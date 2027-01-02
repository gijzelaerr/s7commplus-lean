import LeanS7CommPlus
import LeanS7CommPlusTls.TlsWire

/-!
# An S7CommPlus session over TLS

InitSSL in the clear, then the TLS handshake in COTP data units, then, inside TLS,
CreateObject (V1 frame), SetupSession (V2 frame) and V2 requests with IntegrityIds and
no HMAC (`Session.sendV2`). The frames are those s7commplus sends a CPU 1511-1 PN FW
V2.9.9 (its debug log of 2026-11-29). The PLC's certificate is pinned by its SHA-256
fingerprint.

With a password, `TlsClient.connect` legitimates after the protection-level read, as
s7commplus `authenticate()` does (`LeanS7CommPlus.legitimate`): the legacy exchange or
the new one, which the firmware picks, the latter with an optional user name and a key
from the TLS exporter secret for `EXPERIMENTAL_OMS`.

Once open, the session is a `Client` with IntegrityId counters (`Client.tls`), and every
operation is the plain client's own, run over `sessionWire`: reads, writes, browsing, data
and alarm subscriptions, and reconnecting. So the theorems about those operations hold here.
-/

namespace LeanS7CommPlus.Tls

open LeanS7 LeanS7CommPlus

/-- What a TLS session was opened with, for `TlsClient.reconnect` (s7commplus keeps the
    `connect()` arguments). -/
structure TlsParameters where
  host : String
  port : UInt16
  check : CertificateCheck
  password : Option String
  user : String
  /-- The ServerSession.Role asked for (s7commplus `session_role`). -/
  role : Option UInt32 := none

structure TlsClient where
  /-- The session, its subscriptions and its connection. -/
  client : Client
  engine : Engine
  parameters : TlsParameters
  /-- The effective protection level last read, `none` when the PLC did not report one. -/
  protectionLevel : Option UInt32 := none
  /-- The TLS exporter secret for `EXPERIMENTAL_OMS`, rolled after each new-mode
      legitimation; `none` when the engine could not export it. -/
  omsSecret : Option ByteArray := none

/-- The engine on the socket of a connection. -/
def ioWire (connection : Transport.Connection) (engine : Engine) (timeoutMs : Option Nat) : TlsWire IO where
  send unit := Transport.sendData connection.socket unit timeoutMs
  receiveUnit := Transport.receiveData connection.socket timeoutMs
  engine := engine.run

/-- This client's engine on its socket. -/
def TlsClient.wire (client : TlsClient) : TlsWire IO :=
  ioWire client.client.connection client.engine client.client.timeoutMs

/-- Run an operation of the plain client on the session inside TLS. -/
def TlsClient.over (client : TlsClient) (operation : Wire IO → Client → IO (Client × α)) : IO (TlsClient × α) := do
  let (next, value) ← operation (sessionWire client.wire) client.client
  pure ({ client with client := next }, value)

/-- `TlsClient.over` for an operation that returns the client alone. -/
def TlsClient.after (client : TlsClient) (operation : Wire IO → Client → IO Client) : IO TlsClient := do
  let next ← operation (sessionWire client.wire) client.client
  pure { client with client := next }

/-- What a legitimation did: the exchange, and the protection level before and after. -/
structure LegitimationReport where
  mode : LegitimationMode
  before : UInt32
  after : UInt32

/-- Legitimate with `password`, and `user` in the new exchange (s7commplus
    `authenticate(password, username)`). Returns `none` when there was nothing to do:
    the PLC grants full access, or the password is empty. Fails when the PLC refuses
    the credentials, when its protection level did not drop, or when it cannot be
    legitimated (no protection level, firmware without legitimation, no exporter
    secret for the new exchange). It reads the replies as they come, so it is refused while
    the session has subscriptions, whose notifications could come between. -/
def TlsClient.authenticate (client : TlsClient) (password : String) (user : String := "") :
    IO (TlsClient × Option LegitimationReport) := do
  let some counters := client.client.tls | throw <| IO.userError "not a TLS session"
  unless client.client.registry.states.isEmpty && client.client.alarmIds.isEmpty do
    throw <| IO.userError "legitimate before subscribing"
  let serverSessionVersion := (client.client.createReply.map (·.serverSessionVersion)).getD .empty
  let before := client.protectionLevel
  let ((state, result), session, counters) ←
    legitimateTlsW (roundTripW client.wire) client.client.session counters serverSessionVersion password user
      { level := client.protectionLevel, omsSecret := client.omsSecret }
  let client := { client with
    client := { client.client with session, tls := some counters }
    protectionLevel := state.level, omsSecret := state.omsSecret }
  match result, before, state.level with
  | .error error, _, _ => throw <| IO.userError error.message
  | .ok (some mode), some before, some after => pure (client, some { mode, before, after })
  | _, _, _ => pure (client, none)

/-- Connect, run InitSSL and the TLS handshake, check the certificate, and open the
    session (`openW`, proved in `TlsWireAssurance`). With a password, legitimate
    (`TlsClient.authenticate`). The connection is closed if any of that fails. -/
def TlsClient.connect (host : String) (port : UInt16) (check : CertificateCheck)
    (timeoutMs : Option Nat := some 5000) (password : Option String := none) (user : String := "")
    (peer : PeerProfile := .controller) (role : Option UInt32 := none) :
    IO (TlsClient × String × Option LegitimationReport) := do
  let connection ← connectTransport host port timeoutMs
  try
    let plain : Client := { connection, session := { Session.initial with role }, timeoutMs }
    let (plain, _) ← plain.step .initSsl
    let engine ← Engine.new "" check
    let (opened, omsSecret) ← openW (ioWire connection engine timeoutMs) plain.session
    let client : TlsClient := {
      client := { connection, timeoutMs, peer, session := opened.session, tls := some opened.counters,
                  createReply := some opened.createReply }
      engine, omsSecret, protectionLevel := opened.protectionLevel
      parameters := { host, port, check, password, user, role } }
    let description ← engine.run fun state => (state.description, state)
    match password with
    | none => pure (client, description, none)
    | some password =>
      let (client, report) ← client.authenticate password user
      pure (client, description, report)
  catch error =>
    try Transport.disconnect connection timeoutMs catch _ => pure ()
    throw error

/-- Close this connection and open another the same way: the same certificate check, and the
    same password and user name if there were any (s7commplus `reconnect()`). The data
    subscriptions are kept as ones to create again (`Client.carryOver`). -/
def TlsClient.reconnect (client : TlsClient) : IO TlsClient := do
  let parameters := client.parameters
  try Transport.disconnect client.client.connection client.client.timeoutMs catch _ => pure ()
  let (fresh, _, _) ← TlsClient.connect parameters.host parameters.port parameters.check client.client.timeoutMs
    parameters.password parameters.user client.client.peer parameters.role
  pure { fresh with client := client.client.carryOver fresh.client }

/-- Create a data subscription to these items: its object id. -/
def TlsClient.subscribe (client : TlsClient) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : IO (TlsClient × UInt32) := do
  match ← client.over fun wire session => session.trySubscribeW wire items options with
  | (client, .ok id) => pure (client, id)
  | (_, .error message) => throw <| IO.userError message

/-- Create as many data subscriptions as the items need (`Client.subscribeAll`). -/
def TlsClient.subscribeAll (client : TlsClient) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : IO (TlsClient × List UInt32 × Option String) :=
  client.over fun wire session => session.subscribeAllW wire items options

/-- Create the data subscriptions of the previous session again (`Client.resubscribe`). -/
def TlsClient.resubscribe (client : TlsClient) :
    IO (TlsClient × List (Nat × UInt32) × List (Nat × String)) :=
  client.over fun wire session => session.resubscribeEachW wire session.registry.restorable [] []

/-- The TLS client runs every operation of `PlcSession` with the plain client's code, over
    TLS (`TlsClient.over`). -/
instance : PlcSession TlsClient where
  readExchange := fun client request => client.over fun wire session => session.readExchangeW wire request
  writeExchange := fun client request => client.over fun wire session => session.writeExchangeW wire request
  explore := fun client id attributes => client.over fun wire session => session.exploreTreesW wire id attributes
  tryExplore := fun client id attributes => client.over fun wire session => session.tryExploreW wire id attributes
  exploreRaw := fun client id attributes => client.over fun wire session => session.exploreRawW wire id attributes
  reconnect := TlsClient.reconnect
  resubscribe := TlsClient.resubscribe
  qualifierForm := fun client => client.client.qualifierForm
  frameOverhead := fun client => client.client.frameOverhead
  getVariable := fun client objectId address =>
    client.over fun wire session => session.stepW wire (.getVariableOf objectId address)
  setVariable := fun client objectId address value =>
    client.over fun wire session => session.stepW wire (.setVariableOf objectId address value)
  request := fun client request => client.over fun wire session => session.requestW wire request
  createWatch := fun client job => client.over fun wire session => session.createWatchW wire job
  receiveWatchResult := fun client watch => client.over fun wire session => session.receiveWatchResultW wire watch
  deleteWatch := fun client watch => client.after fun wire session => session.deleteWatchW wire watch
  sessionObject := fun client => client.client.session.sessionId
  subscribe := fun client items options => client.subscribe items options
  receiveNotification := fun client id =>
    client.over fun wire session => session.receiveNotificationW wire id maxNotificationRounds
  unsubscribe := fun client id => client.after fun wire session => session.unsubscribeW wire id
  readAlarms := fun client => client.over fun wire session => session.readAlarmsW wire
  subscribeAlarms := fun client options => client.over fun wire session => session.subscribeAlarmsW wire options
  receiveAlarmNotification := fun client =>
    client.over fun wire session => session.receiveAlarmNotificationW wire maxNotificationRounds
  unsubscribeAlarms := fun client id => client.after fun wire session => session.unsubscribeAlarmsW wire id

/-- Read `size` bytes at `start` of data block `db` (`PlcSession.readDb`). -/
def TlsClient.readDb (client : TlsClient) (db : UInt16) (start size : UInt32) :
    IO (TlsClient × ByteArray) :=
  PlcSession.readDb client db start size

/-- Write `data` at `start` of data block `db` (`PlcSession.writeDb`). -/
def TlsClient.writeDb (client : TlsClient) (db : UInt16) (start : UInt32) (data : ByteArray) :
    IO TlsClient :=
  PlcSession.writeDb client db start data

/-- Read several data-block ranges in as few requests as `limits` allow
    (`PlcSession.readDbMulti`). -/
def TlsClient.readDbMulti (client : TlsClient) (ranges : List (UInt16 × UInt32 × UInt32))
    (limits : BatchLimits := {}) : IO (TlsClient × List (Except UInt64 ByteArray)) :=
  PlcSession.readDbMulti client ranges limits

/-- Write bytes at several data-block offsets in as few requests as `limits` allow
    (`PlcSession.writeDbMulti`). -/
def TlsClient.writeDbMulti (client : TlsClient) (items : List (UInt16 × UInt32 × ByteArray))
    (limits : BatchLimits := {}) : IO (TlsClient × List (Option UInt64)) :=
  PlcSession.writeDbMulti client items limits

/-- The PLC's data blocks: relation id, name and number (`PlcSession.listDataBlocks`). -/
def TlsClient.listDataBlocks (client : TlsClient) : IO (TlsClient × List (UInt32 × String × UInt32)) :=
  PlcSession.listDataBlocks client

def TlsClient.close (client : TlsClient) : IO Unit :=
  Transport.disconnect client.client.connection client.client.timeoutMs

end LeanS7CommPlus.Tls
