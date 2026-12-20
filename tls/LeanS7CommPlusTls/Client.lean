import LeanS7CommPlus
import LeanS7CommPlusTls.Engine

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
-/

namespace LeanS7CommPlus.Tls

open LeanS7 LeanS7CommPlus

structure TlsClient where
  connection : Transport.Connection
  engine : Engine
  session : Session
  counters : IntegrityCounters := {}
  timeoutMs : Option Nat
  /-- The ServerSessionVersion from CreateObject, whose device string picks the
      legitimation exchange. -/
  serverSessionVersion : ByteArray := .empty
  /-- The effective protection level last read, `none` when the PLC did not report one. -/
  protectionLevel : Option UInt32 := none
  /-- The TLS exporter secret for `EXPERIMENTAL_OMS`, rolled after each new-mode
      legitimation; `none` when the engine could not export it. -/
  omsSecret : Option ByteArray := none
  /-- The s7commplus emulator sends its EXPLORE replies without the ExploreId and
      IntegrityId a controller puts before the objects (`exploreItems`). -/
  peer : PeerProfile := .controller

private def orFail [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| IO.userError s!"{label}: {reprStr error}"

/-- The most bytes one COTP data unit carries here: below the 1024-byte TPDU. -/
def maxUnit : Nat := 1000

/-- Send the records the engine has ready, in COTP data units. -/
def flush (connection : Transport.Connection) (engine : Engine) (timeoutMs : Option Nat) : IO Unit := do
  let out ← engine.drain
  let mut offset := 0
  while offset < out.size do
    let piece := out.extract offset (offset + maxUnit)
    Transport.sendData connection.socket piece timeoutMs
    offset := offset + piece.size

/-- Run the handshake, feeding it the PLC's records, for at most `rounds` round trips.
    When the engine rejects a record, the alert it queued is sent before the error. -/
def runHandshake (connection : Transport.Connection) (engine : Engine) (timeoutMs : Option Nat)
    (rounds : Nat := 16) : IO Unit := do
  for _ in [0:rounds] do
    let done ← engine.handshake
    flush connection engine timeoutMs
    if done then return
    let records ← Transport.receiveData connection.socket timeoutMs
    try engine.feed records
    catch error =>
      try flush connection engine timeoutMs catch _ => pure ()
      throw error
  throw <| IO.userError s!"the TLS handshake did not finish within {rounds} round trips"

/-- Send one plaintext frame and return the next whole S7CommPlus message, passing over
    skippable SystemEvents. -/
def TlsClient.roundTrip (client : TlsClient) (frame : ByteArray) : IO ByteArray := do
  client.engine.write frame
  flush client.connection client.engine client.timeoutMs
  let mut buffer := ByteArray.empty
  let mut skipped := 0
  for _ in [0:4096] do
    if buffer.size ≥ 4 && fragmentsComplete buffer then
      match systemEventPayload? buffer with
      | none => return buffer
      | some payload =>
        if systemEventSkippable payload && skipped < maxSystemEventsPerReply then
          buffer := afterSystemEvent buffer
          skipped := skipped + 1
          continue
        else
          throw <| IO.userError s!"the PLC sent a SystemEvent instead of a reply ({payload.size} bytes)"
    client.engine.feed (← Transport.receiveData client.connection.socket client.timeoutMs)
    buffer := buffer ++ (← client.engine.read)
  throw <| IO.userError "no whole reply within 4096 data units"

/-- One request in the session phases before the IntegrityIds (V1 or V2 frame, plain
    session send): the reply payload (`tlsPlainStepW`, proved in `TlsSessionIO`). -/
def TlsClient.plainStep (client : TlsClient) (request : Request)
    (sessionId : ByteArray → Option UInt32 := fun _ => none) : IO (TlsClient × ByteArray) := do
  let (session, payload) ← tlsPlainStepW client.roundTrip client.session request sessionId
  pure ({ client with session }, payload)

/-- One request with an IntegrityId in a V2 frame (`Session.sendV2`): the reply's
    function (the request's, or the generic error) and payload. A read reply must carry
    the request's id plus its sequence number (`tlsReplyIntegrityId`), from a controller
    and from the s7commplus emulator since gijzelaerr/s7commplus-python#288
    (`tlsStepReplyW`, proved in `TlsSessionIO`). -/
def TlsClient.stepReply (client : TlsClient) (request : Request) : IO (TlsClient × UInt16 × ByteArray) := do
  let (session, counters, function, payload) ←
    tlsStepReplyW client.roundTrip client.session client.counters request
  pure ({ client with session, counters }, function, payload)

/-- One request with an IntegrityId in a V2 frame: the reply payload. -/
def TlsClient.step (client : TlsClient) (request : Request) : IO (TlsClient × ByteArray) := do
  let (client, _, payload) ← client.stepReply request
  pure (client, payload)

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
    secret for the new exchange). -/
def TlsClient.authenticate (client : TlsClient) (password : String) (user : String := "") :
    IO (TlsClient × Option LegitimationReport) := do
  let send (request : Request) : StateT TlsClient IO (UInt16 × ByteArray) := do
    let (next, function, payload) ← (← get).stepReply request
    set next
    pure (function, payload)
  let before := client.protectionLevel
  let ((state, result), client) ←
    (legitimate send client.serverSessionVersion password user
      { level := client.protectionLevel, omsSecret := client.omsSecret }).run client
  let client := { client with protectionLevel := state.level, omsSecret := state.omsSecret }
  match result, before, state.level with
  | .error error, _, _ => throw <| IO.userError error.message
  | .ok (some mode), some before, some after => pure (client, some { mode, before, after })
  | _, _, _ => pure (client, none)

/-- How the PLC's certificate is accepted. -/
inductive CertificateCheck where
  /-- Its SHA-256 fingerprint must equal this one. -/
  | pin (fingerprint : ByteArray)
  /-- Any certificate: for tests only, and the CLI says so. -/
  | insecure

/-- Connect, run InitSSL and the TLS handshake, check the certificate, and open the
    session: CreateObject, SetupSession, and the protection-level read s7commplus sends.
    With a password, legitimate (`TlsClient.authenticate`) and close the connection if
    that fails. -/
def TlsClient.connect (host : String) (port : UInt16) (check : CertificateCheck)
    (timeoutMs : Option Nat := some 5000) (password : Option String := none) (user : String := "")
    (peer : PeerProfile := .controller) :
    IO (TlsClient × String × Option LegitimationReport) := do
  let connection ← connectTransport host port timeoutMs
  let plain : Client := { connection, session := Session.initial, timeoutMs }
  let (plain, _) ← plain.step .initSsl
  let engine ← Engine.new ""
  runHandshake connection engine timeoutMs
  let certificate ← engine.peerCertificate
  match check with
  | .pin fingerprint =>
    if certificate.isEmpty || Sha256.hash certificate != fingerprint then
      Transport.disconnect connection timeoutMs
      throw <| IO.userError "the PLC's certificate does not match the pinned fingerprint"
  | .insecure => pure ()
  -- s7commplus derives the secret right after the handshake and goes on without it.
  let omsSecret ← try
      pure (some (← engine.exportKeyingMaterial omsExporterLabel (UInt32.ofNat omsExporterLength)))
    catch _ => pure none
  let client : TlsClient := { connection, engine, session := plain.session, timeoutMs, omsSecret, peer }
  -- CreateObject, SetupSession and the protection-level read s7commplus sends
  -- (`openTlsSessionW`, proved in `TlsSessionIO`).
  let opened ← openTlsSessionW client.roundTrip client.session
  let client := { client with
    session := opened.session, counters := opened.counters,
    serverSessionVersion := opened.serverSessionVersion, protectionLevel := opened.protectionLevel }
  let description ← engine.description
  match password with
  | none => pure (client, description, none)
  | some password =>
    try
      let (client, report) ← client.authenticate password user
      pure (client, description, report)
    catch error =>
      try Transport.disconnect connection timeoutMs catch _ => pure ()
      throw error

/-- One GetMultiVariables request and its reply. The reply carries its IntegrityId after
    the body and before four zero bytes (`… 00 00 05 00000000` from a CPU 1511-1 PN FW
    V2.9.9); its value is checked in `TlsClient.stepReply`. -/
def TlsClient.readExchange (client : TlsClient) (request : ReadRequest) : IO (TlsClient × ReadReply) := do
  let (client, payload) ← client.step (.read request)
  pure (client, ← orFail "read reply" (decodeWithIntegrity (.trailing 4) decodeReadReply payload))

/-- One SetMultiVariables request and its reply, the IntegrityId after the body and
    before four zero bytes (`00 00 06 00000000` from a CPU 1511-1 PN FW V2.9.9,
    s7commplus's debug log of 2026-11-29). -/
def TlsClient.writeExchange (client : TlsClient) (request : WriteRequest) : IO (TlsClient × WriteReply) := do
  let (client, payload) ← client.step (.write request)
  pure (client, ← orFail "write reply" (decodeWithIntegrity (.trailing 4) decodeWriteReply payload))

/-- One EXPLORE: a controller sends the ExploreId and the IntegrityId before the
    objects, the emulator neither. -/
def TlsClient.exploreTrees (client : TlsClient) (exploreId : UInt32) (attributes : List UInt32) :
    IO (TlsClient × List Item) := do
  let (client, payload) ← client.step (.explore exploreId attributes)
  let header := client.peer == .controller
  match exploreItems payload header header with
  | .ok items => pure (client, items)
  | .error message => throw <| IO.userError message

/-- Request frames over TLS carry an IntegrityId and no HMAC. -/
def TlsClient.frameOverhead : Nat := requestFrameOverhead true false

/-- The TLS client runs every operation of `PlcSession`: reads and writes by address or
    by name, batches, browsing and type information, as the plain client does. Requests
    use the VLQ object qualifier. -/
instance : PlcSession TlsClient where
  readExchange := TlsClient.readExchange
  writeExchange := TlsClient.writeExchange
  explore := TlsClient.exploreTrees
  qualifierForm := fun _ => .vlq
  frameOverhead := fun _ => TlsClient.frameOverhead
  getVariable := fun client objectId address => client.step (.getVariableOf objectId address)
  setVariable := fun client objectId address value => client.step (.setVariableOf objectId address value)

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
  Transport.disconnect client.connection client.timeoutMs

end LeanS7CommPlus.Tls
