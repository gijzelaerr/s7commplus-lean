import Std.Async.TCP
import LeanS7.Transport
import LeanS7CommPlus.Session
import LeanS7CommPlus.Fragments
import LeanS7CommPlus.SystemEvents
import LeanS7CommPlus.KeyedSession
import LeanS7CommPlus.KeyDerivation
import LeanS7CommPlus.Blob
import LeanS7CommPlus.Legitimation
import LeanS7CommPlus.Batch
import LeanS7CommPlus.CpuState
import LeanS7CommPlus.BlockProperties
import LeanS7CommPlus.Network
import LeanS7CommPlus.Identification
import LeanS7CommPlus.SessionInfo
import LeanS7CommPlus.Control
import LeanS7CommPlus.Dispatch
import LeanS7CommPlus.Notification
import LeanS7CommPlus.SubscriptionRegistry
import LeanS7CommPlus.SubscriptionGroups
import LeanS7CommPlus.Plcsim
import LeanS7CommPlus.LegacyOms
import LeanS7CommPlus.Alarms
import LeanS7CommPlus.Traces
import LeanS7CommPlus.Alarm

/-!
# A plain V1 client

Connects over ISO-on-TCP with the S7CommPlus TSAPs (calling `0x0600`, called
`SIMATIC-ROOT-HMI`), opens a plain V1 session and reads, writes and browses data
blocks. The socket, TPKT and COTP data handling come from s7-lean; this module adds
the S7CommPlus connection request, whose called TSAP is a 16-byte name.

Replies split over several fragments are reassembled.

This is a test client for the Python emulator. It does not speak TLS or the
SessionKey handshake, and a real S7-1200/1500 with access protection will refuse it.
-/

namespace LeanS7CommPlus

open LeanS7 Std Std.Net Std.Async

/-- The S7CommPlus COTP connection request, in the parameter order of the Python
    client: calling TSAP, called TSAP, TPDU size. -/
def encodeS7CommPlusConnectionRequest (callingTsap : UInt16) (calledTsap : ByteArray)
    (tpduSizeExponent : UInt8) : ByteArray :=
  let parameters := bytes #[0xc1, 2] ++ uint16BE callingTsap ++
    bytes #[0xc2, UInt8.ofNat calledTsap.size] ++ calledTsap ++ bytes #[0xc0, 1, tpduSizeExponent]
  bytes #[UInt8.ofNat (6 + parameters.size), 0xe0, 0, 0, 0, 1, 0] ++ parameters

/-- The S7CommPlus connection request is a class-0 COTP CR header (length byte, `0xe0`,
    references 0 and 1, class 0) and three TLV parameters in s7-lean's canonical form:
    calling TSAP (`0xc1`), called TSAP (`0xc2`) and TPDU size (`0xc0`). -/
theorem encodeS7CommPlusConnectionRequest_parameters (callingTsap : UInt16) (calledTsap : ByteArray)
    (tpduSizeExponent : UInt8) :
    encodeS7CommPlusConnectionRequest callingTsap calledTsap tpduSizeExponent =
      bytes #[UInt8.ofNat (15 + calledTsap.size), 0xe0, 0, 0, 0, 1, 0] ++
        COTP.encodeParameters
          [{ code := 0xc1, value := uint16BE callingTsap }, { code := 0xc2, value := calledTsap },
           { code := 0xc0, value := bytes #[tpduSizeExponent] }] := by
  have hsize : (bytes #[0xc1, 2] ++ uint16BE callingTsap ++ bytes #[0xc2, UInt8.ofNat calledTsap.size] ++
      calledTsap ++ bytes #[0xc0, 1, tpduSizeExponent]).size = 9 + calledTsap.size := by
    simp only [ByteArray.size_append, bytes_size, uint16BE_size, List.size_toArray, List.length_cons,
      List.length_nil]
    omega
  simp only [encodeS7CommPlusConnectionRequest, hsize, COTP.encodeParameters, uint16BE_size,
    bytes_size, List.size_toArray, List.length_cons, List.length_nil, ByteArray.append_empty]
  have h69 : 6 + (9 + calledTsap.size) = 15 + calledTsap.size := by omega
  rw [h69]
  simp only [ByteArray.append_assoc]
  rfl

/-- The connection request is 16 bytes and the called TSAP. -/
theorem encodeS7CommPlusConnectionRequest_size (callingTsap : UInt16) (calledTsap : ByteArray)
    (tpduSizeExponent : UInt8) :
    (encodeS7CommPlusConnectionRequest callingTsap calledTsap tpduSizeExponent).size = 16 + calledTsap.size := by
  simp only [encodeS7CommPlusConnectionRequest, ByteArray.size_append, bytes_size, uint16BE_size,
    List.size_toArray, List.length_cons, List.length_nil]
  omega

def remoteTsap : ByteArray := "SIMATIC-ROOT-HMI".toUTF8
def localTsap : UInt16 := 0x0600

/-- How a session was opened, kept so `Client.reconnect` can open another the same way
    (s7commplus keeps the `connect()` arguments). -/
inductive ConnectMode where
  | plain
  /-- A V1 SessionKey session, with the test hook's key2 and the legitimation password. -/
  | sessionKey (testKey2 : Option ByteArray) (password : Option String)

structure ConnectParameters where
  host : String
  port : UInt16
  timeoutMs : Option Nat
  mode : ConnectMode
  /-- The ServerSession.Role asked for (s7commplus `session_role`). -/
  role : Option UInt32 := none

structure Client where
  connection : Transport.Connection
  session : Session
  /-- The session key and IntegrityId counters, once a SessionKey setup is accepted. -/
  keyed : Option Keyed := none
  /-- The key family and public key of a SessionKey session, for renewals. -/
  keyOwner : Option (KeyFamily × ByteArray) := none
  /-- The IntegrityId counters of a session inside TLS, whose requests carry IntegrityIds and
      no HMAC. The `tls/` package opens such a session and runs this client's operations over
      a `Wire` that carries the frames in TLS records. -/
  tls : Option IntegrityCounters := none
  timeoutMs : Option Nat
  /-- The kind of peer, for where its keyed replies carry their IntegrityId. -/
  peer : PeerProfile := .controller
  /-- The CreateObject reply of this session, for its session information. -/
  createReply : Option CreateObjectReply := none
  /-- Notification messages that arrived while waiting for replies, oldest first, at
      most `maxQueuedNotifications`. -/
  notifications : Array ByteArray := #[]
  /-- The routing state of this session's data subscriptions. -/
  registry : SubscriptionRegistry.Registry := {}
  /-- The change counter and relation id the next subscription gets (s7commplus starts
      them at 1 and 0x7FFFC001). -/
  subscriptionChangeCounter : UInt8 := 1
  subscriptionRelationId : UInt32 := 0x7FFFC001
  /-- The live alarm subscriptions of this session. -/
  alarmIds : List UInt32 := []
  /-- Deleted alarm subscriptions, whose late notifications are dropped. -/
  retiredAlarmIds : List UInt32 := []
  /-- Alarm notifications that arrived while waiting for a data notification. -/
  alarmFrames : Array ByteArray := #[]
  /-- The parameters this session was opened with, for `reconnect`. -/
  parameters : Option ConnectParameters := none
  /-- Whether reads that find the connection dropped reconnect and run once more. -/
  autoReconnect : Bool := false
  /-- The largest subscription request frame, 0 for no limit (s7commplus `max_request_bytes`). -/
  maxRequestBytes : Nat := 900
  /-- When the last automatic reconnect was attempted (`IO.monoMsNow`). -/
  lastAutoReconnectMs : Option Nat := none

private def awaitIO (operation : Async α) : IO α := do
  let task ← operation.toIO
  task.block

private def orFail [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| IO.userError s!"{label}: {reprStr error}"

/-- Open a TCP connection and the ISO transport connection. -/
def connectTransport (host : String) (port : UInt16) (timeoutMs : Option Nat) :
    IO Transport.Connection := do
  let addresses ← Transport.resolve (.hostname host) port timeoutMs
  let some address := addresses[0]? | throw <| IO.userError s!"cannot resolve {host}"
  let socket ← TCP.Socket.Client.mk
  awaitIO (socket.connect address)
  socket.noDelay
  Transport.sendFrame socket (encodeS7CommPlusConnectionRequest localTsap remoteTsap 0x0a) timeoutMs
  let confirmation ← orFail "COTP connection confirm" <|
    COTP.decodeConnectionConfirm (← Transport.receiveFrame socket timeoutMs)
  let connection : Transport.Connection :=
    { socket, localReference := 1, remoteReference := confirmation.sourceReference,
      tpduSizeExponent := 0x0a }
  pure connection

/-- The most bytes of one reassembled reply, as in the Python client. -/
def maxReplyBytes : Nat := 16 * 1024 * 1024

/-! ## The wire

The request path is written once over any monad that can raise an `IO.Error`, against a
`Wire`: a way to send a frame and to receive one ISO data unit. The client runs it in `IO`
on its socket (`Client.ioWire`); `ClientIO.lean` runs it on a recorded trace and proves
what it sends. -/

/-- Sending a frame and receiving one ISO data unit. -/
structure Wire (m : Type → Type) where
  send : ByteArray → m Unit
  receiveUnit : m ByteArray

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Raise a user error in the wire's monad. -/
def failW (message : String) : m α := throw (IO.userError message)

/-- `orFail` in the wire's monad. -/
def orFailW [Repr ε] (label : String) (result : Except ε α) : m α :=
  match result with
  | .ok value => pure value
  | .error error => failW s!"{label}: {reprStr error}"

/-- `orFailText` in the wire's monad. -/
def orFailTextW (result : Except String α) : m α :=
  match result with
  | .ok value => pure value
  | .error message => failW message

/-- The rest of `receiveMessageW`: `units` data units are in `buffer`; at most `fuel` more
    rounds. -/
def receiveMoreW (wire : Wire m) (units : Nat) (buffer : ByteArray) : Nat → m ByteArray
  | 0 =>
    if fragmentsComplete buffer then pure buffer
    else failW s!"reply exceeds {maxFragments} fragments or {maxReplyBytes} bytes"
  | fuel + 1 =>
    if fragmentsComplete buffer then pure buffer
    else if units ≥ maxFragments || buffer.size > maxReplyBytes then
      failW s!"reply exceeds {maxFragments} fragments or {maxReplyBytes} bytes"
    else do
      let unit ← wire.receiveUnit
      receiveMoreW wire (units + 1) (buffer ++ unit) fuel

/-- Receive ISO data units until they hold a whole, possibly fragmented, message,
    starting from the bytes in `start` if there are any; at most `maxFragments` units
    and `maxReplyBytes` bytes. -/
def receiveMessageW (wire : Wire m) (start : ByteArray := ByteArray.empty) : m ByteArray :=
  (if start.isEmpty then wire.receiveUnit else pure start) >>= fun buffer =>
    receiveMoreW wire 1 buffer maxFragments

end Wire

/-- The payload of a SystemEvent frame (version `0xfe`), if `frame` is one. -/
def systemEventPayload? (frame : ByteArray) : Option ByteArray :=
  if 4 ≤ frame.size ∧ frame.get! 0 = 0x72 ∧ frame.get! 1 = 0xfe then
    let length := (frame.get! 2).toNat * 256 + (frame.get! 3).toNat
    some (frame.extract 4 (4 + length))
  else none

/-- The bytes after a SystemEvent frame and its trailer, if one follows: they can hold the
    start of the reply, which the controller may send in the same data unit. -/
def afterSystemEvent (frame : ByteArray) : ByteArray :=
  let length := (frame.get! 2).toNat * 256 + (frame.get! 3).toNat
  let rest := frame.extract (4 + length) frame.size
  if 4 ≤ rest.size ∧ rest.get! 0 = 0x72 ∧ rest.get! 1 = 0xfe ∧ rest.get! 2 = 0 ∧ rest.get! 3 = 0 then
    rest.extract 4 rest.size
  else rest

/-- How many skippable SystemEvents one wait for a reply passes over, as in s7commplus. -/
def maxSystemEventsPerReply : Nat := 16

/-- How many notifications wait for the subscriptions at most (s7commplus
    `_MAX_QUEUED_NOTIFICATION_FRAMES`); the oldest goes first. -/
def maxQueuedNotifications : Nat := 1000

/-- How many stale replies one wait for a reply passes over, as in s7commplus. -/
def maxStaleReplies : Nat := 16

/-- Queue a notification message, dropping the oldest when the queue is full. -/
def queueNotification (queue : Array ByteArray) (message : ByteArray) : Array ByteArray :=
  if queue.size ≥ maxQueuedNotifications then (queue.extract 1 queue.size).push message else queue.push message

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- The rest of `receiveReplyW`: pass over at most `fuel` more skippable SystemEvents. -/
def skipSystemEventsW (wire : Wire m) (frame : ByteArray) : Nat → m ByteArray
  | 0 =>
    if (systemEventPayload? frame).isSome then
      failW s!"more than {maxSystemEventsPerReply} SystemEvents before the reply"
    else pure frame
  | fuel + 1 =>
    match systemEventPayload? frame with
    | none => pure frame
    | some payload =>
      if systemEventSkippable payload then do
        let next ← receiveMessageW wire (afterSystemEvent frame)
        skipSystemEventsW wire next fuel
      else
        failW s!"the controller sent a SystemEvent instead of a reply ({payload.size} bytes: {payload.toList})"

/-- Receive the reply to a request, passing over skippable SystemEvents
    (`systemEventSkippable`); any other SystemEvent ends the exchange with an error. -/
def receiveReplyW (wire : Wire m) : m ByteArray := do
  let frame ← receiveMessageW wire
  skipSystemEventsW wire frame maxSystemEventsPerReply

/-- The rest of `receiveSortedW`: `stale` stale replies passed over so far, at most `fuel`
    more frames. -/
def sortRepliesW (wire : Wire m) (keyed : Option Keyed) (expected : UInt16) :
    Array ByteArray → Nat → Nat → m (ByteArray × Array ByteArray)
  | _, _, 0 => failW "too many frames before the reply"
  | queue, stale, fuel + 1 => do
    let frame ← receiveReplyW wire
    match sortIncoming keyed expected frame with
    | .error message => failW message
    | .ok .reply => pure (frame, queue)
    | .ok (.notification message) => sortRepliesW wire keyed expected (queueNotification queue message) stale fuel
    | .ok .stale =>
      if stale + 1 > maxStaleReplies then
        failW s!"more than {maxStaleReplies} stale replies while waiting for sequence {expected}"
      else sortRepliesW wire keyed expected queue (stale + 1) fuel

/-- Receive the reply with sequence number `expected` (keyed with `keyed` in a SessionKey
    session), queueing the notifications that arrive before it and skipping stale replies
    (`sortIncoming`). -/
def receiveSortedW (wire : Wire m) (keyed : Option Keyed) (expected : UInt16) (queue : Array ByteArray) :
    m (ByteArray × Array ByteArray) :=
  sortRepliesW wire keyed expected queue 0 (maxQueuedNotifications + maxStaleReplies + 1)

end Wire

/-- The IntegrityId this session expects in the reply to `request`, sent with sequence
    number `sequence` while the counters were those of `keyed` (`replyIntegrityId`), from a
    controller and from the s7commplus emulator alike: the emulator sends the same values
    since gijzelaerr/s7commplus-python#288, only some in other places
    (`checkPeerReplyIntegrityId`). `none` outside a SessionKey session. -/
def Client.expectedReplyId (client : Client) (keyed : Keyed) (request : Request) (sequence : UInt16) :
    Option UInt32 :=
  match client.keyOwner with
  | some (family, _) => replyIntegrityId family request (keyed.counters.next request.function).1 sequence
  | none => none

/-- `Keyed.openReplyTo` for this session's peer and key family. -/
def Client.openReplyTo (client : Client) (keyed : Keyed) (request : Request) (sequence : UInt16)
    (reply : ByteArray) : Except String (ResponseHeader × ByteArray) :=
  keyed.openReplyTo request (client.expectedReplyId keyed request sequence) reply client.peer
    ((client.keyOwner.map Prod.fst).getD .s71200)

/-- The IntegrityId counters of a session inside TLS after it sent `request`. -/
def Client.tlsAfter (client : Client) (request : Request) : Option IntegrityCounters :=
  client.tls.map fun counters => (counters.next request.function).2

/-- The frame a request is sent as, its header, the session after it and the keys after
    it: `Session.send`, `Session.sendKeyed` in a SessionKey session, or `Session.sendV2` in a
    session inside TLS (whose counters move on by `Client.tlsAfter`). `none` for a request
    the session's phase does not allow. -/
def Client.prepare (client : Client) (request : Request) :
    Option (ByteArray × RequestHeader × Session × Option Keyed) :=
  match client.keyed with
  | none =>
    match client.tls with
    | none => (client.session.send request).map fun (frame, header, sent) => (frame, header, sent, none)
    | some counters =>
      (client.session.sendV2 counters request).map fun (frame, header, sent, _) => (frame, header, sent, none)
  | some keyed =>
    (client.session.sendKeyed keyed request).map fun (frame, header, sent, keyed) => (frame, header, sent, some keyed)

/-- The reply header and payload of a received reply frame: SystemEvents between its
    fragments dropped, then reassembled and split, or in a SessionKey session opened under
    the key and checked for the IntegrityId the request expects (`Client.openReplyTo`). In a
    session inside TLS a read reply must carry the request's id plus its sequence number
    (`tlsReplyIntegrityId`). -/
def Client.acceptReply (client : Client) (request : Request) (header : RequestHeader) (replyFrame : ByteArray) :
    Except String (ResponseHeader × ByteArray) := do
  let replyFrame ← (dropSystemEvents replyFrame).mapError fun error => s!"SystemEvent between reply fragments: {reprStr error}"
  match client.keyed with
  | none =>
    let (_, message) ← (reassemble replyFrame).mapError fun error => s!"reply frame: {reprStr error}"
    let (reply, payload) ← (splitResponse message).mapError fun error => s!"reply header: {reprStr error}"
    if let some counters := client.tls then
      checkReplyTo request (tlsReplyIntegrityId request (counters.next request.function).1 header.sequence) reply payload
    pure (reply, payload)
  | some before => client.openReplyTo before request header.sequence replyFrame

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Send a request and receive its reply over `wire`: the reply header and the payload
    after it (`Client.prepare`, `receiveSortedW`, `Client.acceptReply`). -/
def Client.exchangeW (wire : Wire m) (client : Client) (request : Request) :
    m (ResponseHeader × ByteArray × RequestHeader × Session × Option Keyed × Array ByteArray) := do
  let some (frame, header, sent, keyed) := client.prepare request
    | failW s!"request {request.function} is not allowed in phase {repr client.session.phase}"
  wire.send frame
  let (replyFrame, notifications) ← receiveSortedW wire keyed header.sequence client.notifications
  let (reply, payload) ← orFailTextW (client.acceptReply request header replyFrame)
  pure (reply, payload, header, sent, keyed, notifications)

end Wire

/-- The client's socket as a `Wire`. -/
def Client.ioWire (client : Client) : Wire IO where
  send frame := Transport.sendData client.connection.socket frame client.timeoutMs
  receiveUnit := Transport.receiveData client.connection.socket client.timeoutMs

/-- Receive ISO data units until they hold a whole message (`receiveMessageW`). -/
def receiveMessage (connection : Transport.Connection) (timeoutMs : Option Nat)
    (start : ByteArray := ByteArray.empty) : IO ByteArray :=
  receiveMessageW ⟨fun frame => Transport.sendData connection.socket frame timeoutMs,
    Transport.receiveData connection.socket timeoutMs⟩ start

/-- Receive the reply to a request (`receiveReplyW`). -/
def receiveReply (connection : Transport.Connection) (timeoutMs : Option Nat) : IO ByteArray :=
  receiveReplyW ⟨fun frame => Transport.sendData connection.socket frame timeoutMs,
    Transport.receiveData connection.socket timeoutMs⟩

/-- Send a request and receive its reply on the client's socket (`Client.exchangeW`). -/
def Client.exchange (client : Client) (request : Request) :
    IO (ResponseHeader × ByteArray × RequestHeader × Session × Option Keyed × Array ByteArray) :=
  client.exchangeW client.ioWire request

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Run one request through the session state machine over `wire`: the exchange, then
    `Session.receive`, which refuses a reply that does not answer the request. -/
def Client.stepW (wire : Wire m) (client : Client) (request : Request)
    (sessionId : ByteArray → Option UInt32 := fun _ => none) : m (Client × ByteArray) := do
  let (reply, payload, header, sent, keyed, notifications) ← client.exchangeW wire request
  let some next := sent.receive request header reply (sessionId payload)
    | failW s!"reply function {reply.function} sequence {reply.sequence} does not answer request {header.function} sequence {header.sequence}"
  pure ({ client with session := next, keyed, notifications, tls := client.tlsAfter request }, payload)

/-- Send a request that gets no answer over `wire` (a subscription's credit update): the
    frame `Client.prepare` makes, and the client with the session and keys after it. -/
def Client.sendOnlyW (wire : Wire m) (client : Client) (request : Request) (refusal : String) : m Client := do
  let some (frame, _, session, keyed) := client.prepare request | failW refusal
  wire.send frame
  pure { client with session, keyed, tls := client.tlsAfter request }

end Wire

/-- Run one request through the session state machine (`Client.stepW` on the socket). -/
def Client.step (client : Client) (request : Request) (sessionId : ByteArray → Option UInt32 := fun _ => none) :
    IO (Client × ByteArray) :=
  client.stepW client.ioWire request sessionId

/-- Decode a CreateObject reply; when it opened no session, say why if its return value
    does (`createObjectRefusal`), such as a PLC that accepts only TLS sessions. Otherwise
    the decoder's reason, with a non-zero return value in hex. -/
def createObjectReplyText (payload : ByteArray) : Except String CreateObjectReply :=
  match decodeCreateObjectReply payload with
  | .ok reply => .ok reply
  | .error error =>
    match decodeReturnValue payload with
    | .ok returnValue =>
      match createObjectRefusal returnValue with
      | some message => .error message
      | none =>
        let value := if returnValue == 0 then "" else s!" (return value {showCode returnValue})"
        .error s!"CreateObject reply: {reprStr error}{value}"
    | .error _ => .error s!"CreateObject reply: {reprStr error}"

/-- `createObjectReplyText` in `IO`. -/
def createObjectReply (payload : ByteArray) : IO CreateObjectReply :=
  orFailTextW (createObjectReplyText payload)

/-- A CreateObject reply that opened a session. Only the sign bit of the low 16 bits of its
    return value marks a refusal, as for SetVariable (`setVariableAccepted`): a CPU 1512SP
    F-1 PN FW V2.6 answers a usable CreateObject with 0x4000800000000011, and s7commplus
    logs it and goes on. -/
def acceptCreateObject (payload : ByteArray) : Except String CreateObjectReply := do
  let reply ← createObjectReplyText payload
  if reply.returnValue &&& 0x8000 != 0 then
    throw s!"CreateObject failed with return value {showCode reply.returnValue}"
  pure reply

/-- The SetupSession reply's return value is zero. -/
def setupReplyAccepted (setupReply : ByteArray) : Except String Unit := do
  let returnValue ← (decodeReturnValue setupReply).mapError fun error => s!"SetupSession reply: {reprStr error}"
  if returnValue != 0 then
    throw s!"SetupSession failed with return value {showCode returnValue}"

/-- The CreateObject request's session id, read from its reply. -/
def createObjectSessionId (payload : ByteArray) : Option UInt32 :=
  match decodeCreateObjectReply payload with
  | .ok reply => some reply.sessionId
  | .error _ => none

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- CreateObject over `wire` on a fresh connection: the client with the session it opened,
    and the reply (`acceptCreateObject`). -/
def Client.createW (wire : Wire m) (client : Client) : m (Client × CreateObjectReply) := do
  let (client, payload) ← client.stepW wire .createObject createObjectSessionId
  let reply ← orFailTextW (acceptCreateObject payload)
  pure ({ client with createReply := some reply }, reply)

/-- A plain V1 session over `wire` on a fresh connection: CreateObject, then SetupSession
    with the ServerSessionVersion the controller sent (`setupReplyAccepted`). -/
def Client.openPlainW (wire : Wire m) (client : Client) : m Client := do
  let (client, reply) ← client.createW wire
  let (client, setupReply) ← client.stepW wire (.setupSession reply.serverSessionVersion)
  orFailTextW (setupReplyAccepted setupReply)
  pure client

end Wire

/-- Connect, then CreateObject: the client and the CreateObject reply. No InitSSL: it
    announces TLS, and a CPU 1511-1 PN FW V2.9.9 ends a session that sent it without
    starting TLS (see `LeanS7CommPlus.Session`). -/
def Client.create (host : String) (port : UInt16) (timeoutMs : Option Nat)
    (peer : PeerProfile := .controller) (role : Option UInt32 := none) : IO (Client × CreateObjectReply) := do
  let connection ← connectTransport host port timeoutMs
  let client : Client := { connection, session := { Session.initial with role }, timeoutMs, peer }
  client.createW client.ioWire

/-- ServerSession.Roles (attribute 305) of the CreateObject reply (s7commplus
    `server_session_roles`); `none` when the PLC did not send it. -/
def Client.serverSessionRoles (client : Client) : Option UInt32 :=
  client.createReply.bind (·.roles)

/-- ServerSession.Role (attribute 299), whose bit `0x20000000` s7commplus reads as a
    secured session. -/
def Client.serverSessionRole (client : Client) : Option UInt32 :=
  client.createReply.bind (·.role)

/-- (SystemOMS, ProjectOMS) of the session (s7commplus `session_oms_version`). -/
def Client.sessionOmsVersion (client : Client) : Option (UInt32 × Option UInt32) :=
  client.createReply.bind (LeanS7CommPlus.sessionOmsVersion ·.serverSessionVersion)

/-- Order number, firmware, module name and family the PLC reported at connect
    (s7commplus `device_info`). -/
def Client.deviceInfo (client : Client) : Option DeviceInfo :=
  client.createReply.bind (LeanS7CommPlus.deviceInfo ·.serverSessionVersion)

def Client.checkSetupReply (setupReply : ByteArray) : IO Unit :=
  orFailTextW (setupReplyAccepted setupReply)

/-- Connect and open a plain V1 session: CreateObject, SetupSession. -/
def Client.connect (host : String) (port : UInt16) (timeoutMs : Option Nat := some 5000)
    (role : Option UInt32 := none) : IO Client := do
  let connection ← connectTransport host port timeoutMs
  let client : Client := { connection, session := { Session.initial with role }, timeoutMs }
  let client ← client.openPlainW client.ioWire
  pure { client with parameters := some { host, port, timeoutMs, mode := .plain, role } }

/-- What the client makes of the reply to its RenewSessionKey request, sent sealed under the
    keys `before` as `header` with the session `sent` and keys `keyed` after it: the reply
    opened under the old key (`Client.openReplyTo`), answering the request
    (`Session.receive`), and accepted (`Keyed.finishRenewal`), which switches to `newKey`. -/
def Client.acceptRenewal (client : Client) (family : KeyFamily) (newKey : ByteArray) (before keyed : Keyed)
    (sent : Session) (request : Request) (header : RequestHeader) (replyFrame : ByteArray) : Except String Client :=
  match client.openReplyTo before request header.sequence replyFrame with
  | .error message => .error s!"renewal reply: {message}"
  | .ok (reply, _) =>
    match sent.receive request header reply none,
        keyed.finishRenewal newKey replyFrame (responseIntegrity client.peer family FunctionCode.setVariable) with
    | some session, some renewed => .ok { client with session, keyed := some renewed }
    | _, _ => .error "the controller did not accept the renewed SessionKey"

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Send the RenewSessionKey request sealed under the current keys and read its reply over
    `wire`: the renewed client, or why the controller did not take the new key (the caller
    then closes the connection, as s7commplus does). -/
def Client.sendRenewalW (wire : Wire m) (client : Client) (family : KeyFamily) (newKey : ByteArray)
    (request : Request) : m (Except String Client) := do
  let some before := client.keyed | failW "renewal needs a SessionKey session"
  let some (frame, header, sent, keyed) := client.session.sendKeyed before request
    | failW "renewal is not allowed in this phase"
  wire.send frame
  let replyFrame ← receiveReplyW wire
  pure (client.acceptRenewal family newKey before keyed sent request header replyFrame)

/-- Wait for the next frame when no request is outstanding over `wire`: a notification is
    queued, a skippable SystemEvent or a late reply is passed over. -/
def Client.awaitNotificationW (wire : Wire m) (client : Client) : m Client := do
  let frame ← receiveReplyW wire
  match sortIncoming client.keyed client.session.sequence frame with
  | .ok (.notification message) => pure { client with notifications := queueNotification client.notifications message }
  | .ok _ => pure client
  | .error message => failW message

end Wire

/-- Whether a device string names an S7-1200 by its order number, as s7commplus's
    `_S7_1200_ORDER_NUMBER` (`(?:^|;)\s*(?:6ES7|6AG1) 21\d-`) finds it. -/
def namesS71200 (device : String) : Bool :=
  let chars := device.toList
  let matchesAt (rest : List Char) : Bool :=
    let rest := rest.dropWhile isPythonSpace
    ["6ES7 21".toList, "6AG1 21".toList].any fun pattern =>
      rest.take pattern.length == pattern &&
        match rest.drop pattern.length with
        | digit :: '-' :: _ => '0' ≤ digit && digit ≤ '9'
        | _ => false
  matchesAt chars || (List.range chars.length).any fun i =>
    chars[i]? == some ';' && matchesAt (chars.drop (i + 1))

/-- Whether the key inside the SecurityKey blob (key2) signs the V3 frames itself, instead of
    the session key derived from it and the challenge: for an S7-1200 that advertises no
    public key. Controller evidence, not a theorem: a CPU 1215C (6ES7 215-1HG40-0XB0) on FW
    V4.0 resets the connection on the first frame signed with the derived key and answers
    one signed with key2 (s7commplus `_blob_key_signs`, gijzelaerr/s7commplus-python#335, run of
    2026-12-22). It is the only CPU seen to do so. -/
def blobKeySigns (reply : CreateObjectReply) : Bool :=
  reply.fingerprint.isNone && ((sessionVersionString reply.serverSessionVersion).map namesS71200).getD false

/-- The object qualifier's form in the SessionKey setup: TIA Portal sends the V2 form to the
    controller of `blobKeySigns`, which is only tested with it. -/
def setupQualifierForm (reply : CreateObjectReply) : QualifierForm :=
  if blobKeySigns reply then .vlq else .fixed

/-- Draw the handshake's randomness and build the blob: key2 (unless given), key1, the
    IV, and the seed's blinding bytes and ladder input; drawn again in the negligible
    case that the ladder input gives the point at infinity. With `key2Signs` the session key
    is key2 itself (`blobKeySigns`), so the SecurityKey announces the id the blob's header has. -/
partial def drawBlob (family : KeyFamily) (publicKey challenge : ByteArray) (key2? : Option ByteArray)
    (key2Signs : Bool := false) : IO (ByteArray × ByteArray) := do
  let key2 ← match key2? with
    | some key2 => pure key2
    | none => IO.getRandomBytes 24
  let key1 ← IO.getRandomBytes 24
  let iv ← IO.getRandomBytes 16
  let blinding ← IO.getRandomBytes 20
  let prng2 ← IO.getRandomBytes 20
  match buildRealPlcBlob family publicKey challenge key1 key2 iv blinding prng2 with
  | some (blob, derived) => pure (blob, if key2Signs then key2.extract 0 24 else derived)
  | none => drawBlob family publicKey challenge key2? key2Signs

/-- An ephemeral P-256 scalar in `1 … n-1`, from 40 random bytes (the bias is below 2⁻⁶³). -/
def drawScalar : IO Nat := do
  let bytes ← IO.getRandomBytes 40
  pure (Plcsim.beNat bytes % (Plcsim.P256.n - 1) + 1)

/-- The PLCSIM blob and session key from fresh draws; with `testKey1` that key1 instead of a
    drawn one (the emulator holds the session key derived from it). -/
def drawPlcsimBlob (publicKey challenge : ByteArray) (testKey1 : Option ByteArray) :
    IO (ByteArray × ByteArray) := do
  let key1 ← match testKey1 with
    | some key1 =>
      if key1.size == 24 then pure key1 else throw <| IO.userError "a PLCSIM test key is 24 bytes"
    | none => IO.getRandomBytes 24
  let key2 ← IO.getRandomBytes 24
  let iv ← IO.getRandomBytes 16
  match Plcsim.plcsimBlob publicKey challenge key1 key2 iv (← drawScalar) with
  | some result => pure result
  | none => throw <| IO.userError "the PLCSIM public key is not a point of P-256"

/-- Draw the legitimation's randomness and build the answer; drawn again in the
    negligible case that the ladder input gives the point at infinity. -/
partial def drawLegitimationAnswer (family : KeyFamily) (publicKey sessionKey : ByteArray) (password : String)
    (challenge : ByteArray) : IO ByteArray := do
  let iv ← IO.getRandomBytes 16
  let blinding ← IO.getRandomBytes 20
  let prng2 ← IO.getRandomBytes 20
  let scalar ← drawScalar
  let answer := if family = .plcsim then
      Plcsim.plcsimLegitimation publicKey sessionKey password challenge iv scalar
    else legitimationAnswer family publicKey sessionKey password challenge iv blinding prng2
  match answer with
  | some answer => pure answer
  | none => drawLegitimationAnswer family publicKey sessionKey password challenge

/-- The random draws of a SessionKey setup: the blob with its session key, and the
    legitimation answer to a challenge. `Client.ioDraws` draws them from the system's
    random source; `SessionKeyIO` takes any. -/
structure SessionKeyDraws (m : Type → Type) where
  /-- The SessionKey blob and the session key it carries, for a family, public key and challenge. -/
  blob : KeyFamily → ByteArray → ByteArray → m (ByteArray × ByteArray)
  /-- The legitimation answer for a family, public key, session key, password and challenge. -/
  legitimation : KeyFamily → ByteArray → ByteArray → String → ByteArray → m ByteArray

/-- The draws `Client.openSessionKey` makes; with `testKey2`, key2 (key1 for PLCSIM) is the
    given value instead of drawn. `key2Signs` as in `drawBlob`. -/
def Client.ioDraws (testKey2 : Option ByteArray) (key2Signs : Bool := false) : SessionKeyDraws IO where
  blob family publicKey challenge :=
    if family = .plcsim then drawPlcsimBlob publicKey challenge testKey2
    else drawBlob family publicKey challenge testKey2 key2Signs
  legitimation := drawLegitimationAnswer

/-- The request that reads the legitimation challenge (address 303): an S7-1200 reads it
    with the V1 object qualifier. -/
def legitimationChallengeRequest (family : KeyFamily) : Request :=
  if family = .s71200 then .getVarSubstreamedV1 AttributeId.serverSessionRequest
  else .getVarSubstreamed AttributeId.serverSessionRequest

/-- The legitimation challenge in a reply, refused unless it is 20 bytes. -/
def legitimationChallengeOf (payload : ByteArray) : Except String ByteArray :=
  match decodeLegitimationChallenge payload with
  | .ok challenge =>
    if challenge.size ≠ 20 then .error s!"legitimation challenge of {challenge.size} bytes, expected 20"
    else .ok challenge
  | .error error => .error s!"legitimation challenge: {reprStr error}"

/-- Whether the controller accepted the legitimation answer. -/
def legitimationAccepted (reply : ByteArray) : Except String Unit :=
  if legitimationRefused reply then
    let code := match decodeReturnValue reply with
      | .ok value => s!": return_value={showCode value}"
      | .error _ => ""
    .error s!"the controller refused the legitimation (wrong password?){code}"
  else .ok ()

/-- The ServerSessionVersion a SessionKey setup echoes: PLCSIM refuses the legitimation
    unless the echo carries the S7-1500's elements 315-318. Any other controller that will be
    given a password gets a legacy SystemOMS, so that newer firmware accepts the SessionKey
    legitimation (`legacySystemOmsEcho`); without a password its own value is echoed. -/
def sessionKeyEcho (family : KeyFamily) (legitimates : Bool) (serverSessionVersion : ByteArray) : ByteArray :=
  if family = .plcsim then Plcsim.patchServerSessionVersion serverSessionVersion
  else if legitimates then legacySystemOmsEcho serverSessionVersion
  else serverSessionVersion

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Legitimate a keyed session with a password over `wire`: read a fresh challenge from
    address 303, write the answer to address 1846, and fail if the controller refuses it. -/
def Client.legitimateW (wire : Wire m) (draws : SessionKeyDraws m) (client : Client) (family : KeyFamily)
    (publicKey sessionKey : ByteArray) (password : String) : m Client := do
  let (client, payload) ← client.stepW wire (legitimationChallengeRequest family)
  let challenge ← orFailTextW (legitimationChallengeOf payload)
  let answer ← draws.legitimation family publicKey sessionKey password challenge
  let (client, reply) ← client.stepW wire (.legitimate answer)
  orFailTextW (legitimationAccepted reply)
  pure client

/-- The SessionKey setup proper, over `wire`: draw the blob and session key, send the
    SessionKey setup with the echo, and on an accepted reply install the key. -/
def Client.setupSessionKeyW (wire : Wire m) (draws : SessionKeyDraws m) (client : Client) (family : KeyFamily)
    (publicKey challenge echo : ByteArray) (form : QualifierForm := .fixed) : m (Client × ByteArray) := do
  let (blob, sessionKey) ← draws.blob family publicKey challenge
  let securityKey := SecurityKey.ofKeys family publicKey sessionKey blob
  let (client, setupReply) ← client.stepW wire (.setupSessionKey echo securityKey.encode form)
  orFailTextW (setupReplyAccepted setupReply)
  pure ({ client with keyed := some (Keyed.install sessionKey family), keyOwner := some (family, publicKey) }, sessionKey)

/-- The activation request after the SessionKey setup, for the families that send one. -/
def Client.activateW (wire : Wire m) (client : Client) (family : KeyFamily) : m Client :=
  if sendsActivation family then do
    let (client, _) ← client.stepW wire .activate
    pure client
  else pure client

/-- `Client.openSessionKey` over `wire`, with the draws given. -/
def Client.openSessionKeyW (wire : Wire m) (draws : SessionKeyDraws m) (client : Client) (reply : CreateObjectReply)
    (challenge : ByteArray) (fingerprint : String) (password : Option String) : m Client := do
  let some (family, _) := parseFingerprint fingerprint
    | failW s!"unsupported fingerprint {fingerprint}"
  let some publicKey := publicKey? fingerprint
    | failW s!"no bundled public key for {fingerprint}"
  let (client, sessionKey) ← client.setupSessionKeyW wire draws family publicKey challenge
    (sessionKeyEcho family password.isSome reply.serverSessionVersion) (setupQualifierForm reply)
  let client ← client.activateW wire family
  let client := { client with
    keyed := client.keyed.map (Keyed.continueAfterActivation · family client.session.sequence) }
  let client ← match password with
    | some password => client.legitimateW wire draws family publicKey sessionKey password
    | none => pure client
  let client := { client with
    keyed := client.keyed.map (Keyed.skipAfterLegitimation · family password.isSome) }
  let (client, _) ← client.stepW wire (.getVarSubstreamed AttributeId.effectiveProtectionLevel)
  pure client

end Wire

/-- Legitimate a keyed session with a password: read a fresh challenge from address
    303, write the answer to address 1846, and fail if the controller refuses it
    (`Client.legitimateW` on the socket). -/
def Client.legitimate (client : Client) (family : KeyFamily) (publicKey sessionKey : ByteArray)
    (password : String) : IO Client :=
  client.legitimateW client.ioWire (Client.ioDraws none) family publicKey sessionKey password

/-- Open a V1 SessionKey session (S7-1200 FW < V4.5, S7-1500 FW 2.6–2.9, families 00
    and 01): build the blob and derive the session key, then the SessionKey setup, the
    activation, the legitimation when a password is given, and the protection-level
    read, then V3 frames throughout.

    PLCSIM (key family 03) builds its 216-byte blob (`Plcsim.plcsimBlob`), echoes the
    ServerSessionVersion with the S7-1500's elements 315-318
    (`Plcsim.patchServerSessionVersion`), sends no activation and answers the legitimation
    with the 284-byte blob; its session key comes from key1, which `testKey2` replaces there.

    With `testKey2`, key2 is the given value instead of drawn. That is for the emulator,
    which holds a configured session key: the session key must be the one derived from
    a key2 the emulator knows. Every other draw is random either way. -/
def Client.openSessionKey (client : Client) (reply : CreateObjectReply) (challenge : ByteArray)
    (fingerprint : String) (testKey2 : Option ByteArray) (password : Option String) : IO Client :=
  client.openSessionKeyW client.ioWire (Client.ioDraws testKey2 (blobKeySigns reply)) reply challenge fingerprint password

/-- What probing bundled keys does with connections: open a fresh one (CreateObject),
    close one, and run the SessionKey setup with one candidate key on one. -/
structure ProbeOps (m : Type → Type) where
  create : m (Client × CreateObjectReply)
  close : Client → m Unit
  openKey : Client → CreateObjectReply → ByteArray → String → m Client

/-- The message when no bundled key was accepted. -/
def refusedEveryKey : String := "the controller refused every bundled public key of its family"

/-- Open a session with each candidate key in turn, in any monad: the first on the given
    connection, every later one on a fresh connection after the one before it was
    closed, until a controller accepts one. -/
def Client.openWithCandidatesW {m : Type → Type} [Monad m] [MonadExcept IO.Error m] (ops : ProbeOps m) :
    Client → CreateObjectReply → List String → m Client
  | _, _, [] => throw <| IO.userError refusedEveryKey
  | client, reply, fingerprint :: rest => do
    let some challenge := reply.challenge
      | throw <| IO.userError "the controller sends no session challenge"
    tryCatch (ops.openKey client reply challenge fingerprint) fun _ => do
      ops.close client
      match rest with
      | [] => throw <| IO.userError refusedEveryKey
      | _ :: _ =>
        let (client, reply) ← ops.create
        Client.openWithCandidatesW ops client reply rest

/-- `ProbeOps` on real connections to `host`. Closing ignores a failure, since the
    connection is given up anyway. -/
def Client.ioProbeOps (host : String) (port : UInt16) (timeoutMs : Option Nat)
    (testKey2 : Option ByteArray) (password : Option String) (peer : PeerProfile)
    (role : Option UInt32 := none) : ProbeOps IO where
  create := Client.create host port timeoutMs peer role
  close client := try Transport.disconnect client.connection client.timeoutMs catch _ => pure ()
  openKey client reply challenge fingerprint := client.openSessionKey reply challenge fingerprint testKey2 password

/-- Open a session with each candidate key in turn, a fresh connection for every one
    after the first, until a controller accepts one (`Client.openWithCandidatesW`). -/
def Client.openWithCandidates (host : String) (port : UInt16) (timeoutMs : Option Nat)
    (testKey2 : Option ByteArray) (password : Option String) (peer : PeerProfile)
    (role : Option UInt32 := none) : Client → CreateObjectReply → List String → IO Client :=
  Client.openWithCandidatesW (Client.ioProbeOps host port timeoutMs testKey2 password peer role)

def Client.openKeyed (host : String) (port : UInt16) (testKey2 : Option ByteArray)
    (password : Option String) (timeoutMs : Option Nat) (peer : PeerProfile)
    (role : Option UInt32 := none) : IO Client := do
  let (client, reply) ← Client.create host port timeoutMs peer role
  let some challenge := reply.challenge
    | throw <| IO.userError "the controller sends no session challenge"
  if challenge.size < 18 then
    throw <| IO.userError s!"session challenge of {challenge.size} bytes is too short"
  match reply.fingerprint with
  | some fingerprint => client.openSessionKey reply challenge fingerprint testKey2 password
  | none =>
    -- A CPU 1512SP F-1 PN on FW V1.8.4 advertises no key. TIA Portal then uses the
    -- S7-1500 key 00:181B7B0847D11694, which the controller accepts (s7commplus
    -- `_unadvertised_key_family`, gijzelaerr/s7commplus-python#258). Try the bundled S7-1500
    -- keys on fresh sessions, as s7commplus does, and the S7-1200 keys for a CPU 1215C on FW
    -- V4.0, which advertises none either (gijzelaerr/s7commplus-python#335).
    if namesS71500 reply.serverSessionVersion then
      Client.openWithCandidates host port timeoutMs testKey2 password peer role client reply
        (familyFingerprints .s71500)
    else if blobKeySigns reply then
      Client.openWithCandidates host port timeoutMs testKey2 password peer role client reply
        (familyFingerprints .s71200)
    else
      throw <| IO.userError "the controller advertises no public-key fingerprint"

/-- Open a V1 SessionKey session, legitimated with `password` when one is given. -/
def Client.connectSessionKey (host : String) (port : UInt16) (testKey2 : Option ByteArray := none)
    (password : Option String := none) (timeoutMs : Option Nat := some 5000)
    (peer : PeerProfile := .controller) (role : Option UInt32 := none) : IO Client := do
  let client ← Client.openKeyed host port testKey2 password timeoutMs peer role
  pure { client with parameters := some { host, port, timeoutMs, mode := .sessionKey testKey2 password, role } }

/-- What a client keeps when it reconnects as `fresh`: its settings, and the data
    subscriptions as ones to create again. -/
def Client.carryOver (client fresh : Client) : Client :=
  { fresh with
    peer := client.peer, registry := client.registry.clear,
    subscriptionChangeCounter := client.subscriptionChangeCounter,
    subscriptionRelationId := client.subscriptionRelationId,
    maxRequestBytes := client.maxRequestBytes,
    autoReconnect := client.autoReconnect, lastAutoReconnectMs := client.lastAutoReconnectMs }

/-- s7commplus `reconnect()`: close this session and open another with the same
    parameters. The data subscriptions are cleared and remembered for `resubscribe`
    (`SubscriptionRegistry.Registry.clear`), the alarm subscriptions forgotten; the next
    subscription's change counter and relation id carry on. -/
def Client.reconnect (client : Client) : IO Client := do
  let some parameters := client.parameters | throw <| IO.userError "not connected"
  try Transport.disconnect client.connection client.timeoutMs catch _ => pure ()
  let fresh ← match parameters.mode with
    | .plain => Client.connect parameters.host parameters.port parameters.timeoutMs parameters.role
    | .sessionKey testKey2 password =>
      Client.connectSessionKey parameters.host parameters.port testKey2 password parameters.timeoutMs client.peer
        parameters.role
  pure (client.carryOver fresh)

/-- Renew the session key under the old one: read a fresh challenge, build a new blob
    and session key, write the SecurityKey with SetVariable to address 1830, and install
    the new key only if the reply opens under the old key and accepts the write
    (`Keyed.finishRenewal`). Otherwise the connection is closed and an error raised. -/
def Client.renewSessionKey (client : Client) (testKey2 : Option ByteArray := none) : IO Client := do
  let some (family, publicKey) := client.keyOwner | throw <| IO.userError "renewal needs a SessionKey session"
  if family = .plcsim then
    throw <| IO.userError "PLCSIM refuses a session key renewal (s7commplus sends none)"
  -- The challenge is read with the generic layout for every family, as s7commplus
  -- `_renewal_challenge_payload` does: a CPU 1214C FW V4.2 rejects the S7-1200
  -- legitimation layout mid-session (s7commplus#169), and a CPU 1211C FW V4.5.2
  -- configured as V4.2 reset the connection on it (s7commplus-lean run of 2026-11-29).
  let read : Request := .getVarSubstreamed AttributeId.serverSessionRequest
  let (client, payload) ← client.step read
  let challenge ← orFail "renewal challenge" (decodeLegitimationChallenge payload)
  if challenge.size ≠ 20 then
    throw <| IO.userError s!"renewal challenge of {challenge.size} bytes, expected 20"
  let (blob, newKey) ← drawBlob family publicKey challenge testKey2 (client.createReply.any blobKeySigns)
  let securityKey := SecurityKey.ofKeys family publicKey newKey blob
  let request := Request.renewSessionKey securityKey.encode
  match ← client.sendRenewalW client.ioWire family newKey request with
  | .ok renewed => pure renewed
  | .error message =>
    Transport.disconnect client.connection client.timeoutMs
    throw <| IO.userError s!"{message}; connection closed"

/-- Whether this session's requests carry IntegrityIds: a SessionKey session's and a
    session's inside TLS do. -/
def Client.identified (client : Client) : Bool := client.keyed.isSome || client.tls.isSome

/-- Whether this session's EXPLORE replies carry an IntegrityId before the objects. Inside TLS
    the s7commplus emulator sends none. -/
def Client.exploreIdentified (client : Client) : Bool :=
  client.keyed.isSome || (client.tls.isSome && client.peer == .controller)

def Client.qualifierForm (client : Client) : QualifierForm :=
  if client.identified then .vlq else .fixed

/-! ## Data subscriptions

As s7commplus's `create_subscription()`, `receive_subscription_notification()` and
`delete_subscription()`: a subscription is created in the session's subscription
container, its notifications are routed by `SubscriptionRegistry`, and before the
controller runs out of credits the client sends it a new credit limit, a SetVariable it
does not answer. -/

/-- DB.ValueActual and ControllerArea.ValueActual (s7commplus `Ids.DB_VALUE_ACTUAL`,
    `Ids.CONTROLLER_AREA_VALUE_ACTUAL`): the sub-area a subscription item reads. -/
def dbValueActual : UInt32 := 2550
def controllerAreaValueActual : UInt32 := 3736

/-- A subscription item for a variable (access area and LIDs) without a reference id of its
    own (0), with SymbolCRC 0 and the access sub-area s7commplus's `SubscriptionItem` infers. -/
def subscriptionItem (address : UInt32 × List UInt32) : Subscription.RefItem :=
  { referenceId := 0, accessArea := address.1, symbolCrc := 0,
    accessSubArea := if address.1 &&& 0xFFFF0000 == 0x8A0E0000 then dbValueActual else controllerAreaValueActual,
    lids := address.2 }

/-- The object ids of a CreateObject reply (s7commplus `parse_create_object_session_id`),
    refused when its return value is not 0 or it carries none. -/
def createdObjectIds (payload : ByteArray) : Except String (List UInt32) := do
  let (returnValue, cursor) ← (Vlq.decodeUInt64 { data := payload }).mapError fun e => s!"CreateObject reply: {reprStr e}"
  let (count, cursor) ← cursor.readUInt8.mapError fun e => s!"CreateObject reply: {reprStr e}"
  let (ids, _) ← (decodeVlqList count.toNat cursor).mapError fun e => s!"CreateObject reply: {reprStr e}"
  if returnValue != 0 || ids.isEmpty then
    throw s!"subscription creation failed: PLC returned {showCode returnValue}"
  pure ids

/-- A reply payload without the IntegrityId that a keyed session's peer puts before the
    body of this function's replies (`responseIntegrity`). -/
def Client.replyBody (client : Client) (function : UInt16) (payload : ByteArray) : Except String ByteArray :=
  match client.keyed, client.keyOwner with
  | some _, some (family, _) =>
    match LeanS7CommPlus.responseIntegrity client.peer family function with
    | .leading =>
      match decodeLeadingIntegrityId payload with
      | .ok (_, rest) => .ok rest
      | .error error => .error s!"reply IntegrityId: {reprStr error}"
    | _ => .ok payload
  | _, _ => .ok payload

/-- `Client.replyBody` in `IO`. -/
def Client.bodyOf (client : Client) (function : UInt16) (payload : ByteArray) : IO ByteArray :=
  match client.replyBody function payload with
  | .ok body => pure body
  | .error message => throw <| IO.userError message

/-- Settings of a data subscription, with s7commplus's defaults. -/
structure SubscriptionOptions where
  cycleMs : UInt32 := 100
  /-- Notification credits, -1 for unlimited. -/
  creditLimit : Int := 10
  creditStep : Nat := 5
  queueSize : Nat := 100

/-- The credit limit as the INT attribute's bits. -/
def SubscriptionOptions.creditBits (options : SubscriptionOptions) : UInt16 :=
  (Int16.ofInt options.creditLimit).toUInt16

/-- Alarm notifications kept for `receiveAlarmNotification` (s7commplus keeps 100). -/
def maxQueuedAlarmFrames : Nat := 100

/-- The subscription id of a notification message (from its opcode), if it has one. -/
def notificationSubscriptionId (message : ByteArray) : Option UInt32 :=
  if message.size ≥ 5 && message.get! 0 == 0x33 then
    match ({ data := message, offset := 1 } : Cursor).readUInt32BE with
    | .ok (id, _) => some id
    | .error _ => none
  else none

/-! ## Alarms -/

/-- Whether an alarm subscription may carry the domain filter and the text attributes:
    not on an S7-1200, known by its key family or its device string (s7commplus
    `_alarm_texts_and_domain_filter`). -/
def Client.alarmTextsAndDomainFilter (client : Client) : Bool :=
  let family := client.keyOwner.map (·.1)
  let device := client.createReply.bind (sessionVersionString ·.serverSessionVersion)
  !(family == some .s71200 || (device.map namesS71200).getD false)

/-- The options of `Client.subscribeAlarms`, as s7commplus `create_alarm_subscription`
    takes them: `none` for every language and every domain. -/
structure AlarmOptions where
  languages : Option (List UInt32) := none
  domains : Option (List UInt16) := none
  creditLimit : Int := 10

/-- An alarm notification as s7commplus's `AlarmNotification`. -/
structure AlarmEvent where
  subscriptionId : UInt32
  creditTick : UInt8
  sequenceNumber : UInt32
  changeCounter : UInt8
  timestamp : Option UInt64
  alarms : List AlarmRecord

/-- The event of an alarm notification message, as `parse_alarm_notification` reads it. -/
def alarmEvent (message : ByteArray) : Except String AlarmEvent := do
  let (n, _) ← (decodeAlarmNotification { data := message }).mapError
    fun error => s!"alarm notification: {reprStr error}"
  let objects := (n.alarms.map (·.objects)).getD []
  let some alarms := (objects.filter isAlarmClass).mapM alarmRecord
    | throw "alarm notification: an alarm field is not an integer"
  let subscriptionId := match n.alarms with
    | some alarmSection => if n.head.subscriptionId = 0 then alarmSection.subscriptionId else n.head.subscriptionId
    | none => n.head.subscriptionId
  pure { subscriptionId, creditTick := n.head.creditTick, sequenceNumber := n.head.sequenceNumber,
         changeCounter := n.head.changeCounter, timestamp := n.head.timestamp, alarms }

/-- Bytes this session's request frames add to a payload: no IntegrityId in a plain V1
    session; an IntegrityId inside TLS, and the HMAC too in a SessionKey session. -/
def Client.frameOverhead (client : Client) : Nat :=
  requestFrameOverhead client.identified client.keyed.isSome

/-- The CreateObject request of a data subscription to these items, or why it is refused
    before anything is sent: s7commplus `create_subscription()`. An item without a reference
    id gets its position, and the request frame must stay within `maxRequestBytes`. -/
def Client.subscriptionRequest (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions) : Except String Subscription.Request := do
  let container := (client.createReply.map (·.subscriptionContainer)).getD 0
  if container == 0 then
    throw "the PLC did not provide a subscription container object"
  if items.isEmpty || items.any (·.lids.isEmpty) then
    throw "a subscription needs items, each with at least one LID"
  unless options.creditStep ≤ 255 do throw "credit step must be between 0 and 255"
  unless -1 ≤ options.creditLimit ∧ options.creditLimit < 32768 do
    throw "credit limit must be -1 or a signed 16-bit positive value"
  if options.queueSize = 0 then throw "queue size must be positive"
  Subscription.checkReferences (Subscription.numberItems items)
  let request : Subscription.Request :=
    { Subscription.planRequest container options.cycleMs options.creditBits (Subscription.numberItems items) with
      relationId := client.subscriptionRelationId, changeCounter := client.subscriptionChangeCounter }
  let frame := (Subscription.encodeSubscriptionRequest request).size + client.frameOverhead
  if 0 < client.maxRequestBytes ∧ client.maxRequestBytes < frame then
    throw s!"subscription request is {frame} bytes, over maxRequestBytes={client.maxRequestBytes}; \
      use subscribeAll to spread the items over several subscriptions"
  pure request

/-- The groups of items `Client.subscribeAll` creates one subscription for each, or why the
    items are refused before anything is sent. -/
def Client.subscriptionGroups (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions) : Except String (List (List Subscription.RefItem)) :=
  Subscription.subscriptionGroups ((client.createReply.map (·.subscriptionContainer)).getD 0) options.cycleMs
    options.creditBits client.maxRequestBytes client.frameOverhead items

/-- What a data subscription's CreateObject reply makes of the client: the subscription
    registered under the object id the reply gives, the next change counter and relation
    id taken, or why it was not created (and the client unchanged). -/
def Client.acceptSubscription (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions) (payload : ByteArray) : Client × Except String UInt32 :=
  match client.replyBody FunctionCode.createObject payload with
  | .error message => (client, .error message)
  | .ok body =>
    match createdObjectIds body with
    | .error message => (client, .error message)
    | .ok ids =>
      match ids.head? with
      | none => (client, .error "no subscription id")
      | some subscriptionId =>
        match client.registry.register subscriptionId.toNat client.subscriptionChangeCounter.toNat
            options.creditLimit options.creditStep options.queueSize items options.cycleMs.toNat with
        | none => (client, .error "queue size must be positive")
        | some registry =>
          ({ client with registry, subscriptionChangeCounter := client.subscriptionChangeCounter % 0xFF + 1,
                         subscriptionRelationId := client.subscriptionRelationId + 1 }, .ok subscriptionId)

/-- The options a remembered subscription is created again with. -/
def SubscriptionRegistry.Spec.options (spec : SubscriptionRegistry.Spec) : SubscriptionOptions :=
  { cycleMs := UInt32.ofNat spec.cycleMs, creditLimit := spec.creditLimit, creditStep := spec.creditStep,
    queueSize := spec.queueSize }

/-- The request of an alarm subscription, or why it is refused before anything is sent. -/
def Client.alarmSubscription (client : Client) (options : AlarmOptions) : Except String AlarmSubscription := do
  let container := (client.createReply.map (·.subscriptionContainer)).getD 0
  if container == 0 then
    throw "the PLC did not provide a subscription container object"
  unless -1 ≤ options.creditLimit ∧ options.creditLimit ≤ 255 do
    throw "credit limit must be -1 (unlimited) or between 0 and 255"
  let full := client.alarmTextsAndDomainFilter
  if !full && (options.languages.isSome || options.domains.isSome) then
    throw "this PLC refuses the alarm domain filter and text languages in an alarm subscription"
  pure { containerId := container, languages := options.languages.getD [],
         domains := options.domains.getD [0xFFFF],
         creditLimit := (Int16.ofInt options.creditLimit).toUInt16, textsAndDomainFilter := full }

/-- The notification queued for subscription `id`, taken from the registry: `none` when its
    queue is empty. -/
def Client.takeNotification (client : Client) (id : Nat) : Except String (Option (Client × Notification)) :=
  match client.registry.pop id with
  | none => .error s!"unknown subscription {id}"
  | some (_, none) => .ok none
  | some (registry, some note) =>
    match decodeNotification { data := note.message } with
    | .ok (notification, _) => .ok (some ({ client with registry }, notification))
    | .error error => .error s!"notification: {reprStr error}"

/-- What `receiveNotification` does with one notification message: the client after it,
    the credit update to send, and the subscription whose queue to look in next (`none`
    when the message was kept for alarms, dropped or not routed). -/
def Client.dispatchNotification (client : Client) (message : ByteArray) :
    Except String (Client × Option (UInt32 × Nat) × Option UInt32) := do
  -- Alarm notifications wait for `receiveAlarmNotification`; late ones of deleted alarm
  -- subscriptions are dropped (s7commplus `receive_notification()`).
  let frameId := (notificationSubscriptionId message).getD 0
  if client.alarmIds.contains frameId then
    let alarmFrames := if client.alarmFrames.size ≥ maxQueuedAlarmFrames then
        client.alarmFrames.extract 1 client.alarmFrames.size
      else client.alarmFrames
    return ({ client with alarmFrames := alarmFrames.push message }, none, none)
  if client.retiredAlarmIds.contains frameId && (client.registry.find? frameId.toNat).isNone then
    return (client, none, none)
  let notification ← match decodeNotification { data := message } with
    | .ok (notification, _) => pure notification
    | .error error => throw s!"notification: {reprStr error}"
  let note : SubscriptionRegistry.Note :=
    { subscriptionId := notification.subscriptionId.toNat, changeCounter := notification.changeCounter.toNat,
      sequence := notification.sequenceNumber.toNat, creditTick := notification.creditTick.toNat, message }
  let (registry, matched, credit) := client.registry.route note
  let client := { client with registry }
  if !matched then return (client, none, none)
  pure (client, credit.map (notification.subscriptionId, ·), some notification.subscriptionId)

/-- What `receiveAlarmNotification` does with one message: the client after it, the credit
    update to send, and the alarm event (`none` when the message was a data notification,
    routed to its subscription, or a late one of a deleted alarm subscription). -/
def Client.dispatchAlarmMessage (client : Client) (message : ByteArray) :
    Except String (Client × Option (UInt32 × Nat) × Option AlarmEvent) := do
  let id := (notificationSubscriptionId message).getD 0
  if (client.registry.find? id.toNat).isSome then
    let notification ← match decodeNotification { data := message } with
      | .ok (notification, _) => pure notification
      | .error error => throw s!"notification: {reprStr error}"
    let note : SubscriptionRegistry.Note :=
      { subscriptionId := notification.subscriptionId.toNat, changeCounter := notification.changeCounter.toNat,
        sequence := notification.sequenceNumber.toNat, creditTick := notification.creditTick.toNat, message }
    let (registry, matched, credit) := client.registry.route note
    let client := { client with registry }
    let credit := if matched then credit.map (notification.subscriptionId, ·) else none
    return (client, credit, none)
  if client.retiredAlarmIds.contains id then return (client, none, none)
  let event ← alarmEvent message
  pure (client, none, some event)

/-- Whether a DeleteObject reply's body accepts the deletion of a `what`: return value 0. -/
def deleteAccepted (what : String) (body : ByteArray) : Except String Unit :=
  match decodeReturnValue body with
  | .ok 0 => .ok ()
  | .ok value => .error s!"{what} delete failed: PLC returned {showCode value}"
  | .error error => .error s!"DeleteObject reply: {reprStr error}"

/-- Whether a reply body accepts a request: its return value is zero. -/
def accepted (what : String) (body : ByteArray) : Except String Unit :=
  match decodeReturnValue body with
  | .ok 0 => .ok ()
  | .ok value => .error s!"{what} failed: PLC returned {showCode value}"
  | .error error => .error s!"{what}: {reprStr error}"

/-- The object id of an alarm subscription's accepted CreateObject reply body: its first. -/
def alarmSubscriptionId (body : ByteArray) : Except String UInt32 :=
  match createdObjectIds body with
  | .error message => .error s!"alarm subscription failed: {message}"
  | .ok ids => match ids.head? with
    | some id => .ok id
    | none => .error "alarm subscription failed: no object id"

/-- The rounds `receiveNotification` and `receiveAlarmNotification` take at most, each
    reading at most one frame: a bound for the proofs that no session reaches. -/
def maxNotificationRounds : Nat := 1000000000

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Create a data subscription to these items over `wire`: the client and the
    subscription's object id, or why it was not created. A refusal after the request was
    sent keeps the client that sent it, so the session's sequence numbers stay in step. -/
def Client.trySubscribeW (wire : Wire m) (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : m (Client × Except String UInt32) :=
  match client.subscriptionRequest items options with
  | .error message => pure (client, .error message)
  | .ok request => do
    let (client, payload) ← client.stepW wire (.createSubscription request)
    pure (client.acceptSubscription items options payload)

/-- Create every subscription in `specs` again, in order (`Client.resubscribe`). -/
def Client.resubscribeEachW (wire : Wire m) : Client → List SubscriptionRegistry.Spec →
    List (Nat × UInt32) → List (Nat × String) → m (Client × List (Nat × UInt32) × List (Nat × String))
  | client, [], restored, failed => pure (client, restored, failed)
  | client, spec :: rest, restored, failed => do
    let attempt ← tryCatchThe IO.Error (client.trySubscribeW wire spec.items spec.options)
      fun error => pure (client, .error (toString error))
    match attempt with
    | (next, .ok id) =>
      Client.resubscribeEachW wire { next with registry := next.registry.markSpecRestored spec } rest
        (restored ++ [(spec.subscriptionId, id)]) failed
    | (next, .error message) =>
      Client.resubscribeEachW wire next rest restored (failed ++ [(spec.subscriptionId, message)])

/-- Create one subscription for each group, in order (`Client.subscribeAll`): the ids of the
    subscriptions created, and why it stopped if it did. The ones created before stay. -/
def Client.subscribeEachW (wire : Wire m) (options : SubscriptionOptions) (total : Nat) :
    Client → List (List Subscription.RefItem) → List UInt32 → m (Client × List UInt32 × Option String)
  | client, [], created => pure (client, created, none)
  | client, group :: rest, created => do
    let attempt ← tryCatchThe IO.Error (client.trySubscribeW wire group options)
      fun error => pure (client, .error (toString error))
    match attempt with
    | (next, .ok id) => Client.subscribeEachW wire options total next rest (created ++ [id])
    | (next, .error message) =>
      pure (next, created, some (if created.isEmpty then message
        else s!"created {created.length} of {total} subscriptions, then: {message}"))

/-- s7commplus `create_subscriptions()` over `wire`: as many subscriptions as the items need. -/
def Client.subscribeAllW (wire : Wire m) (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : m (Client × List UInt32 × Option String) :=
  match client.subscriptionGroups items options with
  | .error message => pure (client, [], some message)
  | .ok groups => client.subscribeEachW wire options groups.length groups []

/-- Send a subscription's new credit limit over `wire`, without waiting for an answer. -/
def Client.sendCreditW (wire : Wire m) (client : Client) (subscriptionId : UInt32) (creditLimit : Nat) :
    m Client := do
  unless 1 ≤ creditLimit ∧ creditLimit ≤ 255 do
    failW "credit limit must be between 1 and 255"
  client.sendOnlyW wire (Request.subscriptionCredit subscriptionId (UInt16.ofNat creditLimit))
    "credit update outside a ready session"

/-- Send the credit update `dispatchNotification` or `dispatchAlarmMessage` asks for, if any. -/
def Client.sendCreditIfW (wire : Wire m) (client : Client) : Option (UInt32 × Nat) → m Client
  | none => pure client
  | some (subscriptionId, limit) => client.sendCreditW wire subscriptionId limit

/-- Wait for a frame when no notification is queued (`Client.awaitNotificationW`). -/
def Client.awaitIfEmptyW (wire : Wire m) (client : Client) : m Client :=
  if client.notifications.isEmpty then client.awaitNotificationW wire else pure client

/-- The notification queued for `subscriptionId`, if one is given and its queue holds one. -/
def Client.queuedForW (client : Client) : Option UInt32 → m (Option (Client × Notification))
  | some id => orFailTextW (client.takeNotification id.toNat)
  | none => pure none

/-- One round of `receiveNotificationW` once the queue held nothing: wait for a frame if
    none is queued, take the oldest queued message, route it, send the credit update it
    asks for, and look in its subscription's queue; `next` runs the following round. -/
def Client.notificationRoundW (wire : Wire m) (subscriptionId : Option UInt32)
    (next : Client → m (Client × Notification)) (client : Client) : m (Client × Notification) := do
  let client ← client.awaitIfEmptyW wire
  match client.notifications[0]? with
  | none => next client
  | some message =>
    let client := { client with notifications := client.notifications.extract 1 client.notifications.size }
    let (client, credit, target) ← orFailTextW (client.dispatchNotification message)
    let client ← client.sendCreditIfW wire credit
    match target with
    | none => next client
    | some routed =>
      match ← orFailTextW (client.takeNotification (subscriptionId.getD routed).toNat) with
      | some result => pure result
      | none => next client

/-- The next notification of a data subscription over `wire`, in at most `fuel` rounds. -/
def Client.receiveNotificationW (wire : Wire m) (subscriptionId : Option UInt32) :
    Nat → Client → m (Client × Notification)
  | 0, _ => failW s!"no notification in {maxNotificationRounds} rounds"
  | fuel + 1, client => do
    match ← client.queuedForW subscriptionId with
    | some result => pure result
    | none => client.notificationRoundW wire subscriptionId (Client.receiveNotificationW wire subscriptionId fuel)

/-- Delete one data subscription over `wire`. -/
def Client.unsubscribeW (wire : Wire m) (client : Client) (subscriptionId : UInt32) : m Client := do
  orFailTextW (if (client.registry.find? subscriptionId.toNat).isNone then
    .error s!"unknown subscription {subscriptionId}" else .ok ())
  let (client, payload) ← client.stepW wire (.deleteSubscription subscriptionId client.qualifierForm)
  let body ← orFailTextW (client.replyBody FunctionCode.deleteObject payload)
  orFailTextW (deleteAccepted "subscription" body)
  pure { client with registry := client.registry.unregister subscriptionId.toNat }

/-! ### Block watches -/

/-- Set an attribute of a job: whether the PLC accepted it. -/
def Client.setJobValueW (wire : Wire m) (client : Client) (object attributeId : UInt32) (value : PValue)
    (what : String) : m (Client × Except String Unit) := do
  let (client, payload) ← client.stepW wire (.setVariableOf object attributeId value.encode)
  pure (client, (client.replyBody FunctionCode.setVariable payload).bind (accepted what))

/-- Delete a job or its subscription. -/
def Client.deleteJobW (wire : Wire m) (client : Client) (object : UInt32) (what : String) : m Client := do
  let (client, payload) ← client.stepW wire (.deleteSubscription object client.qualifierForm)
  let body ← orFailTextW (client.replyBody FunctionCode.deleteObject payload)
  orFailTextW (accepted what body)
  pure client

/-- Create an object and return the ids of it and the objects in it. -/
def Client.createObjectsW (wire : Wire m) (client : Client) (parent : UInt32) (object : ByteArray) :
    m (Client × List UInt32) := do
  let (client, payload) ← client.stepW wire (.createIn parent object)
  let body ← orFailTextW (client.replyBody FunctionCode.createObject payload)
  let ids ← orFailTextW (createdObjectIds body)
  pure (client, ids)

/-- Let the PLC send one more report of a watch. -/
def Client.creditWatchW (wire : Wire m) (client : Client) (reference : UInt32) : m (Client × Except String Unit) :=
  client.setJobValueW wire reference 2711 (.usint 1) "the request of a block watch report"

/-- Start a watch's job and ask for its first report. -/
def Client.startWatchW (wire : Wire m) (client : Client) (watch : Traces.Watch) : m (Client × Except String Unit) := do
  let (client, started) ← client.setJobValueW wire watch.job Traces.enabledConfigured (.bool 1)
    "the start of the block watch"
  match started with
  | .ok () => client.creditWatchW wire watch.reference
  | .error message => pure (client, .error message)

/-- Install a watch job in the session and subscribe to its reports (s7commplus
    `create_block_watch()`). It changes the PLC and was never run on one. What was made before
    a refusal is removed again when the connection still works; it ends with the session. -/
def Client.createWatchW (wire : Wire m) (client : Client) (job : Traces.WatchJob) (queueSize : Nat := 100) :
    m (Client × Traces.Watch) := do
  orFailTextW (Traces.checkBytes [("request", job.request), ("trigger", job.trigger)])
  if queueSize = 0 then failW "queue size must be positive"
  let container := (client.createReply.map (·.subscriptionContainer)).getD 0
  if container == 0 then failW "the PLC did not provide a subscription container object"
  let (client, ids) ← client.createObjectsW wire client.session.sessionId (Traces.watchObject job)
  let some jobId := ids.head? | failW "no object id of the block watch"
  let object := Traces.watchSubscription job.name client.session.sessionId jobId
  let (client, payload) ← client.stepW wire (.createIn container object)
  match (client.replyBody FunctionCode.createObject payload).bind createdObjectIds with
  | .ok (id :: reference :: _) =>
    let watch : Traces.Watch := { id, job := jobId, reference }
    let some registry := client.registry.register id.toNat 1 (-1) 0 queueSize [] 0
      | failW "queue size must be positive"
    let (client, started) ← ({ client with registry } : Client).startWatchW wire watch
    match started with
    | .ok () => pure (client, watch)
    | .error message =>
      let client ← client.deleteJobW wire id "the removal of the block watch"
      let _ ← client.deleteJobW wire jobId "the removal of the block watch"
      failW message
  | .ok _ =>
    let _ ← client.deleteJobW wire jobId "the removal of the block watch"
    failW "the PLC did not return the ids of the subscription to the block watch"
  | .error message =>
    let _ ← client.deleteJobW wire jobId "the removal of the block watch"
    failW message

/-- The next report of a watch; the PLC is asked for the one after it. -/
def Client.receiveWatchResultW (wire : Wire m) (client : Client) (watch : Traces.Watch) :
    m (Client × Traces.WatchResult) := do
  let (client, notification) ← Client.receiveNotificationW wire (some watch.id) maxNotificationRounds client
  let (client, credited) ← client.creditWatchW wire watch.reference
  orFailTextW credited
  pure (client, Traces.watchResult notification)

/-- Stop a watch: delete its subscription, then its job. -/
def Client.deleteWatchW (wire : Wire m) (client : Client) (watch : Traces.Watch) : m Client := do
  let client ← client.unsubscribeW wire watch.id
  client.deleteJobW wire watch.job "the deletion of the block watch"

/-- Subscribe to alarm events over `wire`: the new alarm subscription's object id. -/
def Client.subscribeAlarmsW (wire : Wire m) (client : Client) (options : AlarmOptions := {}) :
    m (Client × UInt32) := do
  let subscription ← orFailTextW (client.alarmSubscription options)
  let (client, payload) ← client.stepW wire (.createAlarmSubscription subscription)
  let body ← orFailTextW (client.replyBody FunctionCode.createObject payload)
  let subscriptionId ← orFailTextW (alarmSubscriptionId body)
  let alarmIds := client.alarmIds.filter (· != subscriptionId) ++ [subscriptionId]
  let retiredAlarmIds := client.retiredAlarmIds.filter (· != subscriptionId)
  pure ({ client with alarmIds, retiredAlarmIds }, subscriptionId)

/-- Delete one alarm subscription over `wire`; its queued and late notifications are
    dropped. -/
def Client.unsubscribeAlarmsW (wire : Wire m) (client : Client) (subscriptionId : UInt32) : m Client := do
  orFailTextW (if client.alarmIds.contains subscriptionId then .ok ()
    else .error s!"unknown alarm subscription {subscriptionId}")
  let (client, payload) ← client.stepW wire (.deleteSubscription subscriptionId client.qualifierForm)
  let body ← orFailTextW (client.replyBody FunctionCode.deleteObject payload)
  orFailTextW (deleteAccepted "alarm subscription" body)
  let alarmFrames := client.alarmFrames.filter (notificationSubscriptionId · != some subscriptionId)
  pure { client with alarmIds := client.alarmIds.filter (· != subscriptionId),
                     retiredAlarmIds := client.retiredAlarmIds ++ [subscriptionId], alarmFrames }

/-- The next message `receiveAlarmNotificationW` looks at: the oldest queued alarm
    notification, or else the oldest queued notification after waiting for a frame if none
    is queued. -/
def Client.nextAlarmMessageW (wire : Wire m) (client : Client) : m (Client × Option ByteArray) :=
  match client.alarmFrames[0]? with
  | some message =>
    pure ({ client with alarmFrames := client.alarmFrames.extract 1 client.alarmFrames.size }, some message)
  | none => do
    let client ← client.awaitIfEmptyW wire
    match client.notifications[0]? with
    | none => pure (client, none)
    | some message =>
      pure ({ client with notifications := client.notifications.extract 1 client.notifications.size },
        some message)

/-- One round of `receiveAlarmNotificationW` on a message: route it, send the credit
    update it asks for, and return its alarm event; `next` runs the following round. -/
def Client.alarmRoundW (wire : Wire m) (next : Client → m (Client × AlarmEvent)) (client : Client)
    (message : ByteArray) : m (Client × AlarmEvent) := do
  let (client, credit, event) ← orFailTextW (client.dispatchAlarmMessage message)
  let client ← client.sendCreditIfW wire credit
  match event with
  | some event => pure (client, event)
  | none => next client

/-- The next alarm notification over `wire`, in at most `fuel` rounds. -/
def Client.receiveAlarmNotificationW (wire : Wire m) : Nat → Client → m (Client × AlarmEvent)
  | 0, _ => failW s!"no alarm notification in {maxNotificationRounds} rounds"
  | fuel + 1, client => do
    match ← client.nextAlarmMessageW wire with
    | (client, none) => Client.receiveAlarmNotificationW wire fuel client
    | (client, some message) => client.alarmRoundW wire (Client.receiveAlarmNotificationW wire fuel) message

end Wire

/-- Create a data subscription to these items: the client and the subscription's object
    id, or why it was not created (`Client.trySubscribeW` on the socket). -/
def Client.trySubscribe (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : IO (Client × Except String UInt32) :=
  client.trySubscribeW client.ioWire items options

/-- Create a data subscription to these items: the subscription's object id. -/
def Client.subscribe (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : IO (Client × UInt32) := do
  match ← client.trySubscribe items options with
  | (client, .ok id) => pure (client, id)
  | (_, .error message) => throw <| IO.userError message

/-- Create as many data subscriptions as the items need, each request within
    `maxRequestBytes`: s7commplus `create_subscriptions()`. The ids of the subscriptions, in
    item order, and why it stopped before the last one, if it did; those created stay. -/
def Client.subscribeAll (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions := {}) : IO (Client × List UInt32 × Option String) :=
  client.subscribeAllW client.ioWire items options

/-- s7commplus `resubscribe()`: create every subscription remembered from the previous
    session again with its items, cycle, credits and queue size. The PLC assigns new
    ids (`restored` maps the old ones to them); one the PLC refuses lands in `failed` and
    stays remembered for another attempt. -/
def Client.resubscribe (client : Client) :
    IO (Client × List (Nat × UInt32) × List (Nat × String)) :=
  Client.resubscribeEachW client.ioWire client client.registry.restorable [] []

/-- Send a subscription's new credit limit without waiting for an answer
    (s7commplus `send_subscription_credit`). -/
def Client.sendCredit (client : Client) (subscriptionId : UInt32) (creditLimit : Nat) : IO Client :=
  client.sendCreditW client.ioWire subscriptionId creditLimit

/-- Wait for the next frame when no request is outstanding: a notification is queued,
    a skippable SystemEvent or a late reply (such as one to a credit update) is passed
    over. -/
def Client.awaitNotification (client : Client) : IO Client :=
  client.awaitNotificationW client.ioWire

/-- The next notification of a data subscription (of `subscriptionId`, or of any), as
    s7commplus routes it: notifications that arrived while waiting for replies come first,
    and a credit update is sent when the controller has used up its credits but one. -/
def Client.receiveNotification (client : Client) (subscriptionId : Option UInt32 := none) :
    IO (Client × Notification) :=
  Client.receiveNotificationW client.ioWire subscriptionId maxNotificationRounds client

/-- Delete one data subscription (its object, not the container: s7commplus
    `delete_subscription()`). -/
def Client.unsubscribe (client : Client) (subscriptionId : UInt32) : IO Client :=
  client.unsubscribeW client.ioWire subscriptionId

/-- Subscribe to alarm events (s7commplus `create_alarm_subscription()`): the new alarm
    subscription's object id. -/
def Client.subscribeAlarms (client : Client) (options : AlarmOptions := {}) : IO (Client × UInt32) :=
  client.subscribeAlarmsW client.ioWire options

/-- Delete one alarm subscription (s7commplus `delete_alarm_subscription()`); its queued
    and late notifications are dropped. -/
def Client.unsubscribeAlarms (client : Client) (subscriptionId : UInt32) : IO Client :=
  client.unsubscribeAlarmsW client.ioWire subscriptionId

/-- The next alarm notification (s7commplus `receive_alarm_notification()`): queued alarm
    notifications first; data notifications that come first are routed to their
    subscriptions, and late ones of deleted alarm subscriptions are dropped. -/
def Client.receiveAlarmNotification (client : Client) : IO (Client × AlarmEvent) :=
  Client.receiveAlarmNotificationW client.ioWire maxNotificationRounds client

/-- Where this session's reply to a function carries its IntegrityId. -/
def Client.responseIntegrity (client : Client) (function : UInt16) : ResponseIntegrity :=
  match client.keyed, client.keyOwner with
  | some _, some (family, _) => LeanS7CommPlus.responseIntegrity client.peer family function
  | _, _ => if client.tls.isSome then .trailing 4 else .none

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- One GetMultiVariables request and its decoded reply, over `wire`. -/
def Client.readExchangeW (wire : Wire m) (client : Client) (request : ReadRequest) : m (Client × ReadReply) := do
  let (client, payload) ← client.stepW wire (.read request)
  let reply ← orFailW "read reply"
    (decodeWithIntegrity (client.responseIntegrity FunctionCode.getMultiVariables) decodeReadReply payload)
  pure (client, reply)

/-- One SetMultiVariables request and its decoded reply, over `wire`. -/
def Client.writeExchangeW (wire : Wire m) (client : Client) (request : WriteRequest) : m (Client × WriteReply) := do
  let (client, payload) ← client.stepW wire (.write request)
  let reply ← orFailW "write reply"
    (decodeWithIntegrity (client.responseIntegrity FunctionCode.setMultiVariables) decodeWriteReply payload)
  pure (client, reply)

end Wire

/-- One GetMultiVariables request and its decoded reply (`Client.readExchangeW` on the socket). -/
def Client.readExchange (client : Client) (request : ReadRequest) : IO (Client × ReadReply) :=
  client.readExchangeW client.ioWire request

/-- One SetMultiVariables request and its decoded reply (`Client.writeExchangeW` on the socket). -/
def Client.writeExchange (client : Client) (request : WriteRequest) : IO (Client × WriteReply) :=
  client.writeExchangeW client.ioWire request

/-- A name without a zero byte that is not valid UTF-8, one character per byte (Python's Latin-1). -/
def decodeName.latin1 (bytes : List UInt8) : String := String.ofList (bytes.map fun byte => Char.ofNat byte.toNat)

/-- A name attribute as text, as s7commplus `decode_object_name` reads it: UTF-16BE when it
    contains a zero byte (the emulator), else UTF-8 (an S7-1200 sends `ß` as `C3 9F`;
    s7commplus-python#325), or one character per byte when it is not valid UTF-8. -/
def decodeName (utf8OrUtf16 : ByteArray) : String :=
  let bytes := utf8OrUtf16.toList
  if bytes.contains 0 then
    let rec pairs : List UInt8 → List Char
      | high :: low :: rest => Char.ofNat (high.toNat * 256 + low.toNat) :: pairs rest
      | _ => []
    String.ofList (pairs bytes)
  else (String.fromUTF8? utf8OrUtf16).getD (decodeName.latin1 bytes)

/-- A name without a zero byte is read as UTF-8 when it is valid UTF-8. -/
theorem decodeName_of_valid (name : ByteArray) (h : (0 : UInt8) ∉ name.toList) (hv : name.IsValidUTF8) :
    decodeName name = String.fromUTF8 name hv := by
  simp [decodeName, h, String.fromUTF8?, hv]

/-- A name without a zero byte that is not valid UTF-8 is read one character per byte. -/
theorem decodeName_of_invalid (name : ByteArray) (h : (0 : UInt8) ∉ name.toList) (hv : ¬ name.IsValidUTF8) :
    decodeName name = decodeName.latin1 name.toList := by
  simp [decodeName, h, String.fromUTF8?, hv]

/-- A name with a zero byte is read as UTF-16BE code units, two bytes per character; a
    trailing odd byte is dropped. -/
theorem decodeName_of_zero_mem (name : ByteArray) (h : (0 : UInt8) ∈ name.toList) :
    decodeName name = String.ofList (decodeName.pairs name.toList) := by
  simp [decodeName, h]

theorem decodeName.pairs_length : ∀ bytes : List UInt8, (decodeName.pairs bytes).length = bytes.length / 2
  | [] => rfl
  | [_] => by simp [decodeName.pairs]
  | _ :: _ :: rest => by
    simp only [decodeName.pairs, List.length_cons, decodeName.pairs_length rest]
    omega

/-- A name sent as UTF-8 without a zero byte, as an S7-1200 and an S7-1500 send it, reads
    back as itself, `ß` and all. -/
theorem decodeName_utf8 (text : String) (h : (0 : UInt8) ∉ text.toUTF8.toList) :
    decodeName text.toUTF8 = text := by
  rw [decodeName_of_valid _ h text.isValidUTF8]
  rfl

/-- Each data-block object (class 2574, or 4600 for a technology object's DB, as
    `ProgramObject.isDataBlock`) of a tree, with its name and block number. Only
    the block object's own attributes count: an instance data block holds nested objects
    with names of their own. `depth` is the number of open objects; `current` the open
    data block and the depth it opened at. -/
def collectDataBlocks : List Item → Nat → Option (Nat × UInt32 × String × UInt32) →
    List (UInt32 × String × UInt32)
  | [], _, _ => []
  | .objectStart relationId 2574 _ _ _ :: rest, depth, none =>
    collectDataBlocks rest (depth + 1) (some (depth + 1, relationId, "", 0))
  -- a technology object's DB, such as the SpeedAxis in DB 333 of a CPU 1512SP F-1 PN FW V4.1.6
  | .objectStart relationId 4600 _ _ _ :: rest, depth, none =>
    collectDataBlocks rest (depth + 1) (some (depth + 1, relationId, "", 0))
  | .objectStart .. :: rest, depth, current => collectDataBlocks rest (depth + 1) current
  | .attribute 233 (.scalar (.wstring name)) :: rest, depth, some (level, id, old, number) =>
    collectDataBlocks rest depth
      (some (level, id, if depth == level then decodeName name else old, number))
  | .attribute 2521 (.scalar (.udint number)) :: rest, depth, some (level, id, name, old) =>
    collectDataBlocks rest depth (some (level, id, name, if depth == level then number else old))
  -- a CPU 1512SP F-1 PN FW V2.6 sends the block number as a UINT
  | .attribute 2521 (.scalar (.uint number)) :: rest, depth, some (level, id, name, old) =>
    collectDataBlocks rest depth
      (some (level, id, name, if depth == level then number.toUInt32 else old))
  | .objectEnd :: rest, depth, some (level, id, name, number) =>
    if depth == level then (id, name, number) :: collectDataBlocks rest (depth - 1) none
    else collectDataBlocks rest (depth - 1) (some (level, id, name, number))
  | .objectEnd :: rest, depth, none => collectDataBlocks rest (depth - 1) none
  | _ :: rest, depth, current => collectDataBlocks rest depth current

/-- Whether the bytes of `payload` from `offset` on are zero, or a VLQ IntegrityId and
    zero bytes. -/
def zeroTrailer (payload : ByteArray) (offset : Nat) : Bool :=
  let zerosFrom (start : Nat) := (payload.extract start payload.size).toList.all (· == 0)
  zerosFrom offset ||
    match Vlq.decodeUInt32 { data := payload, offset } with
    | .ok (_, next) => zerosFrom next.offset
    | .error _ => false

/-- The items of the object trees in the reply to an EXPLORE. A controller follows the
    return value with the ExploreId (a fixed UInt32) and, in a session with IntegrityIds,
    the IntegrityId, before the objects: a CPU 1512SP F-1 PN FW V2.6 answers
    `00 00000001 06 a1 …` (s7commplus-lean run of 2026-11-29; s7commplus
    `_parse_alarm_explore_response`). The emulator starts the objects right away
    (`exploreHeader := false`). Every tree that follows is read. -/
def exploreItems (payload : ByteArray) (exploreHeader integrityId : Bool) :
    Except String (List Item) := do
  let (returnValue, cursor) ← (Vlq.decodeUInt64 { data := payload }).mapError
    fun error => s!"EXPLORE reply: {reprStr error}"
  if returnValue != 0 then
    throw s!"EXPLORE failed with return value {showCode returnValue}"
  let cursor ← if exploreHeader then do
      let (_, cursor) ← cursor.readUInt32BE.mapError fun error => s!"EXPLORE id: {reprStr error}"
      if integrityId then
        let (_, cursor) ← (Vlq.decodeUInt32 cursor).mapError
          fun error => s!"EXPLORE IntegrityId: {reprStr error}"
        pure cursor
      else pure cursor
    else pure cursor
  let (items, cursor) ← (decodeTrees cursor.remaining cursor).mapError
    fun error => s!"EXPLORE tree: {reprStr error}"
  -- A controller's reply ends its objects with zero bytes (captures of a CPU 1512SP F-1 PN
  -- FW V1.8.4 end `A2 00 00 00 00`), or with an IntegrityId and zero bytes (the TLS
  -- emulator, which ends its replies like a PLC's, s7commplus#284). Other bytes after
  -- them, such as the rest of an object a damaged byte closed early, are refused rather
  -- than ignored: s7commplus scans them.
  unless !exploreHeader || zeroTrailer payload cursor.offset do
    throw "EXPLORE reply: bytes after its objects"
  pure items

/-- The active alarms in the reply to an EXPLORE of the alarm subsystem. -/
def Client.alarmsOfReply (client : Client) (payload : ByteArray) : Except String (List AlarmRecord) :=
  match exploreItems payload (client.peer == .controller) client.exploreIdentified with
  | .error message => .error message
  | .ok items =>
    match alarmRecords items with
    | some alarms => .ok alarms
    | none => .error "alarm browse: an alarm field is not an integer"

/-- The PLC's active alarms over `wire`. -/
def Client.readAlarmsW {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (wire : Wire m) (client : Client) :
    m (Client × List AlarmRecord) := do
  let (client, payload) ← client.stepW wire .exploreAlarms
  let alarms ← orFailTextW (client.alarmsOfReply payload)
  pure (client, alarms)

/-- The PLC's active alarms (s7commplus `read_alarms()`), from an EXPLORE of the alarm
    subsystem. -/
def Client.readAlarms (client : Client) : IO (Client × List AlarmRecord) :=
  client.readAlarmsW client.ioWire

/-- The data blocks in the reply to an EXPLORE of thePLCProgram: relation id, name and
    number. s7commplus 0.3.0 sends the data blocks as consecutive top-level objects,
    later versions wrap them in thePLCProgram. -/
def dataBlockList (payload : ByteArray) (exploreHeader integrityId : Bool) :
    Except String (List (UInt32 × String × UInt32)) := do
  pure (collectDataBlocks (← exploreItems payload exploreHeader integrityId) 0 none)

/-- The type-information container: its children describe every data type of the
    controller (s7commplus `Ids.OBJECT_OMS_TYPE_INFO_CONTAINER`). -/
def ObjectId.typeInfoContainer : UInt32 := 537

/-- The attribute with a type's size in standard access, a UDInt (s7commplus
    `typeinfo.TI_TCOM_SIZE`). -/
def tcomSizeAttribute : UInt32 := 1502

/-- The attribute with the time a type last changed (s7commplus
    `Ids.VARIABLE_TYPE_STRUCT_MODIFICATION_TIME`). -/
def modifiedAttribute : UInt32 := 529

/-- A type object of the type-information container: its relation id (the type-info id a
    data block's LID 1 holds), its members, in the order of its vartype and varname lists,
    its size in standard access (0 when not given) and the time it last changed, when given. -/
structure TypeObject where
  relationId : UInt32
  vartypes : List VartypeElement
  varnames : List ByteArray
  tcomSize : Nat := 0
  modified : Option ByteArray := none

/-- The size an attribute value holds: its first four bytes, big-endian (`_tcom_size`). -/
def tcomSizeOf (value : Value) : Nat :=
  (value.rawBytes.toList.take 4).foldl (fun size byte => 256 * size + byte.toNat) 0

/-- A name as text: UTF-8, as s7commplus decodes it (`errors="replace"`), each invalid
    byte shown as U+FFFD. -/
def nameText (name : ByteArray) : String :=
  match String.fromUTF8? name with
  | some text => text
  | none => String.ofList (name.toList.map fun byte =>
      if byte < 0x80 then Char.ofNat byte.toNat else '�')

/-- Every object of the trees as a type object, in the order the objects close. -/
def objectsOf (items : List Item) : List TypeObject := Id.run do
  let mut stack : List TypeObject := []
  let mut done : Array TypeObject := #[]
  for item in items do
    match item, stack with
    | .objectStart relationId .., _ => stack := { relationId, vartypes := [], varnames := [] } :: stack
    | .vartypes list, top :: rest => stack := { top with vartypes := list.elements } :: rest
    | .varnames list, top :: rest => stack := { top with varnames := list.names } :: rest
    | .attribute id value, top :: rest =>
      if id == tcomSizeAttribute then stack := { top with tcomSize := tcomSizeOf value } :: rest
      else if id == modifiedAttribute then stack := { top with modified := some value.rawBytes } :: rest
    | .objectEnd, top :: rest =>
      done := done.push top
      stack := rest
    | _, _ => pure ()
  done.toList

/-- Every object of the trees that carries a vartype list, in the order the objects close. -/
def collectTypeObjects (items : List Item) : List TypeObject :=
  (objectsOf items).filter (!·.vartypes.isEmpty)

/-- The type objects in the reply to an EXPLORE of the type-information container. -/
def typeObjects (payload : ByteArray) (exploreHeader integrityId : Bool) :
    Except String (List TypeObject) := do
  pure (collectTypeObjects (← exploreItems payload exploreHeader integrityId))

/-! ## Operations shared by the plain and the TLS client -/

/-- What the reads, writes and browsing below need from a session: one GetMultiVariables
    and one SetMultiVariables exchange, an EXPLORE, and the request layout. `Client` is
    an instance, and so is the TLS client (`LeanS7CommPlus.Tls.TlsClient`), so both run
    the same operations. -/
class PlcSession (σ : Type) where
  /-- One GetMultiVariables request and its decoded reply. -/
  readExchange : σ → ReadRequest → IO (σ × ReadReply)
  /-- One SetMultiVariables request and its decoded reply. -/
  writeExchange : σ → WriteRequest → IO (σ × WriteReply)
  /-- One EXPLORE of an object with an attribute list: the items of the reply's trees. -/
  explore : σ → UInt32 → List UInt32 → IO (σ × List Item)
  /-- One EXPLORE that the PLC may refuse or answer with something else: the items of the
      reply's trees, or `none` when there are none to read. -/
  tryExplore : σ → UInt32 → List UInt32 → IO (σ × Option (List Item)) :=
    fun session _ _ => pure (session, none)
  /-- One EXPLORE of an object with an attribute list: the reply payload, its return value
      zero, for readers that scan it as s7commplus does (`ExploreXml.findAndDecompress`). -/
  exploreRaw : σ → UInt32 → List UInt32 → IO (σ × ByteArray) :=
    fun _ _ _ => throw <| IO.userError "raw EXPLORE replies are not supported in this session"
  /-- Close this session and open another the same way (`Client.reconnect`). -/
  reconnect : σ → IO σ :=
    fun _ => throw <| IO.userError "reconnecting is not supported in this session"
  /-- Recreate the data subscriptions of the previous session (`Client.resubscribe`). -/
  resubscribe : σ → IO (σ × List (Nat × UInt32) × List (Nat × String)) :=
    fun _ => throw <| IO.userError "resubscribing is not supported in this session"
  /-- The object-qualifier form of this session's read and write requests. -/
  qualifierForm : σ → QualifierForm
  /-- Bytes this session's request frames add to a payload (`requestFrameOverhead`). -/
  frameOverhead : σ → Nat
  /-- One GetVarSubstreamed of an address of an object: the reply body. -/
  getVariable : σ → UInt32 → UInt32 → IO (σ × ByteArray)
  /-- One SetVariable of an encoded value to an address of an object: the reply body. -/
  setVariable : σ → UInt32 → UInt32 → ByteArray → IO (σ × ByteArray)
  /-- One request of the session and the reply body. -/
  request : σ → Request → IO (σ × ByteArray) :=
    fun _ _ => throw <| IO.userError "this request is not supported in this session"
  /-- The session's own object. -/
  sessionObject : σ → UInt32 := fun _ => 0
  /-- Create a data subscription to items: its object id. -/
  subscribe : σ → List Subscription.RefItem → SubscriptionOptions → IO (σ × UInt32) :=
    fun _ _ _ => throw <| IO.userError "subscriptions are not supported in this session"
  /-- The next notification of a data subscription, of one or of any. -/
  receiveNotification : σ → Option UInt32 → IO (σ × Notification) :=
    fun _ _ => throw <| IO.userError "subscriptions are not supported in this session"
  /-- Delete a data subscription. -/
  unsubscribe : σ → UInt32 → IO σ :=
    fun _ _ => throw <| IO.userError "subscriptions are not supported in this session"
  /-- The PLC's active alarms. -/
  readAlarms : σ → IO (σ × List AlarmRecord) :=
    fun _ => throw <| IO.userError "alarms are not supported in this session"
  /-- Create an alarm subscription: its object id. -/
  subscribeAlarms : σ → AlarmOptions → IO (σ × UInt32) :=
    fun _ _ => throw <| IO.userError "alarms are not supported in this session"
  /-- The next alarm notification. -/
  receiveAlarmNotification : σ → IO (σ × AlarmEvent) :=
    fun _ => throw <| IO.userError "alarms are not supported in this session"
  /-- Install a job that watches the values inside a block. -/
  createWatch : σ → Traces.WatchJob → IO (σ × Traces.Watch) :=
    fun _ _ => throw <| IO.userError "block watches are not supported in this session"
  /-- The next report of a block watch. -/
  receiveWatchResult : σ → Traces.Watch → IO (σ × Traces.WatchResult) :=
    fun _ _ => throw <| IO.userError "block watches are not supported in this session"
  /-- Stop and remove a block watch. -/
  deleteWatch : σ → Traces.Watch → IO σ :=
    fun _ _ => throw <| IO.userError "block watches are not supported in this session"
  /-- Delete an alarm subscription. -/
  unsubscribeAlarms : σ → UInt32 → IO σ :=
    fun _ _ => throw <| IO.userError "alarms are not supported in this session"

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- EXPLORE with this session's reply layout, over `wire`: a controller sends an ExploreId,
    and in a session with IntegrityIds an IntegrityId, before the objects (`exploreItems`). -/
def Client.exploreTreesW (wire : Wire m) (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    m (Client × List Item) := do
  let (client, payload) ← client.stepW wire (.explore exploreId attributes)
  match exploreItems payload (client.peer == .controller) client.exploreIdentified with
  | .ok items => pure (client, items)
  | .error message => failW message

/-- EXPLORE over `wire`: the items of the reply's trees, or `none` when the controller refused
    it or answered with something else. -/
def Client.tryExploreW (wire : Wire m) (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    m (Client × Option (List Item)) := do
  let (client, payload) ← client.stepW wire (.explore exploreId attributes)
  pure (client, (exploreItems payload (client.peer == .controller) client.exploreIdentified).toOption)

/-- EXPLORE over `wire`, the reply payload as it came, once its return value is zero. -/
def Client.exploreRawW (wire : Wire m) (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    m (Client × ByteArray) := do
  let (client, payload) ← client.stepW wire (.explore exploreId attributes)
  match decodeReturnValue payload with
  | .ok 0 => pure (client, payload)
  | .ok code => failW s!"EXPLORE failed with return value {showCode code}"
  | .error error => failW s!"EXPLORE reply: {reprStr error}"

end Wire

/-- `Client.exploreTreesW` on the socket. -/
def Client.exploreTrees (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    IO (Client × List Item) :=
  client.exploreTreesW client.ioWire exploreId attributes

/-- `Client.exploreRawW` on the socket. -/
def Client.exploreRaw (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    IO (Client × ByteArray) :=
  client.exploreRawW client.ioWire exploreId attributes

/-- One request over `wire` and the body of its reply (`Client.replyBody`). -/
def Client.requestW {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (wire : Wire m) (client : Client)
    (request : Request) : m (Client × ByteArray) := do
  let (client, payload) ← client.stepW wire request
  let body ← orFailTextW (client.replyBody request.function payload)
  pure (client, body)

instance : PlcSession Client where
  tryExplore := fun client exploreId attributes => client.tryExploreW client.ioWire exploreId attributes
  readExchange := Client.readExchange
  exploreRaw := Client.exploreRaw
  reconnect := Client.reconnect
  resubscribe := Client.resubscribe
  writeExchange := Client.writeExchange
  explore := Client.exploreTrees
  qualifierForm := Client.qualifierForm
  frameOverhead := Client.frameOverhead
  getVariable := fun client objectId address => client.step (.getVariableOf objectId address)
  setVariable := fun client objectId address value => client.step (.setVariableOf objectId address value)
  request := fun client request => client.requestW client.ioWire request
  createWatch := fun client job => client.createWatchW client.ioWire job
  receiveWatchResult := fun client watch => client.receiveWatchResultW client.ioWire watch
  deleteWatch := fun client watch => client.deleteWatchW client.ioWire watch
  sessionObject := fun client => client.session.sessionId
  subscribe := fun client items options => client.subscribe items options
  readAlarms := Client.readAlarms
  subscribeAlarms := fun client options => client.subscribeAlarms options
  receiveAlarmNotification := Client.receiveAlarmNotification
  unsubscribeAlarms := Client.unsubscribeAlarms
  receiveNotification := fun client id => client.receiveNotification id
  unsubscribe := Client.unsubscribe

/-- The single-request operations of a session, in any monad: what `SessionOps.readDb`,
    `SessionOps.readCpuState` and the rest below run on. `PlcSession.ops` gives a
    session's own (in `IO`); `Client.wireOps` gives the plain client's over any `Wire`, so
    `OperationsIO` can run the same operations on a recorded trace. -/
structure SessionOps (σ : Type) (m : Type → Type) where
  readExchange : σ → ReadRequest → m (σ × ReadReply)
  writeExchange : σ → WriteRequest → m (σ × WriteReply)
  explore : σ → UInt32 → List UInt32 → m (σ × List Item)
  tryExplore : σ → UInt32 → List UInt32 → m (σ × Option (List Item))
  getVariable : σ → UInt32 → UInt32 → m (σ × ByteArray)
  setVariable : σ → UInt32 → UInt32 → ByteArray → m (σ × ByteArray)
  /-- One request and the reply body. -/
  request : σ → Request → m (σ × ByteArray)
  /-- The session's own object. -/
  sessionObject : σ → UInt32
  qualifierForm : σ → QualifierForm
  /-- Bytes this session's request frames add to a payload, for planning batches. -/
  frameOverhead : σ → Nat

/-- A session's operations in `IO`. -/
def PlcSession.ops (σ : Type) [PlcSession σ] : SessionOps σ IO where
  readExchange := PlcSession.readExchange
  writeExchange := PlcSession.writeExchange
  explore := PlcSession.explore
  tryExplore := PlcSession.tryExplore
  getVariable := PlcSession.getVariable
  setVariable := PlcSession.setVariable
  request := PlcSession.request
  sessionObject := PlcSession.sessionObject
  qualifierForm := PlcSession.qualifierForm
  frameOverhead := PlcSession.frameOverhead

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- The plain client's operations over `wire`. -/
def Client.wireOps (wire : Wire m) : SessionOps Client m where
  readExchange := Client.readExchangeW wire
  writeExchange := Client.writeExchangeW wire
  explore := Client.exploreTreesW wire
  tryExplore := Client.tryExploreW wire
  getVariable := fun client objectId address => client.stepW wire (.getVariableOf objectId address)
  setVariable := fun client objectId address value => client.stepW wire (.setVariableOf objectId address value)
  request := Client.requestW wire
  sessionObject := fun client => client.session.sessionId
  qualifierForm := Client.qualifierForm
  frameOverhead := Client.frameOverhead

end Wire

/-- The request `SessionOps.readBlob` sends for one ClassicBlob address. -/
def blobReadRequest (form : QualifierForm) (address : ItemAddress) : ReadRequest :=
  { addresses := [address], form, keyQualifier := 0 }

/-- The request `SessionOps.writeBlob` sends: the bytes as one BLOB. -/
def blobWriteRequest (form : QualifierForm) (address : ItemAddress) (data : ByteArray) : WriteRequest :=
  { addresses := [address], values := [.scalar (.blob 0 data)], form, keyQualifier := 0 }

/-- What `SessionOps.readBlob` makes of a read reply's results. -/
def blobOfResults : List ItemResult → Except String ByteArray
  | [.ok (.scalar (.blob _ data))] => .ok data
  | [.ok _] => .error "read returned a value that is not a byte block"
  | [.error code] => .error s!"read failed with PLC error {showCode code}"
  | _ => .error "read returned no result"

/-- The bytes of a read value, refused unless there are the `size` that were asked for. -/
def sizedBytes (size : UInt32) (data : ByteArray) : Except String ByteArray :=
  if data.size = size.toNat then .ok data
  else .error s!"the PLC returned {data.size} bytes for a read of {size}"

/-- Whether `SessionOps.writeBlob` takes a write reply as success: return value zero and
    no item error. -/
def writeReplyAccepted (reply : WriteReply) : Except String Unit :=
  if reply.returnValue != 0 then .error s!"write failed with return value {showCode reply.returnValue}"
  else match reply.errors.head? with
    | some (_, code) => .error s!"write failed with PLC error {showCode code}"
    | none => .ok ()

/-- What `SessionOps.readSymbolicResult` makes of a read reply's results. -/
def symbolicOfResults : List ItemResult → Except String (Except String Value)
  | [.ok value] => .ok (.ok value)
  | [.error code] => .ok (.error s!"read failed with PLC error {showCode code}")
  | _ => .error "read returned no result"

/-- What `SessionOps.readVariableOrRefused` makes of a GetVarSubstreamed reply. -/
def variableOrRefused (payload : ByteArray) : Except String (Option (UInt8 × ByteArray)) :=
  match decodeVariableReply payload with
  | .ok value => .ok (some value)
  | .error (.remoteFailure ..) => .ok none
  | .error error => .error s!"identification reply: {reprStr error}"

/-- What `SessionOps.readClock` makes of the clock reply. -/
def clockOfReply (payload : ByteArray) : Except String UInt64 :=
  match decodeClockReply payload with
  | .ok nanoseconds => .ok nanoseconds
  | .error error => .error s!"clock reply: {reprStr error}"

/-- Whether `SessionOps.setClock` takes the clock write's reply as success. -/
def clockWriteAccepted (reply : ByteArray) : Except String Unit :=
  match decodeReturnValue reply with
  | .ok 0 => .ok ()
  | .ok returnValue => .error s!"Write of the PLC time failed: PLC returned {showCode returnValue}"
  | .error error => .error s!"clock write reply: {reprStr error}"

/-- What `SessionOps.requestOperatingState` makes of the reply: its return value. -/
def operatingStateReturnValue (reply : ByteArray) : Except String UInt64 :=
  match decodeReturnValue reply with
  | .ok returnValue => .ok returnValue
  | .error error => .error s!"operating-state reply: {reprStr error}"

/-- What `SessionOps.typeInfoIdResult` makes of LID 1's read. -/
def typeInfoIdOf (accessArea : UInt32) (result : Except String Value) : Except String UInt32 :=
  result.bind fun
    | .scalar (.rid id) => .ok id
    | _ => .error s!"LID 1 of access area {accessArea} is not a RID"

/-- What `SessionOps.readImRecord` makes of one I&M read: the record's bytes when it is a
    BLOB, `none` when the controller refused it. An empty I&M1 to I&M3 record, which a CPU
    with no project loaded returns, is `none` too (gijzelaerr/s7commplus-python#352). -/
def imRecordOf (address : UInt32) : Option (UInt8 × ByteArray) → Except String (Option ByteArray)
  | none => .ok none
  | some (datatype, data) =>
    if datatype = DataType.blob then
      .ok (if data.size = 0 ∧ address ≠ im0Address then none else some data)
    else .error s!"I&M record {address} is not a BLOB (datatype {datatype})"

/-- An empty I&M record leaves its fields unset, except I&M0, which `identificationOf`
    then refuses (`identificationOf_empty_im0`). -/
theorem imRecordOf_empty (address : UInt32) (h : address ≠ im0Address) :
    imRecordOf address (some (DataType.blob, ByteArray.empty)) = .ok none := by
  simp [imRecordOf, h]

/-- Every other BLOB, and any I&M0, reaches the record decoder as it was received. -/
theorem imRecordOf_blob (address : UInt32) (data : ByteArray) (h : data.size ≠ 0 ∨ address = im0Address) :
    imRecordOf address (some (DataType.blob, data)) = .ok (some data) := by
  rcases h with h | h <;> simp [imRecordOf, h]

/-- What `SessionOps.readIdentification` makes of the module-name read: the text of a
    WString, `none` when the controller refused it or it is not UTF-8. -/
def moduleNameOf : Option (UInt8 × ByteArray) → Except String (Option String)
  | none => .ok none
  | some (datatype, text) =>
    if datatype = DataType.wstring then .ok (String.fromUTF8? text)
    else .error s!"the module name is not a WString (datatype {datatype})"

/-- One I&M record decoded, or `none` when it was not read. -/
def imRecordValue {α : Type} (what : String) (record : Option ByteArray)
    (decode : ByteArray → Except DecodeError α) : Except String (Option α) :=
  match record with
  | none => .ok none
  | some data => match decode data with
    | .ok value => .ok (some value)
    | .error error => .error s!"{what}: {reprStr error}"

/-- The identification of the I&M records read and the module name. -/
def identificationOf (im0 im1 im2 im3 : Option ByteArray) (moduleName : Option String) :
    Except String Identification := do
  pure {
    im0 := ← imRecordValue "I&M0" im0 decodeIm0,
    im1 := ← imRecordValue "I&M1" im1 (decodeImText im1BlockType im1Widths),
    im2 := ← imRecordValue "I&M2" im2 (decodeImText im2BlockType im2Widths),
    im3 := ← imRecordValue "I&M3" im3 (decodeImText im3BlockType im3Widths),
    moduleName }

/-- An empty I&M0 record is an error, whatever the other records hold. -/
theorem identificationOf_empty_im0 (im1 im2 im3 : Option ByteArray) (moduleName : Option String) :
    ∃ message, identificationOf (some ByteArray.empty) im1 im2 im3 moduleName = .error message :=
  ⟨_, rfl⟩

/-- What waiting for an operating state needs of time: a monotonic clock in ms, and a sleep. -/
structure Clock (m : Type → Type) where
  now : m Nat
  sleep : Nat → m Unit

/-- The system's clock. -/
def ioClock : Clock IO where
  now := IO.monoMsNow
  sleep ms := IO.sleep ms.toUInt32

namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- Read the bytes one ClassicBlob address names (`ItemAddress.db`, `ItemAddress.area`). -/
def readBlob (session : σ) (address : ItemAddress) : m (σ × ByteArray) := do
  let (session, reply) ← ops.readExchange session (blobReadRequest (ops.qualifierForm session) address)
  let results ← orFailW "read results" (reply.results 1)
  let data ← orFailTextW (blobOfResults results)
  pure (session, data)

/-- Write bytes to one ClassicBlob address, as a BLOB: s7commplus writes raw byte ranges
    untyped, since controllers refuse a scalar PValue there. -/
def writeBlob (session : σ) (address : ItemAddress) (data : ByteArray) : m σ := do
  let (session, reply) ← ops.writeExchange session (blobWriteRequest (ops.qualifierForm session) address data)
  orFailTextW (writeReplyAccepted reply)
  pure session

/-- `readBlob`, refusing a value that is not `size` bytes. -/
def readSizedBlob (session : σ) (address : ItemAddress) (size : UInt32) : m (σ × ByteArray) := do
  let (session, data) ← ops.readBlob session address
  let data ← orFailTextW (sizedBytes size data)
  pure (session, data)

/-- Read `size` bytes at `start` of data block `db`. -/
def readDb (session : σ) (db : UInt16) (start size : UInt32) : m (σ × ByteArray) :=
  ops.readSizedBlob session (ItemAddress.db db start size) size

/-- Write bytes at `start` of data block `db`. -/
def writeDb (session : σ) (db : UInt16) (start : UInt32) (data : ByteArray) : m σ :=
  ops.writeBlob session (ItemAddress.db db start (UInt32.ofNat data.size)) data

/-- Read `size` bytes at `start` of a controller area (s7commplus `read_area`). -/
def readArea (session : σ) (area : ControllerArea) (start size : UInt32) : m (σ × ByteArray) :=
  ops.readSizedBlob session (ItemAddress.area area.rid start size) size

/-- Write bytes at `start` of a controller area (s7commplus `write_area` with its default
    BLOB datatype). -/
def writeArea (session : σ) (area : ControllerArea) (start : UInt32) (data : ByteArray) : m σ :=
  ops.writeBlob session (ItemAddress.area area.rid start (UInt32.ofNat data.size)) data

/-- Read one variable by its access area and LID path (`ItemAddress.symbolic`); a PLC error
    for the item comes back as a result, with the session moved on. -/
def readSymbolicResult (session : σ) (accessArea : UInt32) (lids : List UInt32) :
    m (σ × Except String Value) := do
  let (session, reply) ← ops.readExchange session
    (blobReadRequest (ops.qualifierForm session) (ItemAddress.symbolic accessArea lids))
  let results ← orFailW "read results" (reply.results 1)
  let result ← orFailTextW (symbolicOfResults results)
  pure (session, result)

/-- `readSymbolicResult`, a PLC error thrown. -/
def readSymbolic (session : σ) (accessArea : UInt32) (lids : List UInt32) : m (σ × Value) := do
  let (session, result) ← ops.readSymbolicResult session accessArea lids
  let value ← orFailTextW result
  pure (session, value)

/-- The PLC's data blocks: relation id, name and number. -/
def listDataBlocks (session : σ) : m (σ × List (UInt32 × String × UInt32)) := do
  let (session, items) ← ops.explore session ObjectId.thePlcProgram
    [AttributeId.objectVariableTypeName, AttributeId.blockNumber]
  pure (session, collectDataBlocks items 0 none)

/-- The CPU's operating state, from an EXPLORE of its execution unit with no attribute list. -/
def readCpuState (session : σ) : m (σ × CpuState) := do
  let (session, items) ← ops.explore session cpuExecUnitId []
  let state ← orFailTextW (LeanS7CommPlus.readCpuState items)
  pure (session, state)

/-- The properties of the block `relationId`, from an EXPLORE that asks for
    `blockPropertyAttributes`. -/
def readBlockProperties (session : σ) (relationId : UInt32) : m (σ × BlockProperties) := do
  let (session, items) ← ops.explore session relationId blockPropertyAttributes
  let properties ← orFailTextW (LeanS7CommPlus.blockProperties relationId items)
  pure (session, properties)

/-- The station name, from an EXPLORE of the CPU object that asks for its name; `none` when the
    controller does not send one (s7commplus `get_station_name`). -/
def readStationName (session : σ) : m (σ × Option String) := do
  let (session, items) ← ops.explore session Network.stationId [Network.stationNameAttribute]
  let name ← orFailTextW (Network.stationName items)
  pure (session, name)

/-- The IP settings and PROFINET device name of the interface X1, from an EXPLORE of its
    network parameters (s7commplus `get_network_parameters`). -/
def readNetworkParameters (session : σ) : m (σ × Network.Parameters) := do
  let (session, items) ← ops.explore session Network.parametersId [Network.parametersAttribute]
  let parameters ← orFailTextW (Network.networkParameters items)
  pure (session, parameters)

/-- One identification read: the datatype and value bytes, or `none` when the controller
    refused it. -/
def readVariableOrRefused (session : σ) (objectId address : UInt32) :
    m (σ × Option (UInt8 × ByteArray)) := do
  let (session, payload) ← ops.getVariable session objectId address
  let value ← orFailTextW (variableOrRefused payload)
  pure (session, value)

/-- One I&M record of object 49: its bytes, or `none` when the controller refused it or left
    an I&M1 to I&M3 record empty. -/
def readImRecord (session : σ) (address : UInt32) : m (σ × Option ByteArray) := do
  let (session, value) ← ops.readVariableOrRefused session imDataObject address
  let record ← orFailTextW (imRecordOf address value)
  pure (session, record)

/-- The CPU's identification: the I&M0 to I&M3 records of object 49, then the module name
    of theCPUcommon. A read the controller refused is `none`. -/
def readIdentification (session : σ) : m (σ × Identification) := do
  let (session, im0) ← ops.readImRecord session im0Address
  let (session, im1) ← ops.readImRecord session im1Address
  let (session, im2) ← ops.readImRecord session im2Address
  let (session, im3) ← ops.readImRecord session im3Address
  let (session, name) ← ops.readVariableOrRefused session cpuCommonObject moduleNameAddress
  let moduleName ← orFailTextW (moduleNameOf name)
  let identification ← orFailTextW (identificationOf im0 im1 im2 im3 moduleName)
  pure (session, identification)

/-- The PLC clock in nanoseconds since 1970-01-01 UTC (s7commplus `get_plc_datetime()`). -/
def readClock (session : σ) : m (σ × UInt64) := do
  let (session, payload) ← ops.getVariable session cpuCommonObject clockAddress
  let nanoseconds ← orFailTextW (clockOfReply payload)
  pure (session, nanoseconds)

/-- Set the PLC clock to `nanoseconds` since 1970-01-01 UTC (s7commplus `set_plc_time`). -/
def setClock (session : σ) (nanoseconds : UInt64) : m σ := do
  let (session, reply) ← ops.setVariable session cpuCommonObject clockAddress
    (clockWritePayloadValue nanoseconds)
  orFailTextW (clockWriteAccepted reply)
  pure session

/-- Send an operating-state request and return the PLC's return value without judging it. -/
def requestOperatingState (session : σ) (request : OperatingStateRequest) : m (σ × UInt64) := do
  let (session, reply) ← ops.setVariable session cpuExecUnitId operatingStateRequestAddress
    (PValue.dint request.code).encode
  let returnValue ← orFailTextW (operatingStateReturnValue reply)
  pure (session, returnValue)

/-- EXPLORE the type-information container and return its type objects. -/
def typeInformation (session : σ) : m (σ × List TypeObject) := do
  let (session, items) ← ops.explore session ObjectId.typeInfoContainer []
  pure (session, collectTypeObjects items)

/-- The type-info id of a data block or other access area: the RID its LID 1 holds. -/
def typeInfoIdResult (session : σ) (accessArea : UInt32) : m (σ × Except String UInt32) := do
  let (session, result) ← ops.readSymbolicResult session accessArea [1]
  pure (session, typeInfoIdOf accessArea result)

/-- `typeInfoIdResult`, an error thrown. -/
def typeInfoId (session : σ) (accessArea : UInt32) : m (σ × UInt32) := do
  let (session, result) ← ops.typeInfoIdResult session accessArea
  let id ← orFailTextW result
  pure (session, id)

/-- Poll the CPU's operating state until it reports `target` (or, when it reported no state
    before the request, any state it cannot name), at most `fuel` times, `pollMs` apart,
    until `timeout` ms after `start` on `clock`. -/
def awaitOperatingState (clock : Clock m) (target : CpuState) (reportsState : Bool)
    (start timeout pollMs : Nat) : Nat → σ → m σ
  | 0, _ => failW s!"the CPU did not report {target.name} within {timeout} ms"
  | fuel + 1, session => do
    let (session, reached) ← ops.readCpuState session
    if reached == target || (reached == .unknown && !reportsState) then pure session
    else do
      let now ← clock.now
      if now - start ≥ timeout then failW s!"the CPU did not report {target.name} within {timeout} ms"
      else do
        clock.sleep pollMs
        awaitOperatingState clock target reportsState start timeout pollMs fuel session

/-- s7commplus `set_operating_state()` for any monad with a clock: read the state before
    (when waiting), send the request, then poll until the CPU reports the target state
    or `timeoutMs` has passed. The polls are bounded by `timeoutMs / pollMs + 2`, which a
    clock whose sleeps last `pollMs` never reaches before the timeout. -/
def setOperatingState (clock : Clock m) (session : σ) (request : OperatingStateRequest)
    (timeoutMs : Option Nat := some 20000) (pollMs : Nat := 200) : m σ := do
  let some target := request.target
    | failW s!"operating-state request {reprStr request} is untested and refused"
  let (session, before) ← match timeoutMs with
    | some _ => ops.readCpuState session
    | none => pure (session, CpuState.unknown)
  let reportsState := timeoutMs.isSome && before != .unknown
  let (session, returnValue) ← ops.requestOperatingState session request
  if returnValue != 0 then failW s!"operating-state request failed: PLC returned {showCode returnValue}"
  else match timeoutMs with
    | none => pure session
    | some timeout => do
      let start ← clock.now
      ops.awaitOperatingState clock target reportsState start timeout pollMs (timeout / max pollMs 1 + 2) session

end SessionOps

namespace PlcSession

variable {σ : Type} [PlcSession σ]

/-- Read the bytes one ClassicBlob address names (`SessionOps.readBlob`). -/
def readBlob (session : σ) (address : ItemAddress) : IO (σ × ByteArray) :=
  (ops σ).readBlob session address

/-- Write bytes to one ClassicBlob address, as a BLOB (`SessionOps.writeBlob`). -/
def writeBlob (session : σ) (address : ItemAddress) (data : ByteArray) : IO σ :=
  (ops σ).writeBlob session address data

/-- Read `size` bytes at `start` of data block `db` (`SessionOps.readDb`). -/
def readDb (session : σ) (db : UInt16) (start size : UInt32) : IO (σ × ByteArray) :=
  (ops σ).readDb session db start size

/-- Write bytes at `start` of data block `db` (`SessionOps.writeDb`). -/
def writeDb (session : σ) (db : UInt16) (start : UInt32) (data : ByteArray) : IO σ :=
  (ops σ).writeDb session db start data

/-- Read `size` bytes at `start` of a controller area (s7commplus `read_area`). -/
def readArea (session : σ) (area : ControllerArea) (start size : UInt32) : IO (σ × ByteArray) :=
  (ops σ).readArea session area start size

/-- Write bytes at `start` of a controller area (s7commplus `write_area` with its default
    BLOB datatype). -/
def writeArea (session : σ) (area : ControllerArea) (start : UInt32) (data : ByteArray) : IO σ :=
  (ops σ).writeArea session area start data

/-- Read one variable by its access area and LID path (`ItemAddress.symbolic`), the
    way to reach the members of an optimized data block, which refuse absolute reads.
    A PLC error for the item comes back as a result, with the session moved on. The LIDs
    come from the PLC's type information (`typeInformation`). -/
def readSymbolicResult (session : σ) (accessArea : UInt32) (lids : List UInt32) :
    IO (σ × Except String Value) :=
  (ops σ).readSymbolicResult session accessArea lids

/-- `readSymbolicResult`, a PLC error thrown. -/
def readSymbolic (session : σ) (accessArea : UInt32) (lids : List UInt32) : IO (σ × Value) :=
  (ops σ).readSymbolic session accessArea lids

/-- The PLC's data blocks: relation id, name and number. -/
def listDataBlocks (session : σ) : IO (σ × List (UInt32 × String × UInt32)) :=
  (ops σ).listDataBlocks session

/-- The CPU's operating state, from an EXPLORE of its execution unit with no attribute
    list, as s7commplus `get_cpu_state()` sends it (`LeanS7CommPlus.cpuState`). -/
def readCpuState (session : σ) : IO (σ × CpuState) :=
  (ops σ).readCpuState session

/-- The properties of the block `relationId` (a data block's is `0x8A0E0000` plus its
    number), from an EXPLORE of it that asks for `blockPropertyAttributes`, as s7commplus
    `block_properties()` sends it (`LeanS7CommPlus.blockProperties`). -/
def readBlockProperties (session : σ) (relationId : UInt32) : IO (σ × BlockProperties) :=
  (ops σ).readBlockProperties session relationId

/-- Read the station name (`SessionOps.readStationName`). -/
def readStationName (session : σ) : IO (σ × Option String) :=
  (ops σ).readStationName session

/-- Read the interface X1's IP settings and PROFINET device name (`SessionOps.readNetworkParameters`). -/
def readNetworkParameters (session : σ) : IO (σ × Network.Parameters) :=
  (ops σ).readNetworkParameters session

/-- One identification read: the datatype and value bytes, or `none` when the controller
    refused it (a CPU 1211C refuses some before a password login), as s7commplus
    `identification_from_replies()` leaves such a field unset. -/
def readVariableOrRefused (session : σ) (objectId address : UInt32) :
    IO (σ × Option (UInt8 × ByteArray)) :=
  (ops σ).readVariableOrRefused session objectId address

/-- The CPU's identification, read as s7commplus `read_identification()` reads it: the
    I&M0 to I&M3 records of object 49, then the module name of theCPUcommon. A read the
    controller refused is `none`. -/
def readIdentification (session : σ) : IO (σ × Identification) :=
  (ops σ).readIdentification session

/-- The PLC clock in nanoseconds since 1970-01-01 UTC (s7commplus `get_plc_datetime()`). -/
def readClock (session : σ) : IO (σ × UInt64) :=
  (ops σ).readClock session

/-- Set the PLC clock to `nanoseconds` since 1970-01-01 UTC (s7commplus `set_plc_time`).
    Throws when the PLC refuses the write, e.g. for lack of access. -/
def setClock (session : σ) (nanoseconds : UInt64) : IO σ :=
  (ops σ).setClock session nanoseconds

/-- Send an operating-state request and return the PLC's return value without judging
    it (s7commplus `request_operating_state`). This stops or starts the PLC program. -/
def requestOperatingState (session : σ) (request : OperatingStateRequest) : IO (σ × UInt64) :=
  (ops σ).requestOperatingState session request

/-- Change the operating state to STOP or RUN and wait, polling `readCpuState` every
    `pollMs`, until the CPU reports it (s7commplus `set_plc_operating_state`). A PLC that
    reported UNKNOWN before the request is not waited for. RESET_RETENTIVE and
    RUN_REDUNDANT are refused before anything is sent. This stops or starts the PLC
    program: use it only on a controller where that is safe. -/
def setOperatingState (session : σ) (request : OperatingStateRequest)
    (timeoutMs : Option Nat := some 20000) (pollMs : Nat := 200) : IO σ :=
  (ops σ).setOperatingState ioClock session request timeoutMs pollMs

/-- EXPLORE the type-information container (no attribute list, as s7commplus `browse()`
    sends it) and return its type objects. The reply spans many fragments. -/
def typeInformation (session : σ) : IO (σ × List TypeObject) :=
  (ops σ).typeInformation session

/-- The type-info id of a data block or other access area: the RID its LID 1 holds
    (s7commplus `_read_typeinfo_rid`), or an error, with the session moved on. -/
def typeInfoIdResult (session : σ) (accessArea : UInt32) : IO (σ × Except String UInt32) :=
  (ops σ).typeInfoIdResult session accessArea

/-- `typeInfoIdResult`, an error thrown. -/
def typeInfoId (session : σ) (accessArea : UInt32) : IO (σ × UInt32) :=
  (ops σ).typeInfoId session accessArea

end PlcSession

def Client.readDb (client : Client) (db : UInt16) (start size : UInt32) : IO (Client × ByteArray) :=
  PlcSession.readDb client db start size

def Client.writeDb (client : Client) (db : UInt16) (start : UInt32) (data : ByteArray) : IO Client :=
  PlcSession.writeDb client db start data

def Client.readSymbolicResult (client : Client) (accessArea : UInt32) (lids : List UInt32) :
    IO (Client × Except String Value) :=
  PlcSession.readSymbolicResult client accessArea lids

def Client.readSymbolic (client : Client) (accessArea : UInt32) (lids : List UInt32) :
    IO (Client × Value) :=
  PlcSession.readSymbolic client accessArea lids

def Client.listDataBlocks (client : Client) : IO (Client × List (UInt32 × String × UInt32)) :=
  PlcSession.listDataBlocks client

def Client.typeInformation (client : Client) : IO (Client × List TypeObject) :=
  PlcSession.typeInformation client

def Client.typeInfoIdResult (client : Client) (accessArea : UInt32) :
    IO (Client × Except String UInt32) :=
  PlcSession.typeInfoIdResult client accessArea

def Client.typeInfoId (client : Client) (accessArea : UInt32) : IO (Client × UInt32) :=
  PlcSession.typeInfoId client accessArea

def Client.close (client : Client) : IO Unit :=
  Transport.disconnect client.connection client.timeoutMs

end LeanS7CommPlus
