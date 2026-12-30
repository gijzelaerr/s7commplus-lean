import LeanS7CommPlus.Client

/-!
# The S7CommPlus session inside TLS

After InitSSL and the TLS handshake, a TLS session sends CreateObject (V1 frame) and
SetupSession (V2 frame) as a plain session does, then V2 requests with IntegrityIds and
no HMAC (`Session.sendV2`). The `tls/` package carries the frames in TLS records; here
the session's side of it is written over any `roundTrip` that sends one plaintext frame
and returns the next whole message the controller sent, so that `TlsSessionIO` can run it
on a trace. The TLS records, the handshake and the certificate check are tls13-lean's.
-/

namespace LeanS7CommPlus

/-- The reply header and payload of a whole message: SystemEvents before it dropped,
    fragments joined. -/
def tlsReplyParts (message : ByteArray) : Except String (ResponseHeader × ByteArray) := do
  let (_, joined) ← (dropSystemEvents message >>= reassemble).mapError fun error => s!"reply frame: {reprStr error}"
  (splitResponse joined).mapError fun error => s!"reply header: {reprStr error}"

/-- What a session before the IntegrityIds makes of the reply to `request`: the session
    the reply moved it to (`Session.receive`), and the payload. -/
def tlsPlainReply (sent : Session) (request : Request) (header : RequestHeader)
    (sessionId : ByteArray → Option UInt32) (message : ByteArray) : Except String (Session × ByteArray) := do
  let (reply, payload) ← tlsReplyParts message
  match sent.receive request header reply (sessionId payload) with
  | some session => pure (session, payload)
  | none => throw s!"reply {reply.function} does not answer request {header.function}"

/-- What a session with IntegrityIds makes of the reply to `request`, sent with the
    counters `counters`: a read reply must carry the request's IntegrityId plus its
    sequence number (`tlsReplyIntegrityId`, `checkReplyTo`). The session the reply moved
    it to, the reply's function and the payload. -/
def tlsKeyedReply (counters : IntegrityCounters) (sent : Session) (request : Request) (header : RequestHeader)
    (message : ByteArray) : Except String (Session × UInt16 × ByteArray) := do
  let (reply, payload) ← tlsReplyParts message
  let expected := tlsReplyIntegrityId request (counters.next request.function).1 header.sequence
  checkReplyTo request expected reply payload
  match sent.receive request header reply none with
  | some session => pure (session, reply.function, payload)
  | none => throw s!"reply {reply.function} does not answer request {header.function}"

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- One request in the session phases before the IntegrityIds (`Session.send`) over
    `roundTrip`: the session after the reply, and the reply payload. -/
def tlsPlainStepW (roundTrip : ByteArray → m ByteArray) (session : Session) (request : Request)
    (sessionId : ByteArray → Option UInt32 := fun _ => none) : m (Session × ByteArray) :=
  match session.send request with
  | none => failW s!"request {request.function} is not allowed in this phase"
  | some (frame, header, sent) => do
    let message ← roundTrip frame
    orFailTextW (tlsPlainReply sent request header sessionId message)

/-- One request with an IntegrityId in a V2 frame (`Session.sendV2`) over `roundTrip`:
    the session and counters after it, the reply's function and its payload. -/
def tlsStepReplyW (roundTrip : ByteArray → m ByteArray) (session : Session) (counters : IntegrityCounters)
    (request : Request) : m (Session × IntegrityCounters × UInt16 × ByteArray) :=
  match session.sendV2 counters request with
  | none => failW s!"request {request.function} is not allowed in this phase"
  | some (frame, header, sent, next) => do
    let message ← roundTrip frame
    let (session, function, payload) ← orFailTextW (tlsKeyedReply counters sent request header message)
    pure (session, next, function, payload)

/-- A TLS session once it is open. -/
structure TlsOpened where
  session : Session
  counters : IntegrityCounters
  /-- The accepted CreateObject reply: its ServerSessionVersion names the device, which picks
      the legitimation exchange, and it gives the container of the session's subscriptions. -/
  createReply : CreateObjectReply
  /-- The effective protection level, `none` when the PLC did not report one. -/
  protectionLevel : Option UInt32

/-- Open the session inside TLS over `roundTrip`, as s7commplus does: CreateObject
    (`acceptCreateObject`), SetupSession with the ServerSessionVersion the controller sent
    (`setupReplyAccepted`), then the read of the effective protection level, the first
    request with an IntegrityId. -/
def openTlsSessionW (roundTrip : ByteArray → m ByteArray) (session : Session) : m TlsOpened := do
  let (session, payload) ← tlsPlainStepW roundTrip session .createObject createObjectSessionId
  let reply ← orFailTextW (acceptCreateObject payload)
  let (session, setupReply) ← tlsPlainStepW roundTrip session (.setupSession reply.serverSessionVersion)
  orFailTextW (setupReplyAccepted setupReply)
  let (session, counters, _, levelReply) ←
    tlsStepReplyW roundTrip session {} (.getVarSubstreamed AttributeId.effectiveProtectionLevel)
  -- A level the PLC does not report is `none`, as in s7commplus; only a legitimation needs it.
  pure { session, counters, createReply := reply,
         protectionLevel := (decodeProtectionLevel levelReply).toOption }

end Wire

end LeanS7CommPlus
