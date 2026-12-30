import HaclStar.P256
import Tls.Client
import LeanS7CommPlus.Sha256

/-!
# A TLS 1.3 engine over caller-supplied bytes

The TLS 1.3 client of [tls13-lean](https://github.com/pb64-lean/tls13-lean), a sans-I/O
state machine in Lean over HACL* primitives. S7CommPlus carries TLS records as the payload
of COTP data units after InitSSL, so the engine must not own the socket: the caller feeds
it the records the PLC sent and drains the records to send. `EngineState` is the pure
engine, and `Engine` keeps one in a reference; `TlsWire` runs its operations next to the
socket.

The engine itself checks the PLC's certificate: until the handshake is done and the
certificate is accepted (`EngineState.accepted`), it neither encrypts nor hands out
application data. `EngineAssurance` proves what that gives, on tls13-lean's
authentication proofs.
-/

namespace LeanS7CommPlus.Tls

/-- How the PLC's certificate is accepted. -/
inductive CertificateCheck where
  /-- Its SHA-256 fingerprint must equal this one. -/
  | pin (fingerprint : ByteArray)
  /-- Any certificate: for tests only, and the CLI says so. -/
  | insecure

/-- What the engine holds between calls. -/
structure EngineState where
  client : _root_.Tls.Client.State
  check : CertificateCheck
  /-- Records waiting for `drain`. -/
  outgoing : ByteArray := .empty
  /-- Application data waiting for `read`. -/
  incoming : ByteArray := .empty
  /-- Set when the client rejected a record: its keys may have sealed an alert, so it
      must not be used again. -/
  failed : Bool := false

/-- The PLC's leaf certificate, once the server's Certificate message is in. -/
def EngineState.peerCertificate? (current : EngineState) : Option TLS13.X509.Certificate :=
  current.client.peerCertificates[0]?

/-- Whether `check` accepts a certificate; the fingerprint is that of its DER bytes. -/
def CertificateCheck.accepts : CertificateCheck → TLS13.X509.Certificate → Bool
  | .pin fingerprint, certificate => Sha256.hash certificate.encoded == fingerprint
  | .insecure, _ => true

/-- Whether application data may pass: the handshake is done and the certificate is
    accepted. -/
def EngineState.accepted (current : EngineState) : Bool :=
  current.client.connected && current.peerCertificate?.any current.check.accepts

/-- Take the client's next state and queue the bytes it produced. -/
def EngineState.advance (current : EngineState) (output : _root_.Tls.Client.Output) :
    EngineState :=
  { current with
    client := output.state
    outgoing := current.outgoing ++ output.wireBytes
    incoming := current.incoming ++ output.plaintext }

/-- A new engine whose ClientHello waits for `drain`. -/
def EngineState.start (config : _root_.Tls.Client.Config) (check : CertificateCheck) :
    Except String EngineState :=
  match _root_.Tls.Client.start config with
  | .ok output => .ok { client := output.state, check, outgoing := output.wireBytes }
  | .error error => .error error.render

/-- What an operation refused after a failure says. -/
def engineFailed : String := "the session has already failed"

/-- What an operation refused before the certificate is accepted says. -/
def engineNotAccepted : String := "the handshake is not done or the PLC's certificate is not accepted"

/-- The records to send after a rejected record: those the client had already produced,
    then the fatal alert, where there are keys to seal one. -/
def failureRecords (failure : _root_.Tls.Client.Failure) : ByteArray :=
  match failure.error.fatalAlertDescription? with
  | none => failure.wireBytes
  | some description =>
    match _root_.Tls.Client.sealFatalAlert failure.state description with
    | .ok alert => failure.wireBytes ++ alert.wireBytes
    | .error _ => failure.wireBytes

/-- Give the engine records received from the PLC. -/
def EngineState.feed (current : EngineState) (data : ByteArray) : Except String Unit × EngineState :=
  if current.failed then (.error engineFailed, current) else
  match _root_.Tls.Client.feedWithFailure current.client data with
  | .ok output => (.ok (), current.advance output)
  | .error failure =>
    (.error failure.error.render,
      { current with outgoing := current.outgoing ++ failureRecords failure, failed := true })

/-- Encrypt application data, for an accepted certificate only. -/
def EngineState.write (current : EngineState) (data : ByteArray) : Except String Unit × EngineState :=
  if current.failed then (.error engineFailed, current) else
  if current.accepted then
    match _root_.Tls.Client.sealApplication current.client data with
    | .ok output => (.ok (), current.advance output)
    | .error error => (.error error.render, current)
  else (.error engineNotAccepted, current)

/-- Take the records the engine wants sent. -/
def EngineState.drain (current : EngineState) : ByteArray × EngineState :=
  (current.outgoing, { current with outgoing := .empty })

/-- Take the decrypted application data, for an accepted certificate only. -/
def EngineState.read (current : EngineState) : Except String ByteArray × EngineState :=
  if current.accepted then (.ok current.incoming, { current with incoming := .empty })
  else (.error engineNotAccepted, current)

/-- How many bytes at the start of `buffer` are one S7CommPlus frame, with the trailer when it
    follows: 0 when the frame is not whole yet, everything when no frame starts there. -/
def frameLength (buffer : ByteArray) : Nat :=
  if buffer.size < 4 then 0
  else if buffer.get! 0 ≠ 0x72 then buffer.size
  else
    let length := 4 + ((buffer.get! 2).toNat * 256 + (buffer.get! 3).toNat)
    if buffer.size < length then 0
    else if length + 4 ≤ buffer.size ∧ buffer.get! length = 0x72 ∧ buffer.get! (length + 2) = 0 ∧
        buffer.get! (length + 3) = 0 then length + 4
    else length

/-- Take one S7CommPlus frame of the decrypted application data (`frameLength`), nothing when
    none is whole yet; for an accepted certificate only. The PLC may put a reply and a
    notification in the same record or data unit. -/
def EngineState.nextFrame (current : EngineState) : Except String ByteArray × EngineState :=
  if current.accepted then
    let length := frameLength current.incoming
    (.ok (current.incoming.extract 0 length),
      { current with incoming := current.incoming.extract length current.incoming.size })
  else (.error engineNotAccepted, current)

/-- A TLS 1.3 cipher suite, as OpenSSL names it. -/
def suiteName : _root_.Tls.CipherSuite → String
  | .aes128GcmSha256 => "TLS_AES_128_GCM_SHA256"
  | .aes256GcmSha384 => "TLS_AES_256_GCM_SHA384"
  | .chacha20Poly1305Sha256 => "TLS_CHACHA20_POLY1305_SHA256"

/-- The negotiated version and cipher suite. -/
def EngineState.description (current : EngineState) : String :=
  s!"TLSv1.3 {suiteName current.client.suite}"

/-- `length` bytes of the RFC 8446 exporter for `label`, with no context; `none` when the
    client cannot export them. -/
def EngineState.exportKeyingMaterial? (current : EngineState) (label : String) (length : UInt32) :
    Option ByteArray :=
  (_root_.Tls.Client.exportKeyingMaterial current.client label length.toNat).toOption

/-- A TLS 1.3 client. It checks the server's CertificateVerify signature against the
    leaf certificate but verifies no certificate chain: `CertificateCheck` pins the
    certificate. -/
structure Engine where
  private state : IO.Ref EngineState

/-- A random P-256 scalar that `HaclStar.P256.publicKey` accepts. -/
private partial def randomP256Scalar : IO ByteArray := do
  let scalar ← IO.getRandomBytes 32
  match HaclStar.P256.publicKey scalar with
  | some _ => pure scalar
  | none => randomP256Scalar

/-- The client's configuration: tls13-lean's default cipher suites
    (`TLS_CHACHA20_POLY1305_SHA256`, `TLS_AES_128_GCM_SHA256` and
    `TLS_AES_256_GCM_SHA384`) with X25519 and P-256 key shares, and no ticket to resume. -/
def engineConfig (serverName : String) (clientRandom x25519Private p256Private : ByteArray) :
    _root_.Tls.Client.Config :=
  { clientRandom, x25519Private
    p256Private := some p256Private
    serverName := if serverName.isEmpty then none else some serverName }

/-- A new engine whose ClientHello waits for `drain`; `serverName` may be empty (no
    SNI). The random and the private scalars come from `IO.getRandomBytes`. -/
def Engine.new (serverName : String) (check : CertificateCheck) : IO Engine := do
  let config := engineConfig serverName (← IO.getRandomBytes 32) (← IO.getRandomBytes 32)
    (← randomP256Scalar)
  match EngineState.start config check with
  | .ok state => pure { state := ← IO.mkRef state }
  | .error message => throw <| IO.userError s!"TLS: {message}"

/-- Run one operation of `EngineState` on the engine's state. -/
def Engine.run (engine : Engine) (operation : EngineState → α × EngineState) : IO α :=
  engine.state.modifyGet operation

end LeanS7CommPlus.Tls
