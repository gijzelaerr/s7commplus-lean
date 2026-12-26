import HaclStar.P256
import Tls.Client

/-!
# A TLS 1.3 engine over caller-supplied bytes

The TLS 1.3 client of [tls13-lean](https://github.com/pb64-lean/tls13-lean), a sans-I/O
state machine in Lean over HACL* primitives. S7CommPlus carries TLS records as the payload
of COTP data units after InitSSL, so the engine must not own the socket: the caller feeds
it the records the PLC sent and drains the records to send. `Engine` keeps the client's
pure state in a reference, so that this interface stays that of a stateful engine.
This is the trusted boundary of the TLS session, as the MAC is for V3 frames; nothing here
is proved (tls13-lean proves its own record and state-machine laws).
-/

namespace LeanS7CommPlus.Tls

/-- What the engine holds between calls. -/
structure EngineState where
  client : _root_.Tls.Client.State
  /-- Records waiting for `drain`. -/
  outgoing : ByteArray := .empty
  /-- Application data waiting for `read`. -/
  incoming : ByteArray := .empty

/-- Take the client's next state and queue the bytes it produced. -/
def EngineState.advance (current : EngineState) (output : _root_.Tls.Client.Output) :
    EngineState :=
  { client := output.state
    outgoing := current.outgoing ++ output.wireBytes
    incoming := current.incoming ++ output.plaintext }

/-- A TLS 1.3 client. It checks the server's CertificateVerify signature against the
    leaf certificate but verifies no certificate chain: the caller pins the certificate
    (`Engine.peerCertificate`). -/
structure Engine where
  private state : IO.Ref EngineState

private def fail (message : String) : IO α :=
  throw <| IO.userError s!"TLS: {message}"

/-- A random P-256 scalar that `HaclStar.P256.publicKey` accepts. -/
private partial def randomP256Scalar : IO ByteArray := do
  let scalar ← IO.getRandomBytes 32
  match HaclStar.P256.publicKey scalar with
  | some _ => pure scalar
  | none => randomP256Scalar

/-- A new engine whose ClientHello waits for `drain`; `serverName` may be empty (no
    SNI). It offers tls13-lean's default cipher suites (`TLS_CHACHA20_POLY1305_SHA256`,
    `TLS_AES_128_GCM_SHA256` and `TLS_AES_256_GCM_SHA384`) with X25519 and P-256 key
    shares; the random and the private scalars come from
    `IO.getRandomBytes`. -/
def Engine.new (serverName : String) : IO Engine := do
  let config : _root_.Tls.Client.Config := {
    clientRandom := ← IO.getRandomBytes 32
    x25519Private := ← IO.getRandomBytes 32
    p256Private := some (← randomP256Scalar)
    serverName := if serverName.isEmpty then none else some serverName }
  match _root_.Tls.Client.start config with
  | .ok output =>
    pure { state := ← IO.mkRef { client := output.state, outgoing := output.wireBytes } }
  | .error error => fail error.render

/-- Whether the handshake is done. The engine advances as `feed` gives it records, so
    there is nothing to run here. -/
def Engine.handshake (engine : Engine) : IO Bool :=
  return (← engine.state.get).client.connected

/-- Give the engine records received from the PLC. The records it answers with wait for
    `drain`, decrypted application data for `read`. On a protocol error it queues the
    fatal alert, where there are keys to seal one, and throws. -/
def Engine.feed (engine : Engine) (data : ByteArray) : IO Unit := do
  let current ← engine.state.get
  match _root_.Tls.Client.feedWithFailure current.client data with
  | .ok output =>
    engine.state.set (current.advance output)
  | .error failure =>
    if let some description := failure.error.fatalAlertDescription? then
      if let .ok alert := _root_.Tls.Client.sealFatalAlert failure.state description then
        engine.state.set { current with outgoing := current.outgoing ++ alert.wireBytes }
    fail failure.error.render

/-- Take the records the engine wants sent (possibly none). -/
def Engine.drain (engine : Engine) : IO ByteArray :=
  engine.state.modifyGet fun current => (current.outgoing, { current with outgoing := .empty })

/-- Encrypt application data; its records wait for `drain`. -/
def Engine.write (engine : Engine) (data : ByteArray) : IO Unit := do
  let current ← engine.state.get
  match _root_.Tls.Client.sealApplication current.client data with
  | .ok output =>
    engine.state.set (current.advance output)
  | .error error => fail error.render

/-- Decrypt the application data the fed records complete (possibly none). -/
def Engine.read (engine : Engine) : IO ByteArray :=
  engine.state.modifyGet fun current => (current.incoming, { current with incoming := .empty })

/-- The PLC's leaf certificate as DER; empty before the server's Certificate message. -/
def Engine.peerCertificate (engine : Engine) : IO ByteArray :=
  return (← engine.state.get).client.leafCertificate?.getD .empty

/-- A TLS 1.3 cipher suite, as OpenSSL names it. -/
def suiteName : _root_.Tls.CipherSuite → String
  | .aes128GcmSha256 => "TLS_AES_128_GCM_SHA256"
  | .aes256GcmSha384 => "TLS_AES_256_GCM_SHA384"
  | .chacha20Poly1305Sha256 => "TLS_CHACHA20_POLY1305_SHA256"

/-- The negotiated version and cipher suite. -/
def Engine.description (engine : Engine) : IO String :=
  return s!"TLSv1.3 {suiteName (← engine.state.get).client.suite}"

/-- `length` bytes of the RFC 8446 exporter for `label`, with no context. -/
def Engine.exportKeyingMaterial (engine : Engine) (label : String) (length : UInt32) :
    IO ByteArray := do
  match _root_.Tls.Client.exportKeyingMaterial (← engine.state.get).client label length.toNat with
  | .ok material => pure material
  | .error error => fail error.render

end LeanS7CommPlus.Tls
