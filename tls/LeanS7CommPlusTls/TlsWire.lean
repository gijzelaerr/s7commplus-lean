import LeanS7CommPlus
import LeanS7CommPlusTls.Engine

/-!
# The TLS engine between the session and the socket

The code that carries the session's frames through the TLS engine: the handshake
(`runHandshakeW`), one request and its reply (`roundTripW`), the legitimation
(`legitimateTlsW`), and the whole opening of a session (`openW`). It is written over a
`TlsWire`, which sends and receives COTP data units and runs the engine's operations, so
that `TlsClient` runs it on a socket and `TlsWireAssurance` on a trace.
-/

namespace LeanS7CommPlus.Tls

open LeanS7 LeanS7CommPlus

/-- Sending and receiving COTP data units, and running one operation of the engine. -/
structure TlsWire (m : Type → Type) extends Wire m where
  engine : {α : Type} → (EngineState → α × EngineState) → m α

/-- The most bytes one COTP data unit carries here: below the 1024-byte TPDU. -/
def maxUnit : Nat := 1000

/-- The bytes of `out` from `offset`, in COTP data units. -/
def units (out : ByteArray) (offset : Nat := 0) : List ByteArray :=
  if offset < out.size then out.extract offset (offset + maxUnit) :: units out (offset + maxUnit) else []
termination_by out.size - offset
decreasing_by simp only [maxUnit]; omega

/-- How many times a handshake waits for the PLC at most. -/
def maxHandshakeRounds : Nat := 16

/-- How many data units one wait for a reply takes at most. -/
def maxReplyUnits : Nat := 4096

section Wire
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- An operation of the engine that can be refused. -/
def TlsWire.attempt (wire : TlsWire m) (operation : EngineState → Except String α × EngineState) : m α := do
  match ← wire.engine operation with
  | .ok value => pure value
  | .error message => failW s!"TLS: {message}"

/-- Send data units in order. -/
def sendUnitsW (wire : TlsWire m) : List ByteArray → m Unit
  | [] => pure ()
  | unit :: rest => do
    wire.send unit
    sendUnitsW wire rest

/-- Send the records the engine has ready. -/
def flushW (wire : TlsWire m) : m Unit := do
  let out ← wire.engine (·.drain)
  sendUnitsW wire (units out)

/-- Give the engine the records of the next data unit. -/
def feedW (wire : TlsWire m) : m Unit := do
  let records ← wire.receiveUnit
  wire.attempt (·.feed records)

/-- Run the handshake, feeding it the PLC's records, for at most `rounds` round trips.
    When the engine rejects a record, the alert it queued is sent before the error. -/
def runHandshakeW (wire : TlsWire m) : Nat → m Unit
  | 0 => failW s!"the TLS handshake did not finish within {maxHandshakeRounds} round trips"
  | rounds + 1 => do
    let done ← wire.engine fun state => (state.client.connected, state)
    flushW wire
    if done then pure () else do
      let records ← wire.receiveUnit
      try wire.attempt (·.feed records)
      catch error =>
        try flushW wire catch _ => pure ()
        throw error
      runHandshakeW wire rounds

/-- The rest of `roundTripW`: `buffer` was read and not yet taken for a reply, `skipped`
    SystemEvents were passed over. -/
def awaitReplyW (wire : TlsWire m) (buffer : ByteArray) (skipped : Nat) : Nat → m ByteArray
  | 0 => failW s!"no whole reply within {maxReplyUnits} data units"
  | fuel + 1 =>
    if buffer.size ≥ 4 && fragmentsComplete buffer then
      match systemEventPayload? buffer with
      | none => pure buffer
      | some payload =>
        if systemEventSkippable payload && skipped < maxSystemEventsPerReply then
          awaitReplyW wire (afterSystemEvent buffer) (skipped + 1) fuel
        else failW s!"the PLC sent a SystemEvent instead of a reply ({payload.size} bytes)"
    else do
      feedW wire
      let bytes ← wire.attempt (·.read)
      awaitReplyW wire (buffer ++ bytes) skipped fuel

/-- Send one plaintext frame and return the next whole S7CommPlus message, passing over
    skippable SystemEvents. -/
def roundTripW (wire : TlsWire m) (frame : ByteArray) : m ByteArray := do
  wire.attempt (·.write frame)
  flushW wire
  awaitReplyW wire .empty 0 maxReplyUnits

/-- The next S7CommPlus frame the PLC sent inside TLS, reading at most `fuel` data units. -/
def receiveFrameW (wire : TlsWire m) : Nat → m ByteArray
  | 0 => failW s!"no whole frame within {maxReplyUnits} data units"
  | fuel + 1 => do
    let frame ← wire.attempt (·.nextFrame)
    if 4 ≤ frame.size then pure frame else do
      feedW wire
      receiveFrameW wire fuel

/-- The session inside TLS as a `Wire`: a frame is sent in TLS records, and what is received is
    one frame of the decrypted data at a time. `Client`'s operations run over it as they do
    over a socket without TLS. -/
def sessionWire (wire : TlsWire m) : Wire m where
  send frame := do
    wire.attempt (·.write frame)
    flushW wire
  receiveUnit := receiveFrameW wire (maxReplyUnits + 1)

/-- One request of a legitimation over `roundTrip` (`tlsStepReplyW`), the session and its
    counters kept as state. -/
def legitimationSendW (roundTrip : ByteArray → m ByteArray) (request : Request) :
    StateT (Session × IntegrityCounters) m (UInt16 × ByteArray) := fun (session, counters) => do
  let (session, counters, function, payload) ← tlsStepReplyW roundTrip session counters request
  pure ((function, payload), (session, counters))

/-- `legitimate` over `roundTrip`. -/
def legitimateTlsW (roundTrip : ByteArray → m ByteArray) (session : Session) (counters : IntegrityCounters)
    (serverSessionVersion : ByteArray) (password user : String) (state : LegitimationState) :
    m ((LegitimationState × Except LegitimationError (Option LegitimationMode)) × Session × IntegrityCounters) :=
  (legitimate (legitimationSendW roundTrip) serverSessionVersion password user state).run (session, counters)

/-- Run the TLS handshake, check the certificate, and open the session: CreateObject,
    SetupSession, and the protection-level read s7commplus sends (`openTlsSessionW`). The
    session, and the exporter secret for `EXPERIMENTAL_OMS`, which s7commplus derives
    right after the handshake and goes on without when it cannot. -/
def openW (wire : TlsWire m) (session : Session) : m (TlsOpened × Option ByteArray) := do
  runHandshakeW wire maxHandshakeRounds
  -- The engine passes no application data for a certificate it does not accept; stop here.
  let accepted ← wire.engine fun state => (state.accepted, state)
  if accepted then do
    let omsSecret ← wire.engine fun state =>
      (state.exportKeyingMaterial? omsExporterLabel (UInt32.ofNat omsExporterLength), state)
    let opened ← openTlsSessionW (roundTripW wire) session
    pure (opened, omsSecret)
  else failW "the PLC's certificate does not match the pinned fingerprint"

end Wire

end LeanS7CommPlus.Tls
