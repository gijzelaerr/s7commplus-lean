import LeanS7CommPlus.ClientIO
import LeanS7CommPlus.TlsSession

/-!
# What the session inside TLS sends

The `tls/` package opens and runs its session with `openTlsSessionW`, `tlsPlainStepW`
and `tlsStepReplyW` over a round trip through the TLS engine. Here the same code runs on
a trace (`TlsSessionIO.traceRoundTrip`: the plaintext frames sent so far, and the whole
messages the engine will deliver), for every message a controller or an attacker can send:

* `TlsSessionIO.plainStep_sends`, `TlsSessionIO.stepReply_sends` — a step sends the frame
  `Session.send` (before the IntegrityIds) or `Session.sendV2` (with them) encodes, once,
  whatever comes back; a request the session's phase does not allow sends nothing.
* `TlsSessionIO.plainStep_ok`, `TlsSessionIO.stepReply_ok` — a successful step took one
  message, and its result is what `tlsPlainReply` or `tlsKeyedReply` makes of it: a reply
  that answers the request (`Session.receive`) and, for a read, carries the IntegrityId
  the request's plus its sequence number (`checkReplyTo`).
* `TlsSessionIO.openTls_ok` — opening the session sends exactly three frames: CreateObject,
  SetupSession with the ServerSessionVersion of an accepted CreateObject reply, and the
  protection-level read with the first IntegrityId; it succeeds only when the SetupSession
  reply is accepted.

What is not covered: the TLS records, the handshake and the certificate check
(tls13-lean), and the COTP data units around the records.
-/

namespace LeanS7CommPlus
namespace TlsSessionIO

open LeanS7 ClientIO

/-- A round trip on a trace: record the frame, take the next whole message. -/
def traceRoundTrip (frame : ByteArray) : TraceM ByteArray := do
  traceWire.send frame
  traceWire.receiveUnit

theorem roundTrip_sends (frame : ByteArray) (t : Trace) :
    (after (traceRoundTrip frame t)).sent = t.sent.push frame := by
  show (after (EStateM.bind (traceWire.send frame) (fun _ => traceWire.receiveUnit) t)).sent = _
  simp only [EStateM.bind, traceWire, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  cases t.inbox <;> rfl

theorem roundTrip_ok {frame message : ByteArray} {t t' : Trace} (h : traceRoundTrip frame t = .ok message t') :
    t'.sent = t.sent.push frame ∧ t.inbox = message :: t'.inbox := by
  obtain ⟨_, t₁, h₁, h₂⟩ := bind_ok h
  simp only [traceWire, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h₁
  cases h₁
  simp only [traceWire] at h₂
  split at h₂
  · cases h₂
  · rename_i unit rest hi
    cases h₂
    exact ⟨rfl, hi⟩

theorem orFailText_ok {result : Except String α} {t t' : Trace} {a : α}
    (h : (orFailTextW result : TraceM α) t = .ok a t') : result = .ok a ∧ t' = t := by
  unfold orFailTextW at h
  cases hr : result with
  | ok value => rw [hr] at h; cases h; exact ⟨rfl, rfl⟩
  | error message => rw [hr] at h; exact absurd h failW_not_ok

/-- A step before the IntegrityIds sends the frame `Session.send` encodes, once, or
    nothing when the session's phase does not allow the request. -/
theorem plainStep_sends (session : Session) (request : Request) (sessionId : ByteArray → Option UInt32)
    (t : Trace) :
    (after (tlsPlainStepW traceRoundTrip session request sessionId t)).sent =
      match session.send request with
      | some (frame, _) => t.sent.push frame
      | none => t.sent := by
  unfold tlsPlainStepW
  cases hs : session.send request with
  | none => rfl
  | some prepared =>
    obtain ⟨frame, header, sent⟩ := prepared
    show (after (EStateM.bind (traceRoundTrip frame) _ t)).sent = _
    unfold EStateM.bind
    have hr := roundTrip_sends frame t
    cases hx : traceRoundTrip frame t with
    | error e t₁ => rw [hx] at hr; exact hr
    | ok message t₁ =>
      rw [hx] at hr
      exact (silent_orFailText _ t₁).trans hr

/-- A successful step before the IntegrityIds sent its frame, took one message, and
    returns what `tlsPlainReply` makes of it. -/
theorem plainStep_ok {session next : Session} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : tlsPlainStepW traceRoundTrip session request sessionId t = .ok (next, payload) t') :
    ∃ frame header sent message, session.send request = some (frame, header, sent) ∧
      tlsPlainReply sent request header sessionId message = .ok (next, payload) ∧
      t'.sent = t.sent.push frame ∧ t.inbox = message :: t'.inbox := by
  unfold tlsPlainStepW at h
  cases hs : session.send request with
  | none => rw [hs] at h; exact absurd h failW_not_ok
  | some prepared =>
    obtain ⟨frame, header, sent⟩ := prepared
    rw [hs] at h
    obtain ⟨message, t₁, h₁, h₂⟩ := bind_ok h
    obtain ⟨hr, rfl⟩ := orFailText_ok h₂
    obtain ⟨hsent, hinbox⟩ := roundTrip_ok h₁
    exact ⟨frame, header, sent, message, rfl, hr, hsent, hinbox⟩

/-- A step with an IntegrityId sends the frame `Session.sendV2` encodes, once, or nothing
    when the session's phase does not allow the request. -/
theorem stepReply_sends (session : Session) (counters : IntegrityCounters) (request : Request) (t : Trace) :
    (after (tlsStepReplyW traceRoundTrip session counters request t)).sent =
      match session.sendV2 counters request with
      | some (frame, _) => t.sent.push frame
      | none => t.sent := by
  unfold tlsStepReplyW
  cases hs : session.sendV2 counters request with
  | none => rfl
  | some prepared =>
    obtain ⟨frame, header, sent, next⟩ := prepared
    show (after (EStateM.bind (traceRoundTrip frame) _ t)).sent = _
    unfold EStateM.bind
    have hr := roundTrip_sends frame t
    cases hx : traceRoundTrip frame t with
    | error e t₁ => rw [hx] at hr; exact hr
    | ok message t₁ =>
      rw [hx] at hr
      exact (silent_bind (silent_orFailText _) (fun _ => silent_pure _) t₁).trans hr

/-- A successful step with an IntegrityId sent its frame, took one message, and returns
    what `tlsKeyedReply` makes of it, with the counters `Session.sendV2` moved on. -/
theorem stepReply_ok {session next : Session} {counters counters' : IntegrityCounters} {request : Request}
    {t t' : Trace} {function : UInt16} {payload : ByteArray}
    (h : tlsStepReplyW traceRoundTrip session counters request t = .ok (next, counters', function, payload) t') :
    ∃ frame header sent message, session.sendV2 counters request = some (frame, header, sent, counters') ∧
      tlsKeyedReply counters sent request header message = .ok (next, function, payload) ∧
      t'.sent = t.sent.push frame ∧ t.inbox = message :: t'.inbox := by
  unfold tlsStepReplyW at h
  cases hs : session.sendV2 counters request with
  | none => rw [hs] at h; exact absurd h failW_not_ok
  | some prepared =>
    obtain ⟨frame, header, sent, moved⟩ := prepared
    rw [hs] at h
    obtain ⟨message, t₁, h₁, h₂⟩ := bind_ok h
    obtain ⟨⟨s, f, p⟩, t₂, h₃, h₄⟩ := bind_ok h₂
    obtain ⟨hr, rfl⟩ := orFailText_ok h₃
    obtain ⟨he, rfl⟩ := pure_ok h₄
    cases he
    obtain ⟨hsent, hinbox⟩ := roundTrip_ok h₁
    exact ⟨frame, header, sent, message, rfl, hr, hsent, hinbox⟩

/-- Opening the session inside TLS sends exactly three frames: the CreateObject request,
    the SetupSession request with the ServerSessionVersion of an accepted CreateObject
    reply, and the protection-level read with the first IntegrityId; it succeeds only when
    the SetupSession reply is accepted, and keeps the ServerSessionVersion it sent. -/
theorem openTls_ok {session : Session} {opened : TlsOpened} {t t' : Trace}
    (h : openTlsSessionW traceRoundTrip session t = .ok opened t') :
    ∃ (created setup : Session) (payload setupReply : ByteArray) (reply : CreateObjectReply)
      (createFrame setupFrame levelFrame : ByteArray) (header₁ header₂ header₃ : RequestHeader)
      (sent₁ sent₂ sent₃ : Session),
      session.send .createObject = some (createFrame, header₁, sent₁) ∧
      acceptCreateObject payload = .ok reply ∧
      created.send (.setupSession reply.serverSessionVersion) = some (setupFrame, header₂, sent₂) ∧
      setupReplyAccepted setupReply = .ok () ∧
      setup.sendV2 {} (.getVarSubstreamed AttributeId.effectiveProtectionLevel) =
        some (levelFrame, header₃, sent₃, opened.counters) ∧
      opened.serverSessionVersion = reply.serverSessionVersion ∧
      t'.sent = ((t.sent.push createFrame).push setupFrame).push levelFrame := by
  unfold openTlsSessionW at h
  obtain ⟨⟨created, payload⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨reply, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨⟨setup, setupReply⟩, t₃, h₃, h⟩ := bind_ok h
  obtain ⟨_, t₄, h₄, h⟩ := bind_ok h
  obtain ⟨⟨levelled, counters, function, levelReply⟩, t₅, h₅, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  subst he
  obtain ⟨createFrame, header₁, sent₁, _, hc, -, hs₁, -⟩ := plainStep_ok h₁
  obtain ⟨hr, rfl⟩ := orFailText_ok h₂
  obtain ⟨setupFrame, header₂, sent₂, _, hsetup, -, hs₃, -⟩ := plainStep_ok h₃
  obtain ⟨ha, rfl⟩ := orFailText_ok h₄
  obtain ⟨levelFrame, header₃, sent₃, _, hl, -, hs₅, -⟩ := stepReply_ok h₅
  exact ⟨created, setup, payload, setupReply, reply, createFrame, setupFrame, levelFrame,
    header₁, header₂, header₃, sent₁, sent₂, sent₃, hc, hr, hsetup, ha, hl, rfl,
    by rw [hs₅, hs₃, hs₁]⟩

end TlsSessionIO
end LeanS7CommPlus
