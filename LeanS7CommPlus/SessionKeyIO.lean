import LeanS7CommPlus.OperationsIO

/-!
# What the SessionKey setup does on the wire

`Client.openSessionKey` runs `Client.openSessionKeyW` on the client's socket with draws from
the system's random source (`Client.ioDraws`). Here it runs on a recorded trace with any
draws that send nothing, so the theorems hold for every reply a controller or an attacker
can send and for every value the random source can give:

* `SessionKeyIO.setupSessionKey_ok` — the first frame is the SessionKey setup of the input
  client, carrying the echo and the encoding of the blob and session key one draw gave
  (`SecurityKey.ofKeys`), and the key is installed only after the controller accepted that
  setup (`setupReplyAccepted`), and it is the session key of that same draw.
* `SessionKeyIO.openSessionKey_ok` — a successful setup sends exactly the requests
  `sessionKeyRequests` lists, in that order, and no other frame: the SessionKey setup, the
  activation for the families that send one, then the protection-level read. It takes no
  password, so probing keys never sends an answer.
* `SessionKeyIO.legitimate_ok` — a legitimation reads the challenge, answers with what the
  draw made of the controller's 20-byte challenge, and succeeds only on a reply
  `legitimationAccepted` takes.
* `SessionKeyIO.finishSessionKey_ok` — finishing the session sends nothing without a
  password or on a controller whose protection level already grants full access; otherwise
  it sends exactly `legitimationRequests` and succeeds only when the level read after is
  below the one before, which is the result it records.

What is not covered: the blob and legitimation cryptography itself (`SessionKeyAssurance`,
the known answers), the random source, and the sockets.
-/

namespace LeanS7CommPlus
namespace SessionKeyIO

open LeanS7 ClientIO OperationsIO

/-- Each frame is a frame `Client.prepare` makes of the request in the same place, on some
    session. -/
inductive FramesOf : List Request → List ByteArray → Prop
  | nil : FramesOf [] []
  | cons {request : Request} {frame : ByteArray} {requests : List Request} {frames : List ByteArray} :
      (∃ (c : Client) (rest : RequestHeader × Session × Option Keyed), c.prepare request = some (frame, rest)) →
      FramesOf requests frames → FramesOf (request :: requests) (frame :: frames)

theorem FramesOf.append {r₁ r₂ : List Request} {f₁ f₂ : List ByteArray}
    (h₁ : FramesOf r₁ f₁) (h₂ : FramesOf r₂ f₂) : FramesOf (r₁ ++ r₂) (f₁ ++ f₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hf _ ih => exact .cons hf ih

/-- `t'` is `t` with one frame per request appended, each a frame `Client.prepare` makes
    of its request on some session. -/
def SentRequests (t t' : Trace) (requests : List Request) : Prop :=
  ∃ frames : List ByteArray, t'.sent = t.sent ++ frames.toArray ∧ FramesOf requests frames

theorem sentRequests_nil {t t' : Trace} (h : t'.sent = t.sent) : SentRequests t t' [] :=
  ⟨[], by simp [h], .nil⟩

theorem sentRequests_append {t t₁ t₂ : Trace} {r₁ r₂ : List Request}
    (h₁ : SentRequests t t₁ r₁) (h₂ : SentRequests t₁ t₂ r₂) : SentRequests t t₂ (r₁ ++ r₂) := by
  obtain ⟨f₁, e₁, a₁⟩ := h₁
  obtain ⟨f₂, e₂, a₂⟩ := h₂
  exact ⟨f₁ ++ f₂, by rw [e₂, e₁]; simp [Array.append_assoc], a₁.append a₂⟩

theorem sentRequests_step {client next : Client} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') : SentRequests t t' [request] := by
  obtain ⟨frame, rest, hp, hs⟩ := step_ok_sent h
  exact ⟨[frame], by simp [hs], .cons ⟨client, rest, hp⟩ .nil⟩

/-- Draws that send nothing. -/
def DrawsSilent (draws : SessionKeyDraws TraceM) : Prop :=
  (∀ family publicKey challenge, Silent (draws.blob family publicKey challenge)) ∧
  (∀ family publicKey sessionKey password challenge,
    Silent (draws.legitimation family publicKey sessionKey password challenge))

/-- The requests of a SessionKey setup, in order. -/
def sessionKeyRequests (family : KeyFamily) (echo key : ByteArray) (form : QualifierForm) : List Request :=
  [.setupSessionKey echo key form] ++
  (if sendsActivation family then [.activate] else []) ++
  [protectionLevelRead]

/-- The requests of a password legitimation, in order. -/
def legitimationRequests (answer : ByteArray) : List Request :=
  [legitimationChallengeRequest, .legitimate answer, protectionLevelRead]

/-- The SessionKey setup proper: the first frame is the input client's SessionKey setup of
    the drawn blob and session key; it succeeds only on an accepted reply, and then installs
    that draw's session key. -/
theorem setupSessionKey_ok {draws : SessionKeyDraws TraceM} (hd : DrawsSilent draws) {client next : Client}
    {family : KeyFamily} {publicKey challenge echo sessionKey : ByteArray} {form : QualifierForm} {t t' : Trace}
    (h : client.setupSessionKeyW traceWire draws family publicKey challenge echo form t = .ok (next, sessionKey) t') :
    ∃ blob t₀ setupFrame rest stepped setupReply t₁,
      draws.blob family publicKey challenge t = .ok (blob, sessionKey) t₀ ∧
      client.prepare (.setupSessionKey echo (SecurityKey.ofKeys family publicKey sessionKey blob).encode form) =
        some (setupFrame, rest) ∧
      stepOf client (.setupSessionKey echo (SecurityKey.ofKeys family publicKey sessionKey blob).encode form) t₀ =
        .ok (stepped, setupReply) t₁ ∧
      setupReplyAccepted setupReply = .ok () ∧
      next = { stepped with keyed := some (Keyed.install sessionKey family), keyOwner := some (family, publicKey) } ∧
      t'.sent = t.sent.push setupFrame := by
  unfold Client.setupSessionKeyW at h
  obtain ⟨⟨blob, key⟩, t₀, hb, h⟩ := bind_ok h
  obtain ⟨⟨stepped, setupReply⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨u, t₂, ha, h⟩ := bind_ok h
  obtain ⟨he, ht'⟩ := pure_ok h
  obtain ⟨ha', ht₂⟩ := orFailTextW_ok ha
  cases he
  obtain ⟨frame, rest, hp, hsent⟩ := step_ok_sent hs
  have h₀ : t₀.sent = t.sent := silent_ok (hd.1 _ _ _) hb
  exact ⟨blob, t₀, frame, rest, stepped, setupReply, t₁, hb, hp, hs, ha', rfl,
    by rw [← ht', ht₂, hsent, h₀]⟩

/-- A successful legitimation read the challenge, answered with
    the draw's answer to the controller's 20-byte challenge, and the controller accepted it. -/
theorem legitimate_ok {draws : SessionKeyDraws TraceM} (hd : DrawsSilent draws) {client next : Client}
    {family : KeyFamily} {publicKey sessionKey : ByteArray} {password : String} {t t' : Trace}
    (h : client.legitimateW traceWire draws family publicKey sessionKey password t = .ok next t') :
    ∃ answer challengeReply challenge reply,
      legitimationChallengeOf challengeReply = .ok challenge ∧
      (∃ t₁ t₂, draws.legitimation family publicKey sessionKey password challenge t₁ = .ok answer t₂) ∧
      legitimationAccepted reply = .ok () ∧
      SentRequests t t' [legitimationChallengeRequest, .legitimate answer] := by
  unfold Client.legitimateW at h
  obtain ⟨⟨c₁, payload⟩, t₁, hs₁, h⟩ := bind_ok h
  obtain ⟨challenge, t₂, hc, h⟩ := bind_ok h
  obtain ⟨answer, t₃, hdraw, h⟩ := bind_ok h
  obtain ⟨⟨c₂, reply⟩, t₄, hs₂, h⟩ := bind_ok h
  obtain ⟨u, t₅, ha, h⟩ := bind_ok h
  obtain ⟨-, ht'⟩ := pure_ok h
  obtain ⟨hc', ht₂⟩ := orFailTextW_ok hc
  obtain ⟨ha', ht₅⟩ := orFailTextW_ok ha
  have h₃ : t₃.sent = t₂.sent := silent_ok (hd.2 _ _ _ _ _) hdraw
  refine ⟨answer, payload, challenge, reply, hc', ⟨_, _, hdraw⟩, ha', ?_⟩
  have s₁ := sentRequests_step hs₁
  have s₂ := sentRequests_step hs₂
  have sMid : SentRequests t₁ t₃ [] := sentRequests_nil (by rw [h₃, ht₂])
  have sEnd : SentRequests t₄ t' [] := sentRequests_nil (by rw [← ht', ht₅])
  simpa using sentRequests_append s₁ (sentRequests_append sMid (sentRequests_append s₂ sEnd))

theorem activate_ok {client next : Client} {family : KeyFamily} {t t' : Trace}
    (h : client.activateW traceWire family t = .ok next t') :
    SentRequests t t' (if sendsActivation family then [.activate] else []) := by
  unfold Client.activateW at h
  split at h
  · rename_i ha
    rw [if_pos ha]
    obtain ⟨⟨c, payload⟩, t₁, hs, h⟩ := bind_ok h
    obtain ⟨-, rfl⟩ := pure_ok h
    exact sentRequests_step hs
  · rename_i ha
    rw [if_neg ha]
    obtain ⟨-, rfl⟩ := pure_ok h
    exact sentRequests_nil rfl

theorem readProtectionLevel_ok {client next : Client} {t t' : Trace}
    (h : client.readProtectionLevelW traceWire t = .ok next t') : SentRequests t t' [protectionLevelRead] := by
  unfold Client.readProtectionLevelW at h
  obtain ⟨⟨c, reply⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  exact sentRequests_step hs

/-- A successful SessionKey setup sends exactly `sessionKeyRequests` of the fingerprint's
    family, the echo and the draw's blob and session key; its first frame is the input
    client's SessionKey setup, and the controller accepted it. -/
theorem openSessionKey_ok {draws : SessionKeyDraws TraceM} (hd : DrawsSilent draws) {client next : Client}
    {reply : CreateObjectReply} {challenge : ByteArray} {fingerprint : String} {t t' : Trace}
    (h : client.openSessionKeyW traceWire draws reply challenge fingerprint t = .ok next t') :
    ∃ family keyId publicKey blob sessionKey t₀ setupFrame rest,
      parseFingerprint fingerprint = some (family, keyId) ∧
      publicKey? fingerprint = some publicKey ∧
      draws.blob family publicKey challenge t = .ok (blob, sessionKey) t₀ ∧
      client.prepare (.setupSessionKey (sessionKeyEcho family reply.serverSessionVersion)
        (SecurityKey.ofKeys family publicKey sessionKey blob).encode (setupQualifierForm reply)) = some (setupFrame, rest) ∧
      (∃ frames : List ByteArray, t'.sent = (t.sent.push setupFrame) ++ frames.toArray) ∧
      SentRequests t t' (sessionKeyRequests family (sessionKeyEcho family reply.serverSessionVersion)
        (SecurityKey.ofKeys family publicKey sessionKey blob).encode (setupQualifierForm reply)) := by
  unfold Client.openSessionKeyW at h
  obtain ⟨⟨family, keyId⟩, hp⟩ : ∃ parsed, parseFingerprint fingerprint = some parsed := by
    cases hp' : parseFingerprint fingerprint with
    | none => rw [hp'] at h; exact absurd h failW_not_ok
    | some parsed => exact ⟨parsed, rfl⟩
  rw [hp] at h
  obtain ⟨publicKey, hk⟩ : ∃ key, publicKey? fingerprint = some key := by
    cases hk' : publicKey? fingerprint with
    | none => simp only [hk'] at h; exact absurd h failW_not_ok
    | some key => exact ⟨key, rfl⟩
  simp only [hk] at h
  obtain ⟨⟨c₁, sessionKey⟩, t₁, hsetup, h⟩ := bind_ok h
  obtain ⟨blob, t₀, setupFrame, rest, stepped, setupReply, t₀', hb, hprep, hs, -, -, hsent⟩ :=
    setupSessionKey_ok hd hsetup
  obtain ⟨c₂, t₂, hact, h⟩ := bind_ok h
  have sAct := activate_ok hact
  have sSetup : SentRequests t t₁ [.setupSessionKey (sessionKeyEcho family reply.serverSessionVersion)
      (SecurityKey.ofKeys family publicKey sessionKey blob).encode (setupQualifierForm reply)] :=
    ⟨[setupFrame], by simp [hsent], .cons ⟨client, rest, hprep⟩ .nil⟩
  have sLevel := readProtectionLevel_ok h
  refine ⟨family, keyId, publicKey, blob, sessionKey, t₀, setupFrame, rest, hp, hk, hb, hprep, ?_, ?_⟩
  · obtain ⟨frames, e, -⟩ := sentRequests_append sAct sLevel
    exact ⟨frames, by rw [e, hsent]⟩
  · unfold sessionKeyRequests
    simpa [List.append_assoc] using sentRequests_append sSetup (sentRequests_append sAct sLevel)

/-- Finishing a SessionKey session, whatever the controller answers, succeeds in one of
    three ways: without a (non-empty) password it sends nothing; at full access it sends
    nothing and records the level; otherwise it sends exactly `legitimationRequests` and
    the level read after them is below the one read before. -/
theorem finishSessionKey_ok {draws : SessionKeyDraws TraceM} (hd : DrawsSilent draws) {client next : Client}
    {password : Option String} {t t' : Trace}
    (h : client.finishSessionKeyW traceWire draws password t = .ok next t') :
    (password.filter (!·.isEmpty) = none ∧ t'.sent = t.sent ∧ next.legitimation = client.legitimation) ∨
    (∃ level full, client.protectionLevel = some level ∧ t'.sent = t.sent ∧
      next.legitimation = some (.notNeeded level full)) ∨
    (∃ secret answer before after dropped, password.filter (!·.isEmpty) = some secret ∧
      client.protectionLevel = some before ∧ 1 < before ∧ next.protectionLevel = some after ∧
      next.legitimation = some (.legitimated before after dropped) ∧
      SentRequests t t' (legitimationRequests answer)) := by
  unfold Client.finishSessionKeyW at h
  cases ho : client.keyOwner with
  | none => simp only [ho] at h; exact absurd h failW_not_ok
  | some owner =>
  cases hk : client.keyed with
  | none => simp only [ho, hk] at h; exact absurd h failW_not_ok
  | some keyed =>
  simp only [ho, hk] at h
  cases hpw : password.filter (!·.isEmpty) with
  | none =>
    simp only [hpw] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact .inl ⟨rfl, rfl, rfl⟩
  | some secret =>
  simp only [hpw] at h
  cases hl : client.protectionLevel with
  | none => simp only [hl] at h; exact absurd h failW_not_ok
  | some before =>
  simp only [hl] at h
  split at h
  · rename_i full
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact .inr (.inl ⟨before, full, rfl, rfl, rfl⟩)
  · rename_i notFull
    obtain ⟨c₁, t₁, hleg, h⟩ := bind_ok h
    obtain ⟨answer, -, -, -, -, -, -, sLeg⟩ := legitimate_ok hd hleg
    obtain ⟨c₂, t₂, hlevel, h⟩ := bind_ok h
    have sLevel := readProtectionLevel_ok hlevel
    cases ha : c₂.protectionLevel with
    | none => simp only [ha] at h; exact absurd h failW_not_ok
    | some after =>
      simp only [ha] at h
      split at h
      · rename_i dropped
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .inr (.inr ⟨secret, answer, before, after, dropped, rfl, rfl, UInt32.not_le.mp notFull, rfl, rfl,
          by simpa [legitimationRequests] using sentRequests_append sLeg sLevel⟩)
      · exact absurd h failW_not_ok

end SessionKeyIO
end LeanS7CommPlus
