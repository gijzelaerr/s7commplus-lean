import LeanS7CommPlus.TlsSessionIO
import LeanS7CommPlusTls.EngineAssurance
import LeanS7CommPlusTls.TlsWire

/-!
# What the client's session sends and accepts through the TLS engine

`TlsClient` runs its handshake, its requests and its legitimation with the code of
`TlsWire` on a socket. Here the same code runs on a trace (`TlsTrace`: the engine, the
data units sent, and the data units still to come), for every inbox, so for every byte the
PLC or an attacker can send:

* `open_from_pinned` — a session that opens was opened by whole messages that came from
  the holder of the pinned certificate's key: every byte of them was read from the engine
  (`received_from_pinned`), and the session made of them what `openTlsSessionW` makes of
  those messages on `TlsSessionIO.traceRoundTrip`, so `TlsSessionIO.openTls_ok` holds of it.
* `step_from_pinned` — the same for one request with an IntegrityId at any later time,
  which every operation of the client goes through: the payload it returns is what
  `tlsKeyedReply` makes of one message read from the engine.
* `legitimate_from_pinned` — the same for a legitimation: the challenge the password is
  hashed or encrypted with, and the PLC's verdict, came from the pinned PLC.
* `roundTrip_refused`, `step_refused`, `legitimate_refused`, `open_refused` — while the
  certificate is not accepted, a request sends nothing and fails, so neither the password
  nor any other request reaches another peer.
* `roundTrip_sent`, `units_join` — a request sends the records the engine made, once and in
  order, whatever comes back.

The assumptions are those of `EngineAssurance`. What is not covered: `Transport.sendData`,
`Transport.receiveData` and `IO.Ref` themselves, the random source, and the InitSSL
exchange in the clear before the handshake, which nothing can authenticate.
-/

namespace LeanS7CommPlus.Tls

open LeanS7 LeanS7CommPlus ClientIO TlsSessionIO
open _root_.Tls.Client (Config Delivery deliveryBytes)

/-- The engine, the data units sent so far, and the data units still to be received. -/
structure TlsTrace where
  engine : EngineState
  sent : List ByteArray
  inbox : List ByteArray

abbrev TlsTraceM := EStateM IO.Error TlsTrace

/-- A `TlsWire` on a trace: an empty inbox fails like a closed socket. -/
def tlsTraceWire : TlsWire TlsTraceM where
  send unit := fun t => .ok () { t with sent := t.sent ++ [unit] }
  receiveUnit := fun t =>
    match t.inbox with
    | [] => .error (IO.userError "connection closed") t
    | unit :: rest => .ok unit { t with inbox := rest }
  engine operation := fun t => .ok (operation t.engine).1 { t with engine := (operation t.engine).2 }

/-! ## Runs on a trace -/

theorem run_bind_ok {σ : Type} {x : EStateM IO.Error σ α} {f : α → EStateM IO.Error σ β} {t t' : σ} {b : β}
    (h : (x >>= f) t = .ok b t') : ∃ a t₁, x t = .ok a t₁ ∧ f a t₁ = .ok b t' := by
  change EStateM.bind x f t = _ at h
  unfold EStateM.bind at h
  cases hx : x t with
  | ok a t₁ => rw [hx] at h; exact ⟨a, t₁, rfl, h⟩
  | error e t₁ => rw [hx] at h; cases h

theorem run_bind_of_ok {σ : Type} {x : EStateM IO.Error σ α} (f : α → EStateM IO.Error σ β) {t t₁ : σ} {a : α}
    (h : x t = .ok a t₁) : (x >>= f) t = f a t₁ := by
  show EStateM.bind x f t = _
  unfold EStateM.bind; rw [h]

theorem run_bind_of_error {σ : Type} {x : EStateM IO.Error σ α} (f : α → EStateM IO.Error σ β) {t t₁ : σ}
    {e : IO.Error} (h : x t = .error e t₁) : (x >>= f) t = .error e t₁ := by
  show EStateM.bind x f t = _
  unfold EStateM.bind; rw [h]

theorem engine_run (operation : EngineState → α × EngineState) (t : TlsTrace) :
    tlsTraceWire.engine operation t =
      .ok (operation t.engine).1 { t with engine := (operation t.engine).2 } := rfl

theorem send_run (unit : ByteArray) (t : TlsTrace) :
    tlsTraceWire.send unit t = .ok () { t with sent := t.sent ++ [unit] } := rfl

theorem attempt_run (operation : EngineState → Except String α × EngineState) (t : TlsTrace) :
    tlsTraceWire.attempt operation t =
      match (operation t.engine).1 with
      | .ok value => .ok value { t with engine := (operation t.engine).2 }
      | .error message => .error (IO.userError s!"TLS: {message}") { t with engine := (operation t.engine).2 } := by
  unfold TlsWire.attempt
  rw [run_bind_of_ok _ (engine_run operation t)]
  cases (operation t.engine).1 <;> rfl

theorem attempt_ok {operation : EngineState → Except String α × EngineState} {t t' : TlsTrace} {value : α}
    (h : tlsTraceWire.attempt operation t = .ok value t') :
    (operation t.engine).1 = .ok value ∧ t' = { t with engine := (operation t.engine).2 } := by
  rw [attempt_run] at h
  split at h
  · rename_i same; cases h; exact ⟨same, rfl⟩
  · cases h

/-! ## Data units -/

/-- The data units hold the bytes, in order. -/
theorem units_join (out : ByteArray) (offset : Nat) :
    (units out offset).foldr (· ++ ·) .empty = out.extract offset out.size := by
  fun_induction units out offset with
  | case1 offset inside ih =>
    rw [List.foldr_cons, ih, ByteArray.extract_append_extract]
    apply ByteArray.ext_getElem
    · simp only [ByteArray.size_extract, maxUnit]; omega
    · intro i h₁ h₂
      have start : min offset (offset + maxUnit) = offset := by omega
      simp only [ByteArray.getElem_extract, start]
  | case2 offset outside =>
    symm
    apply ByteArray.size_eq_zero_iff.mp
    simp only [ByteArray.size_extract]; omega

/-- No data unit is longer than `maxUnit`. -/
theorem units_size (out : ByteArray) (offset : Nat) : ∀ unit ∈ units out offset, unit.size ≤ maxUnit := by
  fun_induction units out offset with
  | case1 offset inside ih =>
    intro unit member
    rcases List.mem_cons.mp member with rfl | later
    · simp only [ByteArray.size_extract, maxUnit]; omega
    · exact ih unit later
  | case2 => simp

theorem sendUnits_run (list : List ByteArray) (t : TlsTrace) :
    sendUnitsW tlsTraceWire list t = .ok () { t with sent := t.sent ++ list } := by
  induction list generalizing t with
  | nil => simp only [sendUnitsW, List.append_nil]; rfl
  | cons unit rest ih =>
    simp only [sendUnitsW]
    rw [run_bind_of_ok _ (send_run unit t), ih]
    simp

theorem flush_run (t : TlsTrace) :
    flushW tlsTraceWire t =
      .ok () { t with engine := t.engine.drain.2, sent := t.sent ++ units t.engine.outgoing } := by
  unfold flushW
  rw [run_bind_of_ok _ (engine_run _ t), sendUnits_run]
  rfl

/-! ## The handshake and one round trip -/

section Run
variable {config : Config} {check : CertificateCheck}

theorem handshake_ok {rounds : Nat} {t t' : TlsTrace} {received : ByteArray}
    (run : EngineRun config check t.engine received)
    (h : runHandshakeW tlsTraceWire rounds t = .ok () t') : EngineRun config check t'.engine received := by
  induction rounds generalizing t with
  | zero => cases h
  | succ rounds ih =>
    unfold runHandshakeW at h
    rw [run_bind_of_ok _ (engine_run _ t), run_bind_of_ok _ (flush_run t)] at h
    split at h
    · cases h; exact run.drain
    · obtain ⟨records, t₁, received₁, h⟩ := run_bind_ok h
      obtain ⟨_, t₂, fed, h⟩ := run_bind_ok h
      have engine₁ : t₁.engine = t.engine.drain.2 := by
        simp only [tlsTraceWire] at received₁
        split at received₁ <;> cases received₁
        rfl
      refine ih ?_ h
      change EStateM.tryCatch _ _ t₁ = _ at fed
      unfold EStateM.tryCatch at fed
      split at fed
      · rename_i same
        obtain ⟨_, _, _, thrown⟩ := run_bind_ok fed
        cases thrown
      · rename_i result other
        rw [(attempt_ok fed).2]
        exact (engine₁ ▸ run.drain).feed records

/-- `messages`, each after bytes that were passed over, make up `read`. -/
inductive Carried : List ByteArray → ByteArray → Prop
  | nil : Carried [] .empty
  | cons {messages : List ByteArray} {rest : ByteArray} (passed message : ByteArray) :
      4 ≤ message.size → Carried messages rest → Carried (message :: messages) (passed ++ message ++ rest)

theorem Carried.append {first second : List ByteArray} {a b : ByteArray} (h : Carried first a)
    (h' : Carried second b) : Carried (first ++ second) (a ++ b) := by
  induction h with
  | nil => simpa using h'
  | cons passed message size _ ih =>
    rw [List.cons_append, ByteArray.append_assoc]
    exact .cons passed message size ih

theorem Carried.ne_empty {messages : List ByteArray} {read : ByteArray} (h : Carried messages read)
    (some : messages ≠ []) : read ≠ .empty := by
  cases h with
  | nil => exact absurd rfl some
  | cons passed message size _ =>
    intro empty
    have := congrArg ByteArray.size empty
    simp only [ByteArray.size_append, ByteArray.size_empty] at this
    omega

theorem afterSystemEvent_suffix (frame : ByteArray) : ∃ passed, frame = passed ++ afterSystemEvent frame := by
  have suffix : ∀ (bytes : ByteArray) (n : Nat), bytes = bytes.extract 0 n ++ bytes.extract n bytes.size := by
    intro bytes n
    rw [ByteArray.extract_append_extract]
    simp
  unfold afterSystemEvent
  simp only
  split
  · exact ⟨_, by
      rw [ByteArray.append_assoc, ← suffix (frame.extract _ frame.size) 4]
      exact suffix frame _⟩
  · exact ⟨_, suffix frame _⟩

theorem feed_ok {t t' : TlsTrace} {received : ByteArray} (run : EngineRun config check t.engine received)
    (h : feedW tlsTraceWire t = .ok () t') : EngineRun config check t'.engine received := by
  obtain ⟨records, t₁, received₁, h⟩ := run_bind_ok h
  have engine₁ : t₁.engine = t.engine := by
    simp only [tlsTraceWire] at received₁
    split at received₁ <;> cases received₁
    rfl
  rw [(attempt_ok h).2]
  exact (engine₁ ▸ run).feed records

/-- The message a wait returns is the end of what was read. -/
theorem awaitReply_ok {fuel : Nat} {buffer message received : ByteArray} {skipped : Nat} {t t' : TlsTrace}
    (run : EngineRun config check t.engine received)
    (h : awaitReplyW tlsTraceWire buffer skipped fuel t = .ok message t') :
    4 ≤ message.size ∧ ∃ read passed, EngineRun config check t'.engine (received ++ read) ∧
      buffer ++ read = passed ++ message := by
  induction fuel generalizing buffer received skipped t with
  | zero => cases h
  | succ fuel ih =>
    unfold awaitReplyW at h
    split at h
    · rename_i whole
      cases event : systemEventPayload? buffer with
      | none =>
        simp only [event] at h
        cases h
        exact ⟨by simpa using (Bool.and_eq_true_iff.mp whole).1, .empty, .empty, by simpa using run, by simp⟩
      | some payload =>
        simp only [event] at h
        split at h
        · obtain ⟨size, read, passed, run', same⟩ := ih run h
          obtain ⟨before, split_⟩ := afterSystemEvent_suffix buffer
          refine ⟨size, read, before ++ passed, run', ?_⟩
          rw [ByteArray.append_assoc, ← same, ← ByteArray.append_assoc, ← split_]
        · cases h
    · obtain ⟨_, t₁, fed, h⟩ := run_bind_ok h
      obtain ⟨bytes, t₂, taken, h⟩ := run_bind_ok h
      obtain ⟨value, rfl⟩ := attempt_ok taken
      obtain ⟨size, read, passed, run', same⟩ := ih ((feed_ok run fed).read value) h
      exact ⟨size, bytes ++ read, passed, by rwa [← ByteArray.append_assoc],
        by rwa [← ByteArray.append_assoc]⟩

/-- A round trip that succeeds returns the end of what it read from the engine. -/
theorem roundTrip_read {frame message received : ByteArray} {t t' : TlsTrace}
    (run : EngineRun config check t.engine received)
    (h : roundTripW tlsTraceWire frame t = .ok message t') :
    ∃ read, Carried [message] read ∧ EngineRun config check t'.engine (received ++ read) := by
  obtain ⟨_, t₁, written, h⟩ := run_bind_ok h
  obtain ⟨-, rfl⟩ := attempt_ok written
  rw [run_bind_of_ok _ (flush_run _)] at h
  obtain ⟨size, read, passed, run', same⟩ := awaitReply_ok (run.write frame).drain h
  rw [ByteArray.empty_append] at same
  refine ⟨read, ?_, run'⟩
  have carried := Carried.cons passed message size .nil
  rwa [ByteArray.append_empty, ← same] at carried

end Run

/-- While the certificate is not accepted a request sends nothing and changes nothing. -/
theorem roundTrip_refused {t : TlsTrace} (frame : ByteArray) (h : t.engine.accepted = false) :
    ∃ error, roundTripW tlsTraceWire frame t = .error error t := by
  obtain ⟨⟨message, refused⟩, same⟩ := write_needs_accepted frame h
  have failed := attempt_run (·.write frame) t
  simp only [refused, same] at failed
  exact ⟨_, run_bind_of_error _ failed⟩

/-- The trace after a run, whether it succeeded or failed. -/
def tlsAfter : EStateM.Result IO.Error TlsTrace α → TlsTrace
  | .ok _ t => t
  | .error _ t => t

theorem after_bind {x : TlsTraceM α} {f : α → TlsTraceM β} (hx : ∀ t, (tlsAfter (x t)).sent = t.sent)
    (hf : ∀ a t, (tlsAfter (f a t)).sent = t.sent) (t : TlsTrace) : (tlsAfter ((x >>= f) t)).sent = t.sent := by
  have first := hx t
  cases h : x t with
  | ok a t₁ => rw [run_bind_of_ok f h, hf]; rw [h] at first; exact first
  | error e t₁ => rw [run_bind_of_error f h]; rw [h] at first; exact first

theorem attempt_silent (operation : EngineState → Except String α × EngineState) (t : TlsTrace) :
    (tlsAfter (tlsTraceWire.attempt operation t)).sent = t.sent := by
  rw [attempt_run]; split <;> rfl

theorem awaitReply_silent (buffer : ByteArray) (skipped fuel : Nat) (t : TlsTrace) :
    (tlsAfter (awaitReplyW tlsTraceWire buffer skipped fuel t)).sent = t.sent := by
  induction fuel generalizing buffer skipped t with
  | zero => rfl
  | succ fuel ih =>
    unfold awaitReplyW
    split
    · cases systemEventPayload? buffer with
      | none => rfl
      | some payload =>
        simp only
        split
        · exact ih _ _ _
        · rfl
    · refine after_bind (fun t => after_bind (fun t => ?_) (fun _ => attempt_silent _) t)
        (fun _ => after_bind (attempt_silent _) fun _ => ih _ _) t
      simp only [tlsTraceWire]
      split <;> rfl

/-- A request sends the records waiting in the engine and those it makes of the frame,
    once and in order, whatever the PLC answers; one the engine refuses sends nothing. -/
theorem roundTrip_sent (frame : ByteArray) (t : TlsTrace) :
    (tlsAfter (roundTripW tlsTraceWire frame t)).sent =
      match (t.engine.write frame).1 with
      | .ok () => t.sent ++ units (t.engine.write frame).2.outgoing
      | .error _ => t.sent := by
  unfold roundTripW
  have written := attempt_run (·.write frame) t
  cases h : (t.engine.write frame).1 with
  | error message =>
    simp only [h] at written
    rw [run_bind_of_error _ written]; rfl
  | ok value =>
    simp only [h] at written
    rw [run_bind_of_ok _ written, run_bind_of_ok _ (flush_run _), awaitReply_silent]

/-! ## The session on both traces -/

/-- When `x` succeeds through the engine, `y` gives the same result on a trace whose inbox
    is the messages that `x` read from the engine. -/
structure Joined (config : Config) (check : CertificateCheck) (x : TlsTraceM α) (y : TraceM α) : Prop where
  messages : ∀ {t t' : TlsTrace} {a : α} {received : ByteArray}, EngineRun config check t.engine received → x t = .ok a t' →
    ∃ (messages : List ByteArray) (frames : Array ByteArray) (read : ByteArray), Carried messages read ∧
      EngineRun config check t'.engine (received ++ read) ∧
      ∀ sent rest, y ⟨sent, messages ++ rest⟩ = .ok a ⟨sent ++ frames, rest⟩

section Joined
variable {config : Config} {check : CertificateCheck}

theorem Joined.pure (a : α) : Joined config check (Pure.pure a) (Pure.pure a) := by
  refine ⟨fun {t t' b received} run h => ?_⟩
  cases h
  exact ⟨[], #[], .empty, .nil, by simpa using run, fun sent rest => by rw [Array.append_empty]; rfl⟩

theorem Joined.failW (message : String) (y : TraceM α) : Joined config check (failW message) y := by
  refine ⟨fun {t t' b received} _ h => ?_⟩
  cases h

theorem Joined.bind {x : TlsTraceM α} {y : TraceM α} {f : α → TlsTraceM β} {g : α → TraceM β}
    (first : Joined config check x y) (next : ∀ a, Joined config check (f a) (g a)) :
    Joined config check (x >>= f) (y >>= g) := by
  refine ⟨fun {t t' b received} run h => ?_⟩
  obtain ⟨a, t₁, h₁, h₂⟩ := run_bind_ok h
  obtain ⟨messages₁, frames₁, read₁, carried₁, run₁, same₁⟩ := first.messages run h₁
  obtain ⟨messages₂, frames₂, read₂, carried₂, run₂, same₂⟩ := (next a).messages run₁ h₂
  refine ⟨messages₁ ++ messages₂, frames₁ ++ frames₂, read₁ ++ read₂, carried₁.append carried₂,
    by rwa [← ByteArray.append_assoc], fun sent rest => ?_⟩
  rw [List.append_assoc, run_bind_of_ok g (same₁ sent _), same₂, Array.append_assoc]

theorem Joined.orFailText (result : Except String α) :
    Joined config check (orFailTextW result) (orFailTextW result) := by
  cases result with
  | ok value => exact .pure value
  | error message => exact .failW message _

theorem Joined.roundTrip (frame : ByteArray) :
    Joined config check (roundTripW tlsTraceWire frame) (traceRoundTrip frame) := by
  refine ⟨fun {t t' message received} run h => ?_⟩
  obtain ⟨read, carried, run'⟩ := roundTrip_read run h
  exact ⟨[message], #[frame], read, carried, run', fun sent rest => rfl⟩

theorem Joined.plainStep (session : Session) (request : Request) (sessionId : ByteArray → Option UInt32) :
    Joined config check (tlsPlainStepW (roundTripW tlsTraceWire) session request sessionId)
      (tlsPlainStepW traceRoundTrip session request sessionId) := by
  unfold tlsPlainStepW
  cases session.send request with
  | none => exact .failW _ _
  | some prepared => exact .bind (.roundTrip _) fun _ => .orFailText _

theorem Joined.stepReply (session : Session) (counters : IntegrityCounters) (request : Request) :
    Joined config check (tlsStepReplyW (roundTripW tlsTraceWire) session counters request)
      (tlsStepReplyW traceRoundTrip session counters request) := by
  unfold tlsStepReplyW
  cases session.sendV2 counters request with
  | none => exact .failW _ _
  | some prepared => exact .bind (.roundTrip _) fun _ => .bind (.orFailText _) fun _ => .pure _

theorem Joined.openTls (session : Session) :
    Joined config check (openTlsSessionW (roundTripW tlsTraceWire) session)
      (openTlsSessionW traceRoundTrip session) := by
  unfold openTlsSessionW
  exact .bind (.plainStep _ _ _) fun _ => .bind (.orFailText _) fun _ => .bind (.plainStep _ _ _) fun _ =>
    .bind (.orFailText _) fun _ => .bind (.stepReply _ _ _) fun _ => .pure _

theorem Joined.legitimationSend (request : Request) (state : Session × IntegrityCounters) :
    Joined config check (legitimationSendW (roundTripW tlsTraceWire) request state)
      (legitimationSendW traceRoundTrip request state) := by
  unfold legitimationSendW
  exact .bind (.stepReply _ _ _) fun _ => .pure _

theorem Joined.stateBind {σ : Type} {x : StateT σ TlsTraceM α} {y : StateT σ TraceM α}
    {f : α → StateT σ TlsTraceM β} {g : α → StateT σ TraceM β}
    (first : ∀ s, Joined config check (x s) (y s)) (next : ∀ a s, Joined config check (f a s) (g a s)) (s : σ) :
    Joined config check ((x >>= f) s) ((y >>= g) s) :=
  .bind (first s) fun (a, s) => next a s

theorem Joined.legitimate (session : Session) (counters : IntegrityCounters) (serverSessionVersion : ByteArray)
    (password user : String) (state : LegitimationState) :
    Joined config check
      (legitimateTlsW (roundTripW tlsTraceWire) session counters serverSessionVersion password user state)
      (legitimateTlsW traceRoundTrip session counters serverSessionVersion password user state) := by
  have finish : ∀ (result : LegitimationState × Except LegitimationError (Option LegitimationMode))
      (s : Session × IntegrityCounters), Joined config check
        ((Pure.pure result : StateT (Session × IntegrityCounters) TlsTraceM _) s)
        ((Pure.pure result : StateT (Session × IntegrityCounters) TraceM _) s) := fun result s => .pure (result, s)
  unfold legitimateTlsW LeanS7CommPlus.legitimate StateT.run
  cases planLegitimation state.level password serverSessionVersion with
  | error message => exact finish _ _
  | ok plan =>
    cases plan with
    | none => exact finish _ _
    | some mode =>
      cases state.level with
      | none => exact finish _ _
      | some before =>
        refine .stateBind (.legitimationSend _) (fun reply s => ?_) _
        simp only
        cases decodeLegitimationChallenge reply.2 with
        | error error => exact finish _ _
        | ok challenge =>
          simp only
          cases legitimationResponse mode challenge password user state.omsSecret with
          | error message => exact finish _ _
          | ok response =>
            refine .stateBind (.legitimationSend _) (fun reply s => ?_) _
            cases legitimationVerdict reply.1 reply.2 with
            | wrongPassword value => exact finish _ _
            | refused reason => exact finish _ _
            | accepted =>
              refine .stateBind (.legitimationSend _) (fun reply s => ?_) _
              cases legitimationOutcome before (decodeProtectionLevel reply.2).toOption with
              | error error => exact finish _ _
              | ok done => exact finish _ _

end Joined

/-! ## What the client accepts comes from the pinned PLC -/

/-- `received` is a prefix of application records that were each sealed, in this session,
    by the holder of the key of one certificate `check` accepts (`received_authenticated`). -/
def FromAccepted (config : Config) (check : CertificateCheck) (received : ByteArray) : Prop :=
  ∃ certificate, check.accepts certificate = true ∧
    ∃ (deliveries : List (Delivery config)) (waiting : ByteArray),
      received ++ waiting = deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, DeliveredBy certificate delivery

theorem Carried.append_ne_empty {messages : List ByteArray} {read : ByteArray} (received : ByteArray)
    (h : Carried messages read) (some : messages ≠ []) : received ++ read ≠ .empty := by
  intro empty
  have size := congrArg ByteArray.size empty
  simp only [ByteArray.size_append, ByteArray.size_empty] at size
  exact h.ne_empty some (ByteArray.size_eq_zero_iff.mp (by omega))

section Pinned
variable {config : Config} {check : CertificateCheck}

/-- **A session that opens was opened by the pinned PLC.** From a new engine, `openW`
    succeeds only with messages that all came from the holder of the accepted certificate's
    key, and the opened session is what `openTlsSessionW` makes of those messages alone
    (`TlsSessionIO.openTls_ok` says what that is). -/
theorem open_from_pinned (noTicket : config.resumptionTicket = none) {session : Session} {opened : TlsOpened}
    {omsSecret : Option ByteArray} {t t' : TlsTrace} (new : EngineState.start config check = .ok t.engine)
    (h : openW tlsTraceWire session t = .ok (opened, omsSecret) t') :
    ∃ (messages : List ByteArray) (frames : Array ByteArray) (received : ByteArray),
      Carried messages received ∧ FromAccepted config check received ∧
      EngineRun config check t'.engine received ∧
      openTlsSessionW traceRoundTrip session ⟨#[], messages⟩ = .ok opened ⟨frames, []⟩ := by
  obtain ⟨_, t₁, shaken, h⟩ := run_bind_ok h
  have run₁ := handshake_ok (.start new) shaken
  rw [run_bind_of_ok _ (engine_run _ t₁)] at h
  split at h
  · obtain ⟨_, t₂, exported, h⟩ := run_bind_ok h
    cases exported
    obtain ⟨_, t₃, openedIt, h⟩ := run_bind_ok h
    cases h
    obtain ⟨messages, frames, read, carried, run, same⟩ := (Joined.openTls session).messages run₁ openedIt
    have replayed := same #[] []
    rw [List.append_nil, Array.empty_append] at replayed
    rw [ByteArray.empty_append] at run
    refine ⟨messages, frames, read, carried,
      received_authenticated noTicket run (carried.ne_empty ?_), run, replayed⟩
    rintro rfl
    obtain ⟨_, _, first, _⟩ := ClientIO.bind_ok (by unfold openTlsSessionW at replayed; exact replayed)
    obtain ⟨_, _, _, _, _, _, _, impossible⟩ := plainStep_ok first
    cases impossible
  · cases h

/-- **Every reply the client accepts comes from the pinned PLC.** At any time after the
    engine started, a request with an IntegrityId succeeds only with one message from the
    holder of the accepted certificate's key, and returns what `tlsKeyedReply` makes of it:
    a reply that answers the request. -/
theorem step_from_pinned (noTicket : config.resumptionTicket = none) {session next : Session}
    {counters counters' : IntegrityCounters} {request : Request} {function : UInt16} {payload received : ByteArray}
    {t t' : TlsTrace} (run : EngineRun config check t.engine received)
    (h : tlsStepReplyW (roundTripW tlsTraceWire) session counters request t =
      .ok (next, counters', function, payload) t') :
    ∃ frame header sent message passed,
      session.sendV2 counters request = some (frame, header, sent, counters') ∧
      tlsKeyedReply counters sent request header message = .ok (next, function, payload) ∧
      EngineRun config check t'.engine (received ++ (passed ++ message)) ∧
      FromAccepted config check (received ++ (passed ++ message)) := by
  obtain ⟨messages, frames, read, carried, run', same⟩ := (Joined.stepReply session counters request).messages run h
  have replayed := same #[] []
  obtain ⟨frame, header, sent, message, prepared, reply, -, inbox⟩ := stepReply_ok replayed
  simp only [List.append_nil] at inbox
  subst inbox
  cases carried with
  | cons passed _ size rest =>
    cases rest
    rw [ByteArray.append_empty] at run'
    refine ⟨frame, header, sent, message, passed, prepared, reply, run', received_authenticated noTicket run' ?_⟩
    have carried := Carried.cons passed message size .nil
    rw [ByteArray.append_empty] at carried
    exact carried.append_ne_empty received (by simp)

/-- **A legitimation is with the pinned PLC**: a run that ends, with or without success,
    used only messages from the holder of the accepted certificate's key (none when there
    was nothing to do), and its result is what `legitimate` makes of those messages. -/
theorem legitimate_from_pinned (noTicket : config.resumptionTicket = none) {session : Session}
    {counters : IntegrityCounters} {serverSessionVersion received : ByteArray} {password user : String}
    {state : LegitimationState}
    {result : (LegitimationState × Except LegitimationError (Option LegitimationMode)) × Session × IntegrityCounters}
    {t t' : TlsTrace} (run : EngineRun config check t.engine received)
    (h : legitimateTlsW (roundTripW tlsTraceWire) session counters serverSessionVersion password user state t =
      .ok result t') :
    ∃ (messages : List ByteArray) (frames : Array ByteArray) (read : ByteArray), Carried messages read ∧
      EngineRun config check t'.engine (received ++ read) ∧
      (messages ≠ [] → FromAccepted config check (received ++ read)) ∧
      legitimateTlsW traceRoundTrip session counters serverSessionVersion password user state ⟨#[], messages⟩ =
        .ok result ⟨frames, []⟩ := by
  obtain ⟨messages, frames, read, carried, run', same⟩ :=
    (Joined.legitimate session counters serverSessionVersion password user state).messages run h
  have replayed := same #[] []
  rw [List.append_nil, Array.empty_append] at replayed
  exact ⟨messages, frames, read, carried, run',
    fun some => received_authenticated noTicket run' (carried.append_ne_empty received some), replayed⟩

end Pinned

/-- `FromAccepted` for a pin: the certificate's SHA-256 is the pinned fingerprint. -/
theorem FromAccepted.pinned {config : Config} {fingerprint received : ByteArray}
    (h : FromAccepted config (.pin fingerprint) received) :
    ∃ certificate, Sha256.hash certificate.encoded = fingerprint ∧
      ∃ (deliveries : List (Delivery config)) (waiting : ByteArray),
        received ++ waiting = deliveryBytes deliveries ∧
        ∀ delivery ∈ deliveries, DeliveredBy certificate delivery := by
  obtain ⟨certificate, accepts, rest⟩ := h
  exact ⟨certificate, by simpa [CertificateCheck.accepts] using accepts, rest⟩

/-! ## Nothing is sent to a peer that is not accepted -/

/-- `x` fails at `t` and leaves it as it was, so it sent nothing. -/
def Refused (x : TlsTraceM α) (t : TlsTrace) : Prop := ∃ error, x t = .error error t

theorem Refused.bind {x : TlsTraceM α} {t : TlsTrace} (h : Refused x t) (f : α → TlsTraceM β) :
    Refused (x >>= f) t := h.imp fun _ failed => run_bind_of_error f failed

/-- While the certificate is not accepted, a request with an IntegrityId sends nothing. -/
theorem step_refused {t : TlsTrace} (h : t.engine.accepted = false) (session : Session)
    (counters : IntegrityCounters) (request : Request) :
    Refused (tlsStepReplyW (roundTripW tlsTraceWire) session counters request) t := by
  unfold tlsStepReplyW
  cases session.sendV2 counters request with
  | none => exact ⟨_, rfl⟩
  | some prepared => exact Refused.bind (roundTrip_refused _ h) _

/-- While the certificate is not accepted, a legitimation sends nothing: neither a request
    nor anything made of the password. -/
theorem legitimate_refused {t : TlsTrace} (h : t.engine.accepted = false) (session : Session)
    (counters : IntegrityCounters) (serverSessionVersion : ByteArray) (password user : String)
    (state : LegitimationState) :
    tlsAfter (legitimateTlsW (roundTripW tlsTraceWire) session counters serverSessionVersion password user state t)
      = t := by
  unfold legitimateTlsW LeanS7CommPlus.legitimate StateT.run
  cases planLegitimation state.level password serverSessionVersion with
  | error message => rfl
  | ok plan =>
    cases plan with
    | none => rfl
    | some mode =>
      cases state.level with
      | none => rfl
      | some before =>
        have refused : Refused (legitimationSendW (roundTripW tlsTraceWire)
            (.getVarSubstreamed AttributeId.serverSessionRequest) (session, counters)) t :=
          (step_refused h session counters _).bind _
        obtain ⟨error, failed⟩ := refused.bind _
        exact congrArg tlsAfter failed

/-- When the handshake ends with a certificate that is not accepted, opening the session
    fails there: it sends no request. -/
theorem open_refused {session : Session} {t t₁ : TlsTrace}
    (shaken : runHandshakeW tlsTraceWire maxHandshakeRounds t = .ok () t₁) (h : t₁.engine.accepted = false) :
    ∃ error, openW tlsTraceWire session t = .error error t₁ := by
  unfold openW
  rw [run_bind_of_ok _ shaken, run_bind_of_ok _ (engine_run _ t₁), h]
  exact ⟨_, rfl⟩

/-! The build fails if these come to depend on another axiom (`sorryAx`, a compiler axiom). -/

/-- info: 'LeanS7CommPlus.Tls.open_from_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_from_pinned
/-- info: 'LeanS7CommPlus.Tls.step_from_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_from_pinned
/-- info: 'LeanS7CommPlus.Tls.legitimate_from_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legitimate_from_pinned
/-- info: 'LeanS7CommPlus.Tls.legitimate_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legitimate_refused

end LeanS7CommPlus.Tls
