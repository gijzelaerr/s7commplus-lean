import LeanS7CommPlus.Client

/-!
# What the client's request path does on the wire

`Client.exchange` runs `Client.exchangeW` on the client's socket. Here the same code runs
on a recorded trace (`TraceM`): the frames sent so far, and the ISO data units the
controller will deliver. The theorems hold for every inbox, so for every reply a
controller or an attacker can send:

* `ClientIO.exchange_sends` — an exchange sends exactly the frame `Client.prepare` makes
  (the frame `Session.send` or `Session.sendKeyed` encodes) once, whether it then succeeds
  or fails; a request the session's phase does not allow sends nothing.
* `ClientIO.exchange_ok` — when an exchange succeeds, its reply header and payload are
  what `Client.acceptReply` makes of one received frame, which `sortIncoming` classified as
  the reply to the request's sequence number (so a stale reply or a notification is never
  taken for it) and which holds no SystemEvent at its start.
* `ClientIO.step_sends`, `ClientIO.step_ok` — a step (`Client.stepW`, which every
  operation of the client runs per request) sends the same, and a successful one moved the
  session by `Session.receive`, so only with a reply that answers the request.
* `ClientIO.sendOnly_sends` — a credit update sends the prepared frame once, or nothing.
* `ClientIO.renewal_sends`, `ClientIO.renewal_ok`, `ClientIO.acceptRenewal_ok` — a key
  renewal sends the RenewSessionKey request sealed under the current keys once, and switches
  to the new key only after the reply opened under the old key, answered the request and
  was accepted (`Keyed.finishRenewal`).
* `ClientIO.silent_awaitNotification` — waiting for a notification sends nothing.
* `ClientIO.openPlain_ok` — opening a plain session sends exactly the CreateObject and
  SetupSession requests, and succeeds only on accepted replies.
* `ClientIO.receiveMessage_complete` — a received message is complete (`fragmentsComplete`).

What is not covered: `Transport.sendData` and `Transport.receiveData` themselves (the
sockets), and the IO operations that do not go through `Client.exchange`.
-/

namespace LeanS7CommPlus
namespace ClientIO

open LeanS7

/-- The frames sent so far, and the data units still to be received. -/
structure Trace where
  sent : Array ByteArray
  inbox : List ByteArray

/-- The request path run on a trace. -/
abbrev TraceM := EStateM IO.Error Trace

/-- A wire on a trace: sending records the frame, receiving takes the next unit of the
    inbox (and fails like a closed socket when there is none). -/
def traceWire : Wire TraceM where
  send frame := modify fun t => { t with sent := t.sent.push frame }
  receiveUnit := fun t =>
    match t.inbox with
    | [] => .error (IO.userError "connection closed") t
    | unit :: rest => .ok unit { t with inbox := rest }

/-- The trace after a run, whether it succeeded or failed. -/
def after : EStateM.Result IO.Error Trace α → Trace
  | .ok _ t => t
  | .error _ t => t

/-- A computation that sends nothing. -/
def Silent (x : TraceM α) : Prop := ∀ t, (after (x t)).sent = t.sent

theorem silent_pure (a : α) : Silent (pure a : TraceM α) := fun _ => rfl

theorem silent_throw (e : IO.Error) : Silent (throw e : TraceM α) := fun _ => rfl

theorem silent_failW (message : String) : Silent (failW message : TraceM α) := fun _ => rfl

theorem silent_bind {x : TraceM α} {f : α → TraceM β} (hx : Silent x) (hf : ∀ a, Silent (f a)) :
    Silent (x >>= f) := by
  intro t
  show (after (EStateM.bind x f t)).sent = t.sent
  unfold EStateM.bind
  have := hx t
  cases h : x t with
  | ok a t' => simp only [h, after] at this ⊢; exact (hf a t').trans this
  | error e t' => simp only [h, after] at this ⊢; exact this

theorem silent_receiveUnit : Silent traceWire.receiveUnit := by
  intro t
  show (after (match t.inbox with
    | [] => .error (IO.userError "connection closed") t
    | unit :: rest => .ok unit { t with inbox := rest })).sent = t.sent
  cases t.inbox <;> rfl

theorem silent_receiveMore (units : Nat) (buffer : ByteArray) (fuel : Nat) :
    Silent (receiveMoreW traceWire units buffer fuel) := by
  induction fuel generalizing units buffer with
  | zero => simp only [receiveMoreW]; split <;> first | exact silent_pure _ | exact silent_failW _
  | succ fuel ih =>
    simp only [receiveMoreW]
    split
    · exact silent_pure _
    · split
      · exact silent_failW _
      · exact silent_bind silent_receiveUnit fun _ => ih _ _

theorem silent_receiveMessage (start : ByteArray) : Silent (receiveMessageW traceWire start) := by
  unfold receiveMessageW
  refine silent_bind ?_ fun _ => silent_receiveMore _ _ _
  split
  · exact silent_receiveUnit
  · exact silent_pure _

theorem silent_skipSystemEvents (frame : ByteArray) (fuel : Nat) :
    Silent (skipSystemEventsW traceWire frame fuel) := by
  induction fuel generalizing frame with
  | zero => simp only [skipSystemEventsW]; split <;> first | exact silent_pure _ | exact silent_failW _
  | succ fuel ih =>
    simp only [skipSystemEventsW]
    split
    · exact silent_pure _
    · split
      · exact silent_bind (silent_receiveMessage _) fun _ => ih _
      · exact silent_failW _

theorem silent_receiveReply : Silent (receiveReplyW traceWire) :=
  silent_bind (silent_receiveMessage _) fun _ => silent_skipSystemEvents _ _

theorem silent_sortReplies (keyed : Option Keyed) (expected : UInt16) (queue : Array ByteArray)
    (stale fuel : Nat) : Silent (sortRepliesW traceWire keyed expected queue stale fuel) := by
  induction fuel generalizing queue stale with
  | zero => exact silent_failW _
  | succ fuel ih =>
    simp only [sortRepliesW]
    refine silent_bind silent_receiveReply fun frame => ?_
    split
    · exact silent_failW _
    · exact silent_pure _
    · exact ih _ _
    · split
      · exact silent_failW _
      · exact ih _ _

theorem silent_orFailText (result : Except String α) : Silent (orFailTextW result : TraceM α) := by
  unfold orFailTextW; split
  · exact silent_pure _
  · exact silent_failW _

/-- An exchange sends exactly the frame `Client.prepare` makes, once, whatever the
    controller answers; a request the session's phase does not allow sends nothing. -/
theorem exchange_sends (client : Client) (request : Request) (t : Trace) :
    (after (client.exchangeW traceWire request t)).sent =
      match client.prepare request with
      | some (frame, _) => t.sent.push frame
      | none => t.sent := by
  unfold Client.exchangeW
  cases h : client.prepare request with
  | none => rfl
  | some prepared =>
    obtain ⟨frame, header, sent, keyed⟩ := prepared
    show (after (EStateM.bind (traceWire.send frame) _ t)).sent = t.sent.push frame
    simp only [EStateM.bind, traceWire, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact silent_bind (silent_sortReplies _ _ _ _ _) (fun _ =>
      silent_bind (silent_orFailText _) fun _ => silent_pure _) _

/-! ## What a successful run returns -/

theorem bind_ok {x : TraceM α} {f : α → TraceM β} {t t' : Trace} {b : β}
    (h : (x >>= f) t = .ok b t') : ∃ a t₁, x t = .ok a t₁ ∧ f a t₁ = .ok b t' := by
  change EStateM.bind x f t = _ at h
  unfold EStateM.bind at h
  cases hx : x t with
  | ok a t₁ => rw [hx] at h; exact ⟨a, t₁, rfl, h⟩
  | error e t₁ => rw [hx] at h; cases h

theorem failW_not_ok {message : String} {t t' : Trace} {b : α} :
    (failW message : TraceM α) t ≠ .ok b t' := fun h => by cases h

theorem pure_ok {a b : α} {t t' : Trace} (h : (pure a : TraceM α) t = .ok b t') : a = b ∧ t = t' := by
  cases h; exact ⟨rfl, rfl⟩

/-- A received message is complete. -/
theorem receiveMore_complete {units : Nat} {buffer : ByteArray} {fuel : Nat} {t t' : Trace} {message : ByteArray}
    (h : receiveMoreW traceWire units buffer fuel t = .ok message t') : fragmentsComplete message = true := by
  induction fuel generalizing units buffer t with
  | zero =>
    simp only [receiveMoreW] at h
    split at h
    · obtain ⟨rfl, -⟩ := pure_ok h; assumption
    · exact absurd h failW_not_ok
  | succ fuel ih =>
    simp only [receiveMoreW] at h
    split at h
    · obtain ⟨rfl, -⟩ := pure_ok h; assumption
    · split at h
      · exact absurd h failW_not_ok
      · obtain ⟨_, _, -, h⟩ := bind_ok h; exact ih h

theorem receiveMessage_complete {start : ByteArray} {t t' : Trace} {message : ByteArray}
    (h : receiveMessageW traceWire start t = .ok message t') : fragmentsComplete message = true := by
  unfold receiveMessageW at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  exact receiveMore_complete h

/-- A reply never starts with a SystemEvent. -/
theorem skipSystemEvents_none {frame : ByteArray} {fuel : Nat} {t t' : Trace} {reply : ByteArray}
    (h : skipSystemEventsW traceWire frame fuel t = .ok reply t') : systemEventPayload? reply = none := by
  induction fuel generalizing frame t with
  | zero =>
    simp only [skipSystemEventsW] at h
    split at h
    · exact absurd h failW_not_ok
    · obtain ⟨rfl, -⟩ := pure_ok h
      cases hp : systemEventPayload? frame with
      | none => rfl
      | some _ => simp [hp] at *
  | succ fuel ih =>
    simp only [skipSystemEventsW] at h
    cases hp : systemEventPayload? frame with
    | none => rw [hp] at h; obtain ⟨rfl, -⟩ := pure_ok h; exact hp
    | some payload =>
      rw [hp] at h
      by_cases hs : systemEventSkippable payload = true
      · dsimp only at h; rw [if_pos hs] at h; obtain ⟨_, _, -, h⟩ := bind_ok h; exact ih h
      · dsimp only at h; rw [if_neg hs] at h; exact absurd h failW_not_ok

theorem receiveReply_none {t t' : Trace} {reply : ByteArray}
    (h : receiveReplyW traceWire t = .ok reply t') : systemEventPayload? reply = none := by
  unfold receiveReplyW at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  exact skipSystemEvents_none h

/-- The frame `receiveSortedW` returns is the reply to `expected`. -/
theorem sortReplies_reply {keyed : Option Keyed} {expected : UInt16} {queue : Array ByteArray}
    {stale fuel : Nat} {t t' : Trace} {frame : ByteArray} {queued : Array ByteArray}
    (h : sortRepliesW traceWire keyed expected queue stale fuel t = .ok (frame, queued) t') :
    sortIncoming keyed expected frame = .ok .reply ∧ systemEventPayload? frame = none := by
  induction fuel generalizing queue stale t with
  | zero => exact absurd h failW_not_ok
  | succ fuel ih =>
    simp only [sortRepliesW] at h
    obtain ⟨received, t₁, hr, h⟩ := bind_ok h
    cases hs : sortIncoming keyed expected received with
    | error message => rw [hs] at h; exact absurd h failW_not_ok
    | ok incoming =>
      rw [hs] at h
      cases incoming with
      | reply =>
        obtain ⟨he, -⟩ := pure_ok h
        cases he
        exact ⟨hs, receiveReply_none hr⟩
      | notification message => exact ih h
      | stale =>
        by_cases hm : stale + 1 > maxStaleReplies
        · rw [if_pos hm] at h; exact absurd h failW_not_ok
        · rw [if_neg hm] at h; exact ih h

theorem receiveSorted_reply {keyed : Option Keyed} {expected : UInt16} {queue : Array ByteArray}
    {t t' : Trace} {frame : ByteArray} {queued : Array ByteArray}
    (h : receiveSortedW traceWire keyed expected queue t = .ok (frame, queued) t') :
    sortIncoming keyed expected frame = .ok .reply ∧ systemEventPayload? frame = none :=
  sortReplies_reply h

/-- When an exchange succeeds, its reply header and payload are what `Client.acceptReply`
    makes of one received frame that `sortIncoming` classified as the reply to the
    request's sequence number, with the keys `Client.prepare` gave. -/
theorem exchange_ok {client : Client} {request : Request} {t t' : Trace}
    {reply : ResponseHeader} {payload : ByteArray} {header : RequestHeader} {sent : Session}
    {keyed : Option Keyed} {notifications : Array ByteArray}
    (h : client.exchangeW traceWire request t = .ok (reply, payload, header, sent, keyed, notifications) t') :
    ∃ frame replyFrame,
      client.prepare request = some (frame, header, sent, keyed) ∧
      sortIncoming keyed header.sequence replyFrame = .ok .reply ∧
      systemEventPayload? replyFrame = none ∧
      client.acceptReply request header replyFrame = .ok (reply, payload) := by
  unfold Client.exchangeW at h
  cases hp : client.prepare request with
  | none => rw [hp] at h; exact absurd h failW_not_ok
  | some prepared =>
    obtain ⟨frame, header', sent', keyed'⟩ := prepared
    rw [hp] at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨⟨replyFrame, queued⟩, _, hs, h⟩ := bind_ok h
    obtain ⟨⟨reply', payload'⟩, _, ha, h⟩ := bind_ok h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    obtain ⟨hsort, hnone⟩ := receiveSorted_reply hs
    refine ⟨frame, replyFrame, rfl, hsort, hnone, ?_⟩
    unfold orFailTextW at ha
    cases hv : client.acceptReply request header replyFrame with
    | ok value => rw [hv] at ha; obtain ⟨rfl, -⟩ := pure_ok ha; rfl
    | error message => rw [hv] at ha; exact absurd ha failW_not_ok

/-! ## A step through the session state machine -/


/-- A step sends what its exchange sends: the prepared frame once, or nothing. -/
theorem step_sends (client : Client) (request : Request) (sessionId : ByteArray → Option UInt32) (t : Trace) :
    (after (client.stepW traceWire request sessionId t)).sent =
      match client.prepare request with
      | some (frame, _) => t.sent.push frame
      | none => t.sent := by
  show (after (EStateM.bind (client.exchangeW traceWire request) _ t)).sent = _
  unfold EStateM.bind
  have h := exchange_sends client request t
  cases hx : client.exchangeW traceWire request t with
  | error e t' => simp only [hx, after] at h ⊢; exact h
  | ok result t' =>
    simp only [hx, after] at h ⊢
    rw [← h]
    obtain ⟨reply, payload, header, sent, keyed, notifications⟩ := result
    dsimp only
    cases sent.receive request header reply (sessionId payload) <;> rfl

/-- A successful step moved the session by `Session.receive`: the reply answered the
    request, and the keys and queued notifications are the exchange's. -/
theorem step_ok {client next : Client} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') :
    ∃ frame replyFrame reply header sent,
      client.prepare request = some (frame, header, sent, next.keyed) ∧
      sortIncoming next.keyed header.sequence replyFrame = .ok .reply ∧
      client.acceptReply request header replyFrame = .ok (reply, payload) ∧
      sent.receive request header reply (sessionId payload) = some next.session := by
  unfold Client.stepW at h
  obtain ⟨⟨reply, payload', header, sent, keyed, notifications⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨frame, replyFrame, hp, hs, -, ha⟩ := exchange_ok hx
  dsimp only at h
  cases hr : sent.receive request header reply (sessionId payload') with
  | none => rw [hr] at h; exact absurd h failW_not_ok
  | some session =>
    rw [hr] at h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    exact ⟨frame, replyFrame, reply, header, sent, hp, hs, ha, hr⟩

/-- A successful step moved the IntegrityId counters of a session inside TLS past its request. -/
theorem step_tls {client next : Client} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') :
    next.tls = client.tlsAfter request := by
  unfold Client.stepW at h
  obtain ⟨⟨reply, payload', header, sent, keyed, notifications⟩, t₁, hx, h⟩ := bind_ok h
  dsimp only at h
  cases hr : sent.receive request header reply (sessionId payload') with
  | none => rw [hr] at h; exact absurd h failW_not_ok
  | some session =>
    rw [hr] at h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    rfl

/-- What a session inside TLS sends for a request, and accepts as its reply: the V2 frame with
    the IntegrityId its own counter holds, answered by a reply that carries the id the request
    expects (`tlsReplyIntegrityId`, for reads). -/
theorem step_tls_ok {client next : Client} {counters : IntegrityCounters} {request : Request}
    {sessionId : ByteArray → Option UInt32} {t t' : Trace} {payload : ByteArray}
    (hkeyed : client.keyed = none) (htls : client.tls = some counters)
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') :
    ∃ frame header sent after reply,
      client.session.sendV2 counters request = some (frame, header, sent, after) ∧ next.tls = some after ∧
      checkReplyTo request (tlsReplyIntegrityId request (counters.next request.function).1 header.sequence)
        reply payload = .ok () ∧
      sent.receive request header reply (sessionId payload) = some next.session := by
  obtain ⟨frame, replyFrame, reply, header, sent, hp, -, ha, hr⟩ := step_ok h
  have ht := step_tls h
  unfold Client.prepare at hp
  simp only [hkeyed, htls, Option.map_eq_some_iff] at hp
  obtain ⟨⟨frame', header', sent', after⟩, hs, he⟩ := hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, -⟩ := he
  refine ⟨_, _, _, after, reply, hs, ?_, ?_, hr⟩
  · rw [ht, Client.tlsAfter, htls]
    exact congrArg some (Session.sendV2_spec _ _ _ _ _ _ _ hs).2.2.2.1.symm
  · unfold Client.acceptReply at ha
    simp only [hkeyed, htls, bind, Except.bind, pure, Except.pure] at ha
    split at ha
    · cases ha
    · split at ha
      · cases ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rename_i hc
            cases ha
            exact hc

/-- A request without an answer sends the prepared frame once, or nothing. -/
theorem sendOnly_sends (client : Client) (request : Request) (refusal : String) (t : Trace) :
    (after (client.sendOnlyW traceWire request refusal t)).sent =
      match client.prepare request with
      | some (frame, _) => t.sent.push frame
      | none => t.sent := by
  unfold Client.sendOnlyW
  cases h : client.prepare request with
  | none => rfl
  | some prepared =>
    obtain ⟨frame, header, sent, keyed⟩ := prepared
    rfl

/-! ## Key renewal and waiting for notifications -/

/-- Waiting for a notification sends nothing. -/
theorem silent_awaitNotification (client : Client) : Silent (client.awaitNotificationW traceWire) := by
  unfold Client.awaitNotificationW
  refine silent_bind silent_receiveReply fun frame => ?_
  cases sortIncoming client.keyed client.session.sequence frame with
  | error message => exact silent_failW _
  | ok incoming => cases incoming <;> exact silent_pure _

/-- A renewal sends the RenewSessionKey request sealed under the current keys once
    (`Session.sendKeyed`), whatever the controller answers, or nothing outside a SessionKey
    session or a phase that allows it. -/
theorem renewal_sends (client : Client) (family : KeyFamily) (newKey : ByteArray) (request : Request) (t : Trace) :
    (after (client.sendRenewalW traceWire family newKey request t)).sent =
      match client.keyed with
      | some before =>
        match client.session.sendKeyed before request with
        | some (frame, _) => t.sent.push frame
        | none => t.sent
      | none => t.sent := by
  unfold Client.sendRenewalW
  cases hk : client.keyed with
  | none => rfl
  | some before =>
    dsimp only
    cases hs : client.session.sendKeyed before request with
    | none => rfl
    | some prepared =>
      obtain ⟨frame, header, sent, keyed⟩ := prepared
      dsimp only
      show (after (EStateM.bind (traceWire.send frame) _ t)).sent = t.sent.push frame
      simp only [EStateM.bind, traceWire, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
      exact silent_bind silent_receiveReply (fun _ => silent_pure _) _

/-- A renewal the controller accepted switched the session key to `newKey`: the reply
    opened under the old key, answered the request, and passed `Keyed.finishRenewal`. -/
theorem acceptRenewal_ok {client next : Client} {family : KeyFamily} {newKey : ByteArray} {before keyed : Keyed}
    {sent : Session} {request : Request} {header : RequestHeader} {replyFrame : ByteArray}
    (h : client.acceptRenewal family newKey before keyed sent request header replyFrame = .ok next) :
    ∃ reply payload renewed,
      client.openReplyTo before request header.sequence replyFrame = .ok (reply, payload) ∧
      sent.receive request header reply none = some next.session ∧
      keyed.finishRenewal newKey replyFrame (responseIntegrity client.peer family FunctionCode.setVariable) =
        some renewed ∧
      next.keyed = some renewed ∧ renewed.sessionKey = newKey := by
  unfold Client.acceptRenewal at h
  cases ho : client.openReplyTo before request header.sequence replyFrame with
  | error message => rw [ho] at h; cases h
  | ok result =>
    obtain ⟨reply, payload⟩ := result
    rw [ho] at h
    dsimp only at h
    cases hr : sent.receive request header reply none with
    | none => rw [hr] at h; cases h
    | some session =>
      cases hf : keyed.finishRenewal newKey replyFrame (responseIntegrity client.peer family FunctionCode.setVariable) with
      | none => rw [hr, hf] at h; cases h
      | some renewed =>
        rw [hr, hf] at h
        cases h
        refine ⟨reply, payload, renewed, rfl, hr, rfl, rfl, ?_⟩
        unfold Keyed.finishRenewal at hf
        split at hf
        · cases hf
        · split at hf
          · cases hf; rfl
          · cases hf

/-- A renewal that returns a renewed client sent the sealed request, and the client it
    returns is `Client.acceptRenewal`'s for a received reply. -/
theorem renewal_ok {client next : Client} {family : KeyFamily} {newKey : ByteArray} {request : Request}
    {t t' : Trace} (h : client.sendRenewalW traceWire family newKey request t = .ok (.ok next) t') :
    ∃ before frame header sent keyed replyFrame,
      client.keyed = some before ∧
      client.session.sendKeyed before request = some (frame, header, sent, keyed) ∧
      client.acceptRenewal family newKey before keyed sent request header replyFrame = .ok next := by
  unfold Client.sendRenewalW at h
  cases hk : client.keyed with
  | none => rw [hk] at h; exact absurd h failW_not_ok
  | some before =>
    rw [hk] at h
    dsimp only at h
    cases hs : client.session.sendKeyed before request with
    | none => rw [hs] at h; exact absurd h failW_not_ok
    | some prepared =>
      obtain ⟨frame, header, sent, keyed⟩ := prepared
      rw [hs] at h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨replyFrame, _, -, h⟩ := bind_ok h
      obtain ⟨he, -⟩ := pure_ok h
      exact ⟨before, frame, header, sent, keyed, replyFrame, rfl, hs, he⟩

/-! ## Opening a plain session -/

theorem silent_ok {x : TraceM α} (hx : Silent x) {t t' : Trace} {a : α} (h : x t = .ok a t') : t'.sent = t.sent := by
  have := hx t; rw [h] at this; exact this

/-- A successful step appended exactly its prepared frame to what was sent. -/
theorem step_ok_sent {client next : Client} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') :
    ∃ frame rest, client.prepare request = some (frame, rest) ∧ t'.sent = t.sent.push frame := by
  obtain ⟨frame, _, _, header, sent, hp, -⟩ := step_ok h
  have hs := step_sends client request sessionId t
  rw [h, hp] at hs
  exact ⟨frame, _, hp, hs⟩

/-- Opening a plain session sends exactly two frames: the CreateObject request the client
    prepares on the fresh connection, then the SetupSession request with the
    ServerSessionVersion of an accepted CreateObject reply, prepared on the session that
    reply opened; and it succeeds only when the SetupSession reply is accepted. -/
theorem openPlain_ok {client next : Client} {t t' : Trace}
    (h : client.openPlainW traceWire t = .ok next t') :
    ∃ (created : Client) (payload : ByteArray) (reply : CreateObjectReply) (setupReply createFrame setupFrame : ByteArray)
      (rest₁ rest₂ : RequestHeader × Session × Option Keyed),
      client.prepare .createObject = some (createFrame, rest₁) ∧
      acceptCreateObject payload = .ok reply ∧
      created.prepare (.setupSession reply.serverSessionVersion) = some (setupFrame, rest₂) ∧
      setupReplyAccepted setupReply = .ok () ∧
      t'.sent = (t.sent.push createFrame).push setupFrame := by
  unfold Client.openPlainW Client.createW at h
  obtain ⟨⟨created₀, reply⟩, t₁, hc, h⟩ := bind_ok h
  obtain ⟨⟨stepped, payload⟩, t₀, hs₀, hc⟩ := bind_ok hc
  obtain ⟨reply', t₀', hr, hc⟩ := bind_ok hc
  obtain ⟨he, ht₀⟩ := pure_ok hc
  have hreply : reply' = reply := congrArg Prod.snd he
  obtain ⟨⟨created, setupReply⟩, t₂, hs₁, h⟩ := bind_ok h
  obtain ⟨_, t₃, ha, h⟩ := bind_ok h
  obtain ⟨-, ht₃⟩ := pure_ok h
  cases ht₃
  obtain ⟨createFrame, rest₁, hp₁, hsent₁⟩ := step_ok_sent hs₀
  obtain ⟨setupFrame, rest₂, hp₂, hsent₂⟩ := step_ok_sent hs₁
  have hr' : acceptCreateObject payload = .ok reply' := by
    unfold orFailTextW at hr
    cases hv : acceptCreateObject payload with
    | ok value => rw [hv] at hr; obtain ⟨rfl, -⟩ := pure_ok hr; rfl
    | error message => rw [hv] at hr; exact absurd hr failW_not_ok
  have hrt : t₀'.sent = t₀.sent := silent_ok (silent_orFailText _) hr
  have ha' : setupReplyAccepted setupReply = .ok () := by
    unfold orFailTextW at ha
    cases hv : setupReplyAccepted setupReply with
    | ok value => rfl
    | error message => rw [hv] at ha; exact absurd ha failW_not_ok
  have hat : t'.sent = t₂.sent := silent_ok (silent_orFailText _) ha
  rw [hreply] at hr'
  refine ⟨created₀, payload, reply, setupReply, createFrame, setupFrame,
    rest₁, rest₂, hp₁, hr', hp₂, ha', ?_⟩
  rw [hat, hsent₂, ← ht₀, hrt, hsent₁]

end ClientIO
end LeanS7CommPlus
