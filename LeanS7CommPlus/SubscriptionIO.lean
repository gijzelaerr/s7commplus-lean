import LeanS7CommPlus.MultiIO

/-!
# Subscriptions, alarms and operating-state changes on the wire

The plain client's subscription and alarm operations and the operating-state change are
written over any `Wire` (or, for the operating state, on `SessionOps` with any `Clock`);
the IO versions run them on the client's socket and the system clock. Here they run on a
recorded trace, for every reply and notification a controller or an attacker can send:

* `SubscriptionIO.trySubscribe_ok` — a subscription the client refuses itself
  (`Client.subscriptionRequest`) sends nothing; otherwise the subscription's CreateObject
  is the only request, and the result is what `Client.acceptSubscription` makes of its
  reply, which registers the subscription only under the object id that reply gives.
* `SubscriptionIO.unsubscribe_ok`, `SubscriptionIO.subscribeAlarms_ok`,
  `SubscriptionIO.unsubscribeAlarms_ok`, `SubscriptionIO.readAlarms_ok` — one request
  each; a subscription is forgotten only after a DeleteObject reply with return value 0.
* `SubscriptionIO.receiveNotification_sends`, `SubscriptionIO.receiveAlarmNotification_sends`
  — waiting for a notification, whatever arrives and however it ends, sends nothing but
  credit updates, at most one per round.
* `SubscriptionIO.resubscribe_sends` — re-creating the remembered subscriptions, however
  it ends, sends nothing but subscription CreateObjects, at most one per remembered
  subscription.
* `SubscriptionIO.setOperatingState_ok` — an operating-state change that succeeds sent the
  state read (when it waits), the one operating-state request, with a return value of 0,
  and then nothing but reads of the CPU's state.
-/

namespace LeanS7CommPlus
namespace SubscriptionIO

open LeanS7 ClientIO OperationsIO SessionKeyIO MultiIO

/-! ## What a run sends, however it ends -/

/-- Every run of `x`, whether it succeeds or fails, sends at most `bound` frames, each the
    frame `Client.prepare` makes of a request satisfying `allowed`. -/
def SendsOnly (allowed : Request → Prop) (bound : Nat) (x : TraceM α) : Prop :=
  ∀ t, ∃ requests frames, (after (x t)).sent = t.sent ++ frames.toArray ∧ FramesOf requests frames ∧
    (∀ r ∈ requests, allowed r) ∧ requests.length ≤ bound

theorem SendsOnly.of_silent {allowed : Request → Prop} {bound : Nat} {x : TraceM α} (h : Silent x) :
    SendsOnly allowed bound x :=
  fun t => ⟨[], [], by simp [h t], .nil, by simp, by simp⟩

theorem SendsOnly.mono {allowed : Request → Prop} {b₁ b₂ : Nat} {x : TraceM α}
    (h : SendsOnly allowed b₁ x) (hb : b₁ ≤ b₂) : SendsOnly allowed b₂ x := fun t => by
  obtain ⟨r, f, e, a, p, l⟩ := h t
  exact ⟨r, f, e, a, p, by omega⟩

theorem SendsOnly.bind {allowed : Request → Prop} {b₁ b₂ : Nat} {x : TraceM α} {f : α → TraceM β}
    (hx : SendsOnly allowed b₁ x) (hf : ∀ a, SendsOnly allowed b₂ (f a)) :
    SendsOnly allowed (b₁ + b₂) (x >>= f) := by
  intro t
  show ∃ requests frames, (after (EStateM.bind x f t)).sent = _ ∧ _
  unfold EStateM.bind
  obtain ⟨r₁, f₁, e₁, a₁, p₁, l₁⟩ := hx t
  cases h : x t with
  | error e t₁ =>
    rw [h] at e₁
    exact ⟨r₁, f₁, e₁, a₁, p₁, by omega⟩
  | ok a t₁ =>
    rw [h] at e₁
    obtain ⟨r₂, f₂, e₂, a₂, p₂, l₂⟩ := hf a t₁
    refine ⟨r₁ ++ r₂, f₁ ++ f₂, ?_, a₁.append a₂, ?_, by simp; omega⟩
    · simp only [after] at e₁; rw [e₂, e₁]; simp [Array.append_assoc]
    · intro r hr; rcases List.mem_append.mp hr with hr | hr
      · exact p₁ r hr
      · exact p₂ r hr

theorem SendsOnly.pure {allowed : Request → Prop} {bound : Nat} (a : α) :
    SendsOnly allowed bound (Pure.pure a : TraceM α) := .of_silent (silent_pure a)

theorem SendsOnly.failW {allowed : Request → Prop} {bound : Nat} (message : String) :
    SendsOnly allowed bound (failW message : TraceM α) := .of_silent (silent_failW message)

theorem SendsOnly.orFailText {allowed : Request → Prop} {bound : Nat} (result : Except String α) :
    SendsOnly allowed bound (orFailTextW result : TraceM α) := .of_silent (silent_orFailText result)

theorem SendsOnly.tryCatch {allowed : Request → Prop} {bound : Nat} {x : TraceM α}
    {handler : IO.Error → TraceM α} (hx : SendsOnly allowed bound x) (hh : ∀ e, Silent (handler e)) :
    SendsOnly allowed bound (tryCatchThe IO.Error x handler) := by
  intro t
  show ∃ requests frames, (after (EStateM.tryCatch x handler t)).sent = _ ∧ _
  unfold EStateM.tryCatch
  obtain ⟨r, f, e, a, p, l⟩ := hx t
  cases h : x t with
  | ok v t₁ => rw [h] at e; exact ⟨r, f, e, a, p, l⟩
  | error err t₁ =>
    rw [h] at e
    refine ⟨r, f, ?_, a, p, l⟩
    simp only [EStateM.Backtrackable.restore, EStateM.dummyRestore]
    rw [hh err t₁]; exact e

/-- A step sends its request, or nothing. -/
theorem SendsOnly.step (client : Client) (request : Request) (sessionId : ByteArray → Option UInt32)
    {allowed : Request → Prop} (ha : allowed request) :
    SendsOnly allowed 1 (client.stepW traceWire request sessionId) := by
  intro t
  rw [step_sends]
  cases hp : client.prepare request with
  | none => exact ⟨[], [], by simp, .nil, by simp, by simp⟩
  | some prepared =>
    obtain ⟨frame, rest⟩ := prepared
    exact ⟨[request], [frame], by simp, .cons ⟨client, rest, hp⟩ .nil, by simpa using ha, by simp⟩

/-- A request without an answer sends its frame, or nothing. -/
theorem SendsOnly.sendOnly (client : Client) (request : Request) (refusal : String)
    {allowed : Request → Prop} (ha : allowed request) :
    SendsOnly allowed 1 (client.sendOnlyW traceWire request refusal) := by
  intro t
  rw [sendOnly_sends]
  cases hp : client.prepare request with
  | none => exact ⟨[], [], by simp, .nil, by simp, by simp⟩
  | some prepared =>
    obtain ⟨frame, rest⟩ := prepared
    exact ⟨[request], [frame], by simp, .cons ⟨client, rest, hp⟩ .nil, by simpa using ha, by simp⟩

/-! ## Notifications -/

/-- A credit update. -/
def IsCredit (request : Request) : Prop := ∃ subscriptionId limit, request = .subscriptionCredit subscriptionId limit

theorem sendCredit_sends (client : Client) (subscriptionId : UInt32) (limit : Nat) :
    SendsOnly IsCredit 1 (client.sendCreditW traceWire subscriptionId limit) := by
  unfold Client.sendCreditW
  split
  · exact .sendOnly _ _ _ ⟨_, _, rfl⟩
  · exact (SendsOnly.bind (b₁ := 0) (.failW _) fun _ => .sendOnly _ _ _ ⟨_, _, rfl⟩).mono (by omega)

theorem sendCreditIf_sends (client : Client) (credit : Option (UInt32 × Nat)) :
    SendsOnly IsCredit 1 (client.sendCreditIfW traceWire credit) := by
  cases credit with
  | none => exact .pure _
  | some c => exact sendCredit_sends _ _ _

theorem silent_awaitIfEmpty (client : Client) : Silent (client.awaitIfEmptyW traceWire) := by
  unfold Client.awaitIfEmptyW
  split
  · exact silent_awaitNotification _
  · exact silent_pure _

theorem silent_queuedFor (client : Client) (subscriptionId : Option UInt32) :
    Silent (client.queuedForW subscriptionId : TraceM _) := by
  cases subscriptionId with
  | none => exact silent_pure _
  | some id => exact silent_orFailText _

theorem notificationRound_sends (subscriptionId : Option UInt32) {bound : Nat}
    {next : Client → TraceM (Client × Notification)} (hnext : ∀ c, SendsOnly IsCredit bound (next c))
    (client : Client) :
    SendsOnly IsCredit (bound + 1) (client.notificationRoundW traceWire subscriptionId next) := by
  unfold Client.notificationRoundW
  rw [show bound + 1 = 0 + (bound + 1) by omega]
  refine .bind (.of_silent (silent_awaitIfEmpty _)) fun c => ?_
  split
  · exact (hnext _).mono (by omega)
  · rw [show bound + 1 = 0 + (1 + bound) by omega]
    refine .bind (.orFailText _) fun ⟨c', credit, target⟩ => ?_
    refine .bind (sendCreditIf_sends c' credit) fun c'' => ?_
    split
    · exact hnext _
    · rw [show bound = 0 + bound by omega]
      refine .bind (.orFailText _) fun found => ?_
      split
      · exact .pure _
      · exact hnext _

/-- Waiting for a data notification, however it ends, sends nothing but credit updates, at
    most one per round. -/
theorem receiveNotification_sends (subscriptionId : Option UInt32) :
    ∀ (fuel : Nat) (client : Client),
      SendsOnly IsCredit fuel (Client.receiveNotificationW traceWire subscriptionId fuel client)
  | 0, client => by simp only [Client.receiveNotificationW]; exact .failW _
  | fuel + 1, client => by
    simp only [Client.receiveNotificationW]
    rw [show fuel + 1 = 0 + (fuel + 1) by omega]
    refine .bind (.of_silent (silent_queuedFor _ _)) fun queued => ?_
    split
    · exact .pure _
    · exact notificationRound_sends subscriptionId (receiveNotification_sends subscriptionId fuel) _

theorem silent_nextAlarmMessage (client : Client) : Silent (client.nextAlarmMessageW traceWire) := by
  unfold Client.nextAlarmMessageW
  split
  · exact silent_pure _
  · refine silent_bind (silent_awaitIfEmpty _) fun c => ?_
    split <;> exact silent_pure _

/-- Waiting for an alarm notification, however it ends, sends nothing but credit updates,
    at most one per round. -/
theorem receiveAlarmNotification_sends :
    ∀ (fuel : Nat) (client : Client),
      SendsOnly IsCredit fuel (Client.receiveAlarmNotificationW traceWire fuel client)
  | 0, client => by simp only [Client.receiveAlarmNotificationW]; exact .failW _
  | fuel + 1, client => by
    simp only [Client.receiveAlarmNotificationW]
    rw [show fuel + 1 = 0 + (fuel + 1) by omega]
    refine .bind (.of_silent (silent_nextAlarmMessage _)) fun ⟨c, message⟩ => ?_
    cases message with
    | none => exact (receiveAlarmNotification_sends fuel c).mono (by omega)
    | some message =>
      unfold Client.alarmRoundW
      rw [show fuel + 1 = 0 + (1 + fuel) by omega]
      refine .bind (.orFailText _) fun ⟨c', credit, event⟩ => ?_
      refine .bind (sendCreditIf_sends c' credit) fun c'' => ?_
      split
      · exact .pure _
      · exact receiveAlarmNotification_sends fuel _

/-! ## Creating subscriptions again -/

/-- A subscription's CreateObject. -/
def IsCreateSubscription (request : Request) : Prop := ∃ subscription, request = .createSubscription subscription

theorem trySubscribe_sends (client : Client) (items : List Subscription.RefItem)
    (options : SubscriptionOptions) :
    SendsOnly IsCreateSubscription 1 (client.trySubscribeW traceWire items options) := by
  unfold Client.trySubscribeW
  split
  · exact .pure _
  · exact (SendsOnly.bind (b₂ := 0) (.step _ _ _ ⟨_, rfl⟩) fun _ => .pure _)

/-- Re-creating the remembered subscriptions, however it ends, sends nothing but
    subscription CreateObjects, at most one per remembered subscription. -/
theorem resubscribeEach_sends :
    ∀ (specs : List SubscriptionRegistry.Spec) (client : Client) (restored : List (Nat × UInt32))
      (failed : List (Nat × String)),
      SendsOnly IsCreateSubscription specs.length
        (Client.resubscribeEachW traceWire client specs restored failed)
  | [], client, restored, failed => by simp only [Client.resubscribeEachW]; exact .pure _
  | spec :: rest, client, restored, failed => by
    simp only [Client.resubscribeEachW, List.length_cons]
    rw [show rest.length + 1 = 1 + rest.length by omega]
    refine .bind (.tryCatch (trySubscribe_sends _ _ _) fun _ => silent_pure _) fun attempt => ?_
    split
    · exact resubscribeEach_sends rest _ _ _
    · exact resubscribeEach_sends rest _ _ _

theorem resubscribe_sends (client : Client) :
    SendsOnly IsCreateSubscription client.registry.restorable.length
      (Client.resubscribeEachW traceWire client client.registry.restorable [] []) :=
  resubscribeEach_sends _ _ _ _

/-! ## Creating as many subscriptions as the items need -/

/-- Creating the groups' subscriptions, however it ends, sends nothing but subscription
    CreateObjects, at most one per group. -/
theorem subscribeEach_sends (options : SubscriptionOptions) (total : Nat) :
    ∀ (groups : List (List Subscription.RefItem)) (client : Client) (created : List UInt32),
      SendsOnly IsCreateSubscription groups.length (client.subscribeEachW traceWire options total groups created)
  | [], client, created => by simp only [Client.subscribeEachW]; exact .pure _
  | group :: rest, client, created => by
    simp only [Client.subscribeEachW, List.length_cons]
    rw [show rest.length + 1 = 1 + rest.length by omega]
    refine .bind (.tryCatch (trySubscribe_sends _ _ _) fun _ => silent_pure _) fun attempt => ?_
    split
    · exact subscribeEach_sends options total rest _ _
    · exact (SendsOnly.pure (bound := 0) _).mono (by omega)

/-- `Client.subscribeAll` sends nothing when it refuses the items, and otherwise at most one
    subscription CreateObject per group. -/
theorem subscribeAll_sends (client : Client) (items : List Subscription.RefItem) (options : SubscriptionOptions) :
    SendsOnly IsCreateSubscription
      (match client.subscriptionGroups items options with | .ok groups => groups.length | .error _ => 0)
      (client.subscribeAllW traceWire items options) := by
  unfold Client.subscribeAllW
  cases client.subscriptionGroups items options with
  | error message => exact .pure _
  | ok groups => exact subscribeEach_sends options _ groups client []

theorem subscribeEach_ok (options : SubscriptionOptions) (total : Nat) :
    ∀ (groups : List (List Subscription.RefItem)) (client : Client) (created : List UInt32)
      {next : Client} {ids : List UInt32} {stopped : Option String} {t t' : Trace},
      client.subscribeEachW traceWire options total groups created t = .ok (next, ids, stopped) t' →
      ∃ more, ids = created ++ more ∧ more.length ≤ groups.length ∧
        (stopped = none ↔ more.length = groups.length)
  | [], client, created, next, ids, stopped, t, t', h => by
    simp only [Client.subscribeEachW] at h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    exact ⟨[], by simp, by simp, by simp⟩
  | group :: rest, client, created, next, ids, stopped, t, t', h => by
    simp only [Client.subscribeEachW] at h
    obtain ⟨attempt, t₁, -, h⟩ := bind_ok h
    split at h
    · rename_i id
      obtain ⟨more, hids, hle, hiff⟩ := subscribeEach_ok options total rest _ _ h
      exact ⟨id :: more, by simp [hids], by simp; omega, by simp [hiff]⟩
    · obtain ⟨he, -⟩ := pure_ok h
      cases he
      exact ⟨[], by simp, by simp, by simp⟩

/-- `Client.subscribeAll` gives the ids of the subscriptions created, one per group from the
    first on, and says it stopped exactly when a group is left without one. -/
theorem subscribeAll_ok {client next : Client} {items : List Subscription.RefItem} {options : SubscriptionOptions}
    {ids : List UInt32} {stopped : Option String} {t t' : Trace}
    (h : client.subscribeAllW traceWire items options t = .ok (next, ids, stopped) t') :
    match client.subscriptionGroups items options with
    | .error message => ids = [] ∧ stopped = some message ∧ t' = t
    | .ok groups => ids.length ≤ groups.length ∧ (stopped = none ↔ ids.length = groups.length) := by
  unfold Client.subscribeAllW at h
  cases hg : client.subscriptionGroups items options with
  | error message =>
    rw [hg] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he
    exact ⟨rfl, rfl, ht.symm⟩
  | ok groups =>
    rw [hg] at h
    obtain ⟨more, hids, hle, hiff⟩ := subscribeEach_ok options _ groups client [] h
    simp only [List.nil_append] at hids
    subst hids
    exact ⟨hle, hiff⟩

/-- An accepted data subscription request holds the numbered items with distinct reference
    ids, and its frame is within the client's limit. -/
theorem subscriptionRequest_ok {client : Client} {items : List Subscription.RefItem} {options : SubscriptionOptions}
    {request : Subscription.Request} (h : client.subscriptionRequest items options = .ok request) :
    items ≠ [] ∧ request.items = Subscription.numberItems items ∧
      (request.items.map (·.referenceId)).Nodup ∧
      (0 < client.maxRequestBytes →
        (Subscription.encodeSubscriptionRequest request).size + client.frameOverhead ≤ client.maxRequestBytes) := by
  unfold Client.subscriptionRequest at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hitems
  split at h
  case isFalse => simp at h
  split at h
  case isFalse => simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hrefs
  split at h
  · simp at h
  rename_i hsize
  cases h
  refine ⟨fun he => hitems (by simp [he]), rfl, Subscription.checkReferences_ok hrefs, fun hpos => ?_⟩
  simp only [not_and, Nat.not_lt] at hsize
  exact hsize hpos

/-! ## One request each -/

/-- A subscription the client refuses itself sends nothing; otherwise its CreateObject is
    the only request, and the result is what `Client.acceptSubscription` makes of the
    reply. -/
theorem trySubscribe_ok {client next : Client} {items : List Subscription.RefItem}
    {options : SubscriptionOptions} {result : Except String UInt32} {t t' : Trace}
    (h : client.trySubscribeW traceWire items options t = .ok (next, result) t') :
    match client.subscriptionRequest items options with
    | .error message => next = client ∧ result = .error message ∧ t' = t
    | .ok request => ∃ stepped payload,
        SentRequests t t' [.createSubscription request] ∧ SameKind client stepped ∧
        stepped.acceptSubscription items options payload = (next, result) := by
  unfold Client.trySubscribeW at h
  cases hr : client.subscriptionRequest items options with
  | error message =>
    rw [hr] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he
    exact ⟨rfl, rfl, ht.symm⟩
  | ok request =>
    rw [hr] at h
    obtain ⟨⟨stepped, payload⟩, t₁, h₁, h₂⟩ := bind_ok h
    obtain ⟨he, ht⟩ := pure_ok h₂
    obtain ⟨s, k⟩ := step_sent h₁
    exact ⟨stepped, payload, sentRequests_silent s (by rw [ht]), k, he⟩

/-- A subscription is registered only under the object id of an accepted CreateObject
    reply; a refusal leaves the client as it was. -/
theorem acceptSubscription_ok {client next : Client} {items : List Subscription.RefItem}
    {options : SubscriptionOptions} {payload : ByteArray} {result : Except String UInt32}
    (h : client.acceptSubscription items options payload = (next, result)) :
    match result with
    | .ok id => ∃ body ids registry,
        client.replyBody FunctionCode.createObject payload = .ok body ∧
        createdObjectIds body = .ok ids ∧ ids.head? = some id ∧
        client.registry.register id.toNat client.subscriptionChangeCounter.toNat options.creditLimit
          options.creditStep options.queueSize items options.cycleMs.toNat = some registry ∧
        next.registry = registry
    | .error _ => next = client := by
  unfold Client.acceptSubscription at h
  split at h
  · cases h; rfl
  · rename_i body hb
    split at h
    · cases h; rfl
    · rename_i ids hi
      split at h
      · cases h; rfl
      · rename_i id hid
        split at h
        · cases h; rfl
        · rename_i registry hreg
          cases h
          exact ⟨body, ids, registry, hb, hi, hid, hreg, rfl⟩

/-- Deleting a data subscription sends its DeleteObject, and forgets the subscription only
    after a reply with return value 0. -/
theorem deleteAccepted_ok {what : String} {body : ByteArray} (h : deleteAccepted what body = .ok ()) :
    decodeReturnValue body = .ok 0 := by
  unfold deleteAccepted at h
  split at h
  · assumption
  · cases h
  · cases h

theorem unsubscribe_ok {client next : Client} {subscriptionId : UInt32} {t t' : Trace}
    (h : client.unsubscribeW traceWire subscriptionId t = .ok next t') :
    (client.registry.find? subscriptionId.toNat).isSome ∧
    ∃ stepped payload body,
      SentRequests t t' [.deleteSubscription subscriptionId client.qualifierForm] ∧ SameKind client stepped ∧
      stepped.replyBody FunctionCode.deleteObject payload = .ok body ∧ decodeReturnValue body = .ok 0 ∧
      next = { stepped with registry := stepped.registry.unregister subscriptionId.toNat } := by
  unfold Client.unsubscribeW at h
  obtain ⟨u, t₀, h₀, h₁⟩ := bind_ok h
  obtain ⟨hk, ht₀⟩ := orFailTextW_ok h₀
  have hknown : (client.registry.find? subscriptionId.toNat).isSome := by
    revert hk; split
    · intro hk; cases hk
    · rename_i hn; intro _; cases hf : client.registry.find? subscriptionId.toNat <;> simp_all
  obtain ⟨⟨stepped, payload⟩, t₁, h₂, h₃⟩ := bind_ok h₁
  obtain ⟨body, t₂, h₄, h₅⟩ := bind_ok h₃
  obtain ⟨hb, ht₂⟩ := orFailTextW_ok h₄
  obtain ⟨u', t₃, h₆, h₇⟩ := bind_ok h₅
  obtain ⟨hd, ht₃⟩ := orFailTextW_ok h₆
  obtain ⟨he, ht⟩ := pure_ok h₇
  obtain ⟨s, k⟩ := step_sent h₂
  rw [ht₀] at s
  exact ⟨hknown, stepped, payload, body, sentRequests_silent s (by rw [← ht, ht₃, ht₂]), k, hb,
    deleteAccepted_ok hd, he.symm⟩

/-- Subscribing to alarms sends the alarm subscription's CreateObject, built by
    `Client.alarmSubscription`, and nothing else; the id returned is what
    `alarmSubscriptionId` reads from the accepted reply, and it is now a live alarm
    subscription. -/
theorem subscribeAlarms_ok {client next : Client} {options : AlarmOptions} {subscriptionId : UInt32}
    {t t' : Trace} (h : client.subscribeAlarmsW traceWire options t = .ok (next, subscriptionId) t') :
    ∃ subscription stepped payload body,
      client.alarmSubscription options = .ok subscription ∧
      SentRequests t t' [.createAlarmSubscription subscription] ∧ SameKind client stepped ∧
      stepped.replyBody FunctionCode.createObject payload = .ok body ∧
      alarmSubscriptionId body = .ok subscriptionId ∧
      subscriptionId ∈ next.alarmIds := by
  unfold Client.subscribeAlarmsW at h
  obtain ⟨subscription, t₀, h₀, h₁⟩ := bind_ok h
  obtain ⟨hs, ht₀⟩ := orFailTextW_ok h₀
  obtain ⟨⟨stepped, payload⟩, t₁, h₂, h₃⟩ := bind_ok h₁
  obtain ⟨s, k⟩ := step_sent h₂
  obtain ⟨body, t₂, h₄, h₅⟩ := bind_ok h₃
  obtain ⟨hb, ht₂⟩ := orFailTextW_ok h₄
  obtain ⟨id, t₃, h₆, h₇⟩ := bind_ok h₅
  obtain ⟨hi, ht₃⟩ := orFailTextW_ok h₆
  obtain ⟨he, ht⟩ := pure_ok h₇
  cases he
  rw [ht₀] at s
  exact ⟨subscription, stepped, payload, body, hs, sentRequests_silent s (by rw [← ht, ht₃, ht₂]), k, hb, hi,
    by simp⟩

/-- Deleting an alarm subscription sends its DeleteObject, and forgets the subscription
    only after a reply with return value 0. -/
theorem unsubscribeAlarms_ok {client next : Client} {subscriptionId : UInt32} {t t' : Trace}
    (h : client.unsubscribeAlarmsW traceWire subscriptionId t = .ok next t') :
    subscriptionId ∈ client.alarmIds ∧
    ∃ stepped payload body,
      SentRequests t t' [.deleteSubscription subscriptionId client.qualifierForm] ∧ SameKind client stepped ∧
      stepped.replyBody FunctionCode.deleteObject payload = .ok body ∧ decodeReturnValue body = .ok 0 ∧
      subscriptionId ∉ next.alarmIds ∧ subscriptionId ∈ next.retiredAlarmIds := by
  unfold Client.unsubscribeAlarmsW at h
  obtain ⟨u, t₀, h₀, h₁⟩ := bind_ok h
  obtain ⟨hk, ht₀⟩ := orFailTextW_ok h₀
  have hknown : subscriptionId ∈ client.alarmIds := by
    revert hk; split
    · rename_i hc; intro _; simpa using hc
    · intro hk; cases hk
  obtain ⟨⟨stepped, payload⟩, t₁, h₂, h₃⟩ := bind_ok h₁
  obtain ⟨body, t₂, h₄, h₅⟩ := bind_ok h₃
  obtain ⟨hb, ht₂⟩ := orFailTextW_ok h₄
  obtain ⟨u', t₃, h₆, h₇⟩ := bind_ok h₅
  obtain ⟨hd, ht₃⟩ := orFailTextW_ok h₆
  obtain ⟨he, ht⟩ := pure_ok h₇
  cases he
  obtain ⟨s, k⟩ := step_sent h₂
  rw [ht₀] at s
  exact ⟨hknown, stepped, payload, body, sentRequests_silent s (by rw [← ht, ht₃, ht₂]), k, hb,
    deleteAccepted_ok hd, by simp, by simp⟩

/-- Reading the active alarms sends one EXPLORE of the alarm subsystem, and its result is
    what `Client.alarmsOfReply` makes of the reply. -/
theorem readAlarms_ok {client next : Client} {alarms : List AlarmRecord} {t t' : Trace}
    (h : client.readAlarmsW traceWire t = .ok (next, alarms) t') :
    SentRequests t t' [.exploreAlarms] ∧ SameKind client next ∧
      ∃ payload, next.alarmsOfReply payload = .ok alarms := by
  unfold Client.readAlarmsW at h
  obtain ⟨⟨stepped, payload⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨a, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨ha, ht₂⟩ := orFailTextW_ok h₃
  obtain ⟨he, ht⟩ := pure_ok h₄
  cases he
  obtain ⟨s, k⟩ := step_sent h₁
  exact ⟨sentRequests_silent s (by rw [← ht, ht₂]), k, payload, ha⟩

/-! ## Changing the operating state -/

/-- The EXPLORE that reads the CPU's operating state. -/
def cpuStateRequest : Request := .explore cpuExecUnitId []

/-- The SetVariable of an operating-state request. -/
def operatingStateRequest (request : OperatingStateRequest) : Request :=
  .setVariableOf cpuExecUnitId operatingStateRequestAddress (PValue.dint request.code).encode

/-- A clock that sends nothing. -/
def ClockSilent (clock : Clock TraceM) : Prop := Silent clock.now ∧ ∀ ms, Silent (clock.sleep ms)

theorem readCpuState_sent {client next : Client} {state : CpuState} {t t' : Trace}
    (h : traceOps.readCpuState client t = .ok (next, state) t') :
    SentRequests t t' [cpuStateRequest] ∧ SameKind client next := by
  obtain ⟨⟨stepped, items⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨s, k⟩ := explore_sent h₁
  obtain ⟨st, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨he, ht⟩ := pure_ok h₄
  cases he
  exact ⟨sentRequests_silent s (by rw [← ht, (orFailTextW_ok h₃).2]), k⟩

theorem requestOperatingState_sent {client next : Client} {request : OperatingStateRequest} {returnValue : UInt64}
    {t t' : Trace} (h : traceOps.requestOperatingState client request t = .ok (next, returnValue) t') :
    SentRequests t t' [operatingStateRequest request] ∧ SameKind client next ∧
      ∃ payload, operatingStateReturnValue payload = .ok returnValue := by
  obtain ⟨⟨stepped, payload⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨s, k⟩ := step_sent (sessionId := fun _ => none) h₁
  obtain ⟨rv, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨he, ht⟩ := pure_ok h₄
  cases he
  obtain ⟨hr, ht₂⟩ := orFailTextW_ok h₃
  exact ⟨sentRequests_silent s (by rw [← ht, ht₂]), k, payload, hr⟩

theorem awaitOperatingState_sent {clock : Clock TraceM} (hc : ClockSilent clock) (target : CpuState)
    (reportsState : Bool) (start timeout pollMs : Nat) :
    ∀ {fuel : Nat} {client next : Client} {t t' : Trace},
      traceOps.awaitOperatingState clock target reportsState start timeout pollMs fuel client t = .ok next t' →
      ∃ polls, SentRequests t t' (List.replicate polls cpuStateRequest) ∧ SameKind client next
  | 0, client, next, t, t', h => by
    simp only [SessionOps.awaitOperatingState] at h; exact absurd h failW_not_ok
  | fuel + 1, client, next, t, t', h => by
    simp only [SessionOps.awaitOperatingState] at h
    obtain ⟨⟨stepped, reached⟩, t₁, h₁, h₂⟩ := bind_ok h
    obtain ⟨s₁, k₁⟩ := readCpuState_sent h₁
    dsimp only at h₂
    split at h₂
    · obtain ⟨he, ht⟩ := pure_ok h₂
      cases he
      exact ⟨1, sentRequests_silent s₁ (by rw [ht]), k₁⟩
    · obtain ⟨now, t₂, h₃, h₄⟩ := bind_ok h₂
      have ht₂ := silent_ok hc.1 h₃
      split at h₄
      · exact absurd h₄ failW_not_ok
      · obtain ⟨u, t₃, h₅, h₆⟩ := bind_ok h₄
        have ht₃ := silent_ok (hc.2 pollMs) h₅
        obtain ⟨polls, s₂, k₂⟩ := awaitOperatingState_sent hc target reportsState start timeout pollMs h₆
        refine ⟨polls + 1, ?_, k₁.trans k₂⟩
        show SentRequests t t' ([cpuStateRequest] ++ List.replicate polls cpuStateRequest)
        exact sentRequests_append (sentRequests_silent s₁ (by rw [ht₃, ht₂])) s₂

/-- An operating-state change that succeeds sent the state read (when it waits), then the
    one operating-state request, which the controller answered with return value 0, then
    nothing but reads of the CPU's state. -/
theorem setOperatingState_ok {clock : Clock TraceM} (hc : ClockSilent clock) {client next : Client}
    {request : OperatingStateRequest} {timeoutMs : Option Nat} {pollMs : Nat} {t t' : Trace}
    (h : traceOps.setOperatingState clock client request timeoutMs pollMs t = .ok next t') :
    ∃ polls payload,
      SentRequests t t' ((if timeoutMs.isSome then [cpuStateRequest] else []) ++ [operatingStateRequest request] ++
        List.replicate polls cpuStateRequest) ∧
      operatingStateReturnValue payload = .ok 0 ∧ SameKind client next := by
  unfold SessionOps.setOperatingState at h
  cases htarget : request.target with
  | none => rw [htarget] at h; exact absurd h failW_not_ok
  | some target =>
    rw [htarget] at h
    dsimp only at h
    cases timeoutMs with
    | none =>
      obtain ⟨⟨c₁, before⟩, t₁, h₁, h₂⟩ := bind_ok h
      obtain ⟨he₁, ht₁⟩ := pure_ok h₁
      cases he₁
      obtain ⟨⟨c₂, returnValue⟩, t₂, h₃, h₄⟩ := bind_ok h₂
      obtain ⟨s₂, k₂, payload, hr⟩ := requestOperatingState_sent h₃
      split at h₄
      · exact absurd h₄ failW_not_ok
      · rename_i hzero
        have h0 : returnValue = 0 := by simpa using hzero
        subst h0
        obtain ⟨he, ht⟩ := pure_ok h₄
        cases he
        refine ⟨0, payload, ?_, hr, k₂⟩
        subst ht₁
        simpa using sentRequests_silent s₂ (by rw [ht])
    | some timeout =>
      obtain ⟨⟨c₁, before⟩, t₁, h₁, h₂⟩ := bind_ok h
      obtain ⟨s₁, k₁⟩ := readCpuState_sent h₁
      obtain ⟨⟨c₂, returnValue⟩, t₂, h₃, h₄⟩ := bind_ok h₂
      obtain ⟨s₂, k₂, payload, hr⟩ := requestOperatingState_sent h₃
      split at h₄
      · exact absurd h₄ failW_not_ok
      · rename_i hzero
        have h0 : returnValue = 0 := by simpa using hzero
        subst h0
        obtain ⟨start, t₃, h₅, h₆⟩ := bind_ok h₄
        have ht₃ := silent_ok hc.1 h₅
        obtain ⟨polls, s₃, k₃⟩ := awaitOperatingState_sent hc _ _ _ _ _ h₆
        have hall := sentRequests_append (sentRequests_append s₁ s₂) (sentRequests_silent' s₃ ht₃)
        exact ⟨polls, payload, by simpa using hall, hr, k₁.trans (k₂.trans k₃)⟩
where
  sentRequests_silent' {t₂ t₃ t' : Trace} {requests : List Request} (h : SentRequests t₃ t' requests)
      (ht : t₃.sent = t₂.sent) : SentRequests t₂ t' requests := by
    obtain ⟨frames, e, a⟩ := h
    exact ⟨frames, by rw [e, ht], a⟩

end SubscriptionIO
end LeanS7CommPlus
