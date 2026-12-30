import LeanS7CommPlus.Subscription

/-!
# Routing data notifications to subscriptions

What a client does with the data notifications of its subscriptions, as s7commplus's
`SubscriptionRegistry` (s7commplus/subscription.py) does it for both of its clients:

- `register` starts a subscription with its change counter, credit limit and step and
  queue size, and takes over the notifications that arrived for it before (the orphans);
- `route` files a notification: a notification for no subscription waits among at most
  100 orphans, unless its subscription was deleted; a notification with another change
  counter is dropped; otherwise it is queued (the oldest dropped when the queue is full),
  a jump in its sequence number counts the updates missed, and when the PLC has used up
  the credits but one, the client must send a new credit limit;
- `pop` takes the oldest queued notification, `diagnostics` reports the queue and the
  counters, `unregister` deletes a subscription and `clear` forgets every subscription
  (after a lost session), adding the live ones, with their items and cycle, to those
  still waiting for `resubscribe` (`Client.resubscribe`); `markRestored` takes the first
  waiting one with that id (ids are per session, so two can share one), `markSpecRestored`
  the one `resubscribe` recreated, and `unregister` of a live id keeps a waiting one.

Of a notification the routing reads its subscription, change counter, sequence number and
credit tick (`Note`); the message travels with it and is decoded by `decodeNotification`
when the client takes it.

`integration/fuzz.py` runs random scripts of these operations through s7commplus's
registry and through this model (kind `subregistry`) and compares every result.

Proved: `creditUpdate_range` (a credit update is always a limit s7commplus's credit frame
accepts, 1 to 255), `Registry.WellFormed` holds after every operation (`apply_wellFormed`:
no queue grows beyond its size, at most 100 orphans), `route_retired` (a deleted
subscription's late notifications are never queued) and `route_missed` (the missed count
grows by exactly the jump in sequence numbers).
-/

namespace LeanS7CommPlus.SubscriptionRegistry

/-- What the routing looks at in a notification. -/
structure Note where
  subscriptionId : Nat
  changeCounter : Nat
  sequence : Nat
  creditTick : Nat
  /-- The notification message itself, which the routing carries but never reads. -/
  message : ByteArray := ByteArray.empty

instance : Repr Note where
  reprPrec note _ := s!"Note({note.subscriptionId}, {note.changeCounter}, {note.sequence}, {note.creditTick})"

/-- One live subscription (s7commplus `_SubscriptionState`). -/
structure State where
  changeCounter : Nat
  creditLimit : Int
  creditStep : Nat
  queueSize : Nat
  queue : List Note := []
  dropped : Nat := 0
  missed : Nat := 0
  lastSequence : Option Nat := none
  nextCreditLimit : Int
  /-- The subscribed items and the cycle, kept for `resubscribe`. -/
  items : List Subscription.RefItem := []
  cycleMs : Nat := 100
  deriving Repr

/-- What `resubscribe` needs to recreate a subscription (s7commplus `SubscriptionSpec`,
    without the callbacks). -/
structure Spec where
  subscriptionId : Nat
  changeCounter : Nat
  creditLimit : Int
  creditStep : Nat
  queueSize : Nat
  items : List Subscription.RefItem := []
  cycleMs : Nat := 100
  deriving BEq, Repr

/-- The orphan queue's length (s7commplus `orphan_queue_size`). -/
def orphanLimit : Nat := 100

structure Registry where
  states : List (Nat × State) := []
  orphans : List Note := []
  retired : List Nat := []
  restorable : List Spec := []
  unmatched : Nat := 0
  deriving Repr

/-- The state of a subscription. -/
def Registry.find? (registry : Registry) (id : Nat) : Option State :=
  (registry.states.find? (·.1 == id)).map (·.2)

/-- Replace a subscription's state in place, or add it at the end (a Python dict). -/
def setState (states : List (Nat × State)) (id : Nat) (state : State) : List (Nat × State) :=
  if states.any (·.1 == id) then states.map fun entry => if entry.1 == id then (id, state) else entry
  else states ++ [(id, state)]

def removeState (states : List (Nat × State)) (id : Nat) : List (Nat × State) :=
  states.filter (·.1 != id)

/-- Queue a notification, dropping the oldest when the queue is full (`_enqueue`). -/
def State.enqueue (state : State) (note : Note) : State :=
  if state.queue.length ≥ state.queueSize then
    { state with queue := state.queue.drop 1 ++ [note], dropped := state.dropped + 1 }
  else { state with queue := state.queue ++ [note] }

/-- Append to a bounded deque: the oldest goes when it is full. -/
def pushBounded (limit : Nat) (queue : List Note) (note : Note) : List Note :=
  if queue.length ≥ limit then queue.drop 1 ++ [note] else queue ++ [note]

/-- The new credit limit after a notification with credit tick `tick`, if the client must
    send one: when the limits are finite and the tick reached the current limit but one. -/
def creditUpdate (state : State) (tick : Nat) : Option Nat :=
  if state.creditLimit > 0 ∧ state.creditStep > 0 ∧ (tick : Int) ≥ state.nextCreditLimit - 1 then
    let next := (state.nextCreditLimit.toNat + state.creditStep) % 255
    some (if next == 0 then state.creditStep else next)
  else none

/-- A notification a subscription takes: count the updates its sequence number skipped,
    queue it, and work out the credit update. -/
def State.accept (state : State) (note : Note) : State × Option Nat :=
  let missed := match state.lastSequence with
    | some last => if note.sequence > last + 1 then state.missed + (note.sequence - last - 1) else state.missed
    | none => state.missed
  let queued := ({ state with missed, lastSequence := some note.sequence } : State).enqueue note
  match creditUpdate queued note.creditTick with
  | some next => ({ queued with nextCreditLimit := next }, some next)
  | none => (queued, none)

/-- `register`: `none` when the queue size is not positive (s7commplus raises). -/
def Registry.register (registry : Registry) (id changeCounter : Nat) (creditLimit : Int)
    (creditStep queueSize : Nat) (items : List Subscription.RefItem := []) (cycleMs : Nat := 100) :
    Option Registry :=
  if queueSize = 0 then none else
  let fresh : State := { changeCounter, creditLimit, creditStep, queueSize, nextCreditLimit := creditLimit,
                         items, cycleMs }
  let taken := registry.orphans.filter fun note => note.subscriptionId == id && note.changeCounter == changeCounter
  let kept := registry.orphans.filter fun note => !(note.subscriptionId == id && note.changeCounter == changeCounter)
  let state := taken.foldl State.enqueue fresh
  some { registry with
    states := setState registry.states id state,
    orphans := kept,
    retired := registry.retired.filter (· != id) }

def Registry.unregister (registry : Registry) (id : Nat) : Registry :=
  { registry with
    states := removeState registry.states id,
    -- Ids are per session: deleting a live subscription keeps one still waiting under its id.
    restorable := if registry.states.any (·.1 == id) then registry.restorable
      else registry.restorable.filter (·.subscriptionId != id),
    retired := if registry.retired.contains id then registry.retired else registry.retired ++ [id],
    orphans := registry.orphans.filter (·.subscriptionId != id) }

def Registry.clear (registry : Registry) : Registry :=
  { states := [], orphans := [], retired := [], unmatched := registry.unmatched,
    restorable := registry.restorable ++
      registry.states.map fun (id, state) =>
        { subscriptionId := id, changeCounter := state.changeCounter, creditLimit := state.creditLimit,
          creditStep := state.creditStep, queueSize := state.queueSize, items := state.items,
          cycleMs := state.cycleMs } }

/-- The outcome of routing: whether a subscription took the notification, and the credit
    limit to send. -/
def Registry.route (registry : Registry) (note : Note) : Registry × Bool × Option Nat :=
  match registry.find? note.subscriptionId with
  | none =>
    if registry.retired.contains note.subscriptionId then
      ({ registry with unmatched := registry.unmatched + 1 }, false, none)
    else
      let full := registry.orphans.length ≥ orphanLimit
      ({ registry with
          orphans := pushBounded orphanLimit registry.orphans note,
          unmatched := if full then registry.unmatched + 1 else registry.unmatched }, false, none)
  | some state =>
    if note.changeCounter != state.changeCounter then
      let states := setState registry.states note.subscriptionId { state with dropped := state.dropped + 1 }
      ({ registry with states }, false, none)
    else
      let (final, credit) := state.accept note
      ({ registry with states := setState registry.states note.subscriptionId final }, true, credit)

/-- `pop`: `none` for an unknown subscription (s7commplus raises KeyError). -/
def Registry.pop (registry : Registry) (id : Nat) : Option (Registry × Option Note) :=
  (registry.find? id).map fun state =>
    match state.queue with
    | [] => (registry, none)
    | note :: rest => ({ registry with states := setState registry.states id ({ state with queue := rest }) }, some note)

/-- `diagnostics`: queued notifications, dropped notifications, missed updates. -/
def Registry.diagnostics (registry : Registry) (id : Nat) : Option (Nat × Nat × Nat) :=
  (registry.find? id).map fun state => (state.queue.length, state.dropped, state.missed)

def Registry.markRestored (registry : Registry) (id : Nat) : Registry :=
  { registry with restorable := registry.restorable.eraseP (·.subscriptionId == id) }

/-- `mark_restored(spec)`: forget the waiting subscription `resubscribe` recreated, not merely
    the first one with its old id. -/
def Registry.markSpecRestored (registry : Registry) (spec : Spec) : Registry :=
  { registry with restorable := registry.restorable.erase spec }

/-! ## Scripts, as the fuzzer runs them -/

inductive Op where
  | register (id changeCounter : Nat) (creditLimit : Int) (creditStep queueSize : Nat)
  | unregister (id : Nat)
  | route (note : Note)
  | pop (id : Nat)
  | diagnostics (id : Nat)
  | clear
  | pending
  | markRestored (id : Nat)
  deriving Repr

/-- The result of one operation, as text the fuzzer compares with s7commplus's: `E` for a
    refused operation. -/
def Registry.apply (registry : Registry) : Op → Registry × String
  | .register id changeCounter creditLimit creditStep queueSize =>
    match registry.register id changeCounter creditLimit creditStep queueSize with
    | some next => (next, "r")
    | none => (registry, "E")
  | .unregister id => (registry.unregister id, "u")
  | .route note =>
    let (next, matched, credit) := registry.route note
    let creditText := match credit with
      | some value => "," ++ toString value
      | none => ""
    (next, if matched then "m" ++ creditText else "n")
  | .pop id =>
    match registry.pop id with
    | some (next, some note) =>
      (next, s!"p{note.subscriptionId}/{note.changeCounter}/{note.sequence}/{note.creditTick}")
    | some (next, none) => (next, "p")
    | none => (registry, "E")
  | .diagnostics id =>
    match registry.diagnostics id with
    | some (queued, dropped, missed) => (registry, s!"d{queued}/{dropped}/{missed}")
    | none => (registry, "E")
  | .clear => (registry.clear, "c")
  | .pending =>
    (registry, "s" ++ ",".intercalate (registry.restorable.map fun spec =>
      s!"{spec.subscriptionId}/{spec.creditLimit}/{spec.creditStep}/{spec.queueSize}"))
  | .markRestored id => (registry.markRestored id, "k")

/-- Run a script: each operation's result, then the unmatched count. -/
def runScript (ops : List Op) : String :=
  let step (acc : Registry × List String) (op : Op) : Registry × List String :=
    let (next, result) := acc.1.apply op
    (next, acc.2 ++ [result])
  let final := ops.foldl step (({} : Registry), [])
  ";".intercalate (final.2 ++ ["x" ++ toString final.1.unmatched])

/-! ## Properties -/

/-- A credit update is a limit the credit frame accepts: 1 to 255, given a step of at
    most 255 (s7commplus `create_subscription` refuses a larger one). -/
theorem creditUpdate_range (state : State) (tick credit : Nat) (hstep : state.creditStep ≤ 255)
    (h : creditUpdate state tick = some credit) : 1 ≤ credit ∧ credit ≤ 255 := by
  unfold creditUpdate at h
  split at h
  · rename_i hcond
    obtain ⟨_, hpos, _⟩ := hcond
    simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i hzero
      exact ⟨hpos, hstep⟩
    · rename_i hzero
      simp only [beq_iff_eq] at hzero
      have := Nat.mod_lt (state.nextCreditLimit.toNat + state.creditStep) (by decide : 255 > 0)
      exact ⟨Nat.pos_of_ne_zero hzero, by omega⟩
  · exact absurd h (by simp)

/-- No queue longer than its size, every size positive, at most `orphanLimit` orphans. -/
def Registry.WellFormed (registry : Registry) : Prop :=
  (∀ entry ∈ registry.states, 0 < entry.2.queueSize ∧ entry.2.queue.length ≤ entry.2.queueSize) ∧
    registry.orphans.length ≤ orphanLimit

theorem State.enqueue_queueSize (state : State) (note : Note) :
    (state.enqueue note).queueSize = state.queueSize := by
  unfold State.enqueue; split <;> rfl

theorem State.enqueue_bound (state : State) (note : Note) (hpos : 0 < state.queueSize)
    (h : state.queue.length ≤ state.queueSize) :
    (state.enqueue note).queue.length ≤ state.queueSize := by
  unfold State.enqueue
  split
  · simp; omega
  · rename_i hlt; simp; omega

theorem pushBounded_length (limit : Nat) (queue : List Note) (note : Note) (hpos : 0 < limit)
    (h : queue.length ≤ limit) : (pushBounded limit queue note).length ≤ limit := by
  unfold pushBounded
  split
  · simp; omega
  · simp; omega

theorem setState_mem {states : List (Nat × State)} {id : Nat} {state : State} {entry : Nat × State}
    (h : entry ∈ setState states id state) : entry ∈ states ∨ entry = (id, state) := by
  unfold setState at h
  split at h
  · rw [List.mem_map] at h
    obtain ⟨original, hmem, heq⟩ := h
    split at heq
    · exact Or.inr heq.symm
    · exact Or.inl (heq ▸ hmem)
  · rw [List.mem_append, List.mem_singleton] at h
    exact h

theorem setState_wellFormed {states : List (Nat × State)} {id : Nat} {state : State}
    (hall : ∀ entry ∈ states, 0 < entry.2.queueSize ∧ entry.2.queue.length ≤ entry.2.queueSize)
    (hpos : 0 < state.queueSize) (hstate : state.queue.length ≤ state.queueSize) :
    ∀ entry ∈ setState states id state, 0 < entry.2.queueSize ∧ entry.2.queue.length ≤ entry.2.queueSize := by
  intro entry hmem
  rcases setState_mem hmem with h | h
  · exact hall entry h
  · subst h; exact ⟨hpos, hstate⟩

theorem find?_mem {registry : Registry} {id : Nat} {state : State} (h : registry.find? id = some state) :
    (id, state) ∈ registry.states := by
  unfold Registry.find? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, hstate⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have hid := List.find?_some hfind
  simp only [beq_iff_eq] at hid
  subst hstate
  rw [← hid]
  exact hmem

theorem foldl_enqueue_bound (notes : List Note) (state : State) (hpos : 0 < state.queueSize)
    (h : state.queue.length ≤ state.queueSize) :
    (notes.foldl State.enqueue state).queueSize = state.queueSize ∧
      (notes.foldl State.enqueue state).queue.length ≤ state.queueSize := by
  induction notes generalizing state with
  | nil => exact ⟨rfl, h⟩
  | cons note rest ih =>
    simp only [List.foldl_cons]
    have hsize := State.enqueue_queueSize state note
    have := ih (state.enqueue note) (hsize ▸ hpos) (hsize ▸ State.enqueue_bound state note hpos h)
    rw [hsize] at this
    exact this

theorem register_wellFormed (registry : Registry) (id changeCounter : Nat) (creditLimit : Int)
    (creditStep queueSize : Nat) (next : Registry) (hwf : registry.WellFormed)
    (h : registry.register id changeCounter creditLimit creditStep queueSize = some next) :
    next.WellFormed := by
  unfold Registry.register at h
  split at h
  · exact absurd h (by simp)
  · rename_i hzero
    simp only [Option.some.injEq] at h
    subst h
    have hpos : 0 < queueSize := Nat.pos_of_ne_zero hzero
    obtain ⟨hsize, hbound⟩ := foldl_enqueue_bound
      (registry.orphans.filter fun note => note.subscriptionId == id && note.changeCounter == changeCounter)
      { changeCounter, creditLimit, creditStep, queueSize, nextCreditLimit := creditLimit } hpos (by simp)
    refine ⟨setState_wellFormed hwf.1 (hsize ▸ hpos) (hsize ▸ hbound), ?_⟩
    exact Nat.le_trans (List.length_filter_le _ _) hwf.2

theorem unregister_wellFormed (registry : Registry) (id : Nat) (hwf : registry.WellFormed) :
    (registry.unregister id).WellFormed := by
  refine ⟨fun entry hmem => hwf.1 entry ?_, Nat.le_trans (List.length_filter_le _ _) hwf.2⟩
  exact (List.mem_filter.mp hmem).1

theorem clear_wellFormed (registry : Registry) : registry.clear.WellFormed := by
  refine ⟨fun entry hmem => ?_, ?_⟩
  · simp [Registry.clear] at hmem
  · simp [Registry.clear, orphanLimit]

theorem State.enqueue_fields (state : State) (note : Note) :
    (state.enqueue note).missed = state.missed ∧ (state.enqueue note).lastSequence = state.lastSequence := by
  unfold State.enqueue; split <;> exact ⟨rfl, rfl⟩

theorem State.accept_bound (state : State) (note : Note) (hpos : 0 < state.queueSize)
    (h : state.queue.length ≤ state.queueSize) :
    (state.accept note).1.queueSize = state.queueSize ∧
      (state.accept note).1.queue.length ≤ state.queueSize := by
  unfold State.accept
  simp only
  split
  · exact ⟨State.enqueue_queueSize _ _, State.enqueue_bound _ _ hpos h⟩
  · exact ⟨State.enqueue_queueSize _ _, State.enqueue_bound _ _ hpos h⟩

/-- The missed count grows by exactly the jump in sequence numbers beyond one, and the
    sequence number is remembered. -/
theorem State.accept_missed (state : State) (note : Note) (last : Nat) (hlast : state.lastSequence = some last) :
    (state.accept note).1.missed = state.missed + (note.sequence - (last + 1)) ∧
      (state.accept note).1.lastSequence = some note.sequence := by
  unfold State.accept
  simp only [hlast]
  have hif : (if note.sequence > last + 1 then state.missed + (note.sequence - last - 1) else state.missed) =
      state.missed + (note.sequence - (last + 1)) := by split <;> omega
  split <;> simp only [(State.enqueue_fields _ _).1, (State.enqueue_fields _ _).2, hif, and_self]

theorem route_wellFormed (registry : Registry) (note : Note) (hwf : registry.WellFormed) :
    (registry.route note).1.WellFormed := by
  unfold Registry.route
  split
  · split
    · exact hwf
    · exact ⟨hwf.1, pushBounded_length _ _ _ (by decide) hwf.2⟩
  · rename_i state hfind
    have hentry := hwf.1 _ (find?_mem hfind)
    simp only at hentry
    split
    · exact ⟨setState_wellFormed hwf.1 hentry.1 hentry.2, hwf.2⟩
    · have hacc := State.accept_bound state note hentry.1 hentry.2
      exact ⟨setState_wellFormed hwf.1 (hacc.1 ▸ hentry.1) (hacc.1 ▸ hacc.2), hwf.2⟩

theorem pop_wellFormed (registry : Registry) (id : Nat) (next : Registry) (note : Option Note)
    (hwf : registry.WellFormed) (h : registry.pop id = some (next, note)) : next.WellFormed := by
  unfold Registry.pop at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨state, hfind, hresult⟩ := h
  have hentry := hwf.1 _ (find?_mem hfind)
  simp only at hentry
  split at hresult
  · simp only [Prod.mk.injEq] at hresult
    rw [← hresult.1]; exact hwf
  · rename_i first rest hqueue
    simp only [Prod.mk.injEq] at hresult
    rw [← hresult.1]
    refine ⟨setState_wellFormed hwf.1 hentry.1 ?_, hwf.2⟩
    have := hentry.2
    rw [hqueue] at this
    simp at this ⊢
    omega

/-- Every operation keeps the registry well formed, so after any script from the empty
    registry no queue is longer than its size and at most 100 notifications wait as
    orphans. -/
theorem apply_wellFormed (registry : Registry) (op : Op) (hwf : registry.WellFormed) :
    (registry.apply op).1.WellFormed := by
  cases op with
  | register id changeCounter creditLimit creditStep queueSize =>
    simp only [Registry.apply]
    split
    · rename_i next h; exact register_wellFormed _ _ _ _ _ _ _ hwf h
    · exact hwf
  | unregister id => exact unregister_wellFormed _ _ hwf
  | route note =>
    simp only [Registry.apply]
    exact route_wellFormed registry note hwf
  | pop id =>
    simp only [Registry.apply]
    split
    · rename_i next note h; exact pop_wellFormed _ _ _ _ hwf h
    · rename_i next h; exact pop_wellFormed _ _ _ _ hwf h
    · exact hwf
  | diagnostics id =>
    simp only [Registry.apply]
    split <;> exact hwf
  | clear => exact clear_wellFormed registry
  | pending => exact hwf
  | markRestored id => exact hwf

theorem empty_wellFormed : ({} : Registry).WellFormed :=
  ⟨fun _ h => by simp at h, by simp [orphanLimit]⟩

/-- A late notification of a deleted subscription is not taken and changes nothing but
    the unmatched count. -/
theorem route_retired (registry : Registry) (note : Note) (hnone : registry.find? note.subscriptionId = none)
    (hretired : registry.retired.contains note.subscriptionId = true) :
    registry.route note = ({ registry with unmatched := registry.unmatched + 1 }, false, none) := by
  unfold Registry.route
  rw [hnone]
  simp only [hretired, ↓reduceIte]

/-- A notification of a live subscription with its change counter is taken by that
    subscription (`State.accept`, `State.accept_missed`). -/
theorem route_accept (registry : Registry) (note : Note) (state : State)
    (hfind : registry.find? note.subscriptionId = some state)
    (hcounter : note.changeCounter = state.changeCounter) :
    registry.route note =
      ({ registry with states := setState registry.states note.subscriptionId (state.accept note).1 }, true,
        (state.accept note).2) := by
  unfold Registry.route
  rw [hfind]
  simp only [hcounter, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

end LeanS7CommPlus.SubscriptionRegistry
