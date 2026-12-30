import LeanS7CommPlus.Subscription
import LeanS7CommPlus.Batch

/-!
# Numbering the items of a subscription and splitting a large one

s7commplus's `create_subscription()` and `create_subscriptions()` take items that may carry
a reference id of their own (`RefItem.referenceId`, 0 for none). An item without one gets its
1-based position (`numberItems`), and two items with the same id are refused
(`checkReferences`), because a notification names an item by its reference id only.

One CreateObject must stay within `max_request_bytes`: real controllers drop the connection on
a larger one. `subscriptionGroups` is s7commplus's `_plan_subscription_groups`: it numbers the
items over all groups and splits them, in order, with `planRequests`, sizing each group as the
request `planRequest` with the default change counter and relation id.

Proved:

- `numberItems_spec`: numbering changes nothing but a missing reference id, and
  `checkReferences_ok`: accepted items have distinct ids, so ids are distinct over all groups
  (`subscriptionGroups_spec`), and the groups are the numbered items, in order, none empty.
- `numberItems_group`: numbering a group again when its subscription is created changes
  nothing, so an item keeps the id it got over all items.
- `encodeSubscriptionRequest_size_le`: no change counter or relation id makes a request
  longer than the planned one, so every group's real request frame stays within the limit
  (`subscriptionGroups_fit`).

`integration/fuzz.py` compares the groups with s7commplus's (kind `subgroups`).
-/

namespace LeanS7CommPlus.Subscription

open LeanS7 LeanS7CommPlus

/-- Give every item without a reference id its position, counted from `next`. -/
def numberFrom : Nat → List RefItem → List RefItem
  | _, [] => []
  | next, item :: rest =>
    (if item.referenceId = 0 then { item with referenceId := UInt32.ofNat next } else item) ::
      numberFrom (next + 1) rest

/-- Give every item without a reference id its 1-based position. -/
def numberItems (items : List RefItem) : List RefItem :=
  numberFrom 1 items

/-- The first reference id that an item before it has already, `seen` holding earlier ones. -/
def repeatedReference : List UInt32 → List RefItem → Option UInt32
  | _, [] => none
  | seen, item :: rest =>
    if item.referenceId ∈ seen then some item.referenceId
    else repeatedReference (item.referenceId :: seen) rest

/-- Refuse items of which two have the same reference id. -/
def checkReferences (items : List RefItem) : Except String Unit :=
  match repeatedReference [] items with
  | some id => .error s!"duplicate subscription reference_id {id}"
  | none => .ok ()

/-- The request that a group of items is sized as: `build_subscription_request` with its
    default change counter and relation id. -/
def planRequest (containerId cycleMs : UInt32) (creditLimit : UInt16) (items : List RefItem) : Request :=
  { containerId, relationId := 0x7FFFC001, items, cycleMs, creditLimit, changeCounter := 1, routeMode := 0x14 }

/-- The groups that `create_subscriptions()` creates one subscription for each, in item order;
    `maxRequestBytes` 0 turns the limit off. -/
def subscriptionGroups (containerId cycleMs : UInt32) (creditLimit : UInt16) (maxRequestBytes overhead : Nat)
    (items : List RefItem) : Except String (List (List RefItem)) := do
  if items.isEmpty then throw "a subscription requires at least one item"
  checkReferences (numberItems items)
  planRequests { maxItems := 0, maxRequestBytes } overhead
    (fun group => (encodeSubscriptionRequest (planRequest containerId cycleMs creditLimit group)).size)
    (numberItems items)

/-! ## Numbering -/

theorem numberFrom_length : ∀ (next : Nat) (items : List RefItem), (numberFrom next items).length = items.length
  | _, [] => rfl
  | next, _ :: rest => by simp [numberFrom, numberFrom_length (next + 1) rest]

theorem numberFrom_get : ∀ (next : Nat) (items : List RefItem) (index : Nat) (item : RefItem),
    items[index]? = some item →
    (numberFrom next items)[index]? =
      some (if item.referenceId = 0 then { item with referenceId := UInt32.ofNat (next + index) } else item)
  | _, [], _, _, h => by simp at h
  | next, first :: rest, 0, item, h => by simp at h; subst h; simp [numberFrom]
  | next, first :: rest, index + 1, item, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [numberFrom, List.getElem?_cons_succ]
    rw [numberFrom_get (next + 1) rest index item h, show next + 1 + index = next + (index + 1) by omega]

/-- An item keeps its reference id, or gets its 1-based position when it has none, and nothing
    else of it changes. -/
theorem numberItems_spec (items : List RefItem) :
    (numberItems items).length = items.length ∧
    ∀ (index : Nat) (item : RefItem), items[index]? = some item →
      (numberItems items)[index]? =
        some (if item.referenceId = 0 then { item with referenceId := UInt32.ofNat (1 + index) } else item) :=
  ⟨numberFrom_length 1 items, numberFrom_get 1 items⟩

theorem numberFrom_numbered : ∀ (next : Nat) (items : List RefItem),
    (∀ item ∈ items, item.referenceId ≠ 0) → numberFrom next items = items
  | _, [], _ => rfl
  | next, item :: rest, h => by
    simp only [numberFrom, if_neg (h item (by simp))]
    rw [numberFrom_numbered (next + 1) rest fun other hother => h other (by simp [hother])]

theorem numberFrom_nonzero : ∀ (next : Nat) (items : List RefItem), 0 < next → next + items.length ≤ 2 ^ 32 →
    ∀ item ∈ numberFrom next items, item.referenceId ≠ 0
  | _, [], _, _ => by simp [numberFrom]
  | next, first :: rest, hpos, hlen => by
    intro item hmem
    simp only [List.length_cons] at hlen
    simp only [numberFrom, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · split
      · intro hzero
        have := congrArg UInt32.toNat hzero
        simp only [UInt32.toNat_ofNat', UInt32.toNat_zero] at this
        omega
      · assumption
    · exact numberFrom_nonzero (next + 1) rest (by omega) (by omega) item hmem

/-- Items that all have a reference id keep it when a group of them is created: numbering
    them again changes nothing. -/
theorem numberItems_group {items group : List RefItem} (hlen : items.length < 2 ^ 32)
    (hsub : ∀ item ∈ group, item ∈ numberItems items) : numberItems group = group :=
  numberFrom_numbered 1 group fun item hmem =>
    numberFrom_nonzero 1 items (by omega) (by omega) item (hsub item hmem)

theorem repeatedReference_none : ∀ (seen : List UInt32) (items : List RefItem),
    repeatedReference seen items = none →
    (items.map (·.referenceId)).Nodup ∧ ∀ item ∈ items, item.referenceId ∉ seen
  | _, [], _ => by simp
  | seen, item :: rest, h => by
    unfold repeatedReference at h
    split at h
    · simp at h
    · rename_i hnot
      obtain ⟨hnodup, hrest⟩ := repeatedReference_none _ rest h
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnodup⟩
        obtain ⟨other, hother, heq⟩ := List.mem_map.mp hmem
        exact hrest other hother (by simp [heq])
      · intro other hother
        rcases List.mem_cons.mp hother with rfl | hother
        · exact hnot
        · exact fun hseen => hrest other hother (List.mem_cons_of_mem _ hseen)

/-- Accepted items have distinct reference ids. -/
theorem checkReferences_ok {items : List RefItem} (h : checkReferences items = .ok ()) :
    (items.map (·.referenceId)).Nodup := by
  unfold checkReferences at h
  split at h
  · simp at h
  · rename_i hnone
    exact (repeatedReference_none [] items hnone).1

/-! ## The size of a request -/

/-- ASCII text takes a byte per character. -/
theorem utf8Encode_size_of_ascii : ∀ (text : List Char), (∀ c ∈ text, c.utf8Size = 1) →
    text.utf8Encode.size = text.length
  | [], _ => rfl
  | c :: rest, h => by
    rw [List.utf8Encode_cons, ByteArray.size_append, utf8Encode_size_of_ascii rest fun d hd => h d (by simp [hd]),
      List.utf8Encode_singleton]
    simp [h c (by simp)]
    omega

/-- The decimal text of a relation id takes at most ten bytes. -/
theorem relationText_size_le (relationId : UInt32) : (toString relationId.toNat).toUTF8.size ≤ 10 := by
  have hdigits : ∀ c ∈ Nat.toDigits 10 relationId.toNat, c.utf8Size = 1 := fun c hc => by
    have := Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [Char.utf8Size_eq_one_iff]
    exact UInt32.le_trans this.2 (by decide)
  have hsize : (toString relationId.toNat).toUTF8.size = (Nat.toDigits 10 relationId.toNat).length := by
    rw [Nat.toString_eq_ofList_toDigits]
    exact utf8Encode_size_of_ascii _ hdigits
  rw [hsize, Nat.length_toDigits_le_iff (by omega) (by omega)]
  have := relationId.toNat_lt
  omega

/-- The name attribute of a subscription is longest for a ten-digit relation id. -/
theorem nameAttribute_size_le (relationId : UInt32) :
    (Item.attribute 233
        (.scalar (.wstring ("Subscription_" ++ toString relationId.toNat).toUTF8))).encode.size ≤
      (Item.attribute 233
        (.scalar (.wstring ("Subscription_" ++ toString (0x7FFFC001 : UInt32).toNat).toUTF8))).encode.size := by
  have htext : ("Subscription_" ++ toString relationId.toNat).toUTF8.size ≤ 23 := by
    have := relationText_size_le relationId
    simp only [String.toUTF8_eq_toByteArray, String.toByteArray_append, ByteArray.size_append] at *
    have hname : "Subscription_".toByteArray.size = 13 := by decide +kernel
    omega
  have hplan : (Item.attribute 233 (.scalar (.wstring
      ("Subscription_" ++ toString (0x7FFFC001 : UInt32).toNat).toUTF8))).encode.size = 29 := by decide +kernel
  rw [hplan]
  generalize ("Subscription_" ++ toString relationId.toNat).toUTF8 = text at htext
  have hlength : (Vlq.encodeUInt32 (UInt32.ofNat text.size)).size = 1 := by
    rw [Vlq.encodeUInt32, Vlq.encodeNat_size, Vlq.groups, if_pos]
    · rfl
    · simp; omega
  have hid : (Vlq.encodeUInt32 233).size = 2 := by decide +kernel
  simp [Item.encode, Value.encode, PValue.encode, PValue.encodeBody, encodeBytes, ByteArray.size_append, hlength, hid]
  omega

theorem headItems_size_le (request : Request) :
    (encodeItems request.headItems).size ≤ (encodeItems { request with relationId := 0x7FFFC001 }.headItems).size := by
  have := nameAttribute_size_le request.relationId
  simp only [Request.headItems, encodeItems, ByteArray.size_append]
  have hstart : (Item.objectStart request.relationId subscriptionClass 0 0 0).encode.size =
      (Item.objectStart 0x7FFFC001 subscriptionClass 0 0 0).encode.size := by
    simp [Item.encode]
  omega

theorem referenceList_size_le (changeCounter : UInt8) (items : List RefItem) :
    (encodeReferenceList changeCounter items).size ≤ (encodeReferenceList 1 items).size := by
  have h := (Vlq.encodeUInt32_size (listHeader changeCounter)).2
  have hone : (Vlq.encodeUInt32 (listHeader 1)).size = 5 := by decide +kernel
  simp only [encodeReferenceList, encodeUDIntArray, referenceValues, encodeVlqList, ByteArray.size_append,
    List.length_cons]
  omega

/-- No change counter or relation id makes a subscription request longer than the one its
    group was sized as. -/
theorem encodeSubscriptionRequest_size_le (containerId cycleMs : UInt32) (creditLimit : UInt16)
    (items : List RefItem) (relationId : UInt32) (changeCounter : UInt8) :
    (encodeSubscriptionRequest { planRequest containerId cycleMs creditLimit items with
        relationId, changeCounter }).size ≤
      (encodeSubscriptionRequest (planRequest containerId cycleMs creditLimit items)).size := by
  have hhead := headItems_size_le { planRequest containerId cycleMs creditLimit items with relationId, changeCounter }
  have hlist := referenceList_size_le changeCounter items
  simp only [encodeSubscriptionRequest, ByteArray.size_append] at *
  simp only [planRequest, Request.requestSet, Request.tailItems, Request.headItems] at *
  omega

/-! ## The groups -/

/-- The groups are the numbered items, in order; none is empty, and no two items of all of them
    have the same reference id. -/
theorem subscriptionGroups_spec {containerId cycleMs : UInt32} {creditLimit : UInt16}
    {maxRequestBytes overhead : Nat} {items : List RefItem} {groups : List (List RefItem)}
    (h : subscriptionGroups containerId cycleMs creditLimit maxRequestBytes overhead items = .ok groups) :
    items ≠ [] ∧ groups.flatten = numberItems items ∧ (∀ group ∈ groups, group ≠ []) ∧
      (groups.flatten.map (·.referenceId)).Nodup := by
  unfold subscriptionGroups at h
  cases items with
  | nil => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | cons first rest =>
    cases hc : checkReferences (numberItems (first :: rest)) with
    | error message => simp [hc, bind, Except.bind] at h
    | ok =>
      simp only [hc, bind, Except.bind, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      obtain ⟨hflat, hall⟩ := planRequests_spec _ _ _ _ _ h
      exact ⟨by simp, hflat, fun group hmem => (hall group hmem).1, by rw [hflat]; exact checkReferences_ok hc⟩

/-- Whatever change counter and relation id a group's subscription is created with, its request
    frame stays within the limit. -/
theorem subscriptionGroups_fit {containerId cycleMs : UInt32} {creditLimit : UInt16}
    {maxRequestBytes overhead : Nat} {items : List RefItem} {groups : List (List RefItem)}
    (h : subscriptionGroups containerId cycleMs creditLimit maxRequestBytes overhead items = .ok groups)
    (hlimit : 0 < maxRequestBytes) (relationId : UInt32) (changeCounter : UInt8) :
    ∀ group ∈ groups,
      (encodeSubscriptionRequest { planRequest containerId cycleMs creditLimit group with
        relationId, changeCounter }).size + overhead ≤ maxRequestBytes := by
  unfold subscriptionGroups at h
  cases items with
  | nil => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | cons first rest =>
    cases hc : checkReferences (numberItems (first :: rest)) with
    | error message => simp [hc, bind, Except.bind] at h
    | ok =>
      simp only [hc, bind, Except.bind, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      intro group hmem
      have hfit := ((planRequests_spec _ _ _ _ _ h).2 group hmem).2.2 hlimit
      have hle := encodeSubscriptionRequest_size_le containerId cycleMs creditLimit group relationId changeCounter
      simp only at hfit
      omega

end LeanS7CommPlus.Subscription
