import LeanS7CommPlus.TagTree

/-!
# Finding a tag is looking it up in the list of all tags

`findTag` walks to one tag by its name; `programTags` lists every tag, which for a large
array is a long list. For a program whose arrays are regular (`TypesRegular`: the axes in use
come first and hold all elements):

* `findTag_eq`: `findTag` gives exactly the first tag of the list with that name, or none when
  the list has none, whatever characters the member names hold;
* `programTags_nodup`: when no two siblings' names meet (`onePathPerName`), no two tags share a
  name;
* `resolveTag_only`: the tag `resolveTag` gives is in the list, has the name asked for, and is
  the only tag with that name, so a write by name reaches no other variable;
* `resolveTag_self`: every tag of such a program is resolved by its own name;
* `countTags_eq`: `countTags` is the length of the list (for any program).
-/

namespace LeanS7CommPlus

/-! ## Regular arrays -/

def product : List Nat → Nat
  | [] => 1
  | n :: rest => n * product rest

/-- An array whose elements each have a label of their own: the axes in use are the first ones,
    and hold all its elements. A one-dimensional array always is regular. -/
def Extent.Regular : Extent → Prop
  | .grid axes count =>
    count = 0 ∨ (usedAxes axes ≠ [] ∧ (∀ axis ∈ usedAxes axes, 0 < axis.2) ∧
      count ≤ product ((usedAxes axes).map (·.2)))
  | _ => True

instance (extent : Extent) : Decidable extent.Regular := by
  cases extent <;> unfold Extent.Regular <;> infer_instance

/-- Every array of the program is regular. -/
def TypesRegular (types : List TypeObject) : Prop :=
  ∀ type ∈ types, ∀ element ∈ type.vartypes, element.offsets.extent.Regular

instance (types : List TypeObject) : Decidable (TypesRegular types) := by
  unfold TypesRegular; infer_instance

/-- The digits of `position` in the mixed base of the axes' counts. -/
def digits : List (Int × Nat) → Nat → List Nat
  | [], _ => []
  | (_, count) :: rest, position => position % count :: digits rest (position / count)

theorem gridPlaces_digits (position : Nat) : ∀ (used rest : List (Int × Nat)) (carry : Nat),
    (∀ axis ∈ used, 0 < axis.2) → carry < product (used.map (·.2)) →
    used.zip (gridPlaces position (used ++ rest) carry) = used.zip (digits used carry)
  | [], _, _, _, _ => by simp
  | [(lower, count)], [], carry, _, h => by
    have : carry < count := by simpa [product] using h
    simp [gridPlaces, digits, Nat.mod_eq_of_lt this]
  | [(lower, count)], next :: more, carry, hp, h => by
    have hc : 0 < count := hp (lower, count) (by simp)
    simp [gridPlaces, digits, hc]
  | (lower, count) :: next :: more, rest, carry, hp, h => by
    have hc : 0 < count := hp (lower, count) (by simp)
    have hlt : carry / count < product ((next :: more).map (·.2)) := by
      rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]; simpa [product] using h
    have ih := gridPlaces_digits position (next :: more) rest (carry / count)
      (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hlt
    simp only [List.cons_append] at ih ⊢
    simp only [gridPlaces, hc, ite_true, digits, List.zip_cons_cons] at ih ⊢
    rw [ih]

theorem placeOf_digits : ∀ (used : List (Int × Nat)) (position : Nat),
    (∀ axis ∈ used, 0 < axis.2) → position < product (used.map (·.2)) →
    placeOf used ((used.zip (digits used position)).map fun (axis, place) => axis.1 + place) = some position
  | [], position, _, h => by
    have : position = 0 := by simpa [product] using h
    simp [placeOf, this]
  | (lower, count) :: rest, position, hp, h => by
    have hc : 0 < count := hp (lower, count) (by simp)
    have hlt : position / count < product (rest.map (·.2)) := by
      rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]; simpa [product] using h
    have ih := placeOf_digits rest (position / count) (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hlt
    have hm := Nat.mod_lt position hc
    simp only [digits, List.zip_cons_cons, List.map_cons, placeOf]
    rw [ite_eq_left (by omega), ih]
    simp only [Option.map_some, Option.some.injEq]
    have := Nat.mod_add_div position count
    omega

/-- The text of an element's label between its brackets. -/
def Extent.labelText (extent : Extent) (position : Nat) : List Char :=
  (",".intercalate ((extent.indices position).map toString)).toList

theorem label_toList (extent : Extent) (position : Nat) :
    (extent.label position).toList = '[' :: (extent.labelText position ++ [']']) := by
  simp [Extent.label, Extent.labelText]

theorem not_mem_labelText (extent : Extent) (position : Nat) : ']' ∉ extent.labelText position :=
  not_mem_indicesText (by decide) (by decide) (by decide)

/-- An element's label gives its position back. -/
theorem positionOf_labelText {extent : Extent} (hr : extent.Regular) {position : Nat} (h : position < extent.count) :
    extent.positionOf (extent.labelText position) = some position := by
  have hlabel : (extent.label position).toList = '[' :: extent.labelText position ++ [']'] := by
    simp [label_toList]
  have hne : extent.indices position ≠ [] := by
    cases extent with
    | one => simp [Extent.count] at h
    | array lower count => simp [Extent.indices]
    | grid axes count =>
      simp only [Extent.count] at h
      obtain hz | ⟨hu, hp, hc⟩ := hr
      · omega
      · have he : axes = usedAxes axes ++ axes.drop (axes.filter (0 < ·.2)).length := by simp [usedAxes]
        have := gridPlaces_digits position (usedAxes axes) (axes.drop (axes.filter (0 < ·.2)).length) position hp (by omega)
        rw [← he] at this
        simp only [Extent.indices, this]
        cases hx : usedAxes axes with
        | nil => exact absurd hx hu
        | cons a b => simp [digits]
  unfold Extent.positionOf
  rw [show extent.labelText position = (",".intercalate ((extent.indices position).map toString)).toList from rfl,
    parseInts_text _ hne]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases extent with
  | one => simp [Extent.count] at h
  | array lower count =>
    simp only [Extent.indices, Extent.placeOfIndices]
    have e : (lower + (position : Int) - lower).toNat = position := by omega
    rw [ite_eq_left (by omega)]
    simp only [Option.bind_some, e]
    refine ite_eq_left ⟨h, ?_⟩
    simpa [Extent.labelText, Extent.indices] using hlabel
  | grid axes count =>
    simp only [Extent.count] at h
    obtain hz | ⟨hu, hp, hc⟩ := hr
    · omega
    · have he : axes = usedAxes axes ++ axes.drop (axes.filter (0 < ·.2)).length := by simp [usedAxes]
      have := gridPlaces_digits position (usedAxes axes) (axes.drop (axes.filter (0 < ·.2)).length) position hp (by omega)
      rw [← he] at this
      have e : (Extent.grid axes count).placeOfIndices ((Extent.grid axes count).indices position) = some position := by
        simp only [Extent.indices, Extent.placeOfIndices, this, List.reverse_reverse]
        exact placeOf_digits _ _ hp (by omega)
      simp only [e, Option.bind_some]
      rw [ite_eq_left ⟨h, by simpa [Extent.labelText] using hlabel⟩]

theorem positionOf_some {extent : Extent} {text : List Char} {position : Nat}
    (h : extent.positionOf text = some position) :
    position < extent.count ∧ extent.labelText position = text := by
  unfold Extent.positionOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨indices, -, found, -, h⟩ := h
  split at h
  · rename_i hc
    cases h
    refine ⟨hc.1, ?_⟩
    have := hc.2
    rw [label_toList] at this
    simpa using this
  · cases h

/-! ## Name parts -/

theorem dropStart_append : ∀ start rest : List Char, dropStart start (start ++ rest) = some rest
  | [], _ => rfl
  | a :: start, rest => by simp [dropStart, dropStart_append start rest]

theorem dropStart_some : ∀ {start text rest : List Char}, dropStart start text = some rest → text = start ++ rest
  | [], _, _, h => by simpa [dropStart] using h
  | _ :: _, [], _, h => by simp [dropStart] at h
  | a :: start, b :: text, rest, h => by
    simp only [dropStart] at h
    split at h
    · rename_i e; subst e; simp [dropStart_some h]
    · cases h

/-- Two texts that go on from the same labels' ends are the same label. -/
theorem append_close_inj : ∀ {a b r s : List Char}, ']' ∉ a → ']' ∉ b →
    a ++ ']' :: r = b ++ ']' :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by simp at h; exact absurd (by simp [← h.1]) hb
  | c :: a, [], _, _, ha, _, h => by simp at h; exact absurd (by simp [h.1]) ha
  | c :: a, d :: b, r, s, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := append_close_inj (fun e => ha (by simp [e])) (fun e => hb (by simp [e])) h
    exact ⟨rfl, rfl⟩

theorem splitClose (body : List Char) :
    (∃ more, body = body.takeWhile (· ≠ ']') ++ ']' :: more ∧ body.dropWhile (· ≠ ']') = ']' :: more ∧
      ']' ∉ body.takeWhile (· ≠ ']')) ∨ (body.dropWhile (· ≠ ']') = [] ∧ ']' ∉ body) := by
  induction body with
  | nil => simp
  | cons c body ih =>
    by_cases h : c = ']'
    · subst h; left; exact ⟨body, by simp⟩
    · rcases ih with ⟨more, h1, h2, h3⟩ | ⟨h1, h2⟩
      · left
        refine ⟨more, ?_, by simpa [h] using h2, ?_⟩
        · simp only [ne_eq, decide_not, h, decide_false, Bool.not_false, List.takeWhile_cons_of_pos, List.cons_append]
          simpa using h1
        · simp only [ne_eq, decide_not, h, decide_false, Bool.not_false, List.takeWhile_cons_of_pos, List.mem_cons, not_or]
          exact ⟨fun e => h e.symm, by simpa using h3⟩
      · right
        exact ⟨by simpa [h] using h1, by simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, h2⟩⟩

theorem itemNamed_label {extent : Extent} (hr : extent.Regular) {position : Nat} (h : position < extent.count)
    (more : List Char) :
    itemNamed extent ((extent.label position).toList ++ more) = some (position, more) := by
  have hc := not_mem_labelText extent position
  have e : (extent.label position).toList ++ more = '[' :: (extent.labelText position ++ ']' :: more) := by
    simp [label_toList]
  rw [e]
  simp only [itemNamed]
  rcases splitClose (extent.labelText position ++ ']' :: more) with ⟨m, h1, h2, h3⟩ | ⟨-, h2⟩
  · obtain ⟨ht, rfl⟩ := append_close_inj hc h3 h1
    rw [h2, ← ht]
    simp [positionOf_labelText hr h]
  · exact absurd (by simp) h2

theorem itemNamed_some {extent : Extent} {rest more : List Char} {position : Nat}
    (h : itemNamed extent rest = some (position, more)) :
    position < extent.count ∧ rest = (extent.label position).toList ++ more := by
  unfold itemNamed at h
  split at h
  · rename_i body
    dsimp only at h
    split at h
    · rename_i m hd
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨p, hp, rfl, rfl⟩ := h
      obtain ⟨hlt, ht⟩ := positionOf_some hp
      refine ⟨hlt, ?_⟩
      rcases splitClose body with ⟨m', h1, h2, -⟩ | ⟨h1, -⟩
      · rw [h2] at hd
        cases hd
        rw [label_toList, ht]
        simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and]
        exact h1
      · rw [h1] at hd; cases hd
    · cases h
  · cases h

/-! ## The list of tags, one step at a time -/

theorem tagsBelow_succ (types : List TypeObject) (fuel : Nat) (place : Place) :
    tagsBelow types (fuel + 1) place =
      match memberType types place.node with
      | some type =>
        if type.members.isEmpty then place.tag.toList
        else type.members.flatMap fun (element, name) => tagsBelow types fuel (place.member element name)
      | none =>
        match place.node with
        | .member element =>
          if element.offsets.extent.count = 0 then place.tag.toList
          else (List.range element.offsets.extent.count).flatMap fun position =>
            tagsBelow types fuel (place.item types element position)
        | _ => place.tag.toList := by
  rw [show tagsBelow types (fuel + 1) place = match place.children types with
      | [] => place.tag.toList
      | children => children.flatMap (tagsBelow types fuel) from rfl]
  unfold Place.children
  cases memberType types place.node with
  | some type =>
    simp only
    cases hm : type.members with
    | nil => simp
    | cons a b => simp [List.flatMap_map, List.flatMap_cons]
  | none =>
    simp only
    cases place.node with
    | member element =>
      simp only
      cases hc : element.offsets.extent.count with
      | zero => simp
      | succ n =>
        simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false, List.range_succ_eq_map,
          List.map_cons, List.flatMap_cons, List.flatMap_map, List.map_map, Function.comp_def]
    | root _ => simp
    | item _ _ => simp

theorem tag_name {place : Place} {tag : Tag} (h : place.tag = some tag) : tag.name = place.name := by
  unfold Place.tag at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem member_name (place : Place) (element : VartypeElement) (name : String) :
    (place.member element name).name.toList = place.name.toList ++ '.' :: name.toList := by
  simp [Place.member]

theorem item_name (types : List TypeObject) (place : Place) (element : VartypeElement) (position : Nat) :
    (place.item types element position).name.toList =
      place.name.toList ++ (element.offsets.extent.label position).toList := by
  simp [Place.item]

theorem partEnds_label (extent : Extent) (position : Nat) (rest : List Char) :
    partEnds ((extent.label position).toList ++ rest) = true := by
  simp [label_toList, partEnds]

/-- The name of a tag goes on from the name of every place above it, at the end of a name part. -/
theorem tagsBelow_name (types : List TypeObject) : ∀ (fuel : Nat) (place : Place) (tag : Tag),
    tag ∈ tagsBelow types fuel place →
    ∃ rest, tag.name.toList = place.name.toList ++ rest ∧ partEnds rest = true
  | 0, _, _, h => by simp [tagsBelow] at h
  | fuel + 1, place, tag, h => by
    have here : tag ∈ place.tag.toList → ∃ rest, tag.name.toList = place.name.toList ++ rest ∧ partEnds rest = true := by
      intro h
      exact ⟨[], by simp [tag_name (Option.mem_toList.mp h)], rfl⟩
    rw [tagsBelow_succ] at h
    split at h
    · split at h
      · exact here h
      · simp only [List.mem_flatMap] at h
        obtain ⟨⟨element, name⟩, _, h⟩ := h
        obtain ⟨rest, hn, _⟩ := tagsBelow_name types fuel _ tag h
        exact ⟨'.' :: name.toList ++ rest, by rw [hn, member_name]; simp, by simp [partEnds]⟩
    · split at h
      · split at h
        · exact here h
        · simp only [List.mem_flatMap] at h
          obtain ⟨position, _, h⟩ := h
          obtain ⟨rest, hn, _⟩ := tagsBelow_name types fuel _ tag h
          exact ⟨_, by rw [hn, item_name, List.append_assoc], partEnds_label _ _ _⟩
      · exact here h

/-! ## Finding is looking up -/

attribute [local irreducible] VartypeElement.offsets

/-- The element of a member node is regular. -/
def NodeRegular : Node → Prop
  | .member element => element.offsets.extent.Regular
  | _ => True

theorem findType_mem {types : List TypeObject} {typeId : UInt32} {type : TypeObject}
    (h : findType types typeId = some type) : type ∈ types := List.mem_of_find?_eq_some h

theorem memberType_mem {types : List TypeObject} {node : Node} {type : TypeObject}
    (h : memberType types node = some type) : type ∈ types := by
  cases node with
  | root typeId => exact findType_mem h
  | member element =>
    simp only [memberType] at h
    split at h
    · cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact findType_mem h
  | item element position =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact findType_mem h

theorem members_regular {types : List TypeObject} (hr : TypesRegular types) {type : TypeObject}
    (h : type ∈ types) {entry : VartypeElement × String} (he : entry ∈ type.members) :
    NodeRegular (.member entry.1) :=
  hr type h entry.1 (List.of_mem_zip he).1

/-- Whether a tag's name is a place's name followed by `rest`. -/
def named (place : Place) (rest : List Char) (tag : Tag) : Bool :=
  tag.name.toList == place.name.toList ++ rest

theorem find?_tag (place : Place) (rest : List Char) :
    place.tag.toList.find? (named place rest) = if rest.isEmpty then place.tag else none := by
  cases h : place.tag with
  | none => simp
  | some tag =>
    cases rest <;> simp [named, tag_name h]

theorem findSome?_only {α β : Type} {f : α → Option β} {a : α} : ∀ {l : List α}, a ∈ l →
    (∀ b ∈ l, b ≠ a → f b = none) → l.findSome? f = f a
  | [], h, _ => by simp at h
  | b :: l, h, hf => by
    rw [List.findSome?_cons]
    by_cases e : b = a
    · subst e
      cases hb : f b with
      | some _ => rfl
      | none =>
        simp only
        rw [List.findSome?_eq_none_iff]
        intro c hc
        by_cases e : c = b
        · rw [e, hb]
        · exact hf c (List.mem_cons_of_mem _ hc) e
    · rw [hf b (by simp) e]
      simp only
      refine findSome?_only ?_ fun c hc => hf c (List.mem_cons_of_mem _ hc)
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm e
      · exact h

theorem findSome?_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (by simp),
      findSome?_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **Finding below a place**: the walk gives the first tag of the list below the place whose
    name is the place's followed by `rest`. -/
theorem findBelow_eq (types : List TypeObject) (hr : TypesRegular types) :
    ∀ (fuel : Nat) (place : Place) (rest : List Char), NodeRegular place.node →
      findBelow types fuel place rest = (tagsBelow types fuel place).find? (named place rest)
  | 0, _, _, _ => by simp [findBelow, tagsBelow]
  | fuel + 1, place, rest, hn => by
    rw [tagsBelow_succ]
    unfold findBelow
    cases hm : memberType types place.node with
    | some type =>
      simp only
      split
      · exact (find?_tag place rest).symm
      · rw [List.find?_flatMap]
        refine findSome?_congr fun entry he => ?_
        obtain ⟨element, name⟩ := entry
        have hreg : NodeRegular (place.member element name).node := members_regular hr (memberType_mem hm) he
        -- A tag below the member whose name is asked for gives what follows the member's name.
        have hits : ∀ tag ∈ tagsBelow types fuel (place.member element name), named place rest tag = true →
            ∃ more, rest = '.' :: name.toList ++ more ∧ partEnds more = true := by
          intro tag ht hnamed
          obtain ⟨more, h1, h2⟩ := tagsBelow_name types fuel _ tag ht
          refine ⟨more, ?_, h2⟩
          simp only [named, beq_iff_eq, h1, member_name, List.append_assoc, List.append_cancel_left_eq] at hnamed
          simpa using hnamed.symm
        cases ha : dropStart ('.' :: name.toList) rest with
        | none =>
          simp only
          rw [eq_comm, List.find?_eq_none]
          intro tag ht hnamed
          obtain ⟨more, h1, -⟩ := hits tag ht hnamed
          rw [h1, dropStart_append] at ha
          cases ha
        | some more =>
          have hrest := dropStart_some ha
          simp only
          split
          · rw [findBelow_eq types hr fuel _ more hreg]
            congr 1
            funext tag
            simp [named, member_name, hrest]
          · rename_i hp
            rw [eq_comm, List.find?_eq_none]
            intro tag ht hnamed
            obtain ⟨more', h1, h2⟩ := hits tag ht hnamed
            rw [h1, dropStart_append] at ha
            cases ha
            exact hp h2
    | none =>
      simp only
      cases hnode : place.node with
      | member element =>
        simp only
        rw [hnode] at hn
        split
        · exact (find?_tag place rest).symm
        · rw [List.find?_flatMap]
          have hits : ∀ position, ∀ tag ∈ tagsBelow types fuel (place.item types element position),
              named place rest tag = true → ∃ more, rest = (element.offsets.extent.label position).toList ++ more := by
            intro position tag ht hnamed
            obtain ⟨more, h1, -⟩ := tagsBelow_name types fuel _ tag ht
            refine ⟨more, ?_⟩
            simp only [named, beq_iff_eq, h1, item_name, List.append_assoc, List.append_cancel_left_eq] at hnamed
            exact hnamed.symm
          cases hi : itemNamed element.offsets.extent rest with
          | none =>
            simp only
            rw [eq_comm, List.findSome?_eq_none_iff]
            intro position hpos
            rw [List.find?_eq_none]
            intro tag ht hnamed
            obtain ⟨more, h1⟩ := hits position tag ht hnamed
            rw [h1, itemNamed_label hn (List.mem_range.mp hpos)] at hi
            cases hi
          | some found =>
            obtain ⟨position, more⟩ := found
            obtain ⟨hlt, hrest⟩ := itemNamed_some hi
            simp only
            rw [findSome?_only (List.mem_range.mpr hlt)]
            · rw [findBelow_eq types hr fuel _ more (by simp [Place.item, NodeRegular])]
              congr 1
              funext tag
              simp [named, item_name, hrest]
            · intro other hother hne
              rw [List.find?_eq_none]
              intro tag ht hnamed
              obtain ⟨more', h1⟩ := hits other tag ht hnamed
              rw [h1, itemNamed_label hn (List.mem_range.mp hother)] at hi
              cases hi
              exact hne rfl
      | root _ => exact (find?_tag place rest).symm
      | item _ _ => exact (find?_tag place rest).symm

/-- **Finding a tag by its name** gives the first tag of the program's list with that name, or
    none when the list has none. -/
theorem findTag_eq (types : List TypeObject) (hr : TypesRegular types) (roots : List Root) (name : String) :
    findTag types roots name = (programTags types roots).find? (·.name == name) := by
  unfold findTag programTags
  rw [List.find?_flatMap]
  refine findSome?_congr fun root _ => ?_
  cases ha : dropStart root.1.toList name.toList with
  | none =>
    simp only
    rw [eq_comm, List.find?_eq_none]
    intro tag ht hname
    obtain ⟨rest, h1, -⟩ := tagsBelow_name types _ _ tag ht
    rw [beq_iff_eq] at hname
    rw [← hname, h1, show (Root.place root).name = root.1 from rfl, dropStart_append] at ha
    cases ha
  | some rest =>
    simp only
    rw [findBelow_eq types hr _ _ rest (by simp [Root.place, NodeRegular])]
    congr 1
    funext tag
    rw [named, show (Root.place root).name = root.1 from rfl, ← dropStart_some ha, Bool.eq_iff_iff]
    simp [String.toList_inj]

/-! ## Counting -/

theorem leafType_tag (place : Place) : place.tag.toList.length = if (leafType place.node).isSome then 1 else 0 := by
  unfold Place.tag
  cases leafType place.node <;> simp

theorem countBelow_eq (types : List TypeObject) : ∀ (fuel : Nat) (place : Place),
    countBelow types fuel place.node = (tagsBelow types fuel place).length
  | 0, _ => rfl
  | fuel + 1, place => by
    rw [tagsBelow_succ]
    unfold countBelow
    cases hm : memberType types place.node with
    | some type =>
      simp only
      split
      · exact (leafType_tag place).symm
      · rw [List.length_flatMap]
        congr 1
        refine List.map_congr_left fun entry _ => ?_
        exact countBelow_eq types fuel (place.member entry.1 entry.2)
    | none =>
      simp only
      cases hnode : place.node with
      | member element =>
        simp only
        split
        · rw [← hnode]; exact (leafType_tag place).symm
        · rw [List.length_flatMap]
          have hconst : ∀ position, countBelow types fuel (.item element position) = countBelow types fuel (.item element 0) := by
            intro position
            cases fuel with
            | zero => rfl
            | succ fuel => rfl
          have : (List.range element.offsets.extent.count).map
              (fun position => (tagsBelow types fuel (place.item types element position)).length) =
              List.replicate element.offsets.extent.count (countBelow types fuel (.item element 0)) := by
            rw [List.eq_replicate_iff]
            refine ⟨by simp, fun b hb => ?_⟩
            simp only [List.mem_map] at hb
            obtain ⟨position, _, rfl⟩ := hb
            rw [← countBelow_eq types fuel (place.item types element position)]
            exact hconst position
          rw [this, List.sum_replicate_nat]
      | root _ => have h := leafType_tag place; rw [hnode] at h; exact h.symm
      | item _ _ => have h := leafType_tag place; rw [hnode] at h; exact h.symm

/-- **Counting without expanding arrays** gives the length of the list of tags. -/
theorem countTags_eq (types : List TypeObject) (roots : List Root) :
    countTags types roots = (programTags types roots).length := by
  unfold countTags programTags
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun root _ => ?_
  exact countBelow_eq types _ (Root.place root)

/-! ## One path per name -/

theorem goesOn_of_append {start rest : List Char} (hp : partEnds rest = true) (hne : rest ≠ []) :
    goesOn start (start ++ rest) = true := by
  unfold goesOn
  rw [dropStart_append]
  cases rest with
  | nil => exact absurd rfl hne
  | cons c rest => simpa [partEnds] using hp

/-- Two texts that go on from two names to the same text: the names are equal or one goes on
    from the other. -/
theorem meet_of_append : ∀ {a b r s : List Char}, partEnds r = true → partEnds s = true → a ++ r = b ++ s →
    a = b ∨ goesOn a b = true ∨ goesOn b a = true := by
  intro a b r s hr hs h
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · cases m with
    | nil => simp
    | cons c m => exact .inr (.inl (goesOn_of_append (by simpa [partEnds] using hr) (by simp)))
  · cases m with
    | nil => simp
    | cons c m => exact .inr (.inr (goesOn_of_append (by simpa [partEnds] using hs) (by simp)))

/-! ## Inside a struct or array -/

theorem goesOn_iff {start name : List Char} :
    goesOn start name = true ↔ ∃ rest, rest ≠ [] ∧ partEnds rest = true ∧ name = start ++ rest := by
  constructor
  · intro h
    unfold goesOn at h
    split at h
    · rename_i c rest hd
      exact ⟨c :: rest, by simp, by simpa [partEnds] using h, dropStart_some hd⟩
    · cases h
  · rintro ⟨rest, hne, hp, rfl⟩
    exact goesOn_of_append hp hne

theorem goesOn_append {start name rest : List Char} (h : goesOn start name = true) :
    goesOn start (name ++ rest) = true := by
  obtain ⟨m, hne, hp, rfl⟩ := goesOn_iff.mp h
  refine goesOn_iff.mpr ⟨m ++ rest, by simp [hne], ?_, by simp⟩
  cases m with
  | nil => exact absurd rfl hne
  | cons c m => simpa [partEnds] using hp

/-- Looking only where the path leads gives every tag inside it: at or below a place, exactly the
    tags whose name goes on from the path. -/
theorem tagsInsideBelow_eq (types : List TypeObject) (path : List Char) : ∀ (fuel : Nat) (place : Place),
    tagsInsideBelow types path fuel place = (tagsBelow types fuel place).filter (goesOn path ·.name.toList)
  | 0, _ => by simp [tagsInsideBelow, tagsBelow]
  | fuel + 1, place => by
    unfold tagsInsideBelow
    simp only
    split
    · rename_i h
      rw [eq_comm, List.filter_eq_self]
      intro tag ht
      obtain ⟨rest, hn, -⟩ := tagsBelow_name types _ _ tag ht
      rw [hn]
      exact goesOn_append h
    · rename_i hout
      split
      · rename_i hon
        rw [show tagsBelow types (fuel + 1) place = match place.children types with
          | [] => place.tag.toList
          | children => children.flatMap (tagsBelow types fuel) from rfl]
        have hchildren : ∀ children : List Place, children.flatMap (tagsInsideBelow types path fuel) =
            (children.flatMap (tagsBelow types fuel)).filter (goesOn path ·.name.toList) := by
          intro children
          rw [List.filter_flatMap]
          congr 1
          funext child
          exact tagsInsideBelow_eq types path fuel child
        split
        · rename_i hnil
          rw [hnil, eq_comm]
          simp only [List.flatMap_nil, List.filter_eq_nil_iff]
          intro tag ht hgo
          rw [tag_name (Option.mem_toList.mp ht)] at hgo
          exact hout hgo
        · exact hchildren _
      · rename_i hon
        rw [eq_comm, List.filter_eq_nil_iff]
        intro tag ht hgo
        obtain ⟨rest, hn, hp⟩ := tagsBelow_name types _ _ tag ht
        obtain ⟨more, -, hm, he⟩ := goesOn_iff.mp hgo
        rcases meet_of_append hp hm (hn.symm.trans he) with h | h | h
        · exact hon (by simp [h])
        · exact hon (by simp [h])
        · exact hout h

/-- **The tags inside a struct or array** are exactly the program's tags whose name goes on from
    its name with a `.` or a `[`, in the program's order. -/
theorem tagsInside_eq (types : List TypeObject) (roots : List Root) (path : String) :
    tagsInside types roots path = (programTags types roots).filter (goesOn path.toList ·.name.toList) := by
  unfold tagsInside programTags
  rw [List.filter_flatMap]
  congr 1
  funext root
  exact tagsInsideBelow_eq types _ _ _

/-- A tag is not inside itself, so a name is never both a tag's and that of a struct it is in. -/
theorem goesOn_irrefl (name : List Char) : goesOn name name = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨rest, hne, -, he⟩ := goesOn_iff.mp h
  exact hne (by simpa using he)

/-! ## The place with a name -/

/-- A child's name goes on from its parent's with a `.` or a `[`. -/
theorem children_name {types : List TypeObject} {place child : Place} (h : child ∈ place.children types) :
    goesOn place.name.toList child.name.toList = true := by
  unfold Place.children at h
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨⟨element, name⟩, -, rfl⟩ := h
    exact goesOn_iff.mpr ⟨_, by simp, by simp [partEnds], member_name _ _ _⟩
  · split at h
    · simp only [List.mem_map] at h
      obtain ⟨position, -, rfl⟩ := h
      refine goesOn_iff.mpr ⟨_, by simp [label_toList], ?_, item_name _ _ _ _⟩
      simpa using partEnds_label _ _ []
    · simp at h

theorem findPlaceBelow_name (types : List TypeObject) : ∀ (fuel : Nat) (place found : Place) (rest : List Char),
    findPlaceBelow types fuel place rest = some found → found.name.toList = place.name.toList ++ rest
  | 0, _, _, _, h => by simp [findPlaceBelow] at h
  | fuel + 1, place, found, rest, h => by
    unfold findPlaceBelow at h
    split at h
    · rename_i he
      cases h
      simp [List.isEmpty_iff.mp he]
    · split at h
      · obtain ⟨⟨element, name⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
        simp only at h
        split at h
        · rename_i more hd
          split at h
          · rw [findPlaceBelow_name types fuel _ found more h, member_name, dropStart_some hd]
            simp
          · cases h
        · cases h
      · split at h
        · split at h
          · rename_i position more hi
            rw [findPlaceBelow_name types fuel _ found more h, item_name, (itemNamed_some hi).2, List.append_assoc]
          · cases h
        · cases h

/-- The place found by a name has that name. -/
theorem findPlace_name {types : List TypeObject} {roots : List Root} {path : String} {place : Place}
    (h : findPlace types roots path = some place) : place.name = path := by
  obtain ⟨root, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i rest hd
    have := findPlaceBelow_name types _ _ place rest h
    rw [show (Root.place root).name = root.1 from rfl, ← dropStart_some hd] at this
    exact String.toList_inj.mp this
  · cases h

/-- One level below a path lists only names that go on from it (`symbolChildren`). -/
theorem symbolChildren_names {types : List TypeObject} {roots : List Root} {path : String} {nodes : List SymbolNode}
    (hp : path.isEmpty = false) (h : symbolChildren types roots path = .ok nodes) :
    ∀ node ∈ nodes, goesOn path.toList node.name.toList = true := by
  unfold symbolChildren at h
  rw [hp] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i place hf
    split at h
    · cases h
    · cases h
      intro node hn
      simp only [List.mem_map] at hn
      obtain ⟨child, hc, rfl⟩ := hn
      rw [← findPlace_name hf]
      exact children_name hc

/-- The tags at or below a path (`symbolLeaves`) are the path itself or go on from it. -/
theorem symbolLeaves_names {types : List TypeObject} {roots : List Root} {path : String} {tags : List Tag}
    (hp : path.isEmpty = false) (h : symbolLeaves types roots path = .ok tags) :
    ∀ tag ∈ tags, tag.name = path ∨ goesOn path.toList tag.name.toList = true := by
  unfold symbolLeaves at h
  rw [hp] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i place hf
    cases h
    intro tag ht
    obtain ⟨rest, hn, he⟩ := tagsBelow_name types _ _ tag ht
    rw [findPlace_name hf] at hn
    by_cases hr : rest = []
    · subst hr
      exact .inl (String.toList_inj.mp (by simpa using hn))
    · exact .inr (goesOn_iff.mpr ⟨rest, hr, he, hn⟩)

/-- Counting without expanding arrays gives the number of tags listed, for every path, and fails
    for the same paths. -/
theorem symbolCount_eq (types : List TypeObject) (roots : List Root) (path : String) :
    symbolCount types roots path = (symbolLeaves types roots path).map List.length := by
  unfold symbolCount symbolLeaves
  split
  · simp [Except.map, countTags_eq]
  · split
    · rfl
    · simp [Except.map, countBelow_eq]

/-- Two siblings whose names do not meet have no tag name in common. -/
def Apart (a b : String) : Prop :=
  ∀ r s : List Char, partEnds r = true → partEnds s = true → a.toList ++ r ≠ b.toList ++ s

theorem namesMeet_pairwise : ∀ {names : List String}, namesMeet names = false → names.Pairwise Apart
  | [], _ => .nil
  | name :: rest, h => by
    simp only [namesMeet, Bool.or_eq_false_iff, List.any_eq_false] at h
    refine .cons (fun other ho r s hr hs he => ?_) (namesMeet_pairwise h.2)
    have := h.1 other ho
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
    rcases meet_of_append hr hs he with e | e | e
    · exact this.1.1 (String.toList_inj.mp e)
    · exact this.1.2 e
    · exact this.2 e

theorem nodup_flatMap {α β γ : Type} {f : α → List β} {g : β → γ} : ∀ {l : List α},
    (∀ a ∈ l, ((f a).map g).Nodup) → l.Pairwise (fun a b => ∀ x ∈ f a, ∀ y ∈ f b, g x ≠ g y) →
    ((l.flatMap f).map g).Nodup
  | [], _, _ => by simp
  | a :: l, h, hp => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    refine ⟨h a (by simp), nodup_flatMap (fun b hb => h b (List.mem_cons_of_mem _ hb)) h2, ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, ⟨b, hb, hy⟩, rfl⟩ := hy
    exact h1 b hb x hx y hy

theorem tag_nodup (place : Place) : (place.tag.toList.map (·.name)).Nodup := by
  cases place.tag <;> simp

theorem tagsBelow_nodup (types : List TypeObject) (hr : TypesRegular types) :
    ∀ (fuel : Nat) (place : Place), NodeRegular place.node → namesApart types fuel place.node = true →
      ((tagsBelow types fuel place).map (·.name)).Nodup
  | 0, _, _, _ => by simp [tagsBelow]
  | fuel + 1, place, hn, h => by
    rw [tagsBelow_succ]
    unfold namesApart at h
    cases hm : memberType types place.node with
    | some type =>
      rw [hm] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      simp only
      split
      · exact tag_nodup place
      · refine nodup_flatMap (fun entry he => ?_) ?_
        · exact tagsBelow_nodup types hr fuel _ (members_regular hr (memberType_mem hm) he) (h.2 entry he)
        · refine (List.pairwise_map.mp (namesMeet_pairwise h.1)).imp fun {a b} hab x hx y hy e => ?_
          obtain ⟨r, h1, h2⟩ := tagsBelow_name types fuel _ x hx
          obtain ⟨s, h3, h4⟩ := tagsBelow_name types fuel _ y hy
          rw [e, h3, member_name, member_name] at h1
          simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq, true_and] at h1
          exact hab r s h2 h4 h1.symm
    | none =>
      rw [hm] at h
      simp only at h ⊢
      cases hnode : place.node with
      | member element =>
        rw [hnode] at hn h
        simp only at h ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        split
        · exact tag_nodup place
        · rename_i hc
          have h := h.resolve_left hc
          refine nodup_flatMap (fun position _ => ?_) ?_
          · refine tagsBelow_nodup types hr fuel _ (by simp [Place.item, NodeRegular]) ?_
            cases fuel <;> exact h
          · refine (List.nodup_range (n := element.offsets.extent.count)).imp_of_mem fun {a b} ha hb hab x hx y hy e => ?_
            obtain ⟨r, h1, -⟩ := tagsBelow_name types fuel _ x hx
            obtain ⟨s, h3, -⟩ := tagsBelow_name types fuel _ y hy
            rw [e, h3, item_name, item_name] at h1
            simp only [List.append_assoc, List.append_cancel_left_eq] at h1
            have ia := itemNamed_label hn (List.mem_range.mp ha) r
            rw [← h1, itemNamed_label hn (List.mem_range.mp hb) s] at ia
            cases ia
            exact hab rfl
      | root _ => exact tag_nodup place
      | item _ _ => exact tag_nodup place

/-- **One path per name**: when no two siblings' names meet, no two tags share a name. -/
theorem programTags_nodup (types : List TypeObject) (hr : TypesRegular types) (roots : List Root)
    (h : onePathPerName types roots = true) : ((programTags types roots).map (·.name)).Nodup := by
  simp only [onePathPerName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine nodup_flatMap (fun root hroot => ?_) ?_
  · exact tagsBelow_nodup types hr _ _ (by simp [Root.place, NodeRegular]) (h.2 root hroot)
  · refine (List.pairwise_map.mp (namesMeet_pairwise h.1)).imp fun {a b} hab x hx y hy e => ?_
    obtain ⟨r, h1, h2⟩ := tagsBelow_name types _ _ x hx
    obtain ⟨s, h3, h4⟩ := tagsBelow_name types _ _ y hy
    rw [e, h3] at h1
    exact hab r s h2 h4 h1.symm

theorem eq_of_nodup_names {tags : List Tag} (h : (tags.map (·.name)).Nodup) {a b : Tag} (ha : a ∈ tags)
    (hb : b ∈ tags) (e : a.name = b.name) : a = b := by
  induction tags with
  | nil => cases ha
  | cons t tags ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · rw [ea, eb]
    · exact absurd (by rw [← ea, e]) (h.1 b hb)
    · exact absurd (by rw [← eb, e]) (h.1 a ha)
    · exact ih h.2 ha hb

/-- **A tag is resolved to the only one with its name**: it is in the program's list, has the
    name asked for, and no other tag has that name. -/
theorem resolveTag_only (types : List TypeObject) (hr : TypesRegular types) (roots : List Root) (name : String)
    (tag : Tag) (h : resolveTag types roots name = .ok tag) :
    tag ∈ programTags types roots ∧ tag.name = name ∧
      ∀ other ∈ programTags types roots, other.name = name → other = tag := by
  unfold resolveTag at h
  split at h
  · rename_i hone
    split at h
    · rename_i found hf
      cases h
      rw [findTag_eq types hr] at hf
      have hm := List.mem_of_find?_eq_some hf
      have hname : tag.name = name := by simpa using List.find?_some hf
      exact ⟨hm, hname, fun other ho hn =>
        eq_of_nodup_names (programTags_nodup types hr roots hone) ho hm (hn.trans hname.symm)⟩
    · cases h
  · split at h
    · rename_i found hf
      cases h
      have key : ∀ t, t ∈ programTags types roots ∧ t.name = name ↔ t = tag := by
        intro t
        have : t ∈ (programTags types roots).filter (·.name == name) ↔ t ∈ [tag] := by rw [hf]
        simpa using this
      have := (key tag).mpr rfl
      exact ⟨this.1, this.2, fun other ho hn => (key other).mp ⟨ho, hn⟩⟩
    · cases h
    · cases h

/-- **Every tag resolves by its own name** when no two siblings' names meet. -/
theorem resolveTag_self (types : List TypeObject) (hr : TypesRegular types) (roots : List Root)
    (hone : onePathPerName types roots = true) (tag : Tag) (h : tag ∈ programTags types roots) :
    resolveTag types roots tag.name = .ok tag := by
  unfold resolveTag
  rw [ite_eq_left hone, findTag_eq types hr]
  cases hf : (programTags types roots).find? (·.name == tag.name) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf tag h)
  | some found =>
    have hm := List.mem_of_find?_eq_some hf
    have hname : found.name = tag.name := by simpa using List.find?_some hf
    rw [eq_of_nodup_names (programTags_nodup types hr roots hone) hm h hname]

end LeanS7CommPlus
