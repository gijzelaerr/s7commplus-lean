import LeanS7CommPlus.IntText
import LeanS7CommPlus.TagValues

/-!
# Structs and arrays

How s7commplus's `read_value` puts the leaves of a struct or array together and `write_value`
takes such a value apart again (`s7commplus.values`, `assemble` and `split`). The tag catalog
lists one tag per scalar leaf, so `DB.s.arr[1].x` is a leaf below `DB.s`. `integration/fuzz.py`
compares both directions with s7commplus.

A name below the struct is a path of member names and array indices (`parsePath`). Both
functions work on one level at a time: the first steps of all paths (`heads`) are the members or
elements there, and `below` are the paths that go on inside one of them.

* `parsePath_renderPath`: the text of a path is split back into that path;
* `split_assemble`: taking apart what was put together gives every leaf its own value back,
  whatever the nesting and the array bounds;
* `split_sublist`: only leaves of the struct are written, each at most once and in the catalog's order;
* `writeStructure_readStructure`: with `TagValues`, a struct or array that was read can be
  written back, and every leaf then holds the value that was read.

The one condition is on DTLs, which become a date and time of whole microseconds with its own
weekday: `DtlsExact` says that no DTL in the struct holds anything else.
-/

namespace LeanS7CommPlus.TagStructures

open LeanS7

/-! ## Paths -/

/-- One step below a struct or array: a member, or an element by its index per dimension. -/
inductive Step where
  | member (name : String)
  | index (indices : List Int)
  deriving DecidableEq, Repr

abbrev Path := List Step

def Step.render : Step → String
  | .member name => "." ++ name
  | .index indices => "[" ++ ",".intercalate (indices.map toString) ++ "]"

/-- The text of a path (`values._render`). -/
def renderPath (path : Path) : String := String.join (path.map Step.render)

/-- An index: an optional `-` and at least one digit. -/
def parseIndex (chars : List Char) : Option Int :=
  let digits := match chars with
    | '-' :: rest => rest
    | _ => chars
  if digits ≠ [] ∧ digits.all Char.isDigit then parseIntChars chars else none

/-- A character of a member name. -/
def nameChar (c : Char) : Bool := c ≠ '.' && c ≠ '[' && c ≠ ']'

/-- The steps of the text after the struct's name (`values._member_path`); `fuel` bounds
    their number. -/
def parsePathChars : Nat → List Char → Option Path
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, '.' :: rest =>
    let name := rest.takeWhile nameChar
    if name = [] then none
    else (parsePathChars fuel (rest.dropWhile nameChar)).map (.member (String.ofList name) :: ·)
  | fuel + 1, '[' :: rest =>
    match rest.dropWhile (· ≠ ']') with
    | ']' :: more =>
      match ((rest.takeWhile (· ≠ ']')).splitOn ',').mapM parseIndex with
      | some indices => (parsePathChars fuel more).map (.index indices :: ·)
      | none => none
    | _ => none
  | _ + 1, _ :: _ => none

def parsePath (text : String) : Option Path := parsePathChars text.toList.length text.toList

/-- The path of catalog name `name` below `pre`. -/
def memberPath (pre name : String) : Option Path :=
  let chars := name.toList.drop pre.toList.length
  parsePathChars chars.length chars

/-! ## One level at a time -/

section Level
variable {κ : Type} [DecidableEq κ] {β : Type}

/-- The distinct first keys, in order of first appearance. -/
def heads : List (List κ × β) → List κ
  | [] => []
  | ([], _) :: rest => heads rest
  | (k :: _, _) :: rest => k :: (heads rest).filter (· ≠ k)

/-- What follows the first key `k`. -/
def below (k : κ) (entries : List (List κ × β)) : List (List κ × β) :=
  entries.filterMap fun
    | (h :: t, b) => if h = k then some (t, b) else none
    | ([], _) => none

end Level

/-! ## Values -/

/-- A date and time (`datetime.datetime`), in microseconds. -/
structure Moment where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  micro : Nat
  deriving DecidableEq, Repr

/-- A Python value of a tag, struct or array, with `α` for the value of a leaf. A `dict`'s
    integer key `i` is the element index `[i]`. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | moment (value : Moment)
  | dict (members : List (Step × Tree α))
  | list (elements : List (Tree α))

/-- What a DTL needs to know of a leaf: its number, if it is one, and the leaf of a number. -/
class LeafNumber (α : Type) where
  number : α → Option Int
  ofNat : Nat → α
  number_ofNat : ∀ n, number (ofNat n) = some (Int.ofNat n)

export LeafNumber (number)

/-- The members of a DTL, in their order in memory. -/
def dtlNames : List Step :=
  ["YEAR", "MONTH", "DAY", "WEEKDAY", "HOUR", "MINUTE", "SECOND", "NANOSECOND"].map .member

/-- Whether the members at a node are exactly a DTL's. -/
def isDtl (steps : List Step) : Bool :=
  steps.all (dtlNames.contains ·) && dtlNames.all (steps.contains ·)

/-- A date and time `datetime.datetime` accepts. -/
def Moment.valid (m : Moment) : Bool :=
  1 ≤ m.year && m.year ≤ 9999 && DateTime.validDate m.year m.month m.day && m.hour < 24 && m.minute < 60 &&
    m.second < 60 && m.micro < 1000000

section Build
variable {α : Type} [LeafNumber α]

/-- The number of the member `name`, if it is a leaf that holds one. -/
def memberNumber (entries : List (Path × α)) (name : String) : Option Nat :=
  match below (.member name) entries with
  | [([], a)] => (number a).bind fun i => if 0 ≤ i then some i.toNat else none
  | _ => none

/-- The date and time of a DTL's members, cut to whole microseconds; `none` when they are not a
    DTL's or hold no valid date (`values._dtl`). -/
def dtlOf (entries : List (Path × α)) : Option Moment :=
  if isDtl (heads entries) then do
    let year ← memberNumber entries "YEAR"
    let month ← memberNumber entries "MONTH"
    let day ← memberNumber entries "DAY"
    let hour ← memberNumber entries "HOUR"
    let minute ← memberNumber entries "MINUTE"
    let second ← memberNumber entries "SECOND"
    let nanosecond ← memberNumber entries "NANOSECOND"
    let m : Moment := ⟨year, month, day, hour, minute, second, nanosecond / 1000⟩
    if m.valid then some m else none
  else none

/-- The last date and time a DTL holds, 2262-04-11 23:47:16.854775, as an ordered list. -/
def dtlMax : List Nat := [2262, 4, 11, 23, 47, 16, 854775]

def Moment.fields (m : Moment) : List Nat := [m.year, m.month, m.day, m.hour, m.minute, m.second, m.micro]

/-- The members of a DTL for a date and time, refused outside 1970 to `dtlMax`
    (`values._dtl_members`). -/
def dtlMembers (m : Moment) : Option (List (Step × α)) :=
  if m.valid ∧ 1970 ≤ m.year ∧ ¬ dtlMax < m.fields then
    some (dtlNames.zip
      ([m.year, m.month, m.day, TagValues.weekdayOf m.year m.month m.day, m.hour, m.minute, m.second, m.micro * 1000].map
        LeafNumber.ofNat))
  else none

/-! ## Putting together -/

/-- The indices at one dimension, in order. -/
def places {β : Type} (elements : List (List Int × β)) : List Int := (heads elements).mergeSort (· ≤ ·)

/-- Nested lists from elements by index, one dimension at a time (`values._nest_indices`);
    `none` when some indices end at a dimension where others go on. -/
def nest : Nat → List (List Int × Tree α) → Option (Tree α)
  | _, [([], tree)] => some tree
  | 0, _ => none
  | fuel + 1, elements =>
    if elements.any (·.1.isEmpty) || (elements.any (·.1.length = 1) && !elements.all (·.1.length = 1)) then none
    else ((places elements).mapM fun i => nest fuel (below i elements)).map .list

/-- The elements of a node, if it is an array. -/
def indexed {β : Type} : List (Step × β) → Option (List (List Int × β))
  | [] => some []
  | (.index i, b) :: rest => (indexed rest).map ((i, b) :: ·)
  | (.member _, _) :: _ => none

/-- The value of a node from those of its children (`values._finish`). -/
def finish (entries : List (Path × α)) (children : List (Step × Tree α)) : Option (Tree α) :=
  match children, indexed children with
  | _ :: _, some elements =>
    if elements.any (·.1.isEmpty) then none else nest ((elements.map (·.1.length)).sum) elements
  | _, _ => match dtlOf entries with
    | some m => some (.moment m)
    | none => some (.dict children)

/-- The value at a node from the paths below it; `none` where a leaf is named twice or lies
    below another leaf. `fuel` bounds the nesting. -/
def build : Nat → List (Path × α) → Option (Tree α)
  | _, [([], a)] => some (.leaf a)
  | 0, _ => none
  | fuel + 1, entries =>
    if entries.any (·.1.isEmpty) then none
    else ((heads entries).mapM fun s => (build fuel (below s entries)).map (s, ·)).bind (finish entries)

/-- The struct or array with these leaves (`values.assemble` after its names are split). -/
def assemblePaths (entries : List (Path × α)) : Option (Tree α) :=
  if entries.any (·.1.isEmpty) then none
  else build ((entries.map (·.1.length)).sum + 1) entries

/-- `values.assemble`: `none` where it raises. -/
def assemble (pre : String) (leaves : List (String × α)) : Option (Tree α) :=
  (leaves.mapM fun leaf => (memberPath pre leaf.1).map fun path => (path, leaf.2)).bind assemblePaths

/-! ## Taking apart -/

/-- Element `step` of nested lists, whose lengths must be those of `indices`
    (`values._element`). -/
def element : Tree α → List Int → List (List Int × Unit) → Option (Tree α)
  | tree, [], _ => some tree
  | .list elements, i :: rest, indices =>
    if elements.length = (places indices).length then
      (elements[(places indices).idxOf i]?).bind fun tree => element tree rest (below i indices)
    else none
  | _, _ :: _, _ => none

/-- A date and time given for a DTL is taken as its members. -/
def openDtl (steps : List Step) : Tree α → Option (Tree α)
  | .moment m => if isDtl steps then (dtlMembers m).map fun ms => .dict (ms.map fun (s, a) => (s, .leaf a))
      else some (.moment m)
  | tree => some tree

/-- The indices among the steps at a node. -/
def indicesOf (steps : List Step) : List (List Int × Unit) :=
  steps.filterMap fun | .index i => some (i, ()) | .member _ => none

/-- The part of a value at one path, `paths` being all paths of the struct from here. The outer
    `none` is an error, the inner one a member that is not given. -/
def pick : Path → List (Path × Unit) → Tree α → Option (Option (Tree α))
  | [], _, tree => some (some tree)
  | step :: rest, paths, tree =>
    match openDtl (heads paths) tree with
    | none => none
    | some (.dict members) =>
      if members.all fun (key, _) => (heads paths).contains key then
        match members.find? (·.1 = step) with
        | some (_, child) => pick rest (below step paths) child
        | none => some none
      else none
    | some tree => match step with
      | .index i => (element tree i (indicesOf (heads paths))).bind (pick rest (below step paths))
      | .member _ => none

/-- The leaf values of a struct or array: for each path its part of the value, or none for a
    member that is not given (`values.split` after its names are split). -/
def splitPaths (paths : List Path) (tree : Tree α) : Option (List (Option (Tree α))) :=
  paths.mapM fun path => pick path (paths.map (·, ())) tree

/-- `values.split`: `none` where it raises. The names are distinct, as those of a catalog are. -/
def split (pre : String) (tree : Tree α) (names : List String) : Option (List (String × Tree α)) := do
  let paths ← names.mapM (memberPath pre)
  let parts ← splitPaths paths tree
  pure ((names.zip parts).filterMap fun (name, part) => part.map (name, ·))

end Build

/-! ## Levels -/

section LevelFacts
variable {κ : Type} [DecidableEq κ] {β γ : Type}

/-- The entries without their values. -/
def shape (entries : List (List κ × β)) : List (List κ × Unit) := entries.map fun e => (e.1, ())

theorem heads_shape : ∀ entries : List (List κ × β), heads (shape entries) = heads entries
  | [] => rfl
  | ([], _) :: rest => heads_shape rest
  | (k :: _, _) :: rest => by
    have := heads_shape rest
    simp only [shape] at this
    simp only [shape, List.map_cons, heads, this]

theorem below_shape (k : κ) (entries : List (List κ × β)) : below k (shape entries) = shape (below k entries) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨path, b⟩ := e
    simp only [below, shape] at ih
    match path with
    | [] => simpa [below, shape] using ih
    | h :: t =>
      by_cases hk : h = k <;> simp [below, shape, hk, ih]

theorem mem_below {k : κ} {t : List κ} {b : β} {entries : List (List κ × β)} :
    (t, b) ∈ below k entries ↔ (k :: t, b) ∈ entries := by
  simp only [below, List.mem_filterMap]
  constructor
  · rintro ⟨⟨path, b'⟩, hmem, h⟩
    match path, h with
    | [], h => simp at h
    | h' :: t', h =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hmem
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_heads {k : κ} : ∀ {entries : List (List κ × β)}, k ∈ heads entries ↔ ∃ t b, (k :: t, b) ∈ entries
  | [] => by simp [heads]
  | ([], _) :: rest => by simp [heads, mem_heads (entries := rest)]
  | (h :: t, b) :: rest => by
    simp only [heads, List.mem_cons, List.mem_filter, mem_heads (entries := rest), Prod.mk.injEq, List.cons.injEq,
      decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨⟨t', b', hm⟩, -⟩)
      · exact ⟨t, b, .inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · exact ⟨t', b', .inr hm⟩
    · rintro ⟨t', b', ⟨⟨rfl, -⟩, -⟩ | hm⟩
      · exact .inl rfl
      · by_cases hk : k = h
        · exact .inl hk
        · exact .inr ⟨⟨t', b', hm⟩, hk⟩

theorem places_shape (elements : List (List Int × β)) : places (shape elements) = places elements := by
  rw [places, heads_shape, places]

theorem mem_places {i : Int} {elements : List (List Int × β)} : i ∈ places elements ↔ i ∈ heads elements := by
  simp [places, List.mem_mergeSort]

end LevelFacts

theorem mapM_length {β γ : Type} {f : β → Option γ} : ∀ {l : List β} {out : List γ}, l.mapM f = some out →
    out.length = l.length
  | [], out, h => by simp at h; subst h; rfl
  | x :: rest, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [mapM_length hys]

theorem mapM_idxOf {β γ : Type} [BEq β] [LawfulBEq β] {f : β → Option γ} : ∀ {l : List β} {out : List γ} {x : β},
    l.mapM f = some out → x ∈ l → ∃ y, f x = some y ∧ out[l.idxOf x]? = some y
  | [], _, _, _, hx => by simp at hx
  | z :: rest, out, x, h, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    by_cases hz : z = x
    · subst hz; exact ⟨y, hy, by simp⟩
    · have hx' : x ∈ rest := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e.symm hz
        · exact e
      obtain ⟨w, hw, hget⟩ := mapM_idxOf hys hx'
      exact ⟨w, hw, by simp [List.idxOf_cons, hz, hget]⟩

/-! ## Taking apart what was put together -/

section RoundTrip
variable {α : Type} [LeafNumber α]

theorem nest_element (fuel : Nat) (elements : List (List Int × Tree α)) (tree : Tree α)
    (h : nest fuel elements = some tree) (i : List Int) (child : Tree α) (hmem : (i, child) ∈ elements) :
    element tree i (shape elements) = some child := by
  induction fuel generalizing elements tree i with
  | zero =>
    unfold nest at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simpa [element] using h.symm
    · cases h
    · omega
  | succ fuel ih =>
    unfold nest at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simpa [element] using h.symm
    · cases h
    · rename_i elements _ _ _ heqn _
      cases heqn
      split at h
      · cases h
      · rename_i hempty
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨outs, houts, rfl⟩ := h
        match i, hmem with
        | [], hmem => exact absurd (by rw [List.any_eq_true.mpr ⟨_, hmem, rfl⟩]; rfl) hempty
        | j :: rest, hmem =>
          have hj : j ∈ places elements := mem_places.mpr (mem_heads.mpr ⟨_, _, hmem⟩)
          obtain ⟨sub, hsub, hget⟩ := mapM_idxOf houts hj
          simp only [element, places_shape, mapM_length houts, ite_true, hget, Option.bind_some, below_shape]
          exact ih _ _ hsub _ (mem_below.mpr hmem)

theorem nest_list (fuel : Nat) (elements : List (List Int × Tree α)) (tree : Tree α)
    (h : nest fuel elements = some tree) (_ : elements ≠ [])
    (hdims : ∀ i t, (i, t) ∈ elements → i ≠ []) : ∃ list, tree = .list list := by
  unfold nest at h
  split at h
  · exact absurd rfl (hdims [] _ (List.mem_singleton.mpr rfl))
  · cases h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨outs, -, rfl⟩ := h
      exact ⟨outs, rfl⟩

omit [LeafNumber α] in
theorem mapM_children {f : Step → Option (Tree α)} {steps : List Step} {children : List (Step × Tree α)}
    (h : (steps.mapM fun s => (f s).map (s, ·)) = some children) :
    children.map (·.1) = steps ∧ ∀ s ∈ steps, ∃ t, f s = some t ∧ children.find? (·.1 = s) = some (s, t) := by
  induction steps generalizing children with
  | nil => simp at h; subst h; simp
  | cons z rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.map_eq_some_iff] at h
    obtain ⟨y, ⟨t, ht, rfl⟩, ys, hys, rfl⟩ := h
    obtain ⟨hkeys, hfind⟩ := ih hys
    refine ⟨by simp [hkeys], ?_⟩
    intro s hs
    by_cases hz : z = s
    · subst hz; exact ⟨t, ht, by simp⟩
    · have hs' : s ∈ rest := by
        rcases List.mem_cons.mp hs with e | e
        · exact absurd e.symm hz
        · exact e
      obtain ⟨t', ht', hf⟩ := hfind s hs'
      exact ⟨t', ht', by simp [hz, hf]⟩

theorem indexed_spec {β : Type} : ∀ {children : List (Step × β)} {elements : List (List Int × β)},
    indexed children = some elements →
    indicesOf (children.map (·.1)) = shape elements ∧
      ∀ s b, (s, b) ∈ children → ∃ i, s = .index i ∧ (i, b) ∈ elements
  | [], elements, h => by cases h; simp [indicesOf, shape]
  | (.index i, b) :: rest, elements, h => by
    simp only [indexed, Option.map_eq_some_iff] at h
    obtain ⟨es, hes, rfl⟩ := h
    obtain ⟨h1, h2⟩ := indexed_spec hes
    refine ⟨by simpa [indicesOf, shape] using h1, ?_⟩
    intro s b' hm
    rcases List.mem_cons.mp hm with e | e
    · cases e; exact ⟨i, rfl, by simp⟩
    · obtain ⟨j, hj, hjm⟩ := h2 s b' e
      exact ⟨j, hj, by simp [hjm]⟩
  | (.member _, _) :: _, _, h => by simp [indexed] at h

/-- The entries below a path. -/
def under : Path → List (Path × α) → List (Path × α)
  | [], entries => entries
  | step :: rest, entries => under rest (below step entries)

/-- Every DTL in the struct holds what a date and time of whole microseconds holds: it is
    within a DTL's range, its nanoseconds are a multiple of 1000 and its weekday is the date's.
    A DTL without a valid date is not one: it stays a `dict` with the members it has. -/
def DtlsExact (entries : List (Path × α)) : Prop :=
  ∀ path m, dtlOf (under path entries) = some m →
    ∃ members, dtlMembers m = some members ∧
      ∀ e ∈ under path entries, ∃ step, e.1 = [step] ∧ (step, e.2) ∈ members

theorem dtlMembers_keys (m : Moment) (members : List (Step × α)) (h : dtlMembers m = some members) :
    members.map (·.1) = dtlNames := by
  unfold dtlMembers at h
  split at h
  · cases h; rfl
  · cases h

theorem find_of_nodup {β : Type} {s : Step} {b : β} : ∀ {l : List (Step × β)}, (l.map (·.1)).Nodup → (s, b) ∈ l →
    l.find? (·.1 = s) = some (s, b)
  | [], _, h => by simp at h
  | (s', b') :: rest, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp h with e | e
    · cases e; simp
    · have : s' ≠ s := fun he => hn.1 _ e he.symm
      simp [this, find_of_nodup hn.2 e]

theorem all_contains_of_keys {β : Type} {l : List (Step × β)} {steps : List Step}
    (h : ∀ s ∈ l.map (·.1), s ∈ steps) : (l.all fun (key, _) => steps.contains key) = true := by
  simp only [List.all_eq_true, List.contains_iff_mem]
  intro e he
  exact h _ (List.mem_map_of_mem he)

theorem pick_build (fuel : Nat) (entries : List (Path × α)) (tree : Tree α) (h : build fuel entries = some tree)
    (hexact : DtlsExact entries) (path : Path) (a : α) (hmem : (path, a) ∈ entries) :
    pick path (shape entries) tree = some (some (.leaf a)) := by
  induction fuel generalizing entries tree path with
  | zero =>
    unfold build at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simpa [pick] using h.symm
    · cases h
    · omega
  | succ fuel ih =>
    unfold build at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simpa [pick] using h.symm
    · cases h
    · rename_i entries _ _ _ heqn _
      cases heqn
      split at h
      · cases h
      · rename_i hempty
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨children, hchildren, hfinish⟩ := h
        obtain ⟨hkeys, hfind⟩ := mapM_children hchildren
        match path, hmem with
        | [], hmem => exact absurd (List.any_eq_true.mpr ⟨_, hmem, rfl⟩) hempty
        | step :: rest, hmem =>
          have hstep : step ∈ heads entries := mem_heads.mpr ⟨_, _, hmem⟩
          obtain ⟨child, hchild, hf⟩ := hfind step hstep
          have hnext : pick rest (shape (below step entries)) child = some (some (.leaf a)) :=
            ih _ _ hchild (fun q m hq => hexact (step :: q) m hq) rest (mem_below.mpr hmem)
          have hin : (step, child) ∈ children := List.mem_of_find?_eq_some hf
          simp only [pick, heads_shape, below_shape]
          unfold finish at hfinish
          split at hfinish
          · rename_i _ _ elements _ hidx
            obtain ⟨hshape, hall⟩ := indexed_spec hidx
            obtain ⟨i, rfl, hi⟩ := hall _ _ hin
            split at hfinish
            · cases hfinish
            · rename_i hdims
              have hel := nest_element _ _ _ hfinish _ _ hi
              obtain ⟨list, rfl⟩ := nest_list _ _ _ hfinish (List.ne_nil_of_mem hi) (by
                rintro i t hm rfl
                exact hdims (List.any_eq_true.mpr ⟨_, hm, rfl⟩))
              simp only [openDtl, ← hkeys, hshape, hel, Option.bind_some, hnext]
          · split at hfinish
            · rename_i m hm
              cases hfinish
              obtain ⟨members, hms, hleaves⟩ := hexact [] m hm
              obtain ⟨s, hs, hsm⟩ := hleaves _ hmem
              simp only [List.cons.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have hd : isDtl (heads entries) = true := by
                unfold dtlOf at hm
                split at hm
                · assumption
                · cases hm
              have hk : (members.map fun x => (x.1, Tree.leaf (α := α) x.2)).map (·.1) = dtlNames := by
                rw [← dtlMembers_keys m members hms]; simp
              have hc : ((members.map fun x => (x.1, Tree.leaf (α := α) x.2)).all
                  fun (key, _) => (heads entries).contains key) = true := by
                apply all_contains_of_keys
                rw [hk]
                simp only [isDtl, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hd
                exact hd.2
              have hg := find_of_nodup (l := members.map fun x => (x.1, Tree.leaf (α := α) x.2)) (s := step)
                (b := .leaf a) (by rw [hk]; decide) (List.mem_map.mpr ⟨_, hsm, rfl⟩)
              simp only [openDtl, hd, ite_true, hms, Option.map_some, hc, hg, pick]
            · cases hfinish
              have hc := all_contains_of_keys (steps := heads entries) (fun s hs => hkeys ▸ hs)
              simp only [openDtl, hc, ite_true, hf, hnext]

theorem mapM_some_of_forall {β γ : Type} {f : β → Option γ} {g : β → γ} : ∀ {l : List β}, (∀ x ∈ l, f x = some (g x)) →
    l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: rest, h => by
    simp [List.mapM_cons, h x (by simp), mapM_some_of_forall (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Taking apart what was put together gives every path its own leaf back. -/
theorem splitPaths_assemblePaths (entries : List (Path × α)) (tree : Tree α) (h : assemblePaths entries = some tree)
    (hexact : DtlsExact entries) :
    splitPaths (entries.map (·.1)) tree = some (entries.map fun e => some (.leaf e.2)) := by
  unfold assemblePaths at h
  split at h
  · cases h
  · simp only [splitPaths, List.mapM_map, List.map_map]
    exact mapM_some_of_forall fun e he => pick_build _ _ _ h hexact e.1 e.2 he

/-- The leaves with their names split. -/
def leafEntries (pre : String) (leaves : List (String × α)) : Option (List (Path × α)) :=
  leaves.mapM fun leaf => (memberPath pre leaf.1).map fun path => (path, leaf.2)

omit [LeafNumber α] in
theorem leafEntries_spec (pre : String) : ∀ (leaves : List (String × α)) (entries : List (Path × α)),
    leafEntries pre leaves = some entries →
    (leaves.map (·.1)).mapM (memberPath pre) = some (entries.map (·.1)) ∧ entries.map (·.2) = leaves.map (·.2)
  | [], entries, h => by simp [leafEntries] at h; subst h; simp
  | leaf :: rest, entries, h => by
    simp only [leafEntries, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨e, ⟨path, hpath, rfl⟩, es, hes, rfl⟩ := h
    obtain ⟨h1, h2⟩ := leafEntries_spec pre rest es hes
    simp [List.mapM_cons, hpath, h1, h2]

omit [LeafNumber α] in
theorem zip_leaves : ∀ (leaves : List (String × α)),
    ((leaves.map (·.1)).zip (leaves.map fun leaf => some (Tree.leaf leaf.2))).filterMap
      (fun (name, part) => part.map (name, ·)) = leaves.map fun leaf => (leaf.1, .leaf leaf.2)
  | [] => rfl
  | leaf :: rest => by simp [zip_leaves rest]

/-- **Taking apart inverts putting together.** For every struct and array, however nested, the
    value put together from its leaves gives each leaf its own value back, in the same order. -/
theorem split_assemble (pre : String) (leaves : List (String × α)) (tree : Tree α)
    (h : assemble pre leaves = some tree)
    (hexact : ∀ entries, leafEntries pre leaves = some entries → DtlsExact entries) :
    split pre tree (leaves.map (·.1)) = some (leaves.map fun leaf => (leaf.1, .leaf leaf.2)) := by
  simp only [assemble, Option.bind_eq_some_iff] at h
  obtain ⟨entries, he, h⟩ := h
  obtain ⟨h1, h2⟩ := leafEntries_spec pre leaves entries he
  have h3 : (entries.map fun e => some (Tree.leaf e.2)) = leaves.map fun leaf => some (.leaf leaf.2) := by
    have := congrArg (List.map fun a : α => some (Tree.leaf a)) h2
    simpa [List.map_map, Function.comp_def] using this
  simp only [split, h1, Option.bind_eq_bind, Option.bind_some, splitPaths_assemblePaths entries tree h (hexact entries he),
    h3, Option.pure_def, zip_leaves]

theorem filterMap_zip_sublist {β : Type} : ∀ (names : List String) (parts : List (Option β)),
    (((names.zip parts).filterMap fun (name, part) => part.map (name, ·)).map (·.1)).Sublist names
  | [], _ => by simp
  | _ :: _, [] => by simp
  | name :: names, none :: parts => by simpa using (filterMap_zip_sublist names parts).cons name
  | name :: names, some _ :: parts => by simpa using (filterMap_zip_sublist names parts).cons_cons name

/-- Whatever value is given, only leaves of the struct are written, each at most once and in the
    catalog's order. -/
theorem split_sublist (pre : String) (tree : Tree α) (names : List String) (out : List (String × Tree α))
    (h : split pre tree names = some out) : (out.map (·.1)).Sublist names := by
  simp only [split, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨paths, -, parts, -, rfl⟩ := h
  exact filterMap_zip_sublist names parts

/-! ## DTLs -/

theorem number_nat (n : Nat) : number (LeafNumber.ofNat (α := α) n) = some (Int.ofNat n) := LeafNumber.number_ofNat n

/-- A date and time written to a DTL reads back as the same one. -/
theorem dtlOf_dtlMembers (m : Moment) (members : List (Step × α)) (h : dtlMembers m = some members) :
    dtlOf (members.map fun (step, a) => ([step], a)) = some m := by
  unfold dtlMembers at h
  split at h
  · rename_i hc
    cases h
    have hh : ∀ a b c d e f g i : α, heads [([Step.member "YEAR"], a), ([.member "MONTH"], b), ([.member "DAY"], c),
        ([.member "WEEKDAY"], d), ([.member "HOUR"], e), ([.member "MINUTE"], f), ([.member "SECOND"], g),
        ([.member "NANOSECOND"], i)] = dtlNames := by
      intros; simp [heads, dtlNames]
    simp only [dtlNames, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right]
    have hd : isDtl dtlNames = true := by decide
    simp only [dtlOf, hh, hd, ite_true]
    have h0 : 0 ≤ (m.micro : Int) * 1000 := by omega
    have h1 : ((m.micro : Int) * 1000).toNat / 1000 = m.micro := by omega
    simp [memberNumber, below, number_nat, h0, h1, hc.1]
  · cases h

end RoundTrip

/-! ## The bytes -/

/-- The number of a scalar, for the members of a DTL. (s7commplus reads a date or duration as
    no number: a struct with a DTL's eight member names of such types is outside this model.) -/
instance : LeafNumber TagValue.Scalar where
  number
    | .bool b => some (if b then 1 else 0)
    | .nat n => some n
    | .int i => some i
    | _ => none
  ofNat := .nat
  number_ofNat _ := rfl

/-- A leaf's value: that of its type or, when its bytes hold none, the bytes themselves. -/
inductive LeafValue where
  | value (value : TagValue.Scalar)
  | raw (bytes : List UInt8)
  deriving DecidableEq, Repr

instance : LeafNumber LeafValue where
  number
    | .value value => number value
    | .raw _ => none
  ofNat n := .value (.nat n)
  number_ofNat _ := rfl

/-- A leaf tag as the catalog lists it. -/
structure LeafTag where
  name : String
  softdatatype : UInt8
  /-- The declared length of a STRING or WSTRING. -/
  stringLength : Nat

/-- The value of a leaf's raw bytes (`SymbolicTag.decode_value`). -/
def LeafTag.decode (tag : LeafTag) (raw : List UInt8) : LeafValue :=
  match TagValues.decodeTagValue tag.softdatatype raw with
  | some value => .value value
  | none => .raw raw

/-- The leaves' values from their raw bytes. -/
def decodeLeaves (tags : List LeafTag) (raws : List (List UInt8)) : List (String × LeafValue) :=
  (tags.zip raws).map fun (tag, raw) => (tag.name, tag.decode raw)

/-- The value `read_value` gives for a struct or array. -/
def readStructure (pre : String) (tags : List LeafTag) (raws : List (List UInt8)) : Option (Tree LeafValue) :=
  if tags.length = raws.length then assemble pre (decodeLeaves tags raws) else none

/-- The raw bytes of one leaf's part of a value. -/
def encodeLeaf (tag : LeafTag) : Tree LeafValue → Option (List UInt8)
  | .leaf (.value value) => TagValues.encodeTagValue tag.softdatatype tag.stringLength value
  | _ => none

/-- The raw bytes of the parts of a value, each for the leaf it is named after. -/
def encodeParts (tags : List LeafTag) (parts : List (String × Tree LeafValue)) : Option (List (String × List UInt8)) :=
  parts.mapM fun (name, part) => (tags.find? (·.name = name)).bind fun tag => (encodeLeaf tag part).map (name, ·)

/-- The tags and raw bytes `write_value` sends for a struct or array; `none` where it raises. -/
def writeStructure (pre : String) (tags : List LeafTag) (tree : Tree LeafValue) :
    Option (List (String × List UInt8)) :=
  (split pre tree (tags.map (·.name))).bind fun parts => if parts.isEmpty then none else encodeParts tags parts

theorem find_tag {tag : LeafTag} : ∀ {tags : List LeafTag}, (tags.map (·.name)).Nodup → tag ∈ tags →
    tags.find? (·.name = tag.name) = some tag
  | [], _, h => by simp at h
  | t :: rest, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp h with rfl | e
    · simp
    · have : t.name ≠ tag.name := fun he => hn.1 _ e he.symm
      simp [this, find_tag hn.2 e]

theorem encodeParts_names {tags : List LeafTag} : ∀ {parts : List (String × Tree LeafValue)}
    {out : List (String × List UInt8)}, encodeParts tags parts = some out → out.map (·.1) = parts.map (·.1)
  | [], out, h => by simp [encodeParts] at h; subst h; rfl
  | part :: rest, out, h => by
    simp only [encodeParts, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨_, -, _, -, rfl⟩, _, hmore, rfl⟩ := h
    simp [encodeParts_names (tags := tags) hmore]

/-- Only leaves of the struct are written, each at most once and in the catalog's order. -/
theorem writeStructure_sublist {pre : String} {tags : List LeafTag} {tree : Tree LeafValue}
    {out : List (String × List UInt8)} (h : writeStructure pre tags tree = some out) :
    (out.map (·.1)).Sublist (tags.map (·.name)) := by
  simp only [writeStructure, Option.bind_eq_some_iff] at h
  obtain ⟨parts, hs, h⟩ := h
  split at h
  · cases h
  · rw [encodeParts_names h]
    exact split_sublist pre tree _ parts hs

theorem reencode_leaves (all : List LeafTag) (hall : (all.map (·.name)).Nodup) :
    ∀ (tags : List LeafTag) (raws : List (List UInt8)),
    (∀ tag ∈ tags, tag ∈ all) → tags.length = raws.length →
    (∀ tag raw, (tag, raw) ∈ tags.zip raws → ∃ value raw',
      TagValues.decodeTagValue tag.softdatatype raw = some value ∧
      TagValues.encodeTagValue tag.softdatatype tag.stringLength value = some raw') →
    (decodeLeaves tags raws).map (·.1) = tags.map (·.name) ∧ ∃ raws', tags.length = raws'.length ∧
      decodeLeaves tags raws' = decodeLeaves tags raws ∧
      encodeParts all ((decodeLeaves tags raws).map fun leaf => (leaf.1, Tree.leaf leaf.2)) =
        some ((tags.map (·.name)).zip raws')
  | [], raws, _, _, _ => ⟨rfl, [], rfl, rfl, rfl⟩
  | _ :: _, [], _, hl, _ => by simp at hl
  | tag :: tags, raw :: raws, hin, hl, hfits => by
    obtain ⟨hnames, raws', hl', hd, hw⟩ := reencode_leaves all hall tags raws
      (fun t ht => hin t (List.mem_cons_of_mem _ ht)) (by simpa using hl)
      (fun t r hm => hfits t r (List.mem_cons_of_mem _ hm))
    obtain ⟨value, raw', hvalue, hraw'⟩ := hfits tag raw (by simp)
    have hback := TagValues.encode_decode _ _ _ _ hraw'
    have hv : tag.decode raw = .value value := by simp [LeafTag.decode, hvalue]
    have hv' : tag.decode raw' = .value value := by simp [LeafTag.decode, hback]
    refine ⟨?_, raw' :: raws', by simp [hl'], ?_, ?_⟩
    · simp only [decodeLeaves] at hnames
      simp [decodeLeaves, hnames]
    · simp only [decodeLeaves] at hd
      simp [decodeLeaves, hd, hv, hv']
    · have ht := find_tag hall (hin tag (by simp))
      simp only [encodeParts, decodeLeaves] at hw
      simp only [encodeParts, decodeLeaves, List.zip_cons_cons, List.map_cons, List.mapM_cons, hw]
      simp [ht, encodeLeaf, hv, hraw']

/-- **What was read can be written back.** Writing a struct or array that was read sends every
    leaf, and reading it again gives the same value. Each leaf's bytes must hold a value of its
    type that the type takes (`TagValues.decode_reencode`: always, but for a string longer than
    its declaration). -/
theorem writeStructure_readStructure (pre : String) (tags : List LeafTag) (raws : List (List UInt8))
    (tree : Tree LeafValue) (h : readStructure pre tags raws = some tree) (hne : tags ≠ [])
    (hnames : (tags.map (·.name)).Nodup)
    (hfits : ∀ tag raw, (tag, raw) ∈ tags.zip raws → ∃ value raw',
      TagValues.decodeTagValue tag.softdatatype raw = some value ∧
      TagValues.encodeTagValue tag.softdatatype tag.stringLength value = some raw')
    (hexact : ∀ entries, leafEntries pre (decodeLeaves tags raws) = some entries → DtlsExact entries) :
    ∃ raws', writeStructure pre tags tree = some ((tags.map (·.name)).zip raws') ∧
      readStructure pre tags raws' = some tree := by
  unfold readStructure at h
  split at h
  · rename_i hl
    obtain ⟨hn, raws', hl', hd, hw⟩ := reencode_leaves tags hnames tags raws (fun _ h => h) hl hfits
    refine ⟨raws', ?_, by simp [readStructure, hl', hd, h]⟩
    have hs := split_assemble pre _ tree h hexact
    rw [hn] at hs
    have hempty : ((decodeLeaves tags raws).map fun leaf => (leaf.1, Tree.leaf leaf.2)).isEmpty = false := by
      cases hd : decodeLeaves tags raws with
      | nil => rw [hd] at hn; exact absurd hn.symm (by simpa using hne)
      | cons _ _ => rfl
    simp only [writeStructure, hs, Option.bind_some, hempty, Bool.false_eq_true, ite_false, hw]
  · cases h

/-! ## The text of a path -/

/-- A step whose text `parsePath` reads back: a member name without `.`, `[` or `]`, and an
    array index of at least one dimension. -/
def Step.Plain : Step → Prop
  | .member name => name.toList ≠ [] ∧ ∀ c ∈ name.toList, nameChar c = true
  | .index indices => indices ≠ []

theorem parseIndex_toString (i : Int) : parseIndex (toString i).toList = some i := by
  have h := parseIntChars_toString i
  have hd : ∀ n : Nat, n.repr.toList ≠ [] ∧ n.repr.toList.all Char.isDigit = true := fun n =>
    ⟨by rw [Nat.toList_repr]; exact Nat.toDigits_ne_nil, List.all_eq_true.mpr fun _ hc => isDigit_of_mem_repr hc⟩
  have key : ∀ chars : List Char, (chars = i.toNat.repr.toList ∨ chars = '-' :: (-i).toNat.repr.toList) →
      parseIntChars chars = some i → parseIndex chars = some i := by
    intro chars hc h
    unfold parseIndex
    rw [h]
    refine ite_eq_left ?_
    rcases hc with rfl | rfl
    · obtain ⟨h1, h2⟩ := hd i.toNat
      split
      · rename_i rest he
        rw [he] at h2
        simp at h2
      · exact ⟨h1, h2⟩
    · exact hd _
  refine key _ ?_ h
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · exact .inl rfl
  · exact .inr (by simp)

theorem takeWhile_append_stop {p : Char → Bool} {l r : List Char} (hl : ∀ c ∈ l, p c = true)
    (hr : ∀ c, r.head? = some c → p c = false) : (l ++ r).takeWhile p = l ∧ (l ++ r).dropWhile p = r := by
  induction l with
  | nil =>
    cases r with
    | nil => simp
    | cons c r => simp [hr c rfl]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp [hl c (by simp), h1, h2]

/-- The characters of a path's text. -/
def pathChars (path : Path) : List Char := path.flatMap fun step => step.render.toList

theorem pathChars_head (path : Path) (c : Char) (h : (pathChars path).head? = some c) : nameChar c = false := by
  match path, h with
  | [], h => simp [pathChars] at h
  | .member _ :: _, h => simp [pathChars, Step.render] at h; subst h; decide
  | .index _ :: _, h => simp [pathChars, Step.render] at h; subst h; decide

theorem parsePathChars_pathChars : ∀ (path : Path) (fuel : Nat), (∀ step ∈ path, step.Plain) → path.length ≤ fuel →
    parsePathChars fuel (pathChars path) = some path
  | [], fuel, _, _ => by cases fuel <;> rfl
  | _ :: _, 0, _, hf => by simp at hf
  | .member name :: rest, fuel + 1, hp, hf => by
    have ih := parsePathChars_pathChars rest fuel (fun s hs => hp s (List.mem_cons_of_mem _ hs)) (by simpa using hf)
    obtain ⟨hne, hall⟩ := hp (.member name) (by simp)
    obtain ⟨h1, h2⟩ := takeWhile_append_stop hall (pathChars_head rest)
    have e : pathChars (.member name :: rest) = '.' :: (name.toList ++ pathChars rest) := by
      simp [pathChars, Step.render]
    rw [e]
    simp [parsePathChars, h1, h2, hne, ih, String.ofList_toList]
  | .index indices :: rest, fuel + 1, hp, hf => by
    have ih := parsePathChars_pathChars rest fuel (fun s hs => hp s (List.mem_cons_of_mem _ hs)) (by simpa using hf)
    have hne : indices ≠ [] := hp (.index indices) (by simp)
    have hclose : ∀ c ∈ (",".intercalate (indices.map toString)).toList, decide (c ≠ ']') = true := by
      intro c hc
      simp only [decide_eq_true_eq]
      rintro rfl
      exact not_mem_indicesText (by decide) (by decide) (by decide) hc
    obtain ⟨h1, h2⟩ := takeWhile_append_stop (r := ']' :: pathChars rest) hclose (by simp)
    have e : pathChars (.index indices :: rest) =
        '[' :: ((",".intercalate (indices.map toString)).toList ++ ']' :: pathChars rest) := by
      simp [pathChars, Step.render]
    have hsplit : ((",".intercalate (indices.map toString)).toList.splitOn ',').mapM parseIndex = some indices := by
      rw [indicesText_toList, List.splitOn_intercalate ',' _ (by simpa using hne)]
      · rw [List.mapM_map]
        have := mapM_some_of_forall (f := parseIndex ∘ fun i : Int => (toString i).toList) (g := id)
          fun i (_ : i ∈ indices) => parseIndex_toString i
        simpa using this
      · intro l hl
        simp only [List.mem_map] at hl
        obtain ⟨i, -, rfl⟩ := hl
        exact not_mem_toString_int (by decide) (by decide)
    rw [e]
    simp only [parsePathChars, h1, h2, hsplit, ih, Option.map_some]

theorem renderPath_toList (path : Path) : (renderPath path).toList = pathChars path := by
  simp [renderPath, pathChars, String.toList_join, List.flatMap_map]

/-- **Splitting a name inverts printing it**: the text of a path is read back as that path, so
    leaves with different paths have different names. -/
theorem parsePath_renderPath (path : Path) (h : ∀ step ∈ path, step.Plain) :
    parsePath (renderPath path) = some path := by
  rw [parsePath, renderPath_toList]
  refine parsePathChars_pathChars path _ h ?_
  induction path with
  | nil => simp
  | cons step rest ih =>
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hs : 1 ≤ step.render.toList.length := by cases step <;> simp [Step.render] <;> omega
    simp only [pathChars, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    omega

/-- The path of a leaf's catalog name below the struct's. -/
theorem memberPath_renderPath (pre : String) (path : Path) (h : ∀ step ∈ path, step.Plain) :
    memberPath pre (pre ++ renderPath path) = some path := by
  have := parsePath_renderPath path h
  simpa [memberPath, parsePath] using this

end LeanS7CommPlus.TagStructures
