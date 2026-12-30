import LeanS7CommPlus.Comments
import LeanS7CommPlus.BlockInterface

/-!
# Comments resolved onto variable names

s7commplus `get_comments()` collects the interface and `LineComm` documents of every block
and the `IntfDescTag` and `TagLineComm` documents of every process area, and resolves the
comments onto the names `browse()` gives (`CommentCollector.resolve` and `_Resolver` in
s7commplus/comments.py). A member typed with a UDT or an FB takes that block's comments, a
DB those of the FB or UDT it is declared with, and the block's own comments win language by
language. `resolve` does the same, with the same limits: at most `maxComments` names, and
blocks typed with blocks at most `maxDepth` deep.

`Resolved.find` is `Comments.find`: the comment of a name, of the array it is an element of,
or of its field in every element, dropping the fewest and innermost indexes first.
-/

namespace LeanS7CommPlus.Comments

open BlockInterface (Member Interface)

/-- Texts by language, in order. -/
abbrev Texts := List (String × String)

def dictGet {α : Type} (d : List (String × α)) (k : String) : Option α :=
  (d.find? (·.1 == k)).map (·.2)

/-- `d[k] = v`: in place when present, at the end otherwise. -/
def dictSet {α : Type} (d : List (String × α)) (k : String) (v : α) : List (String × α) :=
  if d.any (·.1 == k) then d.map (fun (k', v') => if k' == k then (k', v) else (k', v'))
  else d ++ [(k, v)]

/-- What a block or process area contributes (`_BlockComments`). -/
structure BlockComments where
  interface : Interface
  lineComments : List (String × Texts)

def emptyInterface : Interface := { members := [], source := none, references := [], kind := none }

/-- `_BlockComments.for_block`, from the block's interface and `LineComm` documents. -/
def forBlock (interfaceText lineCommText : Option String) : Except String BlockComments := do
  let interface ← match interfaceText with
    | some t => BlockInterface.fromXml t
    | none => pure emptyInterface
  let docs ← lineCommText.toList.mapM Xml.document
  pure { interface, lineComments := lineComments docs "Path" }

/-- `_BlockComments.for_area`, from a process area's `IntfDescTag` and `TagLineComm`
    documents. -/
def forArea (tagText tagLineText : Option String) : Except String BlockComments := do
  let interface ← BlockInterface.fromTagXml tagText.toList
  let docs ← tagLineText.toList.mapM Xml.document
  pure { interface, lineComments := lineComments docs "RefID" }

mutual
/-- `_own_members`: every member a block declares itself with its dotted path, inline Struct
    fields included. -/
def ownMember : Member → String → List (String × Member)
  | m@⟨name, _, _, _, _, _, fields, _, _⟩, pre =>
    let path := pre ++ name
    (path, m) ::
      (if m.typedBlock.isNone && BlockInterface.elementType m.dataType == "Struct" then
        ownMembers fields (path ++ ".") else [])
def ownMembers : List Member → String → List (String × Member)
  | [], _ => []
  | m :: ms, pre => ownMember m pre ++ ownMembers ms pre
end

structure Limits where
  maxComments : Nat := 1000000
  maxDepth : Nat := 64

/-- The blocks by name and the members of each, as `_Resolver` holds them. -/
structure Env where
  blocks : List (String × BlockComments)
  limits : Limits

def Env.types (env : Env) : List (String × List Member) :=
  env.blocks.map fun (n, b) => (n, b.interface.members)

structure State where
  count : Nat := 0
  resolving : List String := []
  resolved : List (String × List (String × Texts)) := []

abbrev R := StateT State (Except String)

/-- `_Resolver.merge`. -/
def merge (env : Env) (comments : List (String × Texts)) (namePath : String) (texts : Texts) :
    R (List (String × Texts)) := do
  if !comments.any (·.1 == namePath) then
    let s ← get
    set { s with count := s.count + 1 }
    if s.count + 1 > env.limits.maxComments then
      throw s!"Comments resolve to more than {env.limits.maxComments} names"
  pure (dictSet comments namePath (update ((dictGet comments namePath).getD []) texts))

def mergeAll (env : Env) (pre : String) (comments : List (String × Texts)) :
    List (String × Texts) → R (List (String × Texts))
  | [] => pure comments
  | (path, texts) :: rest => do mergeAll env pre (← merge env comments (pre ++ path) texts) rest

def mergeLineComments (env : Env) (members : List Member) (comments : List (String × Texts)) :
    List (String × Texts) → R (List (String × Texts))
  | [] => pure comments
  | (idPath, texts) :: rest => do
    let comments ← match BlockInterface.resolveIdPath members idPath env.types with
      | some namePath => if namePath.isEmpty then pure comments else merge env comments namePath texts
      | none => pure comments
    mergeLineComments env members comments rest

mutual
/-- `_Resolver.block`: a block's comments, resolved once. -/
def block (env : Env) : Nat → String → R (List (String × Texts))
  | 0, _ => throw "blocks nest too deep to resolve"
  | fuel + 1, name => do
    let s ← get
    match dictGet s.resolved name with
    | some r => pure r
    | none =>
      if s.resolving.length > env.limits.maxDepth then
        throw s!"Blocks typed with blocks nest deeper than {env.limits.maxDepth} levels"
      set { s with resolving := name :: s.resolving }
      let r ← match dictGet env.blocks name with
        | some b => blockComments env fuel b
        | none => pure []
      modify fun s => { s with resolved := dictSet s.resolved name r, resolving := s.resolving.drop 1 }
      pure r

/-- `_Resolver.comments`. -/
def blockComments (env : Env) : Nat → BlockComments → R (List (String × Texts))
  | 0, _ => throw "blocks nest too deep to resolve"
  | fuel + 1, b => do
    let typed ← typedComments env fuel (ownMembers b.interface.members "") []
    let inherited := match b.interface.source with
      | some src => if src.isEmpty then [] else ((dictGet env.blocks src).map (·.lineComments)).getD []
      | none => []
    let comments ← mergeLineComments env b.interface.members typed inherited
    mergeLineComments env b.interface.members comments b.lineComments

/-- The comments of the blocks members are typed with. -/
def typedComments (env : Env) : Nat → List (String × Member) → List (String × Texts) →
    R (List (String × Texts))
  | 0, _, _ => throw "blocks nest too deep to resolve"
  | _ + 1, [], comments => pure comments
  | fuel + 1, (ownerPath, member) :: rest, comments => do
    let comments ← match member.typedBlock with
      | some t => do
        let s ← get
        if (env.blocks.any (·.1 == t)) && !s.resolving.contains t then do
          let typedTexts ← block env fuel t
          mergeAll env (ownerPath ++ ".") comments typedTexts
        else pure comments
      | none => pure comments
    typedComments env fuel rest comments
end

/-- The name `browse()` gives each process area, by index into s7commplus `PROCESS_AREAS`. -/
def areaNames : List String := ["IArea", "QArea", "MArea", "S7Timers", "S7Counters"]

/-- `_Resolver.program`: the comments of the data blocks `roots` and of the process areas. -/
def program (env : Env) (roots : List String) (areas : List (String × BlockComments)) :
    R (List (String × Texts)) := do
  let fuel := (env.blocks.length + 2) * 4 + 8
  let mut result : List (String × Texts) := []
  for name in roots do
    if env.blocks.any (·.1 == name) then
      for (path, texts) in ← block env fuel name do
        result := dictSet result (name ++ "." ++ path) texts
  for (areaName, area) in areas do
    let comments ← blockComments env fuel area
    result ← mergeAll env (areaName ++ ".") result comments
  pure result

/-! ## Looking comments up -/

/-- Resolved comments with their languages in the order first seen (`Comments`). -/
structure Resolved where
  languages : List String
  entries : List (String × Texts)

def Resolved.make (entries : List (String × Texts)) : Resolved :=
  let languages := (entries.flatMap fun (_, t) => t.map (·.1)).eraseDups
  let rank (l : String) : Nat := languages.idxOf l
  { languages,
    entries := (entries.filter (!·.2.isEmpty)).map fun (n, t) => (n, t.mergeSort (fun a b => rank a.1 ≤ rank b.1)) }

/-- `_split_indexes`: the name without its `[...]` indexes, and each index with its offset
    in that shape. -/
def splitIndexes (name : String) : String × List (Nat × String) :=
  let rec go : Nat → List Char → List Char → List (Nat × String) → List Char × List (Nat × String)
    | 0, _, shape, idx => (shape.reverse, idx.reverse)
    | _ + 1, [], shape, idx => (shape.reverse, idx.reverse)
    | fuel + 1, '[' :: rest, shape, idx =>
      if rest.contains ']' then
        let inner := rest.takeWhile (· != ']')
        go fuel (rest.drop (inner.length + 1)) shape ((shape.length, String.ofList ('[' :: inner ++ [']'])) :: idx)
      else go fuel rest ('[' :: shape) idx
    | fuel + 1, c :: rest, shape, idx => go fuel rest (c :: shape) idx
  let cs := name.toList
  let (shape, idx) := go (cs.length + 1) cs [] []
  (String.ofList shape, idx)

/-- Python list comparison of two lists of numbers. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLt as bs

/-- `Comments._candidates`: the name and the names `find` falls back to, in order. -/
def Resolved.candidates (r : Resolved) (name : String) : List String :=
  let (shape, indexes) := splitIndexes name
  let offsets := indexes.map (·.1)
  let layouts := (r.entries.filterMap fun (n, _) =>
    let (s, i) := splitIndexes n
    if s == shape then some (i.map (·.1)) else none).eraseDups
  let fits := layouts.filter fun l => l.all (offsets.contains ·)
  let key (l : List Nat) : Nat × List Nat :=
    (l.length, ((List.range offsets.length).filter fun i => !l.contains (offsets[i]!)).map
      (fun i => offsets.length - 1 - i) |>.mergeSort (· ≤ ·))
  let before (a b : List Nat) : Bool :=
    let (la, da) := key a
    let (lb, db) := key b
    la > lb || (la == lb && (lexLt da db || da == db))
  let sorted := fits.mergeSort before
  sorted.map fun layout =>
    let (parts, last) := indexes.foldl (fun (parts, last) (offset, index) =>
      if layout.contains offset then (parts ++ [String.ofList ((shape.toList.drop last).take (offset - last)), index], offset)
      else (parts, last)) ([], 0)
    String.join (parts ++ [String.ofList (shape.toList.drop last)])

/-- `Comments.languages`: the text `find` gives in each language. -/
def Resolved.textsOf (r : Resolved) (name : String) : Texts :=
  (r.candidates name).foldl (fun merged candidate =>
    ((dictGet r.entries candidate).getD []).foldl (fun merged (l, t) =>
      if merged.any (·.1 == l) then merged else merged ++ [(l, t)]) merged) []

/-- `Comments.find`. -/
def Resolved.find (r : Resolved) (name : String) (language : Option String := none) : Option String :=
  let texts := r.textsOf name
  match language with
  | some l => dictGet texts l
  | none => (r.languages.find? fun l => texts.any (·.1 == l)).bind (dictGet texts)

/-- `CommentCollector.resolve` over collected blocks and areas: `none` for a block or area
    whose documents s7commplus skips as corrupt is left out by the caller. -/
def resolve (limits : Limits) (blocks : List (String × BlockComments)) (roots : List String)
    (areas : List (String × BlockComments)) : Except String Resolved := do
  let (entries, _) ← (program { blocks, limits } roots areas).run {}
  pure (Resolved.make entries)

/-! ## Properties -/

theorem dictSet_keys_nodup {α : Type} (d : List (String × α)) (k : String) (v : α)
    (h : (d.map (·.1)).Nodup) : ((dictSet d k v).map (·.1)).Nodup := by
  have := update_keys_nodup d [(k, v)] h
  simpa [update, dictSet] using this

theorem dictGet_append {α : Type} (d : List (String × α)) (k l : String) (v : α) :
    dictGet (d ++ [(k, v)]) l = (dictGet d l).or (if k == l then some v else none) := by
  unfold dictGet
  rw [List.find?_append]
  cases d.find? (·.1 == l) <;> by_cases h : k == l <;> simp [h]

theorem any_eq_dictGet {α : Type} (d : List (String × α)) (l : String) :
    d.any (·.1 == l) = (dictGet d l).isSome := by
  simp only [dictGet, Option.isSome_map]
  induction d with
  | nil => rfl
  | cons a rest ih => by_cases h : a.1 == l <;> simp [List.find?_cons, h, ih]

theorem firstWins (l : String) : ∀ (texts merged : Texts),
    dictGet (texts.foldl (fun merged (k, t) => if merged.any (·.1 == k) then merged else merged ++ [(k, t)]) merged) l =
      (dictGet merged l).or (dictGet texts l)
  | [], merged => by simp [dictGet]
  | (k, t) :: rest, merged => by
    rw [List.foldl_cons, firstWins l rest]
    have hcons : dictGet ((k, t) :: rest) l = (if k == l then some t else none).or (dictGet rest l) := by
      by_cases h : k == l <;> simp [dictGet, h]
    rw [hcons]
    simp only [any_eq_dictGet]
    split
    · rename_i h
      by_cases hk : k == l
      · rw [beq_iff_eq] at hk
        subst hk
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
        simp [hv]
      · simp [hk]
    · rw [dictGet_append, Option.or_assoc]

/-- **The nearest comment wins**: the text of a name in a language is that of the first name
    `find` falls back to (`candidates`: the fewest indexes dropped first) that has one in it. -/
theorem find_language (r : Resolved) (name language : String) :
    r.find name (some language) =
      (r.candidates name).findSome? fun candidate => dictGet ((dictGet r.entries candidate).getD []) language := by
  have key : ∀ (candidates : List String) (merged : Texts),
      dictGet (candidates.foldl (fun merged candidate =>
        ((dictGet r.entries candidate).getD []).foldl (fun merged (l, t) =>
          if merged.any (·.1 == l) then merged else merged ++ [(l, t)]) merged) merged) language =
      (dictGet merged language).or
        (candidates.findSome? fun candidate => dictGet ((dictGet r.entries candidate).getD []) language) := by
    intro candidates
    induction candidates with
    | nil => simp
    | cons c rest ih =>
      intro merged
      rw [List.foldl_cons, ih, firstWins, List.findSome?_cons, Option.or_assoc]
      cases dictGet ((dictGet r.entries c).getD []) language <;> simp
  simp only [Resolved.find, Resolved.textsOf, key]
  simp [dictGet]

/-- Without a language, the text is in the first language of the program that the name, or a
    name it falls back to, has a text in. -/
theorem find_default (r : Resolved) (name text : String) (h : r.find name = some text) :
    ∃ language ∈ r.languages, r.find name (some language) = some text := by
  simp only [Resolved.find, Option.bind_eq_some_iff] at h
  obtain ⟨language, hl, ht⟩ := h
  exact ⟨language, List.mem_of_find?_eq_some hl, ht⟩

theorem splitIndexes_example :
    splitIndexes "DB.m[1].s[2,3]" = ("DB.m.s", [(4, "[1]"), (6, "[2,3]")]) := by decide

end LeanS7CommPlus.Comments
