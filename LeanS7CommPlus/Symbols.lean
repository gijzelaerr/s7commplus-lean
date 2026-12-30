import LeanS7CommPlus.TagTreeAssurance

/-!
# Listing a controller's tags

`allTags` lists every tag of a controller as s7commplus `browse()` does: it reads the
data-block list, each block's LID 1 (the relation id of the type object that describes the
block) and the type information, and `programTags` finds the tags in them. The tags of the
native process areas follow those of the data blocks.

`tagBlocks` picks the data blocks that can hold given tags, so that reading a tag by name
(`Multi`) asks for the type-info ids of those only; `programTags_tagBlocks` proves that the
others hold none of them.
-/

namespace LeanS7CommPlus

open LeanS7

/-- A number in upper-case hexadecimal, as s7commplus writes access sequences. -/
def upperHex (value : Nat) : String :=
  String.ofList ((Nat.toDigits 16 value).map Char.toUpper)

/-- An access sequence as s7commplus `browse()` writes it: area and LIDs in hex, dotted. -/
def accessSequence (area : UInt32) (lids : List UInt32) : String :=
  ".".intercalate ((area :: lids).map fun value => upperHex value.toNat)

/-- The roots `allTags` lists tags of, from the type-info id read for each block:
    a block whose read failed or gave id 0 is left out. -/
def leafRoot (roots : List (String × UInt32 × UInt32)) (name : String) (area : UInt32)
    (result : Except String UInt32) : List (String × UInt32 × UInt32) :=
  match result with
  | .ok typeId => if typeId != 0 then roots ++ [(name, area, typeId)] else roots
  | .error _ => roots

/-- The process areas s7commplus `browse()` lists after the data blocks: name, access area
    and synthetic type-info id (`typeinfo.PROCESS_AREAS`). -/
def processAreaRoots : List (String × UInt32 × UInt32) :=
  [("IArea", 80, 0x90010000), ("QArea", 81, 0x90020000), ("MArea", 82, 0x90030000),
    ("S7Timers", 84, 0x90050000), ("S7Counters", 83, 0x90060000)]

/-- Whether a tag with this name can lie in the block or area named `root`. -/
def rootHolds (root tag : String) : Bool := root == tag || goesOn root.toList tag.toList

/-- The data blocks that can hold one of `tags`. A block's name may hold a `.`, so a tag can
    fit more than one. -/
def tagBlocks (blocks : List (UInt32 × String × UInt32)) (tags : List String) :
    List (UInt32 × String × UInt32) :=
  blocks.filter fun (_, name, _) => tags.any (rootHolds name)

/-- A root that cannot hold a tag has no tag of that name, so leaving it out changes nothing. -/
theorem programTags_tagBlocks (types : List TypeObject) (roots : List Root) (name : String) (tag : Tag)
    (hname : tag.name = name) :
    tag ∈ programTags types roots ↔ tag ∈ programTags types (roots.filter fun root => rootHolds root.1 name) := by
  unfold programTags
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨root, hroot, ht⟩
    refine ⟨root, ⟨hroot, ?_⟩, ht⟩
    obtain ⟨rest, h1, h2⟩ := tagsBelow_name types _ _ tag ht
    rw [hname, show (Root.place root).name = root.1 from rfl] at h1
    unfold rootHolds
    by_cases he : rest = []
    · subst he
      simp only [List.append_nil, String.toList_inj] at h1
      simp [h1]
    · rw [h1, goesOn_of_append h2 he, Bool.or_true]
  · rintro ⟨root, ⟨hroot, -⟩, ht⟩
    exact ⟨root, hroot, ht⟩

namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- The type-info id of each block in `blocks` with a number and an area, in order,
    added to `roots` (`leafRoot`). -/
def leafRoots : σ → List (String × UInt32 × UInt32) → List (UInt32 × String × UInt32) →
    m (σ × List (String × UInt32 × UInt32))
  | session, roots, [] => pure (session, roots)
  | session, roots, (area, name, number) :: rest =>
    if number == 0 || area == 0 then leafRoots session roots rest
    else do
      let (session, result) ← ops.typeInfoIdResult session area
      leafRoots session (leafRoot roots name area result) rest

/-- Every readable tag of every data block, then of the process areas (`processAreaRoots`), as
    s7commplus `browse()` lists them, with their addresses. A block whose LID 1 the controller
    does not give is left out, as s7commplus does. -/
def allTags (session : σ) : m (σ × List Tag) := do
  let (session, blocks) ← ops.listDataBlocks session
  let (session, roots) ← leafRoots ops session [] blocks
  let (session, types) ← ops.typeInformation session
  pure (session, programTags types (roots ++ processAreaRoots))

end SessionOps

/-- Every readable tag of every data block and process area (`SessionOps.allTags`). -/
def PlcSession.allTags {σ : Type} [PlcSession σ] (session : σ) : IO (σ × List Tag) :=
  (ops σ).allTags session

def Client.allTags (client : Client) : IO (Client × List Tag) :=
  PlcSession.allTags client

end LeanS7CommPlus
