import LeanS7CommPlus.Symbols

/-!
# Browsing some data blocks, and noticing a changed program

s7commplus's `browse(datablocks=...)` reads the types of the named data blocks only, one
EXPLORE per type (`_explore_types`), instead of the type information of the whole program.
Its `refresh_caches_if_program_changed()` compares the data-block list and the modification
time of each cached block's type with those the tag list was built from, and browses again
when one of them changed.

- `wantedBlocks` picks the blocks by name or number (`_checked_datablocks`,
  `_wanted_datablocks`), `exploreTypes` follows the types from their roots, and
  `SessionOps.tagsOf` puts them together (`_browse_layout`).
- `ProgramCatalog` is a tag list with what it was built from, `SessionOps.readCatalog` builds
  one and `SessionOps.refreshCatalog` rebuilds it when the program changed.

`BrowseAssurance` proves that the tags of the named blocks are those the whole program's type
information gives for them. `integration/fuzz.py` compares the pieces with s7commplus's (kinds
`wantedblocks`, `typewalk` and `typeobject`).
-/

namespace LeanS7CommPlus

/-- A data block as `browse(datablocks=...)` takes it: by name or by number. -/
inductive BlockName where
  | name (name : String)
  | number (number : Nat)
  deriving DecidableEq, Repr

/-- An entry of the data-block list: access area, name and number. -/
abbrev BlockEntry := UInt32 × String × UInt32

def BlockName.names (block : BlockName) (entry : BlockEntry) : Bool :=
  match block with
  | BlockName.name wanted => entry.2.1 == wanted
  | BlockName.number wanted => entry.2.2.toNat == wanted

/-- Refuse a block number that is not 1 to 65535 (`_check_block`). -/
def checkBlockName : BlockName → Except String Unit
  | BlockName.name _ => .ok ()
  | .number number =>
    if 0 < number ∧ number ≤ 0xFFFF then .ok ()
    else .error s!"Data block number {number} is not 1 to 65535"

/-- The listed blocks with a number and an access area that `wanted` names, in the listed
    order, or why there are none for one of the names. -/
def wantedBlocks (blocks : List BlockEntry) (wanted : List BlockName) : Except String (List BlockEntry) := do
  wanted.forM checkBlockName
  let known := blocks.filter fun (area, _, number) => number != 0 && area != 0
  match wanted.find? fun block => !known.any block.names with
  | some (.name name) => throw s!"No data block named {name}"
  | some (.number number) => throw s!"No data block numbered {number}"
  | none => pure (known.filter fun entry => wanted.any (·.names entry))

/-- The types that the members of a type have, each once: structs, UDTs and function-block
    instances (`member_type_ids`). -/
def TypeObject.memberTypeIds (type : TypeObject) : List UInt32 :=
  (type.vartypes.filterMap (·.offsets.relation)).eraseDups

/-- The type object `typeId` in the reply to an EXPLORE of it (`find_type_object`). -/
def typeObjectIn (items : List Item) (typeId : UInt32) : Option TypeObject :=
  (objectsOf items).find? (·.relationId == typeId)

/-- The modification time of the type object `typeId` in the reply to an EXPLORE of it
    (`find_object_attribute`). -/
def modifiedIn (items : List Item) (typeId : UInt32) : Option ByteArray :=
  (objectsOf items).findSome? fun type => if type.relationId == typeId then type.modified else none

/-- The most types that browsing some data blocks follows (`MAX_BROWSED_TYPES`), so a
    controller that keeps naming new ones cannot hold it for ever. -/
def maxBrowsedTypes : Nat := 65536

section
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- Get the types in `pending` and those of their members, one by one with `fetch`, `found`
    holding those already there: every type, or `none` when `fetch` does not give one. At most
    `fuel` more are fetched. -/
def exploreTypes (fetch : σ → UInt32 → m (σ × Option TypeObject)) :
    Nat → σ → List UInt32 → List TypeObject → m (σ × Option (List TypeObject))
  | _, session, [], found => pure (session, some found)
  | fuel, session, typeId :: rest, found =>
    if found.any (·.relationId == typeId) then exploreTypes fetch fuel session rest found
    else match fuel with
      | 0 => failW s!"The data blocks have more than {maxBrowsedTypes} types"
      | fuel + 1 => do
        let (session, type) ← fetch session typeId
        match type with
        | none => pure (session, none)
        | some type =>
          exploreTypes fetch fuel session (type.memberTypeIds.reverse ++ rest) (found ++ [type])
termination_by fuel _ pending => (fuel, pending.length)

/-- The first of `times` for which `current` gives another time, with what it gave. -/
def firstChanged (current : σ → UInt32 → m (σ × Option ByteArray)) :
    σ → List (UInt32 × ByteArray) → m (σ × Option (UInt32 × ByteArray × Option ByteArray))
  | session, [] => pure (session, none)
  | session, (typeId, seen) :: rest => do
    let (session, now) ← current session typeId
    if now = some seen then firstChanged current session rest
    else pure (session, some (typeId, seen, now))

end

/-- A tag list with what it was built from: the data-block list and the modification times of
    the blocks' types. `silent` are the types whose time the controller lists with the whole
    program but does not give when asked for it alone; they are left out of `times`. -/
structure ProgramCatalog where
  tags : List Tag
  blocks : List BlockEntry
  times : List (UInt32 × ByteArray)
  silent : List UInt32 := []

/-- Set the time of a type, in place when it has one already. -/
def setTime (times : List (UInt32 × ByteArray)) (typeId : UInt32) (time : ByteArray) :
    List (UInt32 × ByteArray) :=
  if times.any (·.1 == typeId) then times.map fun entry => if entry.1 == typeId then (typeId, time) else entry
  else times ++ [(typeId, time)]

/-- The modification time of each root's type, where the controller gives one
    (`_type_info_times`). -/
def typeTimes (roots : List Root) (types : List TypeObject) : List (UInt32 × ByteArray) :=
  types.foldl (fun times type => match type.modified with
    | some time => if roots.any (·.2.2 == type.relationId) then setTime times type.relationId time else times
    | none => times) []

namespace SessionOps
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- One type object, from an EXPLORE of it alone; `none` when the controller does not give it. -/
def exploreType (session : σ) (typeId : UInt32) : m (σ × Option TypeObject) := do
  let (session, items) ← ops.tryExplore session typeId []
  pure (session, items.bind (typeObjectIn · typeId))

/-- The modification time of one type, from an EXPLORE that asks for it alone
    (`_read_type_info_time`). -/
def typeTime (session : σ) (typeId : UInt32) : m (σ × Option ByteArray) := do
  let (session, items) ← ops.tryExplore session typeId [modifiedAttribute]
  pure (session, items.bind (modifiedIn · typeId))

/-- The types of `roots` and of their members, one EXPLORE each, or the type information of
    the whole program when the controller leaves one out (`_explore_types`). -/
def typesOf (session : σ) (roots : List Root) : m (σ × List TypeObject) := do
  let (session, types) ← exploreTypes ops.exploreType maxBrowsedTypes session (roots.map (·.2.2)).reverse []
  match types with
  | some types => pure (session, types)
  | none => ops.typeInformation session

/-- Every readable tag of the data blocks `wanted`, as s7commplus `browse(datablocks=...)`
    lists them. A block without type information, such as one in load memory only, is an error. -/
def tagsOf (session : σ) (wanted : List BlockName) : m (σ × List Tag) := do
  orFailTextW (wanted.forM checkBlockName)
  let (session, blocks) ← ops.listDataBlocks session
  let chosen ← orFailTextW (wantedBlocks blocks wanted)
  let (session, roots) ← leafRoots ops session [] chosen
  match chosen.find? fun (area, _, _) => !roots.any (·.2.1 == area) with
  | some (_, name, _) => failW s!"Data block {name} has no type info: it may be in load memory only"
  | none =>
    let (session, types) ← ops.typesOf session roots
    pure (session, programTags types roots)

/-- The tag list of the whole program with what it was built from (`refresh_tag_catalog`). -/
def readCatalog (session : σ) (silent : List UInt32 := []) : m (σ × ProgramCatalog) := do
  let (session, blocks) ← ops.listDataBlocks session
  let (session, roots) ← leafRoots ops session [] blocks
  let (session, types) ← ops.typeInformation session
  let roots := roots ++ processAreaRoots
  pure (session, { tags := programTags types roots, blocks, silent,
                   times := (typeTimes roots types).filter fun entry => !silent.contains entry.1 })

/-- Build the catalog again when the program changed since it was built, as s7commplus
    `refresh_caches_if_program_changed()` finds out: the data-block list differs, or the
    modification time of a recorded type does or is not given any more. `none` when nothing
    changed. A type whose time is still listed but not given when asked for alone is checked
    by the block list only from then on. -/
def refreshCatalog (session : σ) (catalog : ProgramCatalog) : m (σ × Option ProgramCatalog) := do
  let (session, blocks) ← ops.listDataBlocks session
  if !blocks.isPerm catalog.blocks then
    let (session, fresh) ← ops.readCatalog session catalog.silent
    pure (session, some fresh)
  else
    let (session, changed) ← firstChanged ops.typeTime session catalog.times
    match changed with
    | none => pure (session, none)
    | some (typeId, seen, now) =>
      let (session, fresh) ← ops.readCatalog session catalog.silent
      if now = none ∧ (typeId, seen) ∈ fresh.times then
        pure (session, some { fresh with silent := typeId :: fresh.silent
                                         times := fresh.times.filter (·.1 != typeId) })
      else pure (session, some fresh)

end SessionOps

/-- Every readable tag of the data blocks `wanted` (`SessionOps.tagsOf`). -/
def PlcSession.tagsOf {σ : Type} [PlcSession σ] (session : σ) (wanted : List BlockName) : IO (σ × List Tag) :=
  (ops σ).tagsOf session wanted

/-- The tag list with what it was built from (`SessionOps.readCatalog`). -/
def PlcSession.readCatalog {σ : Type} [PlcSession σ] (session : σ) : IO (σ × ProgramCatalog) :=
  (ops σ).readCatalog session

/-- The catalog built again when the program changed (`SessionOps.refreshCatalog`). -/
def PlcSession.refreshCatalog {σ : Type} [PlcSession σ] (session : σ) (catalog : ProgramCatalog) :
    IO (σ × Option ProgramCatalog) :=
  (ops σ).refreshCatalog session catalog

end LeanS7CommPlus
