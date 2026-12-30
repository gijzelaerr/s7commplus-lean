import LeanS7CommPlus.Multi
import LeanS7CommPlus.TagStructures

/-!
# Values of tags, structs and arrays by name

s7commplus's `read_value(s)` and `write_value(s)` on a session: a name is a tag, or a struct,
UDT, DTL or array with tags inside (`planValue`, `_value_tags`). All leaves are read in one
batch and put together (`TagStructures.assemble`); a value to write is taken apart, and every
leaf is encoded before anything is written (`encodeValues`).

`NamedValuesIO` proves what each operation sends, that a name never means both a tag and a
struct, and that a write touches only tags of the names it was given, each at most once.
-/

namespace LeanS7CommPlus

open TagStructures (Tree LeafValue LeafTag)

/-- A name to read or write, whether it is a tag itself, and its tags (`_ValuePlan`). -/
structure ValuePlan where
  name : String
  leaf : Bool
  tags : List Tag

/-- The tag `name`, or the tags inside the struct or array `name`; an error when there are none,
    or when more than one tag has the name. -/
def planValue (types : List TypeObject) (roots : List Root) (name : String) : Except String ValuePlan :=
  match resolveTag types roots name, findTag types roots name with
  | .ok tag, _ => .ok { name, leaf := true, tags := [tag] }
  | .error error, some _ => .error error
  | .error error, none =>
    match tagsInside types roots name with
    | [] => .error error
    | tags => .ok { name, leaf := false, tags }

/-- The data blocks that can hold one of `names` or something inside it. A block's name may hold
    a `.`, so it can go on from a name too. -/
def valueBlocks (blocks : List (UInt32 × String × UInt32)) (names : List String) :
    List (UInt32 × String × UInt32) :=
  blocks.filter fun (_, root, _) => names.any fun name => rootHolds root name || goesOn name.toList root.toList

def Tag.leafTag (tag : Tag) : LeafTag :=
  { name := tag.name, softdatatype := tag.softdatatype, stringLength := tag.stringLength }

/-- The value of one name from its tags' raw bytes. -/
def ValuePlan.assemble (plan : ValuePlan) (raws : List (List UInt8)) : Option (Tree LeafValue) :=
  if plan.leaf then
    match plan.tags, raws with
    | [tag], [raw] => some (.leaf (tag.leafTag.decode raw))
    | _, _ => none
  else TagStructures.readStructure plan.name (plan.tags.map Tag.leafTag) raws

/-- The values of the names from the raw bytes of all their tags (`_assemble_values`). -/
def assembleValues : List ValuePlan → List (List UInt8) → Except String (List (Tree LeafValue))
  | [], _ => .ok []
  | plan :: rest, raws =>
    match plan.assemble (raws.take plan.tags.length) with
    | some value => (assembleValues rest (raws.drop plan.tags.length)).map (value :: ·)
    | none => .error s!"{plan.name}: its tags do not make up one value"

/-- The error naming the items that failed (`_raise_failures`). -/
def failures (action : String) (tags : List Tag) (errors : List (Option UInt64)) : Except String Unit :=
  match (tags.zip errors).filterMap fun (tag, error) => error.map (tag.name, ·) with
  | [] => .ok ()
  | failed@((_, code) :: _) =>
    let names := ", ".intercalate ((failed.take 5).map (·.1)) ++ (if failed.length > 5 then ", ..." else "")
    .error s!"{failed.length} of {tags.length} {action} failed: {names}: error {code}"

/-- The raw bytes of every read, or the error naming those that failed. -/
def readBytes (tags : List Tag) (results : List ItemResult) : Except String (List (List UInt8)) := do
  failures "reads" tags (results.map fun | .ok _ => none | .error code => some code)
  pure (results.filterMap fun | .ok value => some value.rawBytes.toList | .error _ => none)

/-- The raw bytes for the tags of one name, only those its value gives. -/
def ValuePlan.encode (plan : ValuePlan) (value : Tree LeafValue) : Option (List (String × List UInt8)) :=
  if plan.leaf then
    plan.tags.mapM fun tag => (TagStructures.encodeLeaf tag.leafTag value).map (tag.name, ·)
  else TagStructures.writeStructure plan.name (plan.tags.map Tag.leafTag) value

/-- Each written tag with its bytes. -/
def ValuePlan.writes (plan : ValuePlan) (value : Tree LeafValue) : Except String (List (Tag × ByteArray)) :=
  match plan.encode value with
  | none => .error s!"{plan.name}: the value does not fit"
  | some encoded => .ok (encoded.filterMap fun (name, raw) =>
      (plan.tags.find? (·.name == name)).map (·, raw.toByteArray))

/-- Every tag to write with its raw bytes (`_encode_values`); an error where a value does not fit
    its name, and where a tag would be written twice. -/
def encodeValues (plans : List ValuePlan) (values : List (Tree LeafValue)) : Except String (List (Tag × ByteArray)) := do
  let writes ← (plans.zip values).mapM fun (plan, value) => plan.writes value
  let writes := writes.flatten
  if (writes.map (·.1.name)).Nodup then pure writes else throw "a tag is written twice"

namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- What each name stands for, from the data-block list, the type-info ids of the blocks that can
    hold it and the type information (`_plan_values`). -/
def planValues (session : σ) (names : List String) : m (σ × List ValuePlan) := do
  let (session, blocks) ← ops.listDataBlocks session
  let (session, roots) ← leafRoots ops session [] (valueBlocks blocks names)
  let (session, types) ← ops.typeInformation session
  let plans ← orFailTextW (names.mapM (planValue types (roots ++ processAreaRoots)))
  pure (session, plans)

/-- Read tags, structs and arrays by name, all their leaves as one batch (s7commplus
    `read_values`). One leaf the controller refuses fails the read. -/
def readValues (session : σ) (names : List String) (limits : BatchLimits := {}) :
    m (σ × List (Tree LeafValue)) := do
  let (session, plans) ← ops.planValues session names
  let tags := plans.flatMap (·.tags)
  let (session, results) ← ops.readSymbolicMulti session (tags.map fun tag => (tag.area, tag.lids)) limits
  let raws ← orFailTextW (readBytes tags results)
  let values ← orFailTextW (assembleValues plans raws)
  pure (session, values)

/-- Write tags, structs and arrays by name, all their leaves as one batch (s7commplus
    `write_values`). A struct's value may leave out members. Every leaf is encoded before
    anything is written; a leaf the controller refuses fails the write, though others may have
    been written. -/
def writeValues (session : σ) (values : List (String × Tree LeafValue)) (limits : BatchLimits := {}) : m σ := do
  let (session, plans) ← ops.planValues session (values.map (·.1))
  let writes ← orFailTextW (encodeValues plans (values.map (·.2)))
  let variables ← orFailTextW (tagWriteValues (writes.map (·.1)) (writes.map (·.2)))
  let (session, errors) ← ops.writeSymbolicMulti session variables limits
  orFailTextW (failures "writes" (writes.map (·.1)) errors)
  pure session

end SessionOps

namespace PlcSession

variable {σ : Type} [PlcSession σ]

/-- Read tags, structs and arrays by name (`SessionOps.readValues`). -/
def readValues (session : σ) (names : List String) (limits : BatchLimits := {}) : IO (σ × List (Tree LeafValue)) :=
  (ops σ).readValues session names limits

/-- Write tags, structs and arrays by name (`SessionOps.writeValues`). -/
def writeValues (session : σ) (values : List (String × Tree LeafValue)) (limits : BatchLimits := {}) : IO σ :=
  (ops σ).writeValues session values limits

end PlcSession

def Client.readValues (client : Client) (names : List String) (limits : BatchLimits := {}) :
    IO (Client × List (Tree LeafValue)) := PlcSession.readValues client names limits

def Client.writeValues (client : Client) (values : List (String × Tree LeafValue)) (limits : BatchLimits := {}) :
    IO Client := PlcSession.writeValues client values limits

end LeanS7CommPlus
