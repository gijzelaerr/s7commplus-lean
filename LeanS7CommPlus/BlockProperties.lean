import LeanS7CommPlus.Tree

/-!
# Block properties

The properties TIA Portal shows for a block, read from the reply to an EXPLORE of the
block's own relation id that asks for `blockPropertyAttributes`, as s7commplus
`block_properties.parse_block_properties` reads them from the bytes.

The block is the first object in the reply with that relation id. Only its own
attributes count, not those of the objects and structs inside it, and of an attribute
sent twice the first one counts. From them:

- name (233), a WString; number (2521) and language (2523), load memory (2454) and work
  memory (2451), each a scalar USInt, UInt, UDInt or ULInt;
- the times the code (2453), the interface (2543) and the data (2529) changed, and the
  last load (8067), each a scalar ULInt or Timestamp in nanoseconds since 1970;
- title (4287) and comment (4288), sparse WString arrays keyed by the language's LCID
  plus one; empty texts are left out;
- a data block's type info (7833), a scalar RID;
- whether the block carries an IdentES document (2449), a scalar BLOB.

An attribute of another form counts as absent. The block type comes from the object's
ClassId. A data block's kind comes from its IdentES document whenever it has one; that
document is zlib-compressed XML with a preset dictionary, read in `LeanS7CommPlus.IdentEs`
(`details`), so here the kind is decided only for a data block without one, from its type
info (`kindOfTypeInfo`).

Which ClassIds, attribute ids and type-info areas mean what is controller evidence, not a
theorem: replies of S7-1500s on FW V1.8, V2.9 and V3.0 compared with TIA Portal (s7commplus
`block_properties.py`, `tests/fixtures/block_properties_1512sp_v184.py`). They are the named
parameters below. The theorems say what the reading does with them: a block object of
attributes reads back as those attributes (`objectAttributes_block`), objects inside it are
skipped (`directAttributes_nested`), and the data block kinds (`kindOfTypeInfo_global_iff`,
`kindOfTypeInfo_instance_iff`, `kindOfTypeInfo_udt_iff`,
`kindOfTypeInfo_technologyObject_iff`).

The reference finds the block by searching the bytes for `0xA1` and the relation id, and steps
over elements it does not know one byte at a time; here the reply is decoded as object trees
first, so a reply whose tree is malformed is refused.
-/

namespace LeanS7CommPlus

namespace BlockAttribute
/-- s7commplus `Ids.OBJECT_VARIABLE_TYPE_NAME`. -/
def name : UInt32 := 233
/-- `Ids.BLOCK_BLOCK_NUMBER`, `Ids.BLOCK_BLOCK_LANGUAGE`. -/
def number : UInt32 := 2521
def language : UInt32 := 2523
/-- `Ids.BLOCK_IDENT_ES`, `Ids.BLOCK_WORK_MEMORY`, `Ids.BLOCK_CODE_MODIFIED`, `Ids.BLOCK_LOAD_MEMORY`. -/
def identEs : UInt32 := 2449
def workMemory : UInt32 := 2451
def codeModified : UInt32 := 2453
def loadMemory : UInt32 := 2454
/-- `Ids.BLOCK_DATA_MODIFIED`, `Ids.BLOCK_INTERFACE_MODIFIED`, `Ids.BLOCK_LAST_LOADED`. -/
def dataModified : UInt32 := 2529
def interfaceModified : UInt32 := 2543
def lastLoaded : UInt32 := 8067
/-- `Ids.AS_OBJECT_ES_TITLE`, `Ids.AS_OBJECT_ES_COMMENT`, `Ids.DB_TYPE_INFO_RID`. -/
def title : UInt32 := 4287
def comment : UInt32 := 4288
def typeInfoRid : UInt32 := 7833
end BlockAttribute

/-- The attributes the EXPLORE asks for, in the order s7commplus `BLOCK_PROPERTY_ATTRIBUTES`
    lists them. -/
def blockPropertyAttributes : List UInt32 :=
  [BlockAttribute.name, BlockAttribute.number, BlockAttribute.language, BlockAttribute.loadMemory,
    BlockAttribute.workMemory, BlockAttribute.codeModified, BlockAttribute.interfaceModified,
    BlockAttribute.dataModified, BlockAttribute.lastLoaded, BlockAttribute.title,
    BlockAttribute.comment, BlockAttribute.identEs, BlockAttribute.typeInfoRid]

/-- The block type of each ClassId seen for a block object (s7commplus `_BLOCK_TYPES`):
    `Ids.DB_CLASS_RID` 2574 and `TECHNOLOGY_OBJECT_CLASS_RID` 4600 (a technology object's DB,
    such as the SpeedAxis in DB 333 of a CPU 1512SP F-1 PN FW V4.1.6), `FB_CLASS_RID` 2578,
    `FC_CLASS_RID` 2579, and the OBs `PROGRAM_CYCLE_OB_CLASS_RID` 2647 (seen),
    `CYCLIC_OB_CLASS_RID` 2640 (unverified), `MC_SERVO_OB_CLASS_RID` 4637 and
    `MC_INTERPOLATOR_OB_CLASS_RID` 4639 (seen on that CPU 1512SP F-1 PN). A system block has the class
    of an FB or FC and a relation id in an area of its own: 0x8A20 for an SFB, 0x8A21 for an SFC. -/
def blockTypeOf (classId relationId : UInt32) : Option String :=
  if classId = 2574 ∨ classId = 4600 then some "DB"
  else if classId = 2578 then some (if relationId >>> 16 = 0x8A20 then "SFB" else "FB")
  else if classId = 2579 then some (if relationId >>> 16 = 0x8A21 then "SFC" else "FC")
  else if classId = 2640 ∨ classId = 2647 ∨ classId = 4637 ∨ classId = 4639 then some "OB"
  else none

/-- Whether an object's ClassFlags mark a failsafe block (`failsafe_from_class_flags`). -/
def failsafeOf (classFlags : UInt32) : Bool := classFlags &&& 0x40000000 != 0

inductive DataBlockKind where
  | global
  | «instance»
  | udt
  | technologyObject
  | unknown
  deriving BEq, DecidableEq, Repr

def DataBlockKind.name : DataBlockKind → String
  | .global => "global"
  | .instance => "instance"
  | .udt => "udt"
  | .technologyObject => "technology_object"
  | .unknown => "unknown"

/-- The type-info areas of the data block kinds (s7commplus `datablock_kind_from_type_info`): a
    global DB's type info is `0x9200` and its own number, an instance DB's lies in `0x9300`, or
    in `0x0205` for an instance DB of a system FB (the F-runtime DBs 30000 and up of a CPU 1512SP
    F-1 PN FW V4.1.6), a DB typed with a UDT has one in `0x91FD` (optimized) or `0x91FF`
    (standard), and a technology object's DB one in `0x0204` (the SpeedAxis of that CPU, the only
    technology object seen). -/
def globalTypeInfoArea : UInt32 := 0x9200
def instanceTypeInfoAreas : List UInt32 := [0x9300, 0x0205]
def udtTypeInfoAreas : List UInt32 := [0x91FD, 0x91FF]
def technologyObjectTypeInfoArea : UInt32 := 0x0204

/-- The kind of a data block without an IdentES document, from its type info. -/
def kindOfTypeInfo (typeInfoRid : Option UInt32) (number : Option Nat) : DataBlockKind :=
  match typeInfoRid with
  | none => .unknown
  | some rid =>
    if rid >>> 16 = globalTypeInfoArea ∧ number = some (rid &&& 0xFFFF).toNat then .global
    else if rid >>> 16 ∈ instanceTypeInfoAreas then .instance
    else if rid >>> 16 ∈ udtTypeInfoAreas then .udt
    else if rid >>> 16 = technologyObjectTypeInfoArea then .technologyObject
    else .unknown

/-! ## The block's own attributes -/

/-- The attributes of the object at depth 0, until it ends. `depth` counts the objects
    and structs opened inside it. -/
def directAttributes : Nat → List Item → List (UInt32 × Value)
  | _, [] => []
  | 0, .objectEnd :: _ => []
  | depth + 1, .objectEnd :: rest => directAttributes depth rest
  | depth, .objectStart .. :: rest => directAttributes (depth + 1) rest
  | depth, .attributeStruct .. :: rest => directAttributes (depth + 1) rest
  | depth, .memberStruct .. :: rest => directAttributes (depth + 1) rest
  | depth + 1, .structEnd :: rest => directAttributes depth rest
  | 0, .attribute id value :: rest => (id, value) :: directAttributes 0 rest
  | depth, _ :: rest => directAttributes depth rest

/-- The ClassId and the own attributes of the first object `relationId` in the tree. -/
def objectAttributes (relationId : UInt32) : List Item → Option (UInt32 × List (UInt32 × Value))
  | [] => none
  | .objectStart id classId _ _ _ :: rest =>
    if id = relationId then some (classId, directAttributes 0 rest) else objectAttributes relationId rest
  | _ :: rest => objectAttributes relationId rest

/-- The ClassFlags of the first object with this relation id; 0 when there is none. -/
def objectClassFlags (relationId : UInt32) : List Item → UInt32
  | [] => 0
  | .objectStart id _ classFlags _ _ :: rest => if id = relationId then classFlags else objectClassFlags relationId rest
  | _ :: rest => objectClassFlags relationId rest

/-- The first attribute with this id. -/
def attributeValue (attributes : List (UInt32 × Value)) (id : UInt32) : Option Value :=
  (attributes.find? (·.1 == id)).map (·.2)

def unsignedOf : Option Value → Option Nat
  | some (.scalar (.usint v)) => some v.toNat
  | some (.scalar (.uint v)) => some v.toNat
  | some (.scalar (.udint v)) => some v.toNat
  | some (.scalar (.ulint v)) => some v.toNat
  | _ => none

def nanosecondsOf : Option Value → Option UInt64
  | some (.scalar (.ulint v)) => some v
  | some (.scalar (.timestamp v)) => some v
  | _ => none

def ridOf : Option Value → Option UInt32
  | some (.scalar (.rid v)) => some v
  | _ => none

/-- A WString's UTF-8 bytes, undecoded. -/
def wstringOf : Option Value → Option ByteArray
  | some (.scalar (.wstring utf8)) => some utf8
  | _ => none

def isBlob : Option Value → Bool
  | some (.scalar (.blob ..)) => true
  | some (.scalar (.typedBlob ..)) => true
  | some (.scalar (.typedBlobMembers ..)) => true
  | _ => false

/-- The non-empty texts of a sparse WString array, by LCID (the key minus one). -/
def textsOf : Option Value → List (UInt32 × ByteArray)
  | some (.sparse datatype entries) =>
    if datatype = DataType.wstring then
      entries.filterMap fun
        | (key, .wstring utf8) => if utf8.isEmpty then none else some (key - 1, utf8)
        | _ => none
    else []
  | _ => []

structure BlockProperties where
  relationId : UInt32
  classId : UInt32
  classFlags : UInt32
  name : Option ByteArray
  number : Option Nat
  language : Option Nat
  loadMemory : Option Nat
  workMemory : Option Nat
  codeModified : Option UInt64
  interfaceModified : Option UInt64
  dataModified : Option UInt64
  lastLoaded : Option UInt64
  title : List (UInt32 × ByteArray)
  comment : List (UInt32 × ByteArray)
  typeInfoRid : Option UInt32
  hasIdentEs : Bool

def BlockProperties.blockType (p : BlockProperties) : Option String := blockTypeOf p.classId p.relationId

/-- Whether the block belongs to the safety program (`is_failsafe`). -/
def BlockProperties.isFailsafe (p : BlockProperties) : Bool := failsafeOf p.classFlags

/-- A data block's kind when it can be decided here: none for other blocks, and for a data
    block whose IdentES document decides. -/
def BlockProperties.dataBlockKind (p : BlockProperties) : Option DataBlockKind :=
  if p.blockType = some "DB" ∧ !p.hasIdentEs then some (kindOfTypeInfo p.typeInfoRid p.number)
  else none

def blockPropertiesOf (relationId classId classFlags : UInt32) (attributes : List (UInt32 × Value)) : BlockProperties :=
  let get := attributeValue attributes
  { relationId
    classId
    classFlags
    name := wstringOf (get BlockAttribute.name)
    number := unsignedOf (get BlockAttribute.number)
    language := unsignedOf (get BlockAttribute.language)
    loadMemory := unsignedOf (get BlockAttribute.loadMemory)
    workMemory := unsignedOf (get BlockAttribute.workMemory)
    codeModified := nanosecondsOf (get BlockAttribute.codeModified)
    interfaceModified := nanosecondsOf (get BlockAttribute.interfaceModified)
    dataModified := nanosecondsOf (get BlockAttribute.dataModified)
    lastLoaded := nanosecondsOf (get BlockAttribute.lastLoaded)
    title := textsOf (get BlockAttribute.title)
    comment := textsOf (get BlockAttribute.comment)
    typeInfoRid := ridOf (get BlockAttribute.typeInfoRid)
    hasIdentEs := isBlob (get BlockAttribute.identEs) }

/-- The properties of the block `relationId` in the decoded EXPLORE reply. -/
def blockProperties (relationId : UInt32) (items : List Item) : Except String BlockProperties :=
  match objectAttributes relationId items with
  | some (classId, attributes) => .ok (blockPropertiesOf relationId classId (objectClassFlags relationId items) attributes)
  | none => .error s!"EXPLORE reply holds no object {relationId.toNat}"

/-! ## Theorems -/

/-- The items of an object's own attributes. -/
def attributeItems (attributes : List (UInt32 × Value)) : List Item :=
  attributes.map fun (id, value) => .attribute id value

theorem directAttributes_attributes (depth : Nat) (attributes : List (UInt32 × Value))
    (rest : List Item) :
    directAttributes (depth + 1) (attributeItems attributes ++ rest) = directAttributes (depth + 1) rest := by
  induction attributes with
  | nil => rfl
  | cons head tail ih => simp [attributeItems, directAttributes] at ih ⊢; exact ih

theorem directAttributes_own (attributes : List (UInt32 × Value)) (rest : List Item) :
    directAttributes 0 (attributeItems attributes ++ .objectEnd :: rest) = attributes := by
  induction attributes with
  | nil => simp [attributeItems, directAttributes]
  | cons head tail ih =>
    obtain ⟨id, value⟩ := head
    simp [attributeItems, directAttributes] at ih ⊢; exact ih

/-- An object of attributes inside the block is skipped. -/
theorem directAttributes_nested (depth : Nat) (relationId classId classFlags attributeId attributeFlags : UInt32)
    (inner : List (UInt32 × Value)) (rest : List Item) :
    directAttributes depth
        (.objectStart relationId classId classFlags attributeId attributeFlags ::
          attributeItems inner ++ .objectEnd :: rest) =
      directAttributes depth rest := by
  simp only [directAttributes, List.cons_append]
  rw [directAttributes_attributes]
  simp [directAttributes]

/-- A block object of attributes reads back as its ClassId and those attributes, whatever
    follows it. -/
theorem objectAttributes_block (relationId classId classFlags attributeId attributeFlags : UInt32)
    (attributes : List (UInt32 × Value)) (rest : List Item) :
    objectAttributes relationId
        (.objectStart relationId classId classFlags attributeId attributeFlags ::
          attributeItems attributes ++ .objectEnd :: rest) =
      some (classId, attributes) := by
  simp [objectAttributes, directAttributes_own]

/-- Its ClassFlags are those of its own head, so a failsafe mark of an object inside it does not count. -/
theorem objectClassFlags_block (relationId classId classFlags attributeId attributeFlags : UInt32) (rest : List Item) :
    objectClassFlags relationId (.objectStart relationId classId classFlags attributeId attributeFlags :: rest) =
      classFlags := by
  simp [objectClassFlags]

/-- Objects with another relation id before the block are passed over. -/
theorem objectAttributes_other (relationId id classId classFlags attributeId attributeFlags : UInt32)
    (rest : List Item) (h : id ≠ relationId) :
    objectAttributes relationId (.objectStart id classId classFlags attributeId attributeFlags :: rest) =
      objectAttributes relationId rest := by
  simp [objectAttributes, h]

theorem kindOfTypeInfo_global_iff (typeInfoRid : Option UInt32) (number : Option Nat) :
    kindOfTypeInfo typeInfoRid number = .global ↔
      ∃ rid, typeInfoRid = some rid ∧ rid >>> 16 = globalTypeInfoArea ∧ number = some (rid &&& 0xFFFF).toNat := by
  cases typeInfoRid with
  | none => simp [kindOfTypeInfo]
  | some rid =>
    simp only [kindOfTypeInfo, Option.some.injEq, exists_eq_left']
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem kindOfTypeInfo_instance_iff (typeInfoRid : Option UInt32) (number : Option Nat) :
    kindOfTypeInfo typeInfoRid number = .instance ↔
      ∃ rid, typeInfoRid = some rid ∧ rid >>> 16 ∈ instanceTypeInfoAreas := by
  cases typeInfoRid with
  | none => simp [kindOfTypeInfo]
  | some rid =>
    simp only [kindOfTypeInfo, Option.some.injEq, exists_eq_left']
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rw [h.1]; decide
    · split <;> (try split) <;> (try split) <;> simp_all

theorem kindOfTypeInfo_udt_iff (typeInfoRid : Option UInt32) (number : Option Nat) :
    kindOfTypeInfo typeInfoRid number = .udt ↔
      ∃ rid, typeInfoRid = some rid ∧ rid >>> 16 ∈ udtTypeInfoAreas := by
  cases typeInfoRid with
  | none => simp [kindOfTypeInfo]
  | some rid =>
    simp only [kindOfTypeInfo, Option.some.injEq, exists_eq_left']
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rw [h.1]; decide
    · split
      · rename_i h
        simp only [reduceCtorEq, false_iff]
        intro hu
        simp only [instanceTypeInfoAreas, udtTypeInfoAreas, List.mem_cons, List.mem_nil_iff, or_false] at h hu
        rcases h with h | h <;> rcases hu with hu | hu <;> rw [h] at hu <;> exact absurd hu (by decide)
      · split <;> (try split) <;> simp_all

theorem kindOfTypeInfo_technologyObject_iff (typeInfoRid : Option UInt32) (number : Option Nat) :
    kindOfTypeInfo typeInfoRid number = .technologyObject ↔
      ∃ rid, typeInfoRid = some rid ∧ rid >>> 16 = technologyObjectTypeInfoArea := by
  cases typeInfoRid with
  | none => simp [kindOfTypeInfo]
  | some rid =>
    simp only [kindOfTypeInfo, Option.some.injEq, exists_eq_left']
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rw [h.1]; decide
    · split
      · rename_i h
        simp only [reduceCtorEq, false_iff]
        intro ht
        simp only [instanceTypeInfoAreas, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with h | h <;> rw [h] at ht <;> exact absurd ht (by decide)
      · split
        · rename_i h
          simp only [reduceCtorEq, false_iff]
          intro ht
          simp only [udtTypeInfoAreas, List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with h | h <;> rw [h] at ht <;> exact absurd ht (by decide)
        · split <;> simp_all

end LeanS7CommPlus
