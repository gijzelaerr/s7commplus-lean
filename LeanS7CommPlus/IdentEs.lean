import LeanS7CommPlus.BlockProperties
import LeanS7CommPlus.Comments
import LeanS7CommPlus.BlockInterface

/-!
# A block's IdentES document

A block's attribute 2449 is a BLOB holding the `IdentES` document, compressed against a
preset dictionary after a version the controller puts before it (s7commplus
`block_properties._ident_es`). Its `HeaderData` element carries the author, family,
user-defined ID (`Name`) and version TIA Portal shows, and a data block's `DatablockType`
element says what kind of data block it is and names the FB or UDT it copies (`ofname`,
`ofnumber`). `details` reads them as s7commplus `parse_block_properties` does:

- the document is the first `IdentES` stream among the preset-dictionary streams of the BLOB,
  or none when there is none or it is not well-formed;
- an element is the first one below the root with that tag (`.find(".//tag")`), and its
  attributes are taken as they are;
- a `DatablockType` with a `type` decides the kind: `SharedDB` is a global DB, `IDBofFB` with
  `oftype="FB"` an instance DB, `DBOfType` with `oftype="UDT"` a DB typed with a UDT, any other
  is unknown; without one, the type info decides (`kindOfTypeInfo`);
- the FB or UDT is named only for an instance DB or a UDT-typed DB, and its number is
  `int(ofnumber)` when Python reads one.

The kinds and element names are controller evidence (S7-1500 FW V2.9 and V3.0, see
`block_properties.py`), named here as parameters. The preset dictionaries are LGPL-3.0 and
are passed in at run time.
-/

namespace LeanS7CommPlus

/-- The IdentES document of a block's attribute 2449, when it has one that reads. -/
def identEsDocument (dictionaries : List ByteArray) (value : Option Value) : Option Xml.Element :=
  match value with
  | some (.scalar blob) =>
    if isBlob (some (.scalar blob)) then
      match (Comments.presetStreams dictionaries blob.rawBytes).find? (·.preset.kind == "IdentES") with
      | some stream => (Xml.document stream.text).toOption
      | none => none
    else none
  | _ => none

/-- The attributes of the first element `tag` below the root, or none. -/
def identEsAttributes (document : Option Xml.Element) (tag : String) : List (String × String) :=
  match document with
  | some root => match (root.descendants.drop 1).find? (·.tag == tag) with
    | some element => element.attrs
    | none => []
  | none => []

def lookupAttr (attributes : List (String × String)) (key : String) : Option String :=
  (attributes.find? (·.1 == key)).map (·.2)

/-- The data block kinds an IdentES `DatablockType` names (s7commplus `_DATABLOCK_TYPES`). -/
def kindOfDatablockType (type : String) (ofType : Option String) : DataBlockKind :=
  if type == "SharedDB" then .global
  else if type == "IDBofFB" && ofType == some "FB" then .instance
  else if type == "DBOfType" && ofType == some "UDT" then .udt
  -- a technology object's DB, such as a SpeedAxis (CPU 1512SP F-1 PN FW V4.1.6)
  else if type == "IDBofFBT" && ofType == some "FBT" then .technologyObject
  else .unknown

/-- What the IdentES document adds to a block's properties. -/
structure BlockDetails where
  author : Option String
  family : Option String
  userDefinedId : Option String
  version : Option String
  /-- A data block's kind, `none` for other blocks. -/
  dataBlockKind : Option DataBlockKind
  /-- The `type` of its `DatablockType` as the controller sent it. -/
  dataBlockType : Option String
  /-- The FB of an instance DB or the UDT of a typed DB. -/
  typeName : Option String
  typeNumber : Option Int

/-- The details of the block whose properties are `p` and whose IdentES document is `document`. -/
def details (p : BlockProperties) (document : Option Xml.Element) : BlockDetails :=
  let header := identEsAttributes document "HeaderData"
  let base : BlockDetails := {
    author := lookupAttr header "Author", family := lookupAttr header "Family",
    userDefinedId := lookupAttr header "Name", version := lookupAttr header "Version",
    dataBlockKind := none, dataBlockType := none, typeName := none, typeNumber := none }
  if p.blockType == some "DB" then
    let datablock := identEsAttributes document "DatablockType"
    let type := lookupAttr datablock "type"
    let kind := match type with
      | some t => kindOfDatablockType t (lookupAttr datablock "oftype")
      | none => kindOfTypeInfo p.typeInfoRid p.number
    let typed := kind == .instance || kind == .udt
    { base with
      dataBlockKind := some kind, dataBlockType := type,
      typeName := if typed then lookupAttr datablock "ofname" else none,
      typeNumber := if typed then (lookupAttr datablock "ofnumber").bind (BlockInterface.pyInt ·) else none }
  else base

/-- The properties of the block `relationId` in the decoded EXPLORE reply, with its IdentES
    document read with `dictionaries`. -/
def blockDetails (dictionaries : List ByteArray) (relationId : UInt32) (items : List Item) :
    Except String (BlockProperties × BlockDetails) :=
  match objectAttributes relationId items with
  | some (classId, attributes) =>
    let p := blockPropertiesOf relationId classId (objectClassFlags relationId items) attributes
    .ok (p, details p (identEsDocument dictionaries (attributeValue attributes BlockAttribute.identEs)))
  | none => .error s!"EXPLORE reply holds no object {relationId.toNat}"

/-! ## Properties -/

theorem kindOfDatablockType_shared (ofType : Option String) :
    kindOfDatablockType "SharedDB" ofType = .global := rfl

theorem kindOfDatablockType_instance_iff (type : String) (ofType : Option String) :
    kindOfDatablockType type ofType = .instance ↔ type = "IDBofFB" ∧ ofType = some "FB" := by
  unfold kindOfDatablockType
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem kindOfDatablockType_udt_iff (type : String) (ofType : Option String) :
    kindOfDatablockType type ofType = .udt ↔ type = "DBOfType" ∧ ofType = some "UDT" := by
  unfold kindOfDatablockType
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem kindOfDatablockType_technologyObject_iff (type : String) (ofType : Option String) :
    kindOfDatablockType type ofType = .technologyObject ↔ type = "IDBofFBT" ∧ ofType = some "FBT" := by
  unfold kindOfDatablockType
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- A block that is no data block has no data block kind. -/
theorem details_not_db (p : BlockProperties) (document : Option Xml.Element)
    (h : p.blockType ≠ some "DB") : (details p document).dataBlockKind = none := by
  simp [details, h]

/-- A data block without a `DatablockType` type takes its kind from its type info. -/
theorem details_typeInfo (p : BlockProperties) (document : Option Xml.Element)
    (hdb : p.blockType = some "DB")
    (htype : lookupAttr (identEsAttributes document "DatablockType") "type" = none) :
    (details p document).dataBlockKind = some (kindOfTypeInfo p.typeInfoRid p.number) := by
  simp [details, hdb, htype]

end LeanS7CommPlus
