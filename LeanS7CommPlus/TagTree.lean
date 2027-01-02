import LeanS7CommPlus.Client
import LeanS7CommPlus.IntText

/-!
# The tags of a program

A data block's LID 1 holds the relation id of the type object that describes it
(`Client.typeInfoId`), and each type object lists its members with their LIDs, software
datatypes and offset infos (`Client.typeInformation`). This module finds the tags of a
program in them, as s7commplus `typeinfo.py` does:

- `tagsBelow` lists every tag, with its LID path and its byte and bit address in optimized
  and in standard access (`build_flat_list`);
- `findTag` finds one tag by its name without listing the others (`SymbolTree.resolve`); a
  member name may hold `.` or `[`;
- `countBelow` counts the tags without expanding arrays (`SymbolTree.count`), and
  `namesApart` says whether two paths can give one name (`_one_path_per_name`).

A tree is walked one step at a time (`children`): from a root or a struct to its members,
from an array to its elements. The step to an element adds the element's access id to the LID
path: its position, counted from 0 with the first dimension fastest, where a row of a
multi-dimensional BOOL array starts on a multiple of 8. An element of an array of structs
adds a `1` after it.

`TagTreeAssurance` proves that `findTag` finds exactly what the list of all tags holds.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## Offset infos -/

/-- A little-endian signed 32-bit field of an offset info. -/
def littleEndianInt32 (data : ByteArray) (index : Nat) : Int :=
  let value := (littleEndian32 data index).toNat
  if value < 2 ^ 31 then value else value - 2 ^ 32

def littleEndian16 (data : ByteArray) (index : Nat) : Nat :=
  (byteAt data index).toNat + 256 * (byteAt data (index + 1)).toNat

/-- The dimensions of a member. -/
inductive Extent where
  | one
  /-- A one-dimensional array: its lower bound and its element count. -/
  | array (lower : Int) (count : Nat)
  /-- A multi-dimensional array: the lower bound and count of each of its six axes, the
      fastest first and an axis not in use with count 0, and its element count. -/
  | grid (axes : List (Int × Nat)) (count : Nat)

/-- What an offset info says of a member (`parse_offset_info`): its byte offsets in
    optimized and standard access, the declared length of a STRING (`unspecified1`), its
    dimensions, the size in optimized access of one element of an array of structs, and the
    type object of a struct. -/
structure Offsets where
  optimized : Nat
  standard : Nat
  stringLength : Nat
  extent : Extent := .one
  structSize : Nat := 0
  relation : Option UInt32 := none

/-- The six axes from the lower bounds at byte 20 and the counts at byte 44. -/
def gridAxes (info : ByteArray) : List (Int × Nat) :=
  (List.range 6).map fun axis =>
    (littleEndianInt32 info (20 + 4 * axis), (littleEndian32 info (44 + 4 * axis)).toNat)

def VartypeElement.offsets (element : VartypeElement) : Offsets :=
  let info := element.offsetInfo
  let word (index : Nat) : Nat := (littleEndian32 info index).toNat
  match element.kind with
  | 8 => { optimized := littleEndian16 info 0, standard := littleEndian16 info 2, stringLength := 0 }
  -- A struct member's form (1, 2) sends the two 16-bit fields swapped.
  | 1 => { optimized := littleEndian16 info 2, standard := littleEndian16 info 0, stringLength := 0 }
  | 2 => { optimized := word 4, standard := word 8, stringLength := littleEndian16 info 2 }
  | kind =>
    let base : Offsets := { optimized := word 4, standard := word 8, stringLength := littleEndian16 info 0 }
    match kind with
    | 3 | 10 => { base with extent := .array (littleEndianInt32 info 12) (word 16) }
    | 4 | 11 => { base with extent := .grid (gridAxes info) (word 16) }
    | 5 | 12 | 15 | 0 => { base with relation := some (littleEndian32 info 12) }
    | 6 | 13 => { base with extent := .array (littleEndianInt32 info 12) (word 16), structSize := word 24,
                            relation := some (littleEndian32 info 28) }
    | 7 | 14 => { base with extent := .grid (gridAxes info) (word 16), structSize := word 72,
                            relation := some (littleEndian32 info 76) }
    | _ => base

/-- Software datatypes BOOL and BBOOL, whose multi-dimensional rows are padded to 8. -/
def isBoolType (softdatatype : UInt8) : Bool := softdatatype == 1 || softdatatype == 40

/-- The bytes one array element of a software datatype takes (`datatype_size`); a STRING's
    and a WSTRING's depend on its declared length. 0 for a type of unknown size. -/
def datatypeSize (softdatatype : UInt8) (stringLength : Nat) : Nat :=
  let c := softdatatype.toNat
  if [1, 2, 3, 40, 52, 55, 200].contains c then 1
  else if [4, 5, 9, 12, 53, 61, 173, 174, 175, 192, 193, 195, 196, 197, 208, 209, 210].contains c ||
      (144 ≤ c && c ≤ 156) || (160 ≤ c && c ≤ 164) || (168 ≤ c && c ≤ 170) then 2
  else if [6, 7, 8, 10, 11, 54, 128, 129, 130, 134, 171, 201].contains c then 4
  else if [14, 48, 49, 50, 51, 64, 65, 66].contains c then 8
  else if c == 67 then 12
  else if c == 20 then 6
  else if c == 22 || c == 96 then 10
  else if c == 19 then stringLength + 2
  else if c == 62 then 2 * (stringLength + 2)
  else 0

/-- Whether s7commplus `browse()` lists a member of this software datatype as a readable tag
    (`typeinfo.SUPPORTED_SOFTDATATYPES`). Containers and markers, such as the MultiFB (21)
    member of a technology object's DB (the SpeedAxis of a CPU 1512SP F-1 PN FW V4.1.6), and
    types such as TIMER, COUNTER or a BLOCK_* type are left out. -/
def isBrowsedType (c : UInt8) : Bool :=
  (1 ≤ c && c ≤ 14 && c != 13) || [19, 20, 22, 40, 61, 62, 134, 192, 193, 200, 201].contains c ||
    (48 ≤ c && c ≤ 55) || (64 ≤ c && c ≤ 66) || (128 ≤ c && c ≤ 130) || (144 ≤ c && c ≤ 156) ||
    (160 ≤ c && c ≤ 164) || (168 ≤ c && c ≤ 171) || (173 ≤ c && c ≤ 175) || (195 ≤ c && c ≤ 197) ||
    (208 ≤ c && c ≤ 210)

/-! ## Array elements -/

/-- The axes of a grid in use: as many of the first as have a nonzero count. -/
def usedAxes (axes : List (Int × Nat)) : List (Int × Nat) :=
  axes.take (axes.filter (0 < ·.2)).length

/-- The index on each axis of element `position`, counted from 0, the first axis fastest
    (`_mdim_axes`). An axis with count 0 is skipped, and the last one takes what is left. -/
def gridPlaces (position : Nat) : List (Int × Nat) → Nat → List Nat
  | [], _ => []
  | [_], carry => [carry]
  | (_, count) :: rest, carry =>
    if 0 < count then carry % count :: gridPlaces position rest (carry / count)
    else 0 :: gridPlaces position rest position

/-- The number of elements of a member; 0 when it is no array. -/
def Extent.count : Extent → Nat
  | .one => 0
  | .array _ count | .grid _ count => count

def Extent.isArray : Extent → Bool
  | .one => false
  | _ => true

/-- The dimensions as (lower bound, element count) pairs, the fastest first. -/
def Extent.dimensions : Extent → List (Int × Nat)
  | .one => []
  | .array lower count => [(lower, count)]
  | .grid axes _ => axes.filter (0 < ·.2)

/-- The indices of element `position`, as its label writes them: the slowest dimension first. -/
def Extent.indices : Extent → Nat → List Int
  | .one, _ => []
  | .array lower _, position => [lower + position]
  | .grid axes _, position =>
    (((usedAxes axes).zip (gridPlaces position axes position)).map fun (axis, place) => axis.1 + place).reverse

/-- The label of element `position`, such as `[3]` or `[1,-2]`. -/
def Extent.label (extent : Extent) (position : Nat) : String :=
  "[" ++ ",".intercalate ((extent.indices position).map toString) ++ "]"

/-- The access id of element `position`: its position, where a row of a grid of BOOLs is
    padded to a multiple of 8 (`_mdim_access_id`). The padding is confirmed for BOOLs of
    standard-access DBs on one S7-1500, FW V2.9. -/
def Extent.accessId (extent : Extent) (softdatatype : UInt8) (position : Nat) : Nat :=
  match extent with
  | .grid ((_, row) :: _) _ =>
    if isBoolType softdatatype && 0 < row && row % 8 != 0 then
      position + position / row * (8 - row % 8)
    else position
  | _ => position

/-- The position of the element with `indices`, the fastest dimension first, or `none` when
    one is out of range. -/
def placeOf : List (Int × Nat) → List Int → Option Nat
  | [], [] => some 0
  | (lower, count) :: axes, index :: rest =>
    if 0 ≤ index - lower ∧ index - lower < count then
      (placeOf axes rest).map fun place => (index - lower).toNat + count * place
    else none
  | _, _ => none

/-- The position of the element with `indices`, as a label writes them. -/
def Extent.placeOfIndices : Extent → List Int → Option Nat
  | .array lower _, [index] => if lower ≤ index then some (index - lower).toNat else none
  | .grid axes _, indices => placeOf (usedAxes axes) indices.reverse
  | _, _ => none

/-- The position of the element labelled `[text]` (`_element_position`), which must be
    written exactly as its label. -/
def Extent.positionOf (extent : Extent) (text : List Char) : Option Nat := do
  let indices ← (text.splitOn ',').mapM parseIntChars
  let position ← extent.placeOfIndices indices
  if position < extent.count ∧ (extent.label position).toList = '[' :: text ++ [']'] then some position
  else none

/-! ## The tree -/

def findType (types : List TypeObject) (typeId : UInt32) : Option TypeObject :=
  types.find? (·.relationId == typeId)

/-- The members of a type object: element and name. -/
def TypeObject.members (type : TypeObject) : List (VartypeElement × String) :=
  type.vartypes.zip ((type.varnames.map nameText) ++
    List.replicate (type.vartypes.length - type.varnames.length) "")

/-- A node of the tree: a data block or process area, a member, or an array element. -/
inductive Node where
  | root (typeId : UInt32)
  | member (element : VartypeElement)
  | item (element : VartypeElement) (position : Nat)

/-- The type object whose members are the children of a node (`_member_type`). -/
def memberType (types : List TypeObject) : Node → Option TypeObject
  | .root typeId => findType types typeId
  | .member element =>
    if element.offsets.extent.isArray then none else element.offsets.relation.bind (findType types)
  | .item element _ => element.offsets.relation.bind (findType types)

/-- The number of elements below a node: 0 unless it is an array member (`_element_count`). -/
def elementCount : Node → Nat
  | .member element => element.offsets.extent.count
  | _ => 0

/-- The software datatype of a node when `browse()` lists it as a readable tag, should it have
    no children. -/
def leafType : Node → Option VartypeElement
  | .root _ => none
  | .member element | .item element _ => if isBrowsedType element.softdatatype then some element else none

/-- A node with what the path to it adds up to: its name, access area and LIDs, the byte
    address it starts at in optimized and standard access, and the dimensions of the arrays
    it is an element of. -/
structure Place where
  node : Node
  name : String
  area : UInt32
  lids : List UInt32 := []
  optimized : Nat := 0
  standard : Nat := 0
  dimensions : List (Int × Nat) := []
  /-- The flags of the block's own member on the path (`_Cursor.declaration`). -/
  declared : Option (UInt16 × UInt8) := none

/-- A data block or process area: its name, access area and type-info id. -/
abbrev Root := String × UInt32 × UInt32

def Root.place : Root → Place
  | (name, area, typeId) => { node := .root typeId, name, area }

/-- From a root, struct or struct element to one of its members. -/
def Place.member (place : Place) (element : VartypeElement) (name : String) : Place :=
  { place with
    node := .member element
    name := place.name ++ "." ++ name
    lids := place.lids ++ [element.lid]
    optimized := place.optimized + element.offsets.optimized
    standard := place.standard + element.offsets.standard
    declared := place.declared.or (some (element.attributeFlags, element.bitOffsetFlags)) }

/-- The bytes from the start of an array to element `position`, in optimized and in standard
    access. In standard access an element of a struct array takes its type's size
    (`TypeObject.tcomSize`), and BOOLs are packed eight to a byte. -/
def itemOffset (types : List TypeObject) (element : VartypeElement) (position : Nat) : Nat × Nat :=
  let offsets := element.offsets
  match offsets.relation with
  | some relation =>
    (position * offsets.structSize, position * ((findType types relation).map (·.tcomSize)).getD 0)
  | none =>
    let offset := position * datatypeSize element.softdatatype offsets.stringLength
    (offset, if element.softdatatype == 1 then offsets.extent.accessId 1 position / 8 else offset)

/-- From an array to one of its elements. -/
def Place.item (types : List TypeObject) (place : Place) (element : VartypeElement) (position : Nat) :
    Place :=
  let offsets := element.offsets
  let id := UInt32.ofNat (offsets.extent.accessId element.softdatatype position)
  let (optimized, standard) := itemOffset types element position
  { place with
    node := .item element position
    name := place.name ++ offsets.extent.label position
    lids := place.lids ++ (if offsets.relation.isSome then [id, 1] else [id])
    optimized := place.optimized + optimized
    standard := place.standard + standard
    dimensions := place.dimensions ++ offsets.extent.dimensions }

/-- The places one step below. -/
def Place.children (types : List TypeObject) (place : Place) : List Place :=
  match memberType types place.node with
  | some type => type.members.map fun (element, name) => place.member element name
  | none => match place.node with
    | .member element =>
      (List.range element.offsets.extent.count).map (place.item types element)
    | _ => []

/-- A readable tag (`VarInfo`): its name, access area and LIDs, software datatype, address in
    optimized and in standard access as byte and bit, symbol CRC, the dimensions of the arrays
    it is an element of, the declared length of a STRING, and the attribute and bit-offset flags of
    the block's own member that holds it, which say what the block editor shows (`Tag.retain`). -/
structure Tag where
  name : String
  area : UInt32
  lids : List UInt32
  softdatatype : UInt8
  optimized : Nat
  optimizedBit : Nat
  standard : Nat
  standardBit : Nat
  symbolCrc : UInt32
  dimensions : List (Int × Nat)
  stringLength : Nat
  attributeFlags : UInt16 := 0
  declarationFlags : UInt8 := 0
  deriving DecidableEq, Repr

/-! What TIA Portal's block editor says about a tag (s7commplus `DeclaredAttributes`): the flags are
those of the declaration in the block, also for a tag inside a struct or an array. Seen on a CPU 1211C
FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6 (python #357). -/

/-- Kept through a power cycle ("Retain"). -/
def Tag.retain (tag : Tag) : Bool := tag.declarationFlags &&& 0x80 != 0

/-- "Accessible from HMI/OPC UA/Web API". -/
def Tag.accessible (tag : Tag) : Bool := tag.attributeFlags &&& 0x200 != 0

/-- "Writable from HMI/OPC UA/Web API": accessible and not read-only. -/
def Tag.writable (tag : Tag) : Bool := tag.attributeFlags &&& 0x600 == 0x200

/-- "Visible in HMI engineering": accessible and visible. -/
def Tag.visible (tag : Tag) : Bool := tag.attributeFlags &&& 0xA00 == 0xA00

/-- The block editor greys out the other two boxes of a tag that is not accessible. -/
theorem Tag.accessible_of_writable (tag : Tag) (h : tag.writable = true) : tag.accessible = true := by
  unfold Tag.writable at h
  unfold Tag.accessible
  simp only [beq_iff_eq, bne_iff_ne, ne_eq] at h ⊢
  intro hz
  have hm : tag.attributeFlags &&& 0x600 &&& 0x200 = tag.attributeFlags &&& 0x200 := by
    rw [UInt16.and_assoc]; rfl
  rw [h, hz] at hm
  exact absurd hm (by decide)

theorem Tag.accessible_of_visible (tag : Tag) (h : tag.visible = true) : tag.accessible = true := by
  unfold Tag.visible at h
  unfold Tag.accessible
  simp only [beq_iff_eq, bne_iff_ne, ne_eq] at h ⊢
  intro hz
  have hm : tag.attributeFlags &&& 0xA00 &&& 0x200 = tag.attributeFlags &&& 0x200 := by
    rw [UInt16.and_assoc]; rfl
  rw [h, hz] at hm
  exact absurd hm (by decide)

/-- The bit of a tag within its byte in optimized and in standard access (`_leaf_info`). A
    top-level member (selector 8) keeps both in the bit-offset flags (S7-1500, FW V2.9), a
    struct member the low bits of the attribute flags; only an element of a BOOL array has a
    standard bit of its own. -/
def bitOffsets (element : VartypeElement) (position : Option Nat) : Nat × Nat :=
  let flags := element.bitOffsetFlags.toNat
  let inStruct := element.attributeFlags.toNat % 8
  let topLevel := element.kind == 8
  if element.softdatatype == 1 then
    (if topLevel then flags % 8 else inStruct,
      match position with
      | some position => element.offsets.extent.accessId 1 position % 8
      | none => if topLevel || flags / 8 % 2 == 1 then flags / 16 % 8 else inStruct)
  else if element.softdatatype == 40 then (flags % 8, 0)
  else (0, 0)

/-- The tag at a place without children, when it is readable. -/
def Place.tag (place : Place) : Option Tag :=
  let tagOf (element : VartypeElement) (position : Option Nat) : Tag :=
    let (optimizedBit, standardBit) := bitOffsets element position
    { name := place.name, area := place.area, lids := place.lids, softdatatype := element.softdatatype,
      optimized := place.optimized, optimizedBit, standard := place.standard, standardBit,
      symbolCrc := element.symbolCrc, dimensions := place.dimensions,
      stringLength := element.offsets.stringLength
      attributeFlags := (place.declared.map (·.1)).getD 0
      declarationFlags := (place.declared.map (·.2)).getD 0 }
  (leafType place.node).map fun element =>
    tagOf element (match place.node with | .item _ position => some position | _ => none)

/-- Every readable tag at or below a place, in s7commplus's order; `fuel` bounds the nesting. -/
def tagsBelow (types : List TypeObject) : Nat → Place → List Tag
  | 0, _ => []
  | fuel + 1, place =>
    match place.children types with
    | [] => place.tag.toList
    | children => children.flatMap (tagsBelow types fuel)

/-- Deep enough for every program whose types do not hold themselves: each type object adds a
    member and at most one array element to a path. -/
def treeDepth (types : List TypeObject) : Nat := 2 * types.length + 2

/-- Every readable tag of a program (`build_flat_list`). -/
def programTags (types : List TypeObject) (roots : List Root) : List Tag :=
  roots.flatMap fun root => tagsBelow types (treeDepth types) (Root.place root)

/-! ## One tag by name -/

/-- What follows `start` in `text`. -/
def dropStart : (start text : List Char) → Option (List Char)
  | [], text => some text
  | a :: start, b :: text => if a = b then dropStart start text else none
  | _ :: _, [] => none

/-- Whether a name part ends before `rest`: at the end, a `.` or a `[`. -/
def partEnds : List Char → Bool
  | [] => true
  | c :: _ => c == '.' || c == '['

/-- The element that `rest` names at its start, and what follows its label. -/
def itemNamed (extent : Extent) (rest : List Char) : Option (Nat × List Char) :=
  match rest with
  | '[' :: body =>
    let text := body.takeWhile (· ≠ ']')
    match body.dropWhile (· ≠ ']') with
    | ']' :: more => (extent.positionOf text).map (·, more)
    | _ => none
  | _ => none

/-- The first readable tag at or below a place whose name goes on from the place's with
    `rest` (`SymbolTree._match`). It looks only where the name leads: a member name may hold
    `.` or `[`, so each member whose name fits is tried, in order. -/
def findBelow (types : List TypeObject) : Nat → Place → List Char → Option Tag
  | 0, _, _ => none
  | fuel + 1, place, rest =>
    match memberType types place.node with
    | some type =>
      if type.members.isEmpty then if rest.isEmpty then place.tag else none
      else type.members.findSome? fun (element, name) =>
        match dropStart ('.' :: name.toList) rest with
        | some more => if partEnds more then findBelow types fuel (place.member element name) more else none
        | none => none
    | none =>
      match place.node with
      | .member element =>
        if element.offsets.extent.count = 0 then if rest.isEmpty then place.tag else none
        else match itemNamed element.offsets.extent rest with
          | some (position, more) => findBelow types fuel (place.item types element position) more
          | none => none
      | _ => if rest.isEmpty then place.tag else none

/-- The first readable tag of a program with this name (`SymbolTree.resolve`). -/
def findTag (types : List TypeObject) (roots : List Root) (name : String) : Option Tag :=
  roots.findSome? fun root =>
    match dropStart root.1.toList name.toList with
    | some rest => findBelow types (treeDepth types) (Root.place root) rest
    | none => none

/-! ## Counting, and names that meet -/

/-- How many readable tags lie at or below a node, without expanding arrays
    (`SymbolTree._count`). -/
def countBelow (types : List TypeObject) : Nat → Node → Nat
  | 0, _ => 0
  | fuel + 1, node =>
    let leaf := if (leafType node).isSome then 1 else 0
    match memberType types node with
    | some type =>
      if type.members.isEmpty then leaf
      else (type.members.map fun (element, _) => countBelow types fuel (.member element)).sum
    | none =>
      match node with
      | .member element =>
        let count := element.offsets.extent.count
        if count = 0 then leaf else count * countBelow types fuel (.item element 0)
      | _ => leaf

/-- How many readable tags a program has (`SymbolTree.count`). -/
def countTags (types : List TypeObject) (roots : List Root) : Nat :=
  (roots.map fun (_, _, typeId) => countBelow types (treeDepth types) (.root typeId)).sum

/-- Whether `name` goes on from `start` with a `.` or a `[` (`_goes_on`). -/
def goesOn (start name : List Char) : Bool :=
  match dropStart start name with
  | some (c :: _) => c == '.' || c == '['
  | _ => false

/-- The readable tags at or below a place whose name goes on from `path`
    (`SymbolTree._inside`). It looks only where the path leads. -/
def tagsInsideBelow (types : List TypeObject) (path : List Char) : Nat → Place → List Tag
  | 0, _ => []
  | fuel + 1, place =>
    let name := place.name.toList
    if goesOn path name then tagsBelow types (fuel + 1) place
    else if path == name || goesOn name path then
      (place.children types).flatMap (tagsInsideBelow types path fuel)
    else []

/-- The readable tags inside the struct or array named `path`: those whose name goes on from it
    with a `.` or a `[`, in the program's order (`SymbolCatalog.members`). -/
def tagsInside (types : List TypeObject) (roots : List Root) (path : String) : List Tag :=
  roots.flatMap fun root => tagsInsideBelow types path.toList (treeDepth types) (Root.place root)

/-- Whether two siblings share a name, or one's name goes on from another's (`_names_meet`). -/
def namesMeet : List String → Bool
  | [] => false
  | name :: rest =>
    rest.any (fun other => name == other || goesOn name.toList other.toList || goesOn other.toList name.toList) ||
      namesMeet rest

/-- Whether no two members of a type below a node have names that meet, so that no name can
    be reached by two paths. -/
def namesApart (types : List TypeObject) : Nat → Node → Bool
  | 0, _ => true
  | fuel + 1, node =>
    match memberType types node with
    | some type =>
      !namesMeet (type.members.map (·.2)) &&
        type.members.all fun (element, _) => namesApart types fuel (.member element)
    | none =>
      match node with
      | .member element =>
        element.offsets.extent.count = 0 || namesApart types fuel (.item element 0)
      | _ => true

/-- `namesApart` for a whole program (`SymbolTree._one_path_per_name`). -/
def onePathPerName (types : List TypeObject) (roots : List Root) : Bool :=
  !namesMeet (roots.map (·.1)) &&
    roots.all fun (_, _, typeId) => namesApart types (treeDepth types) (.root typeId)

/-- Whether `rest` lies at a place: the first place at or below one whose name goes on from the
    place's with `rest` (`SymbolTree._match` without `readable`). A struct's or an array's own
    name finds it before anything below it. -/
def findPlaceBelow (types : List TypeObject) : Nat → Place → List Char → Option Place
  | 0, _, _ => none
  | fuel + 1, place, rest =>
    if rest.isEmpty then some place
    else match memberType types place.node with
    | some type =>
      type.members.findSome? fun (element, name) =>
        match dropStart ('.' :: name.toList) rest with
        | some more =>
          if partEnds more then findPlaceBelow types fuel (place.member element name) more else none
        | none => none
    | none =>
      match place.node with
      | .member element =>
        match itemNamed element.offsets.extent rest with
        | some (position, more) => findPlaceBelow types fuel (place.item types element position) more
        | none => none
      | _ => none

/-- The first place of a program with this name (`SymbolTree._locate`). -/
def findPlace (types : List TypeObject) (roots : List Root) (path : String) : Option Place :=
  roots.findSome? fun root =>
    match dropStart root.1.toList path.toList with
    | some rest => findPlaceBelow types (treeDepth types + 1) (Root.place root) rest
    | none => none

/-- One node as `SymbolTree.children` lists it (`SymbolNode`): its name, software datatype, own
    array dimensions, and whether something lies below it. -/
structure SymbolNode where
  name : String
  softdatatype : UInt8
  dimensions : List (Int × Nat)
  hasChildren : Bool
  deriving DecidableEq, Repr

def Place.symbolNode (types : List TypeObject) (place : Place) : SymbolNode where
  name := place.name
  softdatatype := match place.node with
    | .root _ => 0
    | .member element | .item element _ => element.softdatatype
  dimensions := match place.node with
    | .member element => element.offsets.extent.dimensions
    | _ => []
  hasChildren := !(place.children types).isEmpty

/-- One level below `path`: the roots for the empty path, else the members of a root, struct or
    struct-array element (`SymbolTree.children`). An unknown path and an array are errors. -/
def symbolChildren (types : List TypeObject) (roots : List Root) (path : String) : Except String (List SymbolNode) :=
  if path.isEmpty then .ok (roots.map fun root => (Root.place root).symbolNode types)
  else match findPlace types roots path with
    | none => .error s!"no tag, struct or array {path}"
    | some place =>
      if elementCount place.node ≠ 0 then .error s!"{path} is an array: name one of its elements"
      else .ok ((place.children types).map (Place.symbolNode types))

/-- How many readable tags lie at or below `path`, in the whole program for the empty path,
    without expanding arrays (`SymbolTree.count`). -/
def symbolCount (types : List TypeObject) (roots : List Root) (path : String) : Except String Nat :=
  if path.isEmpty then .ok (countTags types roots)
  else match findPlace types roots path with
    | none => .error s!"no tag, struct or array {path}"
    | some place => .ok (countBelow types (treeDepth types) place.node)

/-- The readable tags at or below `path` (`SymbolTree.iter_leaves`). -/
def symbolLeaves (types : List TypeObject) (roots : List Root) (path : String) : Except String (List Tag) :=
  if path.isEmpty then .ok (programTags types roots)
  else match findPlace types roots path with
    | none => .error s!"no tag, struct or array {path}"
    | some place => .ok (tagsBelow types (treeDepth types) place)

/-- The tag with this name, when it is the only one: s7commplus's tag catalog refuses a
    program in which two tags share a name. -/
def resolveTag (types : List TypeObject) (roots : List Root) (name : String) : Except String Tag :=
  if onePathPerName types roots then
    match findTag types roots name with
    | some tag => .ok tag
    | none => .error s!"no tag {name}"
  else
    match (programTags types roots).filter (·.name == name) with
    | [tag] => .ok tag
    | [] => .error s!"no tag {name}"
    | _ => .error s!"more than one tag has the name {name}"

end LeanS7CommPlus
