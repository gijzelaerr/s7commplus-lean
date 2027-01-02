import LeanS7CommPlus.ProgramComments

/-!
# The objects of the PLC program

s7commplus `program_objects()` explores the program for every object's name and block number
and lists the objects as they close, children before their parent (`_parse_program_objects`
in s7commplus/client.py). For each object it reads:

- the name (233), as `CommentCollector.add` reads it (`Comments.objectName`);
- the block language (2523): a scalar USInt's first byte, or a scalar UInt's or Word's first
  two bytes, big-endian;
- whether the block is know-how protected (2524): a scalar integer (USInt, UInt, UDInt, Byte,
  Word or DWord) that is not zero, or any other value. CPUs send the attribute for every block
  of a full EXPLORE, as Word 0 when the block is not protected (a CPU 1211C FW V4.7, CPUs
  1512SP F-1 PN FW V1.8.4 and V4.1.6, a CPU 1511-1 PN FW V2.9.9; lab, 2026-12-17);
- whether it is unlinked (2527): the first byte of its value is not zero;
- the block number (2521): a scalar UInt's or UDInt's bytes, big-endian.

An attribute's bytes are those `decode_pvalue_to_bytes` gives (`Value.rawBytes`; a struct's
are its members' bytes in order). s7commplus reads the reply byte by byte, skips what it does
not know and stops at a value it cannot decode, keeping the objects listed so far; this module
reads the items `decodeTrees` accepts, so it refuses such a reply instead.
-/

namespace LeanS7CommPlus

/-- An object of the program (s7commplus `ProgramObject`). -/
structure ProgramObject where
  relationId : UInt32
  classId : UInt32
  name : String
  language : Option Nat
  knowhowProtected : Bool
  unlinked : Bool
  number : Option Nat
  classFlags : UInt32 := 0
  deriving BEq, Repr

namespace ProgramAttribute
def name : UInt32 := 233
def number : UInt32 := 2521
def language : UInt32 := 2523
/-- `Ids.BLOCK_KNOWHOW_PROTECTED` (0x9DC), `Ids.BLOCK_UNLINKED` (0x9DF). -/
def knowhowProtected : UInt32 := 0x9DC
def unlinked : UInt32 := 0x9DF
end ProgramAttribute

/-- The attributes `program_objects()` asks for. -/
def programObjectAttributes : List UInt32 := [ProgramAttribute.name, ProgramAttribute.number]

/-- The datatypes whose know-how value counts by being zero or not. -/
def knowhowIntegers : List UInt8 :=
  [DataType.usint, DataType.uint, DataType.udint, DataType.byte, DataType.word, DataType.dword]

def bigEndian (bytes : List UInt8) : Nat := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- One attribute of an object: its id, whether its flags mark an array, its datatype and
    its bytes. -/
def ProgramObject.apply (o : ProgramObject) (id : UInt32) (array : Bool) (datatype : UInt8)
    (value : ByteArray) : ProgramObject :=
  let bytes := value.toList
  if id == ProgramAttribute.name then { o with name := Comments.objectName value }
  else if id == ProgramAttribute.language then
    if bytes.isEmpty then o
    else if !array && datatype == DataType.usint then { o with language := some (bigEndian (bytes.take 1)) }
    else if !array && (datatype == DataType.uint || datatype == DataType.word) && bytes.length ≥ 2 then
      { o with language := some (bigEndian (bytes.take 2)) }
    else o
  else if id == ProgramAttribute.knowhowProtected then
    if !array && knowhowIntegers.contains datatype then { o with knowhowProtected := bytes.any (· != 0) }
    else { o with knowhowProtected := true }
  else if id == ProgramAttribute.unlinked then
    match bytes with
    | b :: _ => { o with unlinked := b != 0 }
    | [] => o
  else if id == ProgramAttribute.number then
    if !bytes.isEmpty && !array && (datatype == DataType.uint || datatype == DataType.udint) then
      { o with number := some (bigEndian bytes) }
    else o
  else o

/-- Whether a value's flags mark an array (bit `0x10`). -/
def Value.isArray : Value → Bool
  | .array .. => true
  | .blobArray _ => true
  | _ => false

/-- The walk: open objects, innermost first; a struct attribute being read (its id, the
    struct depth and its members' bytes so far); the objects closed so far, in reverse. -/
structure ProgramWalk where
  open_ : List ProgramObject := []
  struct : Option (UInt32 × Nat × ByteArray) := none
  closed : List ProgramObject := []

def ProgramWalk.onTop (w : ProgramWalk) (f : ProgramObject → ProgramObject) : ProgramWalk :=
  match w.open_ with
  | o :: rest => { w with open_ := f o :: rest }
  | [] => w

def ProgramWalk.step (w : ProgramWalk) : Item → ProgramWalk
  | .objectStart relationId classId classFlags .. =>
    { w with open_ := { relationId, classId, name := "", language := none, knowhowProtected := false,
                        unlinked := false, number := none, classFlags } :: w.open_ }
  | .objectEnd =>
    match w.open_ with
    | o :: rest => { w with open_ := rest, closed := o :: w.closed }
    | [] => w
  | .attribute id value => w.onTop (·.apply id value.isArray value.datatype value.rawBytes)
  | .attributeStruct id _ => { w with struct := some (id, 1, .empty) }
  | .memberStruct .. =>
    match w.struct with
    | some (id, depth, bytes) => { w with struct := some (id, depth + 1, bytes) }
    | none => w
  | .member _ value =>
    match w.struct with
    | some (id, depth, bytes) => { w with struct := some (id, depth, bytes ++ value.rawBytes) }
    | none => w
  | .structEnd =>
    match w.struct with
    | some (id, 1, bytes) => { w with struct := none }.onTop (·.apply id false 0x17 bytes)
    | some (id, depth, bytes) => { w with struct := some (id, depth - 1, bytes) }
    | none => w
  | _ => w

/-- Whether `_parse_program_objects` reads the item as the tree does. It knows only object
    starts, object ends and attributes (struct values included) and steps over any other tag
    one byte at a time, so a relation or a vartype or varname list in a reply is scanned
    for tags instead: the oracle refuses those replies rather than compare two readings. -/
def Item.programScanned : Item → Bool
  | .relation .. | .vartypes _ | .varnames _ => false
  | _ => true

/-- The objects of the items of an EXPLORE reply, each listed when it closes. -/
def programObjects (items : List Item) : List ProgramObject :=
  (items.foldl ProgramWalk.step {}).closed.reverse

/-- Data blocks, as `ProgramObject.is_datablock` tells them: class 2574, or 4600 for a
    technology object's DB (a SpeedAxis on a CPU 1512SP F-1 PN FW V4.1.6), in the DB area. -/
def ProgramObject.isDataBlock (o : ProgramObject) : Bool :=
  (o.classId == 2574 || o.classId == 4600) && o.relationId &&& 0xFFFF0000 == 0x8A0E0000

/-! ## Properties -/

/-- A child closes before its parent. -/
theorem programObjects_child_first (parent child : UInt32) (pc cc : UInt32) :
    (programObjects [.objectStart parent pc 0 0 0, .objectStart child cc 0 0 0, .objectEnd, .objectEnd]).map
      (·.relationId) = [child, parent] := rfl

/-- A know-how attribute that is not a scalar integer marks the block, whatever its value. -/
theorem apply_knowhow (o : ProgramObject) (array : Bool) (datatype : UInt8) (value : ByteArray)
    (h : array = true ∨ datatype ∉ knowhowIntegers) :
    (o.apply ProgramAttribute.knowhowProtected array datatype value).knowhowProtected = true := by
  rcases h with h | h <;>
    simp [ProgramObject.apply, ProgramAttribute.knowhowProtected, ProgramAttribute.name,
      ProgramAttribute.language, h]

/-- A scalar Word know-how value marks the block exactly when it is not zero. -/
theorem apply_knowhow_word (o : ProgramObject) (hi lo : UInt8) :
    (o.apply ProgramAttribute.knowhowProtected false DataType.word (ByteArray.mk #[hi, lo])).knowhowProtected =
      (hi != 0 || lo != 0) := by
  simp [ProgramObject.apply, ProgramAttribute.knowhowProtected, ProgramAttribute.name,
    ProgramAttribute.language, knowhowIntegers, LeanS7.byteArray_toList_data, DataType.word,
    DataType.usint, DataType.uint, DataType.udint, DataType.byte]

/-- A scalar UInt block number is its two bytes, big-endian. -/
theorem apply_number_uint (o : ProgramObject) (hi lo : UInt8) :
    (o.apply ProgramAttribute.number false DataType.uint (ByteArray.mk #[hi, lo])).number =
      some (hi.toNat * 256 + lo.toNat) := by
  simp [ProgramObject.apply, ProgramAttribute.number, ProgramAttribute.name, ProgramAttribute.language,
    ProgramAttribute.knowhowProtected, ProgramAttribute.unlinked, bigEndian, LeanS7.byteArray_toList_data]

end LeanS7CommPlus
