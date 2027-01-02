import LeanS7.Binary
import LeanS7CommPlus.Vlq
import LeanS7CommPlus.PValue
import LeanS7CommPlus.TypeInfo

/-!
# Attribute values and the object tree

An attribute or struct member holds a scalar PValue, a fixed-size array or a struct.

- A **fixed-size array** is flags `0x10`, the element datatype, a VLQ element count
  and the elements. The decoder also accepts flags `0x90`: a CPU 1512SP F-1 PN FW V1.8.4
  sends a STRING or WSTRING value as a USINT or UINT array with the `0x80` bit set
  (2026-12-06), and s7commplus `ArrayKind.from_flags` ignores that bit, as it does for
  scalars (`decodePValue`). It also accepts `0x20`, an address array, as S7-1500s send the
  project languages (`fixtures/s7-1200-1500-cpu-and-program.json`). The encoder writes `0x10`. Only element types with a fixed size are accepted: BOOL, USINT,
  BYTE, SINT (1 byte), UINT, WORD, INT (2), REAL, RID (4), LREAL, TIMESTAMP (8). The
  CreateObject reply of a CPU 1214C carries its session challenge as a USINT array.
  Arrays of VLQ element types are not accepted yet: the Python reference reads them
  inconsistently (gijzelaerr/s7commplus-python#147).
- An **array of BLOBs** is flags `0x10` (or `0x20` or `0x90`), datatype BLOB, a VLQ count and that
  many BLOB bodies (`decodeBlobBody`, so plain and type-safe ones); an alarm's associated
  values are one. s7commplus `decode_pvalue_to_bytes` returns their data joined.
- A **sparse array** is flags `0x40`, datatype BLOB or WSTRING, entries of a nonzero VLQ
  key and a value body, and a closing key 0 in any VLQ form; an alarm's texts are one,
  keyed by language and text id. Other datatypes are rejected, as
  `decode_pvalue_to_bytes` rejects them.
- A **struct** is flags `0x00`, datatype `0x17`, a big-endian struct id, members as
  a nonzero VLQ key followed by a value, and a `0x00` terminator. Packed structs are
  not accepted yet (gijzelaerr/s7commplus-python#150).

The object tree is read as a flat sequence of items with a stack of open objects
and structs, so nesting needs no recursive datatype:

- `A1` relation id (big-endian), class id, class flags, attribute id (VLQs) and, when
  the attribute id is not 0, its flags (a VLQ): start of an object;
- `A2`: end of an object;
- `A3` attribute id (VLQ) and a value: an attribute (a struct value opens a struct);
- `A4` relation id (VLQ) and a big-endian target: a relation;
- `AB` and `AC`: the vartype and varname lists of a type object (`TypeInfo`);
- inside a struct, a key and a value (a struct value opens a struct), or `0x00` to
  close it.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## Fixed-size arrays and values -/

/-- The element size of an array datatype, or 0 when arrays of it are not accepted. -/
def arrayElementSize (datatype : UInt8) : Nat :=
  if datatype = DataType.bool ∨ datatype = DataType.usint ∨ datatype = DataType.byte ∨
      datatype = DataType.sint then 1
  else if datatype = DataType.uint ∨ datatype = DataType.word ∨ datatype = DataType.int then 2
  else if datatype = DataType.real ∨ datatype = DataType.rid then 4
  else if datatype = DataType.lreal ∨ datatype = DataType.timestamp then 8
  else 0

inductive Value where
  | scalar (value : PValue)
  | array (datatype : UInt8) (elements : ByteArray)
  /-- Flags `0x10`, datatype BLOB: a VLQ count and that many BLOB bodies. -/
  | blobArray (values : List PValue)
  /-- Flags `0x40`: entries of a nonzero VLQ key and a value body, closed by key 0. -/
  | sparse (datatype : UInt8) (entries : List (UInt32 × PValue))
  deriving BEq

/-- The bodies of PValues back to back. -/
def encodeBodies : List PValue → ByteArray
  | [] => ByteArray.empty
  | value :: rest => value.encodeBody ++ encodeBodies rest

/-- The entries of a sparse array and its closing key 0. -/
def encodeSparseEntries : List (UInt32 × PValue) → ByteArray
  | [] => Vlq.encodeUInt32 0
  | (key, value) :: rest => Vlq.encodeUInt32 key ++ value.encodeBody ++ encodeSparseEntries rest

def Value.encode : Value → ByteArray
  | .scalar value => value.encode
  | .blobArray values =>
    bytes #[0x10, DataType.blob] ++ Vlq.encodeUInt32 (UInt32.ofNat values.length) ++ encodeBodies values
  | .sparse datatype entries => bytes #[0x40, datatype] ++ encodeSparseEntries entries
  | .array datatype elements =>
    bytes #[0x10, datatype] ++
      Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)) ++ elements

/-- The value's big-endian bytes whatever its datatype, as s7commplus
    `decode_pvalue_to_bytes` returns them: fixed-width scalars in their width, VLQ
    scalars widened to 4 or 8 bytes, a BLOB's or WString's data, an array's elements. -/
def PValue.rawBytes : PValue → ByteArray
  | .null => ByteArray.empty
  | .bool raw => bytes #[raw]
  | .usint value => bytes #[value]
  | .sint bits => bytes #[bits]
  | .byte value => bytes #[value]
  | .uint value => uint16BE value
  | .int bits => uint16BE bits
  | .word value => uint16BE value
  | .udint value => uint32BE value
  | .dint value => uint32BE value.toUInt32
  | .dword value => uint32BE value
  | .real bits => uint32BE bits
  | .rid value => uint32BE value
  | .aid value => uint32BE value
  | .ulint value => uint64BE value
  | .lint value => uint64BE value.toUInt64
  | .lword value => uint64BE value
  | .lreal bits => uint64BE bits
  | .timestamp value => uint64BE value
  | .timespan value => uint64BE value.toUInt64
  | .blob _ data => data
  | .typedBlob _ _ _ data => data
  | .typedBlobMembers _ _ members => members
  | .wstring utf8 => utf8

def Value.rawBytes : Value → ByteArray
  | .scalar value => value.rawBytes
  | .array _ elements => elements
  | .blobArray values => values.foldl (fun acc value => acc ++ value.rawBytes) ByteArray.empty
  | .sparse _ entries => entries.foldl (fun acc entry => acc ++ entry.2.rawBytes) ByteArray.empty

def Value.datatype : Value → UInt8
  | .scalar value => value.datatype
  | .array datatype _ => datatype
  | .blobArray _ => DataType.blob
  | .sparse datatype _ => datatype

def Value.Fits : Value → Prop
  | .scalar value => value.LengthsFit
  | .array datatype elements =>
    0 < arrayElementSize datatype ∧ elements.size % arrayElementSize datatype = 0 ∧
      elements.size / arrayElementSize datatype < 2 ^ 32
  | .blobArray values =>
    values.length < 2 ^ 32 ∧ ∀ value ∈ values, value.datatype = DataType.blob ∧ value.LengthsFit
  | .sparse datatype entries =>
    (datatype = DataType.blob ∨ datatype = DataType.wstring) ∧
      (∀ entry ∈ entries, entry.1 ≠ 0 ∧ entry.2.datatype = datatype ∧ entry.2.LengthsFit) ∧
      (entries.map (·.1)).Nodup

def decodeArray (cursor : Cursor) : Except DecodeError (Value × Cursor) := do
  let (_, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  let size := arrayElementSize datatype
  if size = 0 then
    throw (.invalidField cursor.offset s!"unsupported array element datatype {datatype}")
  let (count, cursor) ← Vlq.decodeUInt32 cursor
  let (elements, cursor) ← cursor.readBytes (count.toNat * size)
  pure (.array datatype elements, cursor)

/-- `count` BLOB bodies. -/
def decodeBlobElements : Nat → Cursor → Except DecodeError (List PValue × Cursor)
  | 0, cursor => pure ([], cursor)
  | count + 1, cursor => do
    let (value, cursor) ← decodeBlobBody cursor
    let (rest, cursor) ← decodeBlobElements count cursor
    pure (value :: rest, cursor)

/-- An array of BLOBs: flags, datatype, a VLQ count and the BLOB bodies. -/
def decodeBlobArray (cursor : Cursor) : Except DecodeError (Value × Cursor) := do
  let (_, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  if datatype ≠ DataType.blob then
    throw (.invalidField (cursor.offset - 1) s!"expected a BLOB array, got datatype {datatype}")
  let (count, cursor) ← Vlq.decodeUInt32 cursor
  let (values, cursor) ← decodeBlobElements count.toNat cursor
  pure (.blobArray values, cursor)

/-- Sparse-array entries up to the closing key 0; `fuel` bounds their number. -/
def decodeSparseEntries (datatype : UInt8) :
    Nat → Cursor → Except DecodeError (List (UInt32 × PValue) × Cursor)
  | 0, cursor => throw (.invalidField cursor.offset "sparse array without its closing key")
  | fuel + 1, cursor => do
    let (key, cursor) ← Vlq.decodeUInt32 cursor
    if key = 0 then
      pure ([], cursor)
    else
      let (value, cursor) ← decodePValueBody datatype cursor
      let (rest, cursor) ← decodeSparseEntries datatype fuel cursor
      pure ((key, value) :: rest, cursor)

/-- A sparse array (flags `0x40`) of BLOBs or WSTRINGs. -/
def decodeSparse (cursor : Cursor) : Except DecodeError (Value × Cursor) := do
  let (_, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  if datatype = DataType.blob ∨ datatype = DataType.wstring then
    let (entries, cursor) ← decodeSparseEntries datatype cursor.remaining cursor
    -- a key twice is ambiguous; s7commplus refuses it too (`decode_pvalue_sparse_array`)
    if (entries.map (·.1)).Nodup then pure (.sparse datatype entries, cursor)
    else throw (.invalidField cursor.offset "sparse array key repeated")
  else
    throw (.invalidField (cursor.offset - 1) s!"unsupported sparse array datatype {datatype}")

/-- Decode a scalar value (flags `0x00` or `0x80`), a fixed-size array or an array of
    BLOBs (flags `0x10`, `0x20` or `0x90`), or a sparse array of BLOBs or WSTRINGs (flags `0x40`). -/
def decodeValue (cursor : Cursor) : Except DecodeError (Value × Cursor) := do
  let (flags, afterFlags) ← cursor.readUInt8
  if flags = 0x10 ∨ flags = 0x20 ∨ flags = 0x90 then
    let (datatype, _) ← afterFlags.readUInt8
    if datatype = DataType.blob then decodeBlobArray cursor else decodeArray cursor
  else if flags = 0x40 then decodeSparse cursor
  else (decodePValue cursor).map fun (value, next) => (.scalar value, next)

/-! ## Tree items -/

inductive Frame where
  | object
  | struct
  deriving BEq, DecidableEq

inductive Item where
  | objectStart (relationId classId classFlags attributeId attributeFlags : UInt32)
  | objectEnd
  | attribute (id : UInt32) (value : Value)
  | attributeStruct (id : UInt32) (structId : UInt32)
  | relation (id : UInt32) (target : UInt32)
  | vartypes (list : VartypeList)
  | varnames (list : VarnameList)
  | member (key : UInt32) (value : Value)
  | memberStruct (key : UInt32) (structId : UInt32)
  | structEnd
  deriving BEq

def structHeader (structId : UInt32) : ByteArray :=
  bytes #[0x00, 0x17] ++ uint32BE structId

/-- The AttributeIdFlags of an object start: present only when the AttributeId is not 0. -/
def attributeFlagsBytes (attributeId attributeFlags : UInt32) : ByteArray :=
  if attributeId = 0 then ByteArray.empty else Vlq.encodeUInt32 attributeFlags

def Item.encode : Item → ByteArray
  | .objectStart relationId classId classFlags attributeId attributeFlags =>
    bytes #[0xa1] ++ uint32BE relationId ++ Vlq.encodeUInt32 classId ++
      Vlq.encodeUInt32 classFlags ++ Vlq.encodeUInt32 attributeId ++
      attributeFlagsBytes attributeId attributeFlags
  | .objectEnd => bytes #[0xa2]
  | .attribute id value => bytes #[0xa3] ++ Vlq.encodeUInt32 id ++ value.encode
  | .attributeStruct id structId => bytes #[0xa3] ++ Vlq.encodeUInt32 id ++ structHeader structId
  | .relation id target => bytes #[0xa4] ++ Vlq.encodeUInt32 id ++ uint32BE target
  | .vartypes list => bytes #[0xab] ++ list.encode
  | .varnames list => bytes #[0xac] ++ list.encode
  | .member key value => Vlq.encodeUInt32 key ++ value.encode
  | .memberStruct key structId => Vlq.encodeUInt32 key ++ structHeader structId
  | .structEnd => bytes #[0x00]

def encodeItems : List Item → ByteArray
  | [] => ByteArray.empty
  | item :: rest => item.encode ++ encodeItems rest

/-- The stack after an item, or `none` when the item cannot follow. -/
def step : List Frame → Item → Option (List Frame)
  | [], .objectStart .. => some [.object]
  | [], _ => none
  | .object :: rest, item =>
    match item with
    | .objectStart .. => some (.object :: .object :: rest)
    | .objectEnd => some rest
    | .attribute .. => some (.object :: rest)
    | .attributeStruct .. => some (.struct :: .object :: rest)
    | .relation .. => some (.object :: rest)
    | .vartypes .. => some (.object :: rest)
    | .varnames .. => some (.object :: rest)
    | _ => none
  | .struct :: rest, item =>
    match item with
    | .member .. => some (.struct :: rest)
    | .memberStruct .. => some (.struct :: .struct :: rest)
    | .structEnd => some rest
    | _ => none

/-- A struct id that marks a packed struct, whose members travel as one opaque blob
    (s7commplus `_is_packed_struct`, after `ValueStruct` in thomas-v2/S7CommPlusDriver). -/
def packedStructId (id : UInt32) : Bool :=
  (0x90000000 < id && id < 0x9FFFFFFF) || (0x02000000 < id && id < 0x02FFFFFF)

/-- The value after an attribute id or member key: a struct header opens a struct. A packed
    struct is refused: its layout is not that of members. -/
def decodeSlot (cursor : Cursor) : Except DecodeError (Sum UInt32 Value × Cursor) := do
  let (flags, afterFlags) ← cursor.readUInt8
  let (datatype, afterType) ← afterFlags.readUInt8
  if flags = 0x00 ∧ datatype = 0x17 then
    let (structId, next) ← afterType.readUInt32BE
    if packedStructId structId then throw (.invalidField afterType.offset "packed struct")
    else pure (.inl structId, next)
  else
    let (value, next) ← decodeValue cursor
    pure (.inr value, next)

/-- Decode one item. Outside a struct (and at the start, `top = .object`) it is an
    object element; inside a struct it is a member or the struct terminator. -/
def decodeItem (top : Frame) (cursor : Cursor) : Except DecodeError (Item × Cursor) :=
  match top with
  | .object => do
    let (tag, cursor) ← cursor.readUInt8
    if tag = 0xa1 then
      let (relationId, cursor) ← cursor.readUInt32BE
      let (classId, cursor) ← Vlq.decodeUInt32 cursor
      let (classFlags, cursor) ← Vlq.decodeUInt32 cursor
      let (attributeId, cursor) ← Vlq.decodeUInt32 cursor
      if attributeId = 0 then
        pure (.objectStart relationId classId classFlags attributeId 0, cursor)
      else
        let (attributeFlags, cursor) ← Vlq.decodeUInt32 cursor
        pure (.objectStart relationId classId classFlags attributeId attributeFlags, cursor)
    else if tag = 0xa2 then
      pure (.objectEnd, cursor)
    else if tag = 0xa3 then
      let (id, cursor) ← Vlq.decodeUInt32 cursor
      let (slot, cursor) ← decodeSlot cursor
      match slot with
      | .inl structId => pure (.attributeStruct id structId, cursor)
      | .inr value => pure (.attribute id value, cursor)
    else if tag = 0xa4 then
      let (id, cursor) ← Vlq.decodeUInt32 cursor
      let (target, cursor) ← cursor.readUInt32BE
      pure (.relation id target, cursor)
    else if tag = 0xab then
      let (list, cursor) ← decodeVartypeList cursor
      pure (.vartypes list, cursor)
    else if tag = 0xac then
      let (list, cursor) ← decodeVarnameList cursor
      pure (.varnames list, cursor)
    else
      throw (.invalidField (cursor.offset - 1) s!"unsupported object element {tag}")
  | .struct => do
    let (first, afterFirst) ← cursor.readUInt8
    if first = 0x00 then
      pure (.structEnd, afterFirst)
    else
      let (key, cursor) ← Vlq.decodeUInt32 cursor
      if key = 0 then
        throw (.invalidField cursor.offset "struct member key 0")
      let (slot, cursor) ← decodeSlot cursor
      match slot with
      | .inl structId => pure (.memberStruct key structId, cursor)
      | .inr value => pure (.member key value, cursor)

/-- Decode items until the outermost object closes; `fuel` bounds the item count. -/
def decodeItems : Nat → List Frame → Cursor → Except DecodeError (List Item × Cursor)
  | 0, _, cursor => .error (.invalidField cursor.offset "object tree has too many items")
  | fuel + 1, stack, cursor => do
    let (item, cursor) ← decodeItem (stack.headD .object) cursor
    match step stack item with
    | none => throw (.invalidField cursor.offset "object tree element out of place")
    | some [] => pure ([item], cursor)
    | some next => do
      let (rest, cursor) ← decodeItems fuel next cursor
      pure (item :: rest, cursor)

/-- Decode one complete object tree, starting with `A1` and ending when it closes. -/
def decodeTree (cursor : Cursor) : Except DecodeError (List Item × Cursor) :=
  decodeItems cursor.remaining [] cursor

/-! ## Round trip of values -/

theorem PValue.encode_shape (value : PValue) (suffix : ByteArray) :
    value.encode ++ suffix = bytes #[0x00] ++ (bytes #[value.datatype] ++ (value.encodeBody ++ suffix)) := by
  simp only [PValue.encode, ← ByteArray.append_assoc]
  rfl

theorem PValue.datatype_ne_struct (value : PValue) : value.datatype ≠ 0x17 := by
  cases value <;> simp [PValue.datatype, DataType.null, DataType.bool, DataType.usint, DataType.uint, DataType.udint, DataType.ulint, DataType.sint, DataType.int, DataType.dint, DataType.lint, DataType.byte, DataType.word, DataType.dword, DataType.lword, DataType.real, DataType.lreal, DataType.timestamp, DataType.timespan, DataType.rid, DataType.aid, DataType.blob, DataType.wstring]

theorem decodeBlobElements_encode (values : List PValue)
    (hfit : ∀ value ∈ values, value.datatype = DataType.blob ∧ value.LengthsFit)
    (pre suffix : ByteArray) :
    decodeBlobElements values.length
        { data := pre ++ (encodeBodies values ++ suffix), offset := pre.size } =
      .ok (values,
        { data := pre ++ (encodeBodies values ++ suffix),
          offset := pre.size + (encodeBodies values).size }) := by
  induction values generalizing pre with
  | nil => simp [decodeBlobElements, encodeBodies, pure, Except.pure]
  | cons value rest ih =>
    obtain ⟨hblob, hlen⟩ := hfit value (by simp)
    have r1 := decodeBlobBody_encodeBody value hblob hlen pre (encodeBodies rest ++ suffix)
    have r2 := ih (fun v hv => hfit v (by simp [hv])) (pre ++ value.encodeBody)
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    simp only [encodeBodies, ByteArray.append_assoc, List.length_cons]
    rw [decodeBlobElements, r1]
    simp only [bind, Except.bind]
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

theorem encodeSparseEntries_size (entries : List (UInt32 × PValue)) :
    entries.length + 1 ≤ (encodeSparseEntries entries).size := by
  induction entries with
  | nil => simp only [encodeSparseEntries, List.length_nil]; have := (Vlq.encodeUInt32_size 0).1; omega
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    have := (Vlq.encodeUInt32_size key).1
    simp only [encodeSparseEntries, ByteArray.size_append, List.length_cons]
    omega

theorem decodeSparseEntries_encode (datatype : UInt8) (entries : List (UInt32 × PValue))
    (hfit : ∀ entry ∈ entries, entry.1 ≠ 0 ∧ entry.2.datatype = datatype ∧ entry.2.LengthsFit)
    (fuel : Nat) (hfuel : entries.length + 1 ≤ fuel) (pre suffix : ByteArray) :
    decodeSparseEntries datatype fuel
        { data := pre ++ (encodeSparseEntries entries ++ suffix), offset := pre.size } =
      .ok (entries,
        { data := pre ++ (encodeSparseEntries entries ++ suffix),
          offset := pre.size + (encodeSparseEntries entries).size }) := by
  induction entries generalizing fuel pre with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have r1 := Vlq.decodeUInt32_encodeUInt32 0 pre suffix
    simp only [encodeSparseEntries]
    rw [decodeSparseEntries]
    simp only [bind, Except.bind]
    rw [r1]
    simp [pure, Except.pure]
  | cons entry rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    obtain ⟨key, value⟩ := entry
    obtain ⟨hkey, htype, hlen⟩ := hfit (key, value) (by simp)
    have r1 := Vlq.decodeUInt32_encodeUInt32 key pre
      (value.encodeBody ++ (encodeSparseEntries rest ++ suffix))
    have r2 := decodePValueBody_encodeBody value hlen (pre ++ Vlq.encodeUInt32 key)
      (encodeSparseEntries rest ++ suffix)
    have r3 := ih (fun e he => hfit e (by simp [he])) fuel (by simp at hfuel; omega)
      (pre ++ Vlq.encodeUInt32 key ++ value.encodeBody)
    simp only [ByteArray.size_append, ByteArray.append_assoc, htype] at r2 r3
    simp only [encodeSparseEntries, ByteArray.append_assoc]
    rw [decodeSparseEntries]
    simp only [bind, Except.bind]
    rw [r1]
    simp only [hkey, ite_false]
    rw [r2]
    simp only
    rw [show pre.size + (Vlq.encodeUInt32 key).size + value.encodeBody.size =
      pre.size + ((Vlq.encodeUInt32 key).size + value.encodeBody.size) by omega, r3]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

theorem decodeValue_encode (value : Value) (hfit : value.Fits) (pre suffix : ByteArray) :
    decodeValue { data := pre ++ (value.encode ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (value.encode ++ suffix),
          offset := pre.size + value.encode.size }) := by
  cases value with
  | scalar value =>
    have h := decodePValue_encode value hfit pre suffix
    unfold decodeValue
    simp only [Value.encode]
    rw [PValue.encode_shape, Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ ((0x00 : UInt8) = 0x10 ∨ (0x00 : UInt8) = 0x20 ∨ (0x00 : UInt8) = 0x90) by decide,
      show ¬ ((0x00 : UInt8) = 0x40) by decide, ite_false]
    rw [← PValue.encode_shape, h]
    rfl
  | array datatype elements =>
    obtain ⟨hsize, hmod, hcount⟩ := hfit
    have hcountNat : (UInt32.ofNat (elements.size / arrayElementSize datatype)).toNat =
        elements.size / arrayElementSize datatype := by
      rw [UInt32.toNat_ofNat']
      generalize elements.size / arrayElementSize datatype = quotient at hcount ⊢
      omega
    have hbytes : (elements.size / arrayElementSize datatype) * arrayElementSize datatype =
        elements.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hshape : Value.encode (.array datatype elements) ++ suffix =
        bytes #[0x10] ++ (bytes #[datatype] ++
          (Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)) ++
            (elements ++ suffix))) := by
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
    have r0 := Cursor.readUInt8_append_byte pre (bytes #[datatype] ++
      (Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)) ++
        (elements ++ suffix))) 0x10
    have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x10])
      (Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)) ++
        (elements ++ suffix)) datatype
    have r2 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype))
      (pre ++ bytes #[0x10] ++ bytes #[datatype]) (elements ++ suffix)
    have r3 := Cursor.readBytes_append (pre ++ bytes #[0x10] ++ bytes #[datatype] ++
      Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype))) elements suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2 r3
    rw [hshape]
    unfold decodeValue decodeArray
    rw [r0]
    simp only [bind, Except.bind, true_or, ite_true]
    have hnb : ¬ datatype = DataType.blob := by
      rintro rfl; exact absurd hsize (by decide)
    rw [r1]
    simp only [hnb, show ¬ arrayElementSize datatype = 0 by omega, ite_false]
    rw [show pre.size + 1 + 1 = pre.size + (0 + 1 + (0 + 1)) by omega, r2]
    simp only [hcountNat, hbytes]
    rw [show pre.size + (0 + 1 + (0 + 1)) +
        (Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype))).size =
        pre.size + (0 + 1 + (0 + 1 + (Vlq.encodeUInt32
          (UInt32.ofNat (elements.size / arrayElementSize datatype))).size)) by omega, r3]
    simp only [pure, Except.pure, Value.encode, ByteArray.size_append, bytes_size,
      List.size_toArray, List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega
  | blobArray values =>
    obtain ⟨hcount, hvalues⟩ := hfit
    have hcountNat : (UInt32.ofNat values.length).toNat = values.length := by
      rw [UInt32.toNat_ofNat']; omega
    have hshape : Value.encode (.blobArray values) ++ suffix =
        bytes #[0x10] ++ (bytes #[DataType.blob] ++
          (Vlq.encodeUInt32 (UInt32.ofNat values.length) ++ (encodeBodies values ++ suffix))) := by
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
    have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x10])
      (Vlq.encodeUInt32 (UInt32.ofNat values.length) ++ (encodeBodies values ++ suffix)) DataType.blob
    have r2 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat values.length)
      (pre ++ bytes #[0x10] ++ bytes #[DataType.blob]) (encodeBodies values ++ suffix)
    have r3 := decodeBlobElements_encode values hvalues (pre ++ bytes #[0x10] ++ bytes #[DataType.blob] ++
      Vlq.encodeUInt32 (UInt32.ofNat values.length)) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2 r3
    rw [hshape]
    unfold decodeValue decodeBlobArray
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, true_or, ite_true]
    rw [r1]
    simp only [ite_true, ne_eq, not_true_eq_false, ite_false]
    rw [show pre.size + (0 + 1) + 1 = pre.size + (0 + 1 + (0 + 1)) by omega, r2]
    simp only [hcountNat]
    rw [show pre.size + (0 + 1 + (0 + 1)) + (Vlq.encodeUInt32 (UInt32.ofNat values.length)).size =
        pre.size + (0 + 1 + (0 + 1 + (Vlq.encodeUInt32 (UInt32.ofNat values.length)).size)) by omega, r3]
    simp only [pure, Except.pure, Value.encode, ByteArray.size_append, bytes_size,
      List.size_toArray, List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega
  | sparse datatype entries =>
    obtain ⟨htype, hentries, hnodup⟩ := hfit
    have hshape : Value.encode (.sparse datatype entries) ++ suffix =
        bytes #[0x40] ++ (bytes #[datatype] ++ (encodeSparseEntries entries ++ suffix)) := by
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
    have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x40])
      (encodeSparseEntries entries ++ suffix) datatype
    have hsize := encodeSparseEntries_size entries
    have r2 := decodeSparseEntries_encode datatype entries hentries
      ((pre ++ bytes #[0x40] ++ bytes #[datatype] ++ (encodeSparseEntries entries ++ suffix)).size -
        (pre.size + 1 + 1)) (by simp [bytes_size]; omega)
      (pre ++ bytes #[0x40] ++ bytes #[datatype]) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2
    rw [hshape]
    unfold decodeValue decodeSparse
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ ((0x40 : UInt8) = 0x10 ∨ (0x40 : UInt8) = 0x20 ∨ (0x40 : UInt8) = 0x90) by decide,
      ite_false, ite_true]
    rw [r1]
    simp only [htype, ite_true, Cursor.remaining, ByteArray.size_append, bytes_size,
      List.size_toArray, List.length_cons, List.length_nil]
    rw [show pre.size + 1 + 1 = pre.size + (0 + 1 + (0 + 1)) by omega] at r2 ⊢
    rw [r2]
    simp only [hnodup, ite_true, pure, Except.pure, Value.encode, ByteArray.size_append, bytes_size,
      List.size_toArray, List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega

/-! ## Round trip of slots and items -/

theorem decodeSlot_struct (structId : UInt32) (hpacked : packedStructId structId = false) (pre suffix : ByteArray) :
    decodeSlot { data := pre ++ (structHeader structId ++ suffix), offset := pre.size } =
      .ok (.inl structId,
        { data := pre ++ (structHeader structId ++ suffix), offset := pre.size + 6 }) := by
  have hshape : structHeader structId ++ suffix =
      bytes #[0x00] ++ (bytes #[0x17] ++ (uint32BE structId ++ suffix)) := by
    simp only [structHeader, ByteArray.append_assoc]
    rfl
  have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x00]) (uint32BE structId ++ suffix) 0x17
  have r2 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[0x00] ++ bytes #[0x17]) suffix structId
  simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil] at r1 r2
  rw [hshape]
  unfold decodeSlot
  rw [Cursor.readUInt8_append_byte]
  simp only [bind, Except.bind]
  rw [r1]
  simp only [and_self, ite_true]
  rw [show pre.size + 1 + 1 = pre.size + (0 + 1 + (0 + 1)) by omega, r2]
  simp only [hpacked, pure, Except.pure, Bool.false_eq_true, ite_false]

theorem decodeSlot_value (value : Value) (hfit : value.Fits) (pre suffix : ByteArray) :
    decodeSlot { data := pre ++ (value.encode ++ suffix), offset := pre.size } =
      .ok (.inr value,
        { data := pre ++ (value.encode ++ suffix),
          offset := pre.size + value.encode.size }) := by
  have hdecode := decodeValue_encode value hfit pre suffix
  obtain ⟨flags, datatype, rest, hshape, hnot⟩ : ∃ flags datatype rest,
      value.encode ++ suffix = bytes #[flags] ++ (bytes #[datatype] ++ rest) ∧
        ¬ (flags = 0x00 ∧ datatype = 0x17) := by
    cases value with
    | scalar scalar =>
      exact ⟨0x00, scalar.datatype, scalar.encodeBody ++ suffix, PValue.encode_shape scalar suffix,
        fun h => PValue.datatype_ne_struct scalar h.2⟩
    | array datatype elements =>
      refine ⟨0x10, datatype, Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)) ++
        (elements ++ suffix), ?_, fun h => absurd h.1 (by decide)⟩
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
    | blobArray values =>
      refine ⟨0x10, DataType.blob, Vlq.encodeUInt32 (UInt32.ofNat values.length) ++
        (encodeBodies values ++ suffix), ?_, fun h => absurd h.1 (by decide)⟩
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
    | sparse datatype entries =>
      refine ⟨0x40, datatype, encodeSparseEntries entries ++ suffix, ?_,
        fun h => absurd h.1 (by decide)⟩
      simp only [Value.encode, ByteArray.append_assoc]
      rfl
  have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[flags]) rest datatype
  simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil] at r1
  unfold decodeSlot
  rw [hshape, Cursor.readUInt8_append_byte]
  simp only [bind, Except.bind]
  rw [show pre.size + 1 = pre.size + (0 + 1) by omega, r1]
  simp only [hnot, ite_false]
  rw [← hshape, hdecode]
  rfl

/-- The frame an item belongs to. -/
def Item.top : Item → Frame
  | .member .. | .memberStruct .. | .structEnd => .struct
  | _ => .object

def Item.Fits : Item → Prop
  | .objectStart _ _ _ attributeId attributeFlags => attributeId = 0 → attributeFlags = 0
  | .attribute _ value => value.Fits
  | .member key value => key ≠ 0 ∧ value.Fits
  | .attributeStruct _ structId => packedStructId structId = false
  | .memberStruct key structId => key ≠ 0 ∧ packedStructId structId = false
  | .vartypes list => list.Fits
  | .varnames list => list.Fits
  | _ => True

/-- The VLQ of a nonzero number starts with a nonzero byte. -/
theorem encodeUInt32_head (key : UInt32) (hkey : key ≠ 0) :
    ∃ first rest, Vlq.encodeUInt32 key = bytes #[first] ++ rest ∧ first ≠ 0 := by
  have hk : key.toNat ≠ 0 := by
    intro h; apply hkey; exact UInt32.toNat_inj.mp (by simpa using h)
  simp only [Vlq.encodeUInt32, Vlq.encodeNat]
  have hlt := Vlq.groups_lt key.toNat
  cases hrev : (Vlq.groups key.toNat).reverse with
  | nil => exact absurd (by simpa using hrev) (Vlq.groups_ne_nil key.toNat)
  | cons top lower =>
    have htop : top < 128 := hlt top (by rw [← List.mem_reverse, hrev]; simp)
    cases lower with
    | nil =>
      have hgroups : Vlq.groups key.toNat = [top] := by
        rw [← List.reverse_reverse (Vlq.groups key.toNat), hrev]; rfl
      have hsmall : key.toNat < 128 := by
        rw [Vlq.groups] at hgroups
        split at hgroups
        · assumption
        · rename_i hlarge
          have hne := Vlq.groups_ne_nil (key.toNat / 128)
          simp only [List.cons.injEq] at hgroups
          exact absurd hgroups.2 hne
      have htopval : top = key.toNat := by
        rw [Vlq.groups, ite_eq_left hsmall] at hgroups
        simpa using hgroups.symm
      refine ⟨UInt8.ofNat top, ByteArray.empty, rfl, ?_⟩
      intro h
      have := congrArg UInt8.toNat h
      rw [UInt8.toNat_ofNat'] at this
      simp at this
      omega
    | cons next tail =>
      refine ⟨UInt8.ofNat (top + 128), (Vlq.encodeGroups (next :: tail)).toByteArray, ?_, ?_⟩
      · simp only [Vlq.encodeGroups]
        rw [show UInt8.ofNat (top + 128) :: Vlq.encodeGroups (next :: tail) =
          [UInt8.ofNat (top + 128)] ++ Vlq.encodeGroups (next :: tail) from rfl,
          List.toByteArray_append]
        rfl
      · intro h
        have := congrArg UInt8.toNat h
        rw [UInt8.toNat_ofNat'] at this
        simp at this
        omega

/-- Reading at an offset given in any arithmetic form. -/
private theorem cursor_offset_eq {data : ByteArray} {offset offset' : Nat} (h : offset = offset') :
    ({ data, offset } : Cursor) = { data, offset := offset' } := by
  rw [h]

theorem decodeItem_encode (item : Item) (hfit : item.Fits) (pre suffix : ByteArray) :
    decodeItem item.top { data := pre ++ (item.encode ++ suffix), offset := pre.size } =
      .ok (item,
        { data := pre ++ (item.encode ++ suffix),
          offset := pre.size + item.encode.size }) := by
  cases item
  case objectStart relationId classId classFlags attributeId attributeFlags =>
    simp only [Item.Fits] at hfit
    have hshape : Item.encode (.objectStart relationId classId classFlags attributeId attributeFlags) ++
        suffix = bytes #[0xa1] ++ (uint32BE relationId ++ (Vlq.encodeUInt32 classId ++
          (Vlq.encodeUInt32 classFlags ++ (Vlq.encodeUInt32 attributeId ++
            (attributeFlagsBytes attributeId attributeFlags ++ suffix))))) := by
      simp only [Item.encode, ByteArray.append_assoc]
    have r1 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[0xa1])
      (Vlq.encodeUInt32 classId ++ (Vlq.encodeUInt32 classFlags ++ (Vlq.encodeUInt32 attributeId ++
        (attributeFlagsBytes attributeId attributeFlags ++ suffix))))
      relationId
    have r2 := Vlq.decodeUInt32_encodeUInt32 classId (pre ++ bytes #[0xa1] ++ uint32BE relationId)
      (Vlq.encodeUInt32 classFlags ++ (Vlq.encodeUInt32 attributeId ++
        (attributeFlagsBytes attributeId attributeFlags ++ suffix)))
    have r3 := Vlq.decodeUInt32_encodeUInt32 classFlags
      (pre ++ bytes #[0xa1] ++ uint32BE relationId ++ Vlq.encodeUInt32 classId)
      (Vlq.encodeUInt32 attributeId ++ (attributeFlagsBytes attributeId attributeFlags ++ suffix))
    have r4 := Vlq.decodeUInt32_encodeUInt32 attributeId
      (pre ++ bytes #[0xa1] ++ uint32BE relationId ++ Vlq.encodeUInt32 classId ++
        Vlq.encodeUInt32 classFlags) (attributeFlagsBytes attributeId attributeFlags ++ suffix)
    have r5 := Vlq.decodeUInt32_encodeUInt32 attributeFlags
      (pre ++ bytes #[0xa1] ++ uint32BE relationId ++ Vlq.encodeUInt32 classId ++
        Vlq.encodeUInt32 classFlags ++ Vlq.encodeUInt32 attributeId) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, uint32BE_size] at r1 r2 r3 r4 r5
    simp only [Item.top]
    rw [hshape]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1) + 4 = pre.size + (0 + 1 + 4) by omega), r2]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1 + 4) + (Vlq.encodeUInt32 classId).size =
      pre.size + (0 + 1 + (4 + (Vlq.encodeUInt32 classId).size)) by omega), r3]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1 + (4 + (Vlq.encodeUInt32 classId).size)) +
        (Vlq.encodeUInt32 classFlags).size =
      pre.size + (0 + 1 + (4 + ((Vlq.encodeUInt32 classId).size +
        (Vlq.encodeUInt32 classFlags).size))) by omega), r4]
    simp only
    by_cases h0 : attributeId = 0
    · have hf := hfit h0
      subst h0 hf
      simp only [ite_true, pure, Except.pure, Item.encode, attributeFlagsBytes, ByteArray.size_append,
        bytes_size, uint32BE_size, List.size_toArray, List.length_cons, List.length_nil,
        ByteArray.size_empty]
      congr 2
      simp only [Cursor.mk.injEq, true_and]
      omega
    · simp only [h0, ite_false, attributeFlagsBytes] at r5 ⊢
      rw [cursor_offset_eq (show pre.size + (0 + 1 + (4 + ((Vlq.encodeUInt32 classId).size +
          (Vlq.encodeUInt32 classFlags).size))) + (Vlq.encodeUInt32 attributeId).size =
        pre.size + (0 + 1 + (4 + ((Vlq.encodeUInt32 classId).size +
          ((Vlq.encodeUInt32 classFlags).size + (Vlq.encodeUInt32 attributeId).size)))) by omega), r5]
      simp only [pure, Except.pure, Item.encode, attributeFlagsBytes, h0, ite_false,
        ByteArray.size_append, bytes_size, uint32BE_size, List.size_toArray, List.length_cons,
        List.length_nil]
      congr 2
      simp only [Cursor.mk.injEq, true_and]
      omega
  case objectEnd =>
    simp only [Item.top, Item.encode]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xa2 : UInt8) = 0xa1 by decide, ite_false, ite_true]
    rfl
  case structEnd =>
    simp only [Item.top, Item.encode]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, ite_true]
    rfl
  case «attribute» id value =>
    simp only [Item.Fits] at hfit
    have r1 := Vlq.decodeUInt32_encodeUInt32 id (pre ++ bytes #[0xa3]) (value.encode ++ suffix)
    have r2 := decodeSlot_value value hfit (pre ++ bytes #[0xa3] ++ Vlq.encodeUInt32 id) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xa3 : UInt8) = 0xa1 by decide,
      show ¬ (0xa3 : UInt8) = 0xa2 by decide, ite_false, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1) + (Vlq.encodeUInt32 id).size =
      pre.size + (0 + 1 + (Vlq.encodeUInt32 id).size) by omega), r2]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega
  case attributeStruct id structId =>
    have r1 := Vlq.decodeUInt32_encodeUInt32 id (pre ++ bytes #[0xa3]) (structHeader structId ++ suffix)
    have r2 := decodeSlot_struct structId hfit (pre ++ bytes #[0xa3] ++ Vlq.encodeUInt32 id) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xa3 : UInt8) = 0xa1 by decide,
      show ¬ (0xa3 : UInt8) = 0xa2 by decide, ite_false, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1) + (Vlq.encodeUInt32 id).size =
      pre.size + (0 + 1 + (Vlq.encodeUInt32 id).size) by omega), r2]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, structHeader, uint32BE_size]
    congr 2
  case relation id target =>
    have r1 := Vlq.decodeUInt32_encodeUInt32 id (pre ++ bytes #[0xa4]) (uint32BE target ++ suffix)
    have r2 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[0xa4] ++ Vlq.encodeUInt32 id)
      suffix target
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1 r2
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xa4 : UInt8) = 0xa1 by decide,
      show ¬ (0xa4 : UInt8) = 0xa2 by decide, show ¬ (0xa4 : UInt8) = 0xa3 by decide,
      ite_false, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only
    rw [cursor_offset_eq (show pre.size + (0 + 1) + (Vlq.encodeUInt32 id).size =
      pre.size + (0 + 1 + (Vlq.encodeUInt32 id).size) by omega), r2]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, uint32BE_size]
    congr 2
  case vartypes list =>
    simp only [Item.Fits] at hfit
    have r1 := decodeVartypeList_encode list hfit (pre ++ bytes #[0xab]) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xab : UInt8) = 0xa1 by decide,
      show ¬ (0xab : UInt8) = 0xa2 by decide,
      show ¬ (0xab : UInt8) = 0xa3 by decide,
      show ¬ (0xab : UInt8) = 0xa4 by decide,
      ite_false, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega
  case varnames list =>
    simp only [Item.Fits] at hfit
    have r1 := decodeVarnameList_encode list hfit (pre ++ bytes #[0xac]) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ (0xac : UInt8) = 0xa1 by decide,
      show ¬ (0xac : UInt8) = 0xa2 by decide,
      show ¬ (0xac : UInt8) = 0xa3 by decide,
      show ¬ (0xac : UInt8) = 0xa4 by decide,
      show ¬ (0xac : UInt8) = 0xab by decide,
      ite_false, ite_true]
    rw [cursor_offset_eq (show pre.size + 1 = pre.size + (0 + 1) by omega), r1]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil]
    congr 2
    simp only [Cursor.mk.injEq, true_and]
    omega
  case member key value =>
    obtain ⟨hkey, hvalue⟩ := hfit
    obtain ⟨first, rest, hhead, hfirst⟩ := encodeUInt32_head key hkey
    have hpeek : Cursor.readUInt8
        { data := pre ++ (Vlq.encodeUInt32 key ++ (value.encode ++ suffix)), offset := pre.size } =
        .ok (first,
          { data := pre ++ (Vlq.encodeUInt32 key ++ (value.encode ++ suffix)),
            offset := pre.size + 1 }) := by
      rw [hhead, ByteArray.append_assoc]
      exact Cursor.readUInt8_append_byte _ _ _
    have r2 := decodeSlot_value value hvalue (pre ++ Vlq.encodeUInt32 key) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append] at r2
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [hpeek]
    simp only [bind, Except.bind, hfirst, ite_false]
    rw [Vlq.decodeUInt32_encodeUInt32]
    simp only [show ¬ key = 0 from hkey, ite_false]
    rw [r2]
    simp [pure, Except.pure, ByteArray.size_append]
    omega
  case memberStruct key structId =>
    have hkey : key ≠ 0 := hfit.1
    obtain ⟨first, rest, hhead, hfirst⟩ := encodeUInt32_head key hkey
    have hpeek : Cursor.readUInt8
        { data := pre ++ (Vlq.encodeUInt32 key ++ (structHeader structId ++ suffix)), offset := pre.size } =
        .ok (first,
          { data := pre ++ (Vlq.encodeUInt32 key ++ (structHeader structId ++ suffix)),
            offset := pre.size + 1 }) := by
      rw [hhead, ByteArray.append_assoc]
      exact Cursor.readUInt8_append_byte _ _ _
    have r2 := decodeSlot_struct structId hfit.2 (pre ++ Vlq.encodeUInt32 key) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append] at r2
    simp only [Item.top, Item.encode, ByteArray.append_assoc]
    unfold decodeItem
    rw [hpeek]
    simp only [bind, Except.bind, hfirst, ite_false]
    rw [Vlq.decodeUInt32_encodeUInt32]
    simp only [show ¬ key = 0 from hkey, ite_false]
    rw [r2]
    simp [pure, Except.pure, ByteArray.size_append, structHeader]
    omega

/-! ## Round trip of trees -/

/-- `items` is a well-nested continuation from `stack` that closes the outermost
    object exactly at its last item. -/
def Closes : List Frame → List Item → Prop
  | _, [] => False
  | stack, item :: rest =>
    match step stack item with
    | none => False
    | some [] => rest = []
    | some next => Closes next rest

theorem step_top (stack : List Frame) (item : Item) (next : List Frame)
    (h : step stack item = some next) : stack.headD .object = item.top := by
  cases stack with
  | nil => cases item <;> simp [step, Item.top] at h ⊢
  | cons frame rest =>
    cases frame <;> cases item <;> simp [step, Item.top] at h ⊢

theorem Item.encode_size_pos (item : Item) : 0 < item.encode.size := by
  cases item
  case member key value =>
    have := (Vlq.encodeUInt32_size key).1
    simp [Item.encode, ByteArray.size_append]
    omega
  case memberStruct key structId =>
    have := (Vlq.encodeUInt32_size key).1
    simp [Item.encode, ByteArray.size_append]
    omega
  all_goals (simp [Item.encode, ByteArray.size_append]; try omega)

theorem encodeItems_size_ge (items : List Item) : items.length ≤ (encodeItems items).size := by
  induction items with
  | nil => simp [encodeItems]
  | cons item rest ih =>
    have := item.encode_size_pos
    simp only [encodeItems, ByteArray.size_append, List.length_cons]
    omega

theorem decodeItems_encode (items : List Item) (stack : List Frame) (hcloses : Closes stack items)
    (hfits : ∀ item ∈ items, item.Fits) (fuel : Nat) (hfuel : items.length ≤ fuel)
    (pre suffix : ByteArray) :
    decodeItems fuel stack { data := pre ++ (encodeItems items ++ suffix), offset := pre.size } =
      .ok (items,
        { data := pre ++ (encodeItems items ++ suffix),
          offset := pre.size + (encodeItems items).size }) := by
  induction items generalizing stack fuel pre with
  | nil => exact absurd hcloses (by simp [Closes])
  | cons item rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [Closes] at hcloses
    split at hcloses
    · contradiction
    · rename_i hstep
      subst hcloses
      have htop := step_top _ _ _ hstep
      have hitem := decodeItem_encode item (hfits item (by simp)) pre suffix
      simp only [encodeItems, ByteArray.append_empty]
      rw [decodeItems, htop, hitem]
      simp only [bind, Except.bind, hstep, pure, Except.pure]
    · rename_i next hnext hstep
      have htop := step_top _ _ _ hstep
      have hitem := decodeItem_encode item (hfits item (by simp)) pre (encodeItems rest ++ suffix)
      have hrest := ih next hcloses (fun i hi => hfits i (by simp [hi])) fuel
        (by simp at hfuel; omega) (pre ++ item.encode)
      simp only [ByteArray.append_assoc, ByteArray.size_append] at hrest
      simp only [encodeItems, ByteArray.append_assoc]
      rw [decodeItems, htop, hitem]
      simp only [bind, Except.bind]
      split
      · rename_i h; rw [hstep] at h; contradiction
      · rename_i h; rw [hstep] at h; injection h with h; exact absurd (by simp_all) hnext
      · rename_i next' h
        rw [hstep] at h
        injection h with h
        subst h
        rw [hrest]
        simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

/-- Decoding the encoding of a complete, well-nested object tree, inside arbitrary
    surrounding bytes, returns its items and consumes exactly its encoding. -/
theorem decodeTree_encode (items : List Item) (hcloses : Closes [] items)
    (hfits : ∀ item ∈ items, item.Fits) (pre suffix : ByteArray) :
    decodeTree { data := pre ++ (encodeItems items ++ suffix), offset := pre.size } =
      .ok (items,
        { data := pre ++ (encodeItems items ++ suffix),
          offset := pre.size + (encodeItems items).size }) := by
  unfold decodeTree
  apply decodeItems_encode items [] hcloses hfits
  have := encodeItems_size_ge items
  simp only [Cursor.remaining, ByteArray.size_append]
  omega

/-! ## Canonical form

The tree decoders add little freedom of their own: tags, struct headers and big-endian
ids are checked or read exactly, and an array's flags byte is `0x10`, `0x20` or `0x90`. What they accept beyond the encoder's
output comes only from the VLQ fields (ids, keys, class fields and array counts, see
`Vlq.UInt32Form`) and from the PValues inside (`PValue.BodyForm`). -/

/-- BLOB bodies back to back, each in an accepted form. -/
def BlobsForm : List PValue → ByteArray → Prop
  | [], input => input = ByteArray.empty
  | value :: rest, input => ∃ first others, input = first ++ others ∧
      value.datatype = DataType.blob ∧ value.BodyForm first ∧ BlobsForm rest others

/-- Sparse-array entries, each a nonzero key and a value body in accepted forms, then the
    closing key 0 in any VLQ form. -/
def SparseForm (datatype : UInt8) : List (UInt32 × PValue) → ByteArray → Prop
  | [], input => Vlq.UInt32Form 0 input
  | (key, value) :: rest, input => ∃ keyBytes valueBytes others,
      input = keyBytes ++ valueBytes ++ others ∧ Vlq.UInt32Form key keyBytes ∧ key ≠ 0 ∧
      value.datatype = datatype ∧ value.BodyForm valueBytes ∧ SparseForm datatype rest others

/-- The bytes the decoder accepts for a value. -/
def Value.Form : Value → ByteArray → Prop
  | .scalar value, input => ∃ flags body, (flags = 0x00 ∨ flags = 0x80) ∧
      input = bytes #[flags, value.datatype] ++ body ∧ value.BodyForm body
  | .array datatype elements, input => ∃ flags countBytes, (flags = 0x10 ∨ flags = 0x20 ∨ flags = 0x90) ∧
      input = bytes #[flags, datatype] ++ countBytes ++ elements ∧
      0 < arrayElementSize datatype ∧ elements.size % arrayElementSize datatype = 0 ∧
      Vlq.UInt32Form (UInt32.ofNat (elements.size / arrayElementSize datatype)) countBytes ∧
      elements.size / arrayElementSize datatype < 2 ^ 32
  | .blobArray values, input => ∃ flags countBytes body, (flags = 0x10 ∨ flags = 0x20 ∨ flags = 0x90) ∧
      input = bytes #[flags, DataType.blob] ++ countBytes ++ body ∧
      Vlq.UInt32Form (UInt32.ofNat values.length) countBytes ∧ values.length < 2 ^ 32 ∧
      BlobsForm values body
  | .sparse datatype entries, input => ∃ body, input = bytes #[0x40, datatype] ++ body ∧
      (datatype = DataType.blob ∨ datatype = DataType.wstring) ∧ SparseForm datatype entries body

/-- The bytes the decoder accepts for an item. -/
def Item.Form : Item → ByteArray → Prop
  | .objectStart relationId classId classFlags attributeId attributeFlags, input =>
    ∃ classBytes flagsBytes attributeBytes extraBytes,
      input = bytes #[0xa1] ++ uint32BE relationId ++ classBytes ++ flagsBytes ++ attributeBytes ++
        extraBytes ∧
      Vlq.UInt32Form classId classBytes ∧ Vlq.UInt32Form classFlags flagsBytes ∧
      Vlq.UInt32Form attributeId attributeBytes ∧
      (attributeId = 0 → attributeFlags = 0 ∧ extraBytes = ByteArray.empty) ∧
      (attributeId ≠ 0 → Vlq.UInt32Form attributeFlags extraBytes)
  | .objectEnd, input => input = bytes #[0xa2]
  | .attribute id value, input => ∃ idBytes valueBytes,
      input = bytes #[0xa3] ++ idBytes ++ valueBytes ∧ Vlq.UInt32Form id idBytes ∧
      value.Form valueBytes
  | .attributeStruct id structId, input => ∃ idBytes,
      input = bytes #[0xa3] ++ idBytes ++ structHeader structId ∧ Vlq.UInt32Form id idBytes
  | .relation id target, input => ∃ idBytes,
      input = bytes #[0xa4] ++ idBytes ++ uint32BE target ∧ Vlq.UInt32Form id idBytes
  | .vartypes list, input => input = bytes #[0xab] ++ list.encode ∧ list.Fits
  | .varnames list, input => input = bytes #[0xac] ++ list.encode ∧ list.Fits
  | .member key value, input => ∃ keyBytes valueBytes,
      input = keyBytes ++ valueBytes ∧ Vlq.UInt32Form key keyBytes ∧ key ≠ 0 ∧
      value.Form valueBytes
  | .memberStruct key structId, input => ∃ keyBytes,
      input = keyBytes ++ structHeader structId ∧ Vlq.UInt32Form key keyBytes ∧ key ≠ 0
  | .structEnd, input => input = bytes #[0x00]

/-- A sequence of items, each in an accepted form, back to back. -/
def ItemsForm : List Item → ByteArray → Prop
  | [], input => input = ByteArray.empty
  | item :: rest, input => ∃ first others, input = first ++ others ∧ item.Form first ∧
      ItemsForm rest others

theorem decodeArray_canonical (cursor next : Cursor) (value : Value)
    (h : decodeArray cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset + 1 ≤ next.offset ∧
      ∃ datatype elements countBytes, value = .array datatype elements ∧
        cursor.data.extract cursor.offset next.offset =
          cursor.data.extract cursor.offset (cursor.offset + 1) ++ bytes #[datatype] ++
            countBytes ++ elements ∧
        0 < arrayElementSize datatype ∧ elements.size % arrayElementSize datatype = 0 ∧
        Vlq.UInt32Form (UInt32.ofNat (elements.size / arrayElementSize datatype)) countBytes ∧
        elements.size / arrayElementSize datatype < 2 ^ 32 := by
  simp only [decodeArray, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hsize
        split at h
        · contradiction
        · rename_i _ r3 h3
          split at h
          · contradiction
          · rename_i _ r4 h4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨-, -, hn1⟩ := readUInt8_extract _ _ _ h1
            rw [hn1] at h2
            obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
            rw [hn2] at h3
            obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
            have hs4 := readBytes_size _ _ _ _ h4
            obtain ⟨hp4, hn4⟩ := readBytes_extract _ _ _ _ h4
            simp only at hx2 hd3 hle3 hf3
            have hpos : 0 < arrayElementSize r2.fst := Nat.pos_of_ne_zero hsize
            have hdiv : r4.fst.size / arrayElementSize r2.fst = r3.fst.toNat := by
              rw [hs4, Nat.mul_div_cancel _ hpos]
            refine ⟨by rw [hn4]; exact hd3, by rw [hn4]; simp; omega, r2.fst, r4.fst,
              cursor.data.extract (cursor.offset + 1 + 1) r3.snd.offset, rfl, ?_, hpos,
              by rw [hs4, Nat.mul_mod_left], by rw [hdiv, UInt32.ofNat_toNat]; exact hf3,
              by rw [hdiv]; exact r3.fst.toNat_lt⟩
            rw [hn4, hp4, hd3, hx2]
            simp only
            rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) hle3,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]

theorem decodeBlobElements_canonical (count : Nat) (cursor next : Cursor) (values : List PValue)
    (h : decodeBlobElements count cursor = .ok (values, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧ values.length = count ∧
      BlobsForm values (cursor.data.extract cursor.offset next.offset) := by
  induction count generalizing cursor values with
  | zero =>
    simp only [decodeBlobElements, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, rfl, extract_self _ _⟩
  | succ count ih =>
    simp only [decodeBlobElements, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      split at h
      · contradiction
      · rename_i _ r2 h2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hd1, hle1, hblob, hf1⟩ := decodeBlobBody_canonical _ _ _ h1
        obtain ⟨hd2, hle2, hlen, hf2⟩ := ih _ _ h2
        rw [hd1] at hf2
        refine ⟨by rw [hd2, hd1], by omega, by simp [hlen], _, _, ?_, hblob, hf1, hf2⟩
        rw [ByteArray.extract_append_extract_of_le _ hle1 hle2]

theorem decodeSparseEntries_canonical (datatype : UInt8) (fuel : Nat) (cursor next : Cursor)
    (entries : List (UInt32 × PValue))
    (h : decodeSparseEntries datatype fuel cursor = .ok (entries, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      SparseForm datatype entries (cursor.data.extract cursor.offset next.offset) := by
  induction fuel generalizing cursor entries with
  | zero => simp [decodeSparseEntries, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel ih =>
    simp only [decodeSparseEntries, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt32_form _ _ _ h1
      split at h
      · rename_i hkey
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hkey] at hf1
        exact ⟨hd1, hle1, hf1⟩
      · rename_i hkey
        split at h
        · contradiction
        · rename_i _ r2 h2
          split at h
          · contradiction
          · rename_i _ r3 h3
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hd2, hle2, htype, hf2⟩ := decodePValueBody_canonical _ _ _ _ h2
            obtain ⟨hd3, hle3, hf3⟩ := ih _ _ h3
            rw [hd1] at hf2
            rw [hd2, hd1] at hf3
            refine ⟨by rw [hd3, hd2, hd1], by omega, _, _, _, ?_, hf1, hkey, htype, hf2, hf3⟩
            rw [ByteArray.extract_append_extract_of_le _ hle1 hle2,
              ByteArray.extract_append_extract_of_le _ (by omega) hle3]

theorem decodeBlobArray_canonical (cursor next : Cursor) (value : Value)
    (h : decodeBlobArray cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset + 1 ≤ next.offset ∧
      ∃ values countBytes body, value = .blobArray values ∧
        cursor.data.extract cursor.offset next.offset =
          cursor.data.extract cursor.offset (cursor.offset + 1) ++ bytes #[DataType.blob] ++
            countBytes ++ body ∧
        Vlq.UInt32Form (UInt32.ofNat values.length) countBytes ∧ values.length < 2 ^ 32 ∧
        BlobsForm values body := by
  simp only [decodeBlobArray, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hblob
        simp only [ne_eq, Decidable.not_not] at hblob
        split at h
        · contradiction
        · rename_i _ r3 h3
          split at h
          · contradiction
          · rename_i _ r4 h4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨-, -, hn1⟩ := readUInt8_extract _ _ _ h1
            rw [hn1] at h2
            obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
            rw [hn2] at h3
            obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
            obtain ⟨hd4, hle4, hlen, hf4⟩ := decodeBlobElements_canonical _ _ _ _ h4
            simp only at hx2 hd3 hle3 hf3
            rw [hd3] at hf4
            refine ⟨by rw [hd4, hd3], by omega, r4.fst,
              cursor.data.extract (cursor.offset + 1 + 1) r3.snd.offset,
              cursor.data.extract r3.snd.offset r4.snd.offset, rfl, ?_,
              by rw [hlen, UInt32.ofNat_toNat]; exact hf3, by rw [hlen]; exact r3.fst.toNat_lt, hf4⟩
            rw [← hblob, hx2,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) hle3,
              ByteArray.extract_append_extract_of_le _ (by omega) hle4]

theorem decodeSparse_canonical (cursor next : Cursor) (value : Value)
    (h : decodeSparse cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset + 1 ≤ next.offset ∧
      ∃ datatype entries body, value = .sparse datatype entries ∧
        cursor.data.extract cursor.offset next.offset =
          cursor.data.extract cursor.offset (cursor.offset + 1) ++ bytes #[datatype] ++ body ∧
        (datatype = DataType.blob ∨ datatype = DataType.wstring) ∧
        SparseForm datatype entries body := by
  simp only [decodeSparse, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      split at h
      · rename_i htype
        split at h
        · contradiction
        · rename_i _ r3 h3
          split at h
          rotate_left
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨-, -, hn1⟩ := readUInt8_extract _ _ _ h1
          rw [hn1] at h2
          obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
          rw [hn2] at h3
          obtain ⟨hd3, hle3, hf3⟩ := decodeSparseEntries_canonical _ _ _ _ _ h3
          simp only at hx2 hd3 hle3 hf3
          refine ⟨hd3, by omega, r2.fst, r3.fst,
            cursor.data.extract (cursor.offset + 1 + 1) r3.snd.offset, rfl, ?_, htype, hf3⟩
          rw [hx2, ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
            ByteArray.extract_append_extract_of_le _ (by omega) hle3]
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem decodeValue_canonical (cursor next : Cursor) (value : Value)
    (h : decodeValue cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      value.Form (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeValue, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, -⟩ := readUInt8_extract _ _ _ h1
    split at h
    · rename_i hflags
      split at h
      · contradiction
      · split at h
        · obtain ⟨hd, hle, values, countBytes, body, rfl, hext, hform, hlt, hbody⟩ :=
            decodeBlobArray_canonical _ _ _ h
          refine ⟨hd, by omega, r1.fst, countBytes, body, hflags, ?_, hform, hlt, hbody⟩
          rw [hext, ← hx1, bytes_pair]
        · obtain ⟨hd, hle, datatype, elements, countBytes, rfl, hext, hpos, hmod, hform, hlt⟩ :=
            decodeArray_canonical _ _ _ h
          refine ⟨hd, by omega, r1.fst, countBytes, hflags, ?_, hpos, hmod, hform, hlt⟩
          rw [hext, ← hx1, bytes_pair]
    · split at h
      · rename_i hsparse
        obtain ⟨hd, hle, datatype, entries, body, rfl, hext, htype, hbody⟩ :=
          decodeSparse_canonical _ _ _ h
        refine ⟨hd, by omega, body, ?_, htype, hbody⟩
        rw [hext, ← hx1, hsparse, bytes_pair]
      · obtain ⟨⟨v, c⟩, he, hf⟩ := Except.map_eq_ok h
        simp only [Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact decodePValue_canonical _ _ _ he

/-- The bytes a slot consumed: a struct header, or a value in an accepted form. -/
def SlotForm : Sum UInt32 Value → ByteArray → Prop
  | .inl structId, input => input = structHeader structId
  | .inr value, input => value.Form input

theorem decodeSlot_canonical (cursor next : Cursor) (slot : Sum UInt32 Value)
    (h : decodeSlot cursor = .ok (slot, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      SlotForm slot (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeSlot, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      split at h
      · rename_i hstruct
        split at h
        · contradiction
        · rename_i _ r3 h3
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
          rw [hn1] at h2
          obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
          rw [hn2] at h3
          obtain ⟨-, hx3, hn3⟩ := readUInt32BE_value _ _ _ h3
          simp only at hx2 hx3 hn3
          rw [hstruct.1] at hx1
          rw [hstruct.2] at hx2
          refine ⟨by rw [hn3], by rw [hn3]; dsimp only; omega, ?_⟩
          show _ = structHeader _
          rw [hn3, structHeader, bytes_pair, hx1, hx2, hx3]
          simp only
          rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
            ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
      · split at h
        · contradiction
        · rename_i _ r3 h3
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact decodeValue_canonical _ _ _ h3

theorem decodeItem_canonical (top : Frame) (cursor next : Cursor) (item : Item)
    (h : decodeItem top cursor = .ok (item, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      item.Form (cursor.data.extract cursor.offset next.offset) := by
  cases top with
  | object =>
    simp only [decodeItem, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
      rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
      · -- A1: object start
        rw [htag] at hx1
        split at h
        · contradiction
        · rename_i _ r2 h2
          rw [hn1] at h2
          obtain ⟨-, hx2, hn2⟩ := readUInt32BE_value _ _ _ h2
          simp only at hx2 hn2
          split at h
          · contradiction
          · rename_i _ r3 h3
            rw [hn2] at h3
            obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
            simp only at hd3 hle3 hf3
            split at h
            · contradiction
            · rename_i _ r4 h4
              obtain ⟨hd4, hle4, hf4⟩ := Vlq.decodeUInt32_form _ _ _ h4
              rw [hd3] at hf4
              split at h
              · contradiction
              · rename_i _ r5 h5
                obtain ⟨hd5, hle5, hf5⟩ := Vlq.decodeUInt32_form _ _ _ h5
                rw [hd4, hd3] at hf5
                rcases ite_eq_cases h with ⟨h0, h⟩ | ⟨h0, h⟩
                · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨by rw [hd5, hd4, hd3], by omega, _, _, _, ByteArray.empty, ?_, hf3, hf4,
                    hf5, fun _ => ⟨rfl, rfl⟩, fun hne => absurd h0 hne⟩
                  rw [ByteArray.append_empty, hx1, hx2,
                    ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                    ByteArray.extract_append_extract_of_le _ (by omega) hle3,
                    ByteArray.extract_append_extract_of_le _ (by omega) hle4,
                    ByteArray.extract_append_extract_of_le _ (by omega) hle5]
                · split at h
                  · contradiction
                  · rename_i _ r6 h6
                    obtain ⟨hd6, hle6, hf6⟩ := Vlq.decodeUInt32_form _ _ _ h6
                    rw [hd5, hd4, hd3] at hf6
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    refine ⟨by rw [hd6, hd5, hd4, hd3], by omega, _, _, _, _, ?_, hf3, hf4, hf5,
                      fun h0' => absurd h0' h0, fun _ => hf6⟩
                    rw [hx1, hx2,
                      ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                      ByteArray.extract_append_extract_of_le _ (by omega) hle3,
                      ByteArray.extract_append_extract_of_le _ (by omega) hle4,
                      ByteArray.extract_append_extract_of_le _ (by omega) hle5,
                      ByteArray.extract_append_extract_of_le _ (by omega) hle6]
      · rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
        · -- A2: object end
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by rw [hn1], by rw [hn1]; dsimp only; omega, ?_⟩
          show _ = bytes #[0xa2]
          rw [hn1, ← htag, hx1]
        · rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
          · -- A3: attribute
            rw [htag] at hx1
            split at h
            · contradiction
            · rename_i _ r2 h2
              rw [hn1] at h2
              obtain ⟨hd2, hle2, hf2⟩ := Vlq.decodeUInt32_form _ _ _ h2
              simp only at hd2 hle2 hf2
              split at h
              · contradiction
              · rename_i _ r3 h3
                obtain ⟨hd3, hle3, hf3⟩ := decodeSlot_canonical _ _ _ h3
                rw [hd2] at hf3
                split at h
                · rename_i structId hslot
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [hslot] at hf3
                  simp only [SlotForm] at hf3
                  refine ⟨by rw [hd3, hd2], by omega, _, ?_, hf2⟩
                  rw [hx1, ← hf3,
                    ByteArray.extract_append_extract_of_le _ (by omega) hle2,
                    ByteArray.extract_append_extract_of_le _ (by omega) hle3]
                · rename_i value hslot
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [hslot] at hf3
                  simp only [SlotForm] at hf3
                  refine ⟨by rw [hd3, hd2], by omega, _, _, ?_, hf2, hf3⟩
                  rw [hx1, ByteArray.extract_append_extract_of_le _ (by omega) hle2,
                    ByteArray.extract_append_extract_of_le _ (by omega) hle3]
          · rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
            · -- A4: relation
              rw [htag] at hx1
              split at h
              · contradiction
              · rename_i _ r2 h2
                rw [hn1] at h2
                obtain ⟨hd2, hle2, hf2⟩ := Vlq.decodeUInt32_form _ _ _ h2
                simp only at hd2 hle2 hf2
                split at h
                · contradiction
                · rename_i _ r3 h3
                  obtain ⟨-, hx3, hn3⟩ := readUInt32BE_value _ _ _ h3
                  rw [hd2] at hx3
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨by rw [hn3]; exact hd2, by rw [hn3]; dsimp only; omega, _, ?_, hf2⟩
                  rw [hn3, hx1, hx3]
                  dsimp only
                  rw [ByteArray.extract_append_extract_of_le _ (by omega) hle2,
                    ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
            · rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
              · -- AB: vartype list
                rw [htag] at hx1
                split at h
                · contradiction
                · rename_i _ r2 h2
                  rw [hn1] at h2
                  obtain ⟨hd2, hle2, hx2, hf2⟩ := decodeVartypeList_canonical _ _ _ h2
                  simp only at hd2 hle2 hx2
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨hd2, by omega, ?_, hf2⟩
                  rw [hx1, ← hx2, ByteArray.extract_append_extract_of_le _ (by omega) hle2]
              · rcases ite_eq_cases h with ⟨htag, h⟩ | ⟨-, h⟩
                · -- AC: varname list
                  rw [htag] at hx1
                  split at h
                  · contradiction
                  · rename_i _ r2 h2
                    rw [hn1] at h2
                    obtain ⟨hd2, hle2, hx2, hf2⟩ := decodeVarnameList_canonical _ _ _ h2
                    simp only at hd2 hle2 hx2
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    refine ⟨hd2, by omega, ?_, hf2⟩
                    rw [hx1, ← hx2, ByteArray.extract_append_extract_of_le _ (by omega) hle2]
                · simp [throw, throwThe, MonadExceptOf.throw] at h
  | struct =>
    simp only [decodeItem, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
      rcases ite_eq_cases h with ⟨hfirst, h⟩ | ⟨hfirst, h⟩
      · -- the struct terminator
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by rw [hn1], by rw [hn1]; dsimp only; omega, ?_⟩
        show _ = bytes #[0x00]
        rw [hn1, ← hfirst, hx1]
      · -- a member: the key is read from the first byte on
        split at h
        · contradiction
        · rename_i _ r2 h2
          obtain ⟨hd2, hle2, hf2⟩ := Vlq.decodeUInt32_form _ _ _ h2
          rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hkey, h⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · contradiction
            · rename_i _ r3 h3
              obtain ⟨hd3, hle3, hf3⟩ := decodeSlot_canonical _ _ _ h3
              rw [hd2] at hf3
              split at h
              · rename_i structId hslot
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [hslot] at hf3
                simp only [SlotForm] at hf3
                refine ⟨by rw [hd3, hd2], by omega, _, ?_, hf2, hkey⟩
                rw [← hf3, ByteArray.extract_append_extract_of_le _ hle2 hle3]
              · rename_i value hslot
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [hslot] at hf3
                simp only [SlotForm] at hf3
                refine ⟨by rw [hd3, hd2], by omega, _, _, ?_, hf2, hkey, hf3⟩
                rw [ByteArray.extract_append_extract_of_le _ hle2 hle3]

/-- Canonical form of the item sequence: the items close the given stack (each one is
    allowed where it stands, and the last one closes the outermost frame), and the
    bytes are their accepted forms back to back. -/
theorem decodeItems_canonical (fuel : Nat) (stack : List Frame) (cursor next : Cursor)
    (items : List Item) (h : decodeItems fuel stack cursor = .ok (items, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧ Closes stack items ∧
      ItemsForm items (cursor.data.extract cursor.offset next.offset) := by
  induction fuel generalizing stack cursor items next with
  | zero => simp [decodeItems] at h
  | succ fuel ih =>
    simp only [decodeItems, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨hd1, hle1, hf1⟩ := decodeItem_canonical _ _ _ _ h1
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hstep
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hd1, hle1, by simp [Closes, hstep], _, ByteArray.empty, by simp, hf1,
          by simp [ItemsForm]⟩
      · rename_i nextStack hne hstep
        split at h
        · contradiction
        · rename_i _ r2 h2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd2, hle2, hc2, hf2⟩ := ih _ _ _ _ h2
          rw [hd1] at hf2
          refine ⟨by rw [hd2, hd1], by omega, ?_, _, _,
            (ByteArray.extract_append_extract_of_le _ hle1 hle2).symm, hf1, hf2⟩
          cases nextStack with
          | nil => exact (hne rfl).elim
          | cons frame rest => simp [Closes, hstep, hc2]

/-- Canonical form of an object tree: an accepted tree is a well-nested item sequence
    that closes the outermost object, and its bytes are the items' accepted forms. -/
theorem decodeTree_canonical (cursor next : Cursor) (items : List Item)
    (h : decodeTree cursor = .ok (items, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧ Closes [] items ∧
      ItemsForm items (cursor.data.extract cursor.offset next.offset) :=
  decodeItems_canonical _ _ _ _ _ h

/-! ### The encoders' bytes are accepted forms -/

theorem Value.form_encode (value : Value) (hfit : value.Fits) : value.Form value.encode := by
  cases value with
  | scalar value =>
    exact ⟨0x00, value.encodeBody, .inl rfl, by simp [Value.encode, PValue.encode, bytes_pair],
      PValue.bodyForm_encodeBody value hfit⟩
  | array datatype elements =>
    obtain ⟨hsize, hmod, hcount⟩ := hfit
    exact ⟨0x10, Vlq.encodeUInt32 (UInt32.ofNat (elements.size / arrayElementSize datatype)),
      .inl rfl, by simp [Value.encode], hsize, hmod, Vlq.uint32Form_encode _, hcount⟩
  | blobArray values =>
    obtain ⟨hcount, hvalues⟩ := hfit
    refine ⟨0x10, Vlq.encodeUInt32 (UInt32.ofNat values.length), encodeBodies values, .inl rfl,
      by simp [Value.encode], Vlq.uint32Form_encode _, hcount, ?_⟩
    clear hcount
    induction values with
    | nil => rfl
    | cons value rest ih =>
      obtain ⟨hblob, hlen⟩ := hvalues value (by simp)
      exact ⟨_, _, rfl, hblob, PValue.bodyForm_encodeBody value hlen,
        ih (fun v hv => hvalues v (by simp [hv]))⟩
  | sparse datatype entries =>
    obtain ⟨htype, hentries, -⟩ := hfit
    refine ⟨encodeSparseEntries entries, by simp [Value.encode], htype, ?_⟩
    induction entries with
    | nil => exact Vlq.uint32Form_encode 0
    | cons entry rest ih =>
      obtain ⟨key, value⟩ := entry
      obtain ⟨hkey, hdt, hlen⟩ := hentries (key, value) (by simp)
      exact ⟨_, _, _, by simp [encodeSparseEntries, ByteArray.append_assoc],
        Vlq.uint32Form_encode key, hkey, hdt, PValue.bodyForm_encodeBody value hlen,
        ih (fun e he => hentries e (by simp [he]))⟩

theorem Item.form_encode (item : Item) (hfit : item.Fits) : item.Form item.encode := by
  rcases item with ⟨relationId, classId, classFlags, attributeId, attributeFlags⟩ | _ | ⟨id, value⟩ |
      ⟨id, structId⟩ | ⟨id, target⟩ | list | list | ⟨key, value⟩ | ⟨key, structId⟩ | _
  · by_cases h0 : attributeId = 0
    · exact ⟨_, _, _, ByteArray.empty, by simp [Item.encode, attributeFlagsBytes, h0],
        Vlq.uint32Form_encode _, Vlq.uint32Form_encode _, Vlq.uint32Form_encode _,
        fun h => ⟨hfit h, rfl⟩, fun hne => absurd h0 hne⟩
    · exact ⟨_, _, _, _, by simp [Item.encode, attributeFlagsBytes, h0],
        Vlq.uint32Form_encode _, Vlq.uint32Form_encode _, Vlq.uint32Form_encode _,
        fun h => absurd h h0, fun _ => Vlq.uint32Form_encode _⟩
  · rfl
  · exact ⟨_, _, rfl, Vlq.uint32Form_encode _, Value.form_encode value hfit⟩
  · exact ⟨_, rfl, Vlq.uint32Form_encode _⟩
  · exact ⟨_, rfl, Vlq.uint32Form_encode _⟩
  · exact ⟨rfl, hfit⟩
  · exact ⟨rfl, hfit⟩
  · exact ⟨_, _, rfl, Vlq.uint32Form_encode _, hfit.1, Value.form_encode value hfit.2⟩
  · exact ⟨_, rfl, Vlq.uint32Form_encode _, hfit.1⟩
  · rfl

theorem itemsForm_encodeItems (items : List Item) (hfits : ∀ item ∈ items, item.Fits) :
    ItemsForm items (encodeItems items) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    exact ⟨item.encode, encodeItems rest, rfl, Item.form_encode item (hfits item (by simp)),
      ih (fun other hother => hfits other (by simp [hother]))⟩

end LeanS7CommPlus
