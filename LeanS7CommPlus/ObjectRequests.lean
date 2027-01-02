import LeanS7CommPlus.Access

/-!
# Reading and writing below an object

Three request payloads of s7commplus that name an object of the PLC and something in it:

- `variablesPayload` reads several variables of one object with one GetMultiVariables, as
  TIA Portal reads the cycle time and the memory usage (`cpu_usage.variables_read_payload`);
- `pathPayload` reads what a path of ids names with a GetVarSubStreamed, and `pathWritePayload`
  writes it with a SetVarSubStreamed, as TIA reads and writes all values of a data block
  (`_handshake._build_get_var_substreamed_payload`, `_build_set_var_substreamed_payload`).

The layouts are controller evidence: TIA Portal V21 captures of a CPU 1512SP F-1 PN FW V1.8.4
and a CPU 1215C FW V4.0. `decodeVariables_encode` and `decodePath_encode` say that what a
payload names reads back from it.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## Several variables of one object -/

def variablesHead (objectId : UInt32) (variables : List UInt32) : ByteArray :=
  uint32BE objectId ++ Vlq.encodeUInt32 (UInt32.ofNat variables.length) ++
    Vlq.encodeUInt32 (UInt32.ofNat variables.length) ++ encodeVlqList variables

def variablesPayload (objectId : UInt32) (variables : List UInt32) (form : QualifierForm) : ByteArray :=
  variablesHead objectId variables ++ encodeObjectQualifier form 0 ++ uint32BE 0

/-- The object and the variables a payload names. -/
def decodeVariables (cursor : Cursor) : Except DecodeError ((UInt32 × List UInt32) × Cursor) := do
  let (objectId, cursor) ← cursor.readUInt32BE
  let (count, cursor) ← Vlq.decodeUInt32 cursor
  let (fields, cursor) ← Vlq.decodeUInt32 cursor
  if fields ≠ count then throw (.invalidField cursor.offset "variables count twice")
  let (variables, cursor) ← decodeVlqList count.toNat cursor
  pure ((objectId, variables), cursor)

/-! ## A path of ids below an object -/

/-- The object, then the path as a UDInt array with flags `0x20`. -/
def pathHead (objectId : UInt32) (path : List UInt32) : ByteArray :=
  uint32BE objectId ++ uint16BE 0x2004 ++ Vlq.encodeUInt32 (UInt32.ofNat path.length) ++ encodeVlqList path

def pathPayload (objectId : UInt32) (path : List UInt32) : ByteArray :=
  pathHead objectId path ++ encodeObjectQualifier .vlq 0 ++ uint16BE 1 ++ uint32BE 0

/-- `value` is the encoded value to write. -/
def pathWritePayload (objectId : UInt32) (path : List UInt32) (value : ByteArray) : ByteArray :=
  pathHead objectId path ++ encodeObjectQualifier .vlq 0 ++ uint16BE 1 ++ value ++ uint32BE 0

/-- The object and the path a payload names. -/
def decodePath (cursor : Cursor) : Except DecodeError ((UInt32 × List UInt32) × Cursor) := do
  let (objectId, cursor) ← cursor.readUInt32BE
  let (header, cursor) ← cursor.readUInt16BE
  if header ≠ 0x2004 then throw (.invalidField cursor.offset "a path is a UDInt array")
  let (count, cursor) ← Vlq.decodeUInt32 cursor
  let (path, cursor) ← decodeVlqList count.toNat cursor
  pure ((objectId, path), cursor)

/-! ## Round trips -/

/-- The object and variables of a payload read back, whatever follows them. -/
theorem decodeVariables_encode (objectId : UInt32) (variables : List UInt32) (hfit : variables.length < 2 ^ 32)
    (pre suffix : ByteArray) :
    decodeVariables { data := pre ++ (variablesHead objectId variables ++ suffix), offset := pre.size } =
      .ok ((objectId, variables),
        { data := pre ++ (variablesHead objectId variables ++ suffix),
          offset := pre.size + (variablesHead objectId variables).size }) := by
  have hcount : (UInt32.ofNat variables.length).toNat = variables.length := by
    rw [UInt32.toNat_ofNat']; omega
  let count := Vlq.encodeUInt32 (UInt32.ofNat variables.length)
  have r1 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat variables.length) (pre ++ uint32BE objectId)
    (count ++ (encodeVlqList variables ++ suffix))
  have r2 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat variables.length) (pre ++ uint32BE objectId ++ count)
    (encodeVlqList variables ++ suffix)
  have r3 := decodeVlqList_encode variables (pre ++ uint32BE objectId ++ count ++ count) suffix
  simp only [ByteArray.size_append, uint32BE_size, count] at r1 r2 r3
  simp only [ByteArray.append_assoc] at r1 r2 r3
  simp only [variablesHead, ByteArray.append_assoc]
  unfold decodeVariables
  rw [Cursor.readUInt32BE_append_uint32BE]
  simp only [bind, Except.bind]
  rw [r1]
  simp only
  rw [r2]
  simp only [ne_eq, not_true_eq_false, ite_false, hcount]
  rw [r3]
  simp only [pure, Except.pure, ByteArray.size_append, uint32BE_size, Nat.add_assoc]

/-- The object and path of a payload read back, whatever follows them. -/
theorem decodePath_encode (objectId : UInt32) (path : List UInt32) (hfit : path.length < 2 ^ 32)
    (pre suffix : ByteArray) :
    decodePath { data := pre ++ (pathHead objectId path ++ suffix), offset := pre.size } =
      .ok ((objectId, path),
        { data := pre ++ (pathHead objectId path ++ suffix),
          offset := pre.size + (pathHead objectId path).size }) := by
  have hcount : (UInt32.ofNat path.length).toNat = path.length := by
    rw [UInt32.toNat_ofNat']; omega
  let count := Vlq.encodeUInt32 (UInt32.ofNat path.length)
  have r1 := Cursor.readUInt16BE_append_uint16BE (pre ++ uint32BE objectId)
    (count ++ (encodeVlqList path ++ suffix)) 0x2004
  have r2 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat path.length) (pre ++ uint32BE objectId ++ uint16BE 0x2004)
    (encodeVlqList path ++ suffix)
  have r3 := decodeVlqList_encode path (pre ++ uint32BE objectId ++ uint16BE 0x2004 ++ count) suffix
  simp only [ByteArray.size_append, uint32BE_size, uint16BE_size, count] at r1 r2 r3
  simp only [ByteArray.append_assoc] at r1 r2 r3
  simp only [pathHead, ByteArray.append_assoc]
  unfold decodePath
  rw [Cursor.readUInt32BE_append_uint32BE]
  simp only [bind, Except.bind]
  rw [r1]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [r2]
  simp only [hcount]
  rw [r3]
  simp only [pure, Except.pure, ByteArray.size_append, uint32BE_size, uint16BE_size, Nat.add_assoc]

end LeanS7CommPlus
