import LeanS7CommPlus.Session

/-!
# Snapshots of a data block's values, and its start values

What s7commplus's `snapshot` module reads and writes: TIA Portal's "Snapshot of the actual
values" and "Load snapshots as actual values" move all values of a data block at once. The PLC
keeps them in up to three parts, each one BLOB below the block's actual values (2550): part 3
has the values with a fixed place, part 4 the retentive ones and part 5 the other ones of a
block with optimized access. `[2550, 1]` is the RID of the block's type info and `[2550, 6]` a
number TIA compares before it loads a snapshot. The start values are below 2548.

TIA writes False to variable 1845 of its own session before the parts and Null after them; a
CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6 accept that in a session with role 1,
and a CPU 1211C FW V4.7 refuses it.

Controller evidence: a TIA Portal V21 capture of a CPU 1512SP F-1 PN FW V1.8.4, and reads and
loads of the three CPUs above.
-/

namespace LeanS7CommPlus
namespace Snapshot

open LeanS7

/-- The three parts of a data block's values, in the order TIA reads and writes them. -/
inductive Part where
  | classic
  | retain
  | volatile
  deriving BEq, DecidableEq, Repr

def Part.id : Part → UInt32
  | .classic => 3
  | .retain => 4
  | .volatile => 5

def Part.name : Part → String
  | .classic => "classic"
  | .retain => "retain"
  | .volatile => "volatile"

def parts : List Part := [.classic, .retain, .volatile]

def actualValues : UInt32 := 2550
def startValues : UInt32 := 2548
def typeInfoId : UInt32 := 1
def layoutStampId : UInt32 := 6
def sizeId : UInt32 := 0xFFFFFFF9
def sessionToken : UInt32 := 1845

/-- All values of a data block at one moment. -/
structure DataBlock where
  number : UInt16
  typeInfoRid : UInt32
  layoutStamp : UInt64
  classic : ByteArray
  retain : ByteArray
  volatile : ByteArray
  deriving BEq

def DataBlock.part (block : DataBlock) : Part → ByteArray
  | .classic => block.classic
  | .retain => block.retain
  | .volatile => block.volatile

def blockRid (number : UInt16) : UInt32 := 0x8A0E0000 + number.toUInt32

/-! ## Requests -/

def readTypeInfo (number : UInt16) : Request := .readPath (blockRid number) [actualValues, typeInfoId]
def readLayoutStamp (number : UInt16) : Request := .readPath (blockRid number) [actualValues, layoutStampId]
/-- `values` are the actual or the start values. -/
def readPart (number : UInt16) (values : UInt32) (part : Part) : Request := .readPath (blockRid number) [values, part.id]
def readPartSize (number : UInt16) (part : Part) : Request :=
  .readPath (blockRid number) [actualValues, part.id, sizeId]
def writePart (block : DataBlock) (part : Part) : Request :=
  .writePath (blockRid block.number) [actualValues, part.id] (PValue.blob 0 (block.part part)).encode
/-- The writes to the session's own variable before and after the parts are written. -/
def beginLoad (session : UInt32) : Request := .setVariableOf session sessionToken (PValue.bool 0).encode
def endLoad (session : UInt32) : Request := .setVariableOf session sessionToken PValue.null.encode

/-! ## Replies -/

/-- The value of a GetVarSubstreamed reply: the return value, a zero byte and one value. -/
def encodeValueReply (value : PValue) : ByteArray := Vlq.encodeUInt64 0 ++ (bytes #[0x00] ++ value.encode)

def decodeValueReply (payload : ByteArray) : Except DecodeError PValue := do
  let (returnValue, cursor) ← Vlq.decodeUInt64 { data := payload }
  if returnValue ≠ 0 then throw (.remoteFailure 0 s!"the read failed with return value {showCode returnValue}")
  let (zero, cursor) ← cursor.readUInt8
  if zero ≠ 0 then throw (.invalidField cursor.offset "a zero byte before the value")
  let (value, _) ← decodePValue cursor
  pure value

def typeInfoOf (payload : ByteArray) : Except String UInt32 :=
  match decodeValueReply payload with
  | .ok (.rid id) => .ok id
  | .ok _ => .error "the type info of the data block is no RID"
  | .error error => .error s!"read of the type info: {reprStr error}"

def layoutStampOf (payload : ByteArray) : Except String UInt64 :=
  match decodeValueReply payload with
  | .ok (.ulint stamp) => .ok stamp
  | .ok _ => .error "the layout stamp of the data block is no ULInt"
  | .error error => .error s!"read of the layout stamp: {reprStr error}"

def partOf (payload : ByteArray) : Except String ByteArray :=
  match decodeValueReply payload with
  | .ok value => match blobData value with
    | some data => .ok data
    | none => .error "the values of the data block are no BLOB"
  | .error error => .error s!"read of the values: {reprStr error}"

def partSizeOf (payload : ByteArray) : Except String Nat :=
  match decodeValueReply payload with
  | .ok (.udint size) => .ok size.toNat
  | .ok _ => .error "the size of the values is no UDInt"
  | .error error => .error s!"read of the size of the values: {reprStr error}"

/-- Whether a block with this type info, stamp and sizes still has the layout of a snapshot;
    its values may be written only then. -/
def sameLayout (block : DataBlock) (typeInfoRid : UInt32) (layoutStamp : UInt64) (sizes : List Nat) : Bool :=
  typeInfoRid == block.typeInfoRid && layoutStamp == block.layoutStamp &&
    sizes == parts.map fun part => (block.part part).size

/-- The first part whose write is over `limit` bytes with the frame's `overhead`; 0 is no limit. -/
def tooLarge (block : DataBlock) (limit overhead : Nat) : Option Part :=
  if limit = 0 then none
  else parts.find? fun part =>
    limit < (pathWritePayload (blockRid block.number) [actualValues, part.id]
      (PValue.blob 0 (block.part part)).encode).size + overhead

/-- The reads that tell whether a block still has the layout of a snapshot. -/
def layoutRequests (number : UInt16) : List Request :=
  readTypeInfo number :: readLayoutStamp number :: parts.map (readPartSize number)

/-- Whether the replies to `layoutRequests` let the snapshot be loaded. -/
def mayLoad (block : DataBlock) (bodies : List ByteArray) : Except String Unit := do
  match bodies with
  | typeInfo :: stamp :: sizes =>
    if sameLayout block (← typeInfoOf typeInfo) (← layoutStampOf stamp) (← sizes.mapM partSizeOf) then .ok ()
    else .error s!"DB{block.number} in the PLC no longer has the layout of the snapshot; nothing was written"
  | _ => .error "no layout"

/-! ## Theorems -/

theorem decodeValueReply_encode (value : PValue) (h : value.LengthsFit) :
    decodeValueReply (encodeValueReply value) = .ok value := by
  have r1 := Vlq.decodeUInt64_encodeUInt64 0 ByteArray.empty (bytes #[0x00] ++ value.encode)
  have r2 : Cursor.readUInt8
      { data := Vlq.encodeUInt64 0 ++ (bytes #[0x00] ++ value.encode), offset := (Vlq.encodeUInt64 0).size } =
      .ok (0, { data := Vlq.encodeUInt64 0 ++ (bytes #[0x00] ++ value.encode), offset := (Vlq.encodeUInt64 0).size + 1 }) := by
    have := Cursor.readUInt8_append_byte (Vlq.encodeUInt64 0) value.encode 0
    exact this
  have r3 := decodePValue_encode value h (Vlq.encodeUInt64 0 ++ bytes #[0x00]) ByteArray.empty
  have hsize : (Vlq.encodeUInt64 0 ++ bytes #[0x00]).size = (Vlq.encodeUInt64 0).size + 1 := by
    rw [ByteArray.size_append]; rfl
  simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at r1
  simp only [ByteArray.append_empty, ByteArray.append_assoc, hsize] at r3
  unfold decodeValueReply encodeValueReply
  simp only [bind, Except.bind, pure, Except.pure]
  rw [r1]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [r2]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [r3]

/-- A snapshot is loaded only into a block whose parts have the sizes of the snapshot's. -/
theorem sameLayout_sizes {block : DataBlock} {typeInfoRid : UInt32} {layoutStamp : UInt64} {sizes : List Nat}
    (h : sameLayout block typeInfoRid layoutStamp sizes = true) :
    typeInfoRid = block.typeInfoRid ∧ layoutStamp = block.layoutStamp ∧
      sizes = [block.classic.size, block.retain.size, block.volatile.size] := by
  simp only [sameLayout, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Values are written only after the PLC said that the block has the snapshot's type info,
    stamp and sizes. -/
theorem mayLoad_ok {block : DataBlock} {bodies : List ByteArray} (h : mayLoad block bodies = .ok ()) :
    ∃ typeInfo stamp sizes, bodies = typeInfo :: stamp :: sizes ∧
      typeInfoOf typeInfo = .ok block.typeInfoRid ∧ layoutStampOf stamp = .ok block.layoutStamp ∧
      sizes.mapM partSizeOf = .ok [block.classic.size, block.retain.size, block.volatile.size] := by
  unfold mayLoad at h
  split at h
  · rename_i typeInfo stamp sizes
    simp only [bind, Except.bind] at h
    cases h₁ : typeInfoOf typeInfo with
    | error e => simp [h₁] at h
    | ok a =>
      cases h₂ : layoutStampOf stamp with
      | error e => simp [h₁, h₂] at h
      | ok b =>
        cases h₃ : sizes.mapM partSizeOf with
        | error e => simp [h₁, h₂, h₃] at h
        | ok c =>
          simp only [h₁, h₂, h₃] at h
          split at h
          · rename_i hsame
            obtain ⟨rfl, rfl, rfl⟩ := sameLayout_sizes hsame
            exact ⟨typeInfo, stamp, sizes, rfl, h₁, h₂, h₃⟩
          · cases h
  · cases h

end Snapshot
end LeanS7CommPlus
