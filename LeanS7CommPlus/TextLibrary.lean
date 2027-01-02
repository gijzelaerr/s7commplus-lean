import LeanS7CommPlus.Alarms
import LeanS7CommPlus.AlarmText
import LeanS7CommPlus.BlockProperties

/-!
# Text lists, project languages and configured alarm texts

What s7commplus's `text_library` module reads with one EXPLORE each: the languages of the
project (the text container 0x72), the text lists of one language (`0x8A370000 + LCID`), its
alarm texts (`0x8A360000 + LCID`) and the names of the system diagnostics lists
(`0x8A7E0000`).

A text library holds index tables and one BLOB of texts, all little-endian. A table starts
with the version 2, a zero, the size of its keys in bits and its own size (UInt32 each); the
texts start with the version 2 and their size. An index is a count (UInt32) and that many
records of a key and an offset (UInt32). The first table is one index, right after its header:

- text lists: list number (2 bytes) → the list's index in the second table, value (2 bytes) →
  the offset of its text;
- alarm texts: the block's relation id (4 bytes) → second table, alarm number (2 bytes) →
  third table, kind of text (1 byte) → the offset of its text.

A text is its size in bytes (UInt16) and UTF-8. The layouts are controller evidence: read-only
EXPLOREs of a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6.

As in s7commplus, the indexes read from a table may not hold more bytes together than the
table has (`index`): a reply cannot make them overlap to ask for more work than its size.
`textAt_encode` and `textAt_canonical` say that a text reads back wherever it is stored and
that whatever is read is a stored text; `index_encode` and `index_canonical` say the same of an
index, and that the indexes read one after the other take no more bytes than were left.
-/

namespace LeanS7CommPlus
namespace TextLibrary

open LeanS7

/-! ## Numbers -/

/-- A little-endian number from its bytes. -/
def natLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * natLE rest

/-- The `width` low bytes of a number, the lowest first. -/
def encodeLE : Nat → Nat → List UInt8
  | 0, _ => []
  | width + 1, n => UInt8.ofNat n :: encodeLE width (n / 256)

/-- The bytes at an offset, or `none` when the data ends before them. -/
def slice (data : ByteArray) (offset width : Nat) : Option (List UInt8) :=
  if offset + width ≤ data.size then some (data.extract offset (offset + width)).toList else none

def numberAt (data : ByteArray) (offset width : Nat) : Option Nat := (slice data offset width).map natLE

theorem encodeLE_length (width n : Nat) : (encodeLE width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [encodeLE, ih]

theorem natLE_encodeLE (width n : Nat) (h : n < 256 ^ width) : natLE (encodeLE width n) = n := by
  induction width generalizing n with
  | zero => simp only [Nat.pow_zero] at h; simp [encodeLE, natLE]; omega
  | succ width ih =>
    have : n / 256 < 256 ^ width := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    simp only [encodeLE, natLE, ih _ this, UInt8.toNat_ofNat']
    omega

theorem encodeLE_natLE (bytes : List UInt8) : encodeLE bytes.length (natLE bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    have hb := b.toNat_lt
    have hd : (b.toNat + 256 * natLE rest) / 256 = natLE rest := by omega
    simp only [List.length_cons, natLE, encodeLE, hd, ih, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    omega

theorem extract_mid (pre mid suffix : ByteArray) :
    (pre ++ mid ++ suffix).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_extract, ByteArray.data_append, ByteArray.data_append, Array.toList_extract,
    Array.toList_append, Array.toList_append, List.append_assoc]
  rw [List.extract_eq_take_drop, show pre.size = pre.data.toList.length from rfl, List.drop_left,
    Nat.add_sub_cancel_left, show mid.size = mid.data.toList.length from rfl, List.take_left]

/-- Bytes between others are read at their offset. -/
theorem slice_mid (pre mid suffix : ByteArray) :
    slice (pre ++ mid ++ suffix) pre.size mid.size = some mid.toList := by
  have he : (pre ++ mid ++ suffix).extract pre.size (pre.size + mid.size) = mid := by
    exact extract_mid pre mid suffix
  rw [slice, he, ite_eq_left]
  simp only [ByteArray.size_append]
  omega

/-- What is read at an offset are the bytes there. -/
theorem slice_bytes {data : ByteArray} {offset width : Nat} {bytes : List UInt8}
    (h : slice data offset width = some bytes) :
    offset + width ≤ data.size ∧ (data.extract offset (offset + width)).toList = bytes ∧ bytes.length = width := by
  unfold slice at h
  split at h
  · rename_i hfit
    simp only [Option.some.injEq] at h
    refine ⟨hfit, h, ?_⟩
    rw [← h, byteArray_toList_data, Array.length_toList]
    change (data.extract offset (offset + width)).size = width
    rw [ByteArray.size_extract]
    omega
  · cases h

/-- Two slices next to each other are one. -/
theorem slice_append {data : ByteArray} {offset a b : Nat} {x y : List UInt8}
    (hx : slice data offset a = some x) (hy : slice data (offset + a) b = some y) :
    slice data offset (a + b) = some (x ++ y) := by
  obtain ⟨_, hx', _⟩ := slice_bytes hx
  obtain ⟨hfit, hy', _⟩ := slice_bytes hy
  rw [slice, ite_eq_left (by omega), ← hx', ← hy']
  simp only [byteArray_toList_data, ← Array.toList_append, Option.some.injEq]
  congr 1
  simp only [ByteArray.data_extract]
  rw [Array.extract_append_extract]
  congr 1 <;> omega

theorem numberAt_mid (pre suffix : ByteArray) (width n : Nat) (h : n < 256 ^ width) :
    numberAt (pre ++ ⟨(encodeLE width n).toArray⟩ ++ suffix) pre.size width = some n := by
  have hs := slice_mid pre ⟨(encodeLE width n).toArray⟩ suffix
  have hw : (ByteArray.mk (encodeLE width n).toArray).size = width := by simp [ByteArray.size, encodeLE_length]
  rw [hw] at hs
  simp [numberAt, hs, byteArray_toList_data, natLE_encodeLE width n h]

theorem numberAt_slice {data : ByteArray} {offset width n : Nat} (h : numberAt data offset width = some n) :
    slice data offset width = some (encodeLE width n) := by
  unfold numberAt at h
  cases hs : slice data offset width with
  | none => rw [hs] at h; cases h
  | some bytes =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have := encodeLE_natLE bytes
    rw [(slice_bytes hs).2.2, h] at this
    rw [this]

/-! ## Texts -/

/-- A text as a library stores it: its size (UInt16) and its bytes. -/
def encodeText (text : ByteArray) : ByteArray := ⟨(encodeLE 2 text.size).toArray⟩ ++ text

/-- The UTF-8 bytes of the text at an offset. -/
def textAt (texts : ByteArray) (offset : Nat) : Option ByteArray := do
  let size ← numberAt texts offset 2
  if offset + 2 + size ≤ texts.size then some (texts.extract (offset + 2) (offset + 2 + size)) else none

/-- A stored text reads back, whatever is stored around it. -/
theorem textAt_encode (pre text suffix : ByteArray) (h : text.size < 65536) :
    textAt (pre ++ encodeText text ++ suffix) pre.size = some text := by
  have hn := numberAt_mid pre (text ++ suffix) 2 text.size (by omega)
  have ha : pre ++ encodeText text ++ suffix =
      pre ++ ⟨(encodeLE 2 text.size).toArray⟩ ++ (text ++ suffix) := by
    simp [encodeText, ByteArray.append_assoc]
  have hw : (ByteArray.mk (encodeLE 2 text.size).toArray).size = 2 := by
    rw [ByteArray.size, List.size_toArray, encodeLE_length]
  have hp : (pre ++ ByteArray.mk (encodeLE 2 text.size).toArray).size = pre.size + 2 := by
    rw [ByteArray.size_append, hw]
  have he : (pre ++ ByteArray.mk (encodeLE 2 text.size).toArray ++ (text ++ suffix)).extract
      (pre.size + 2) (pre.size + 2 + text.size) = text := by
    rw [← hp, ← ByteArray.append_assoc]
    exact extract_mid _ text suffix
  rw [ha, textAt, hn]
  simp only [Option.bind_eq_bind, Option.bind_some, he]
  rw [ite_eq_left]
  simp only [ByteArray.size_append, hw]
  omega

/-- What is read is the text stored there. -/
theorem textAt_canonical {texts text : ByteArray} {offset : Nat} (h : textAt texts offset = some text) :
    slice texts offset (2 + text.size) = some (encodeText text).toList := by
  unfold textAt at h
  cases hn : numberAt texts offset 2 with
  | none => simp [hn] at h
  | some size =>
    simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hfit
      simp only [Option.some.injEq] at h
      have hsize : text.size = size := by rw [← h, ByteArray.size_extract]; omega
      have hb : slice texts (offset + 2) text.size = some text.toList := by
        rw [slice, hsize, ite_eq_left hfit, h]
      rw [slice_append (numberAt_slice hn) hb]
      simp [encodeText, byteArray_toList_data, hsize]
    · cases h

/-! ## Indexes -/

/-- The records of an index: keys of `width` bytes, each with an offset. -/
def encodeRecords (width : Nat) : List (Nat × Nat) → List UInt8
  | [] => []
  | (key, target) :: rest => encodeLE width key ++ encodeLE 4 target ++ encodeRecords width rest

def encodeIndex (width : Nat) (records : List (Nat × Nat)) : List UInt8 :=
  encodeLE 4 records.length ++ encodeRecords width records

def recordsAt (table : ByteArray) (width : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => some []
  | count + 1, offset => do
    let key ← numberAt table offset width
    let target ← numberAt table (offset + width) 4
    let rest ← recordsAt table width count (offset + (width + 4))
    some ((key, target) :: rest)

/-- The index at an offset and how many of the `left` bytes indexes may still take after it. -/
def index (table : ByteArray) (width offset left : Nat) : Option (List (Nat × Nat) × Nat) := do
  let count ← numberAt table offset 4
  let size := 4 + count * (width + 4)
  if offset + size ≤ table.size ∧ size ≤ left then
    (recordsAt table width count (offset + 4)).map (·, left - size)
  else none

theorem encodeRecords_length (width : Nat) (records : List (Nat × Nat)) :
    (encodeRecords width records).length = records.length * (width + 4) := by
  induction records with
  | nil => simp [encodeRecords]
  | cons r rest ih => simp [encodeRecords, encodeLE_length, ih, Nat.succ_mul]; omega

theorem recordsAt_encode (width : Nat) (records : List (Nat × Nat)) (pre suffix : ByteArray)
    (h : ∀ r ∈ records, r.1 < 256 ^ width ∧ r.2 < 256 ^ 4) :
    recordsAt (pre ++ ⟨(encodeRecords width records).toArray⟩ ++ suffix) width records.length pre.size =
      some records := by
  induction records generalizing pre with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨key, target⟩ := r
    have hr := h (key, target) (by simp)
    let k : ByteArray := ⟨(encodeLE width key).toArray⟩
    let t : ByteArray := ⟨(encodeLE 4 target).toArray⟩
    let e : ByteArray := ⟨(encodeRecords width rest).toArray⟩
    have hk : k.size = width := by simp [k, ByteArray.size, encodeLE_length]
    have ht : t.size = 4 := by simp [t, ByteArray.size, encodeLE_length]
    have hsplit : pre ++ ⟨(encodeRecords width ((key, target) :: rest)).toArray⟩ ++ suffix =
        pre ++ k ++ t ++ e ++ suffix := by
      apply ByteArray.ext
      simp [k, t, e, encodeRecords]
    have h₁ : numberAt (pre ++ k ++ t ++ e ++ suffix) pre.size width = some key := by
      have := numberAt_mid pre (t ++ e ++ suffix) width key hr.1
      simpa only [ByteArray.append_assoc] using this
    have h₂ : numberAt (pre ++ k ++ t ++ e ++ suffix) (pre.size + width) 4 = some target := by
      have := numberAt_mid (pre ++ k) (e ++ suffix) 4 target hr.2
      simpa only [ByteArray.append_assoc, ByteArray.size_append, hk] using this
    have h₃ := ih (pre ++ k ++ t) fun r hr => h r (by simp [hr])
    rw [show (pre ++ k ++ t).size = pre.size + (width + 4) by simp [ByteArray.size_append, hk, ht]; omega] at h₃
    rw [hsplit, List.length_cons, recordsAt, h₁, h₂]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [h₃]
    rfl

theorem recordsAt_canonical (table : ByteArray) (width count offset : Nat) (records : List (Nat × Nat))
    (hfit : offset ≤ table.size) (h : recordsAt table width count offset = some records) :
    records.length = count ∧
      slice table offset (count * (width + 4)) = some (encodeRecords width records) := by
  induction count generalizing offset records with
  | zero =>
    simp only [recordsAt, Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    simp [slice, hfit, encodeRecords, byteArray_toList_data]
  | succ count ih =>
    rw [recordsAt] at h
    cases hk : numberAt table offset width with
    | none => simp [hk] at h
    | some key =>
    cases ht : numberAt table (offset + width) 4 with
    | none => simp [hk, ht] at h
    | some target =>
    cases hr : recordsAt table width count (offset + (width + 4)) with
    | none => simp [hk, ht, hr] at h
    | some rest =>
      simp only [hk, ht, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      have h₁ := slice_append (numberAt_slice hk) (numberAt_slice ht)
      obtain ⟨hlen, h₂⟩ := ih (offset + (width + 4)) rest (by have := (slice_bytes h₁).1; omega) hr
      refine ⟨by simp [hlen], ?_⟩
      have := slice_append h₁ h₂
      rw [show (count + 1) * (width + 4) = width + 4 + count * (width + 4) by rw [Nat.succ_mul]; omega, this]
      rfl

/-- An index reads back wherever a table holds it, and takes its size from what is left. -/
theorem index_encode (width : Nat) (records : List (Nat × Nat)) (pre suffix : ByteArray) (left : Nat)
    (h : ∀ r ∈ records, r.1 < 256 ^ width ∧ r.2 < 256 ^ 4) (hcount : records.length < 256 ^ 4)
    (hleft : (encodeIndex width records).length ≤ left) :
    index (pre ++ ⟨(encodeIndex width records).toArray⟩ ++ suffix) width pre.size left =
      some (records, left - (encodeIndex width records).length) := by
  let c : ByteArray := ⟨(encodeLE 4 records.length).toArray⟩
  let e : ByteArray := ⟨(encodeRecords width records).toArray⟩
  have hc : c.size = 4 := by simp [c, ByteArray.size, encodeLE_length]
  have he : e.size = records.length * (width + 4) := by simp [e, ByteArray.size, encodeRecords_length]
  have hsplit : pre ++ ⟨(encodeIndex width records).toArray⟩ ++ suffix = pre ++ c ++ e ++ suffix := by
    apply ByteArray.ext
    simp [c, e, encodeIndex]
  have hlen : (encodeIndex width records).length = 4 + records.length * (width + 4) := by
    simp [encodeIndex, encodeLE_length, encodeRecords_length]
  have h₁ : numberAt (pre ++ c ++ e ++ suffix) pre.size 4 = some records.length := by
    have := numberAt_mid pre (e ++ suffix) 4 records.length hcount
    simpa only [ByteArray.append_assoc] using this
  have h₂ := recordsAt_encode width records (pre ++ c) suffix h
  rw [show (pre ++ c).size = pre.size + 4 by rw [ByteArray.size_append, hc]] at h₂
  rw [hsplit, index, h₁]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left, h₂, hlen]
  · rfl
  · rw [hlen] at hleft
    refine ⟨?_, hleft⟩
    simp only [ByteArray.size_append, hc, he]
    omega

/-- Whatever index is read is stored there, and its bytes were left: indexes that are read one
    after the other never hold more bytes than they may take together. -/
theorem index_canonical {table : ByteArray} {width offset left left' : Nat} {records : List (Nat × Nat)}
    (h : index table width offset left = some (records, left')) :
    slice table offset (encodeIndex width records).length = some (encodeIndex width records) ∧
      left' + (encodeIndex width records).length = left := by
  unfold index at h
  cases hn : numberAt table offset 4 with
  | none => simp [hn] at h
  | some count =>
    simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hfit
      cases hr : recordsAt table width count (offset + 4) with
      | none => simp [hr] at h
      | some found =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlen, hs⟩ := recordsAt_canonical table width count (offset + 4) found
          (by have := (slice_bytes (numberAt_slice hn)).1; exact this) hr
        have := slice_append (numberAt_slice hn) hs
        have hl : (encodeIndex width found).length = 4 + count * (width + 4) := by
          simp [encodeIndex, encodeLE_length, encodeRecords_length, hlen]
        rw [hl, this]
        refine ⟨by simp [encodeIndex, hlen], ?_⟩
        omega
    · cases h

/-! ## Libraries -/

def tableHeaderSize : Nat := 16

/-- The text container of a PLC and the attribute with the project languages. -/
def containerId : UInt32 := 0x72
def languagesAttribute : UInt32 := 2717
/-- The high halves of the RIDs of the languages' texts, text lists and alarm texts. -/
def languageTextsArea : UInt32 := 0x8A38
def textListsId (language : Nat) : UInt32 := 0x8A370000 + UInt32.ofNat language
def alarmTextsId (language : Nat) : UInt32 := 0x8A360000 + UInt32.ofNat language
def indexAttribute : UInt32 := 608
def textsAttribute : UInt32 := 609
/-- The system diagnostics container and the attribute with its list names. -/
def diagnosticsId : UInt32 := 0x8A7E0000
def listNamesAttribute : UInt32 := 3613

/-- The last attribute with this id, as Python's dict keeps it. -/
def lastAttribute (attributes : List (UInt32 × Value)) (id : UInt32) : Option Value :=
  attributeValue attributes.reverse id

def blobOf : Option Value → Option ByteArray
  | some (.scalar value) => blobData value
  | _ => none

/-- A table or the texts start with the version 2 and, at `sizeAt`, their size. -/
def headed (data : ByteArray) (sizeAt : Nat) : Bool :=
  numberAt data 0 4 == some 2 && numberAt data sizeAt 4 == some data.size

/-- The index tables and the texts of the library `relationId` in an EXPLORE reply. -/
def library (relationId : UInt32) (tables : Nat) (items : List Item) : Except String (List ByteArray × ByteArray) :=
  match objectAttributes relationId items with
  | none => .error s!"EXPLORE reply holds no object {relationId.toNat}"
  | some (_, attributes) =>
    let index := match lastAttribute attributes indexAttribute with
      | some (.blobArray values) => values.filterMap blobData
      | _ => []
    match blobOf (lastAttribute attributes textsAttribute) with
    | some texts =>
      if index.length = tables ∧ index.all (headed · 12) ∧ headed texts 4 then .ok (index, texts)
      else .error s!"text library {relationId.toNat} has no {tables} index tables and texts of version 2"
    | none => .error s!"text library {relationId.toNat} has no texts"

/-- One text list in one language, with the UTF-8 bytes of its texts. -/
structure TextList where
  number : Nat
  languageId : Nat
  texts : List (Nat × ByteArray)
  deriving BEq

def textsOf (texts : ByteArray) (records : List (Nat × Nat)) : Option (List (Nat × ByteArray)) :=
  records.mapM fun (key, offset) => (textAt texts offset).map (key, ·)

/-- The lists the records of the first table name, with what indexes may still take. -/
def listsOf (second texts : ByteArray) (language : Nat) : Nat → List (Nat × Nat) → Option (List TextList)
  | _, [] => some []
  | left, (number, offset) :: rest => do
    let (records, left) ← index second 2 offset left
    let found ← textsOf texts records
    let lists ← listsOf second texts language left rest
    some ({ number, languageId := language, texts := dictOf found } :: lists)

/-- The text lists of one language, from an EXPLORE reply of `textListsId` (s7commplus
    `parse_text_lists`). -/
def textLists (language : Nat) (items : List Item) : Except String (List TextList) := do
  match ← library (textListsId language) 2 items with
  | ([first, second], texts) =>
    let lists := do
      let (records, _) ← index first 2 tableHeaderSize first.size
      listsOf second texts language second.size records
    match lists with
    | some lists => .ok lists
    | none => .error "an index or text does not fit in the text library"
  | _ => .error "no two index tables"

/-- The id of the alarm `number` of a block, `Alarm.cpu_alarm_id`. -/
def cpuAlarmId (block number : Nat) : Nat := block * 2 ^ 32 + number * 2 ^ 16

/-- The texts of one alarm by kind: 0 is the info text, 1 the alarm text, 2 to 10 are the
    additional texts and other kinds no texts. -/
def alarmTextOf (texts third : ByteArray) (language offset left : Nat) : Option (AlarmTexts × Nat) := do
  let (records, left) ← index third 1 offset left
  let found ← textsOf texts (records.filter (·.1 ≤ 10))
  let kind (n : Nat) := ((found.reverse.find? (·.1 == n)).map (·.2)).getD ByteArray.empty
  some ({ languageId := language, infoText := kind 0, alarmText := kind 1,
          additionalTexts := (List.range 9).map fun n => kind (n + 2) }, left)

def alarmsOf (texts third : ByteArray) (language block : Nat) :
    Nat → List (Nat × Nat) → Option (List (Nat × AlarmTexts) × Nat)
  | left, [] => some ([], left)
  | left, (number, offset) :: rest => do
    let (alarm, left) ← alarmTextOf texts third language offset left
    let (alarms, left) ← alarmsOf texts third language block left rest
    some ((cpuAlarmId block number, alarm) :: alarms, left)

def blockAlarmsOf (second third texts : ByteArray) (language : Nat) :
    Nat → Nat → List (Nat × Nat) → Option (List (Nat × AlarmTexts))
  | _, _, [] => some []
  | left₂, left₃, (block, offset) :: rest => do
    let (records, left₂) ← index second 2 offset left₂
    let (alarms, left₃) ← alarmsOf texts third language block left₃ records
    let others ← blockAlarmsOf second third texts language left₂ left₃ rest
    some (alarms ++ others)

/-- The configured alarm texts of one language by alarm id, from an EXPLORE reply of
    `alarmTextsId` (s7commplus `parse_alarm_texts`). -/
def configuredAlarmTexts (language : Nat) (items : List Item) : Except String (List (Nat × AlarmTexts)) := do
  match ← library (alarmTextsId language) 3 items with
  | ([first, second, third], texts) =>
    let alarms := do
      let (records, _) ← index first 4 tableHeaderSize first.size
      blockAlarmsOf second third texts language second.size third.size records
    match alarms with
    | some alarms => .ok (dictOf alarms)
    | none => .error "an index or text does not fit in the alarm text library"
  | _ => .error "no three index tables"

/-! ## Languages -/

/-- The relation ids of the objects directly in the first object `relationId`. -/
def childIds (relationId : UInt32) : List Item → List UInt32
  | [] => []
  | .objectStart id .. :: rest => if id = relationId then go 0 rest else childIds relationId rest
  | _ :: rest => childIds relationId rest
where
  go : Nat → List Item → List UInt32
    | _, [] => []
    | 0, .objectEnd :: _ => []
    | depth + 1, .objectEnd :: rest => go depth rest
    | depth + 1, .structEnd :: rest => go depth rest
    | 0, .objectStart id .. :: rest => id :: go 1 rest
    | depth, .objectStart .. :: rest => go (depth + 1) rest
    | depth, .attributeStruct .. :: rest => go (depth + 1) rest
    | depth, .memberStruct .. :: rest => go (depth + 1) rest
    | depth, _ :: rest => go depth rest

/-- Big-endian UInt16s back to back. -/
def words : List UInt8 → List Nat
  | a :: b :: rest => (256 * a.toNat + b.toNat) :: words rest
  | _ => []

/-- The LCIDs of the project languages, from an EXPLORE reply of `containerId` (s7commplus
    `parse_languages`): those of the array, then those of the children; 0 is no language. -/
def languages (items : List Item) : Except String (List Nat) :=
  match objectAttributes containerId items with
  | none => .error s!"EXPLORE reply holds no object {containerId.toNat}"
  | some (_, attributes) => do
    let listed ← match lastAttribute attributes languagesAttribute with
      | none => .ok []
      | some (.array 3 elements) => .ok (words elements.toList)
      | some _ => .error "the project languages are not UInt values"
    let children := (childIds containerId items).filterMap fun (id : UInt32) =>
      if id >>> 16 = languageTextsArea then some (id &&& 0xFFFF).toNat else none
    .ok (((listed ++ children).filter (· ≠ 0)).foldl (fun found id => if found.contains id then found else found ++ [id]) [])

/-! ## Names -/

/-- The bytes up to a zero byte, or `none` without one. -/
def nameAt : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest => if b = 0 then some [] else (nameAt rest).map (b :: ·)

theorem nameAt_zero (name rest : List UInt8) (h : 0 ∉ name) : nameAt (name ++ 0 :: rest) = some name := by
  induction name with
  | nil => simp [nameAt]
  | cons b name ih =>
    simp only [List.mem_cons, not_or] at h
    simp [nameAt, Ne.symm h.1, ih h.2]

def namePairs : List Nat → List (Nat × Nat)
  | number :: offset :: rest => (number, offset) :: namePairs rest
  | _ => []

/-- The named lists of `data`: a count, that many numbers and offsets, and the names. -/
def listNamesOf (data : List UInt8) : Except String (List (String × Nat)) := do
  let count := (data.take 4).foldl (fun n b => 256 * n + b.toNat) 0
  if data.length < 4 + 4 * count then .error s!"{count} text list names do not fit"
  let names := data.drop (4 + 4 * count)
  let found ← (namePairs (words ((data.drop 4).take (4 * count)))).mapM fun (number, offset) =>
    match nameAt (names.drop offset) with
    | some name => .ok (String.ofList (AlarmText.utf8Text ⟨name.toArray⟩), number)
    | none => .error s!"the name of text list {number} has no end"
  .ok (dictOf found)

/-- The numbers of the named text lists, from an EXPLORE reply of `diagnosticsId` (s7commplus
    `parse_text_list_names`). -/
def listNames (items : List Item) : Except String (List (String × Nat)) :=
  match objectAttributes diagnosticsId items with
  | none => .error s!"EXPLORE reply holds no object {diagnosticsId.toNat}"
  | some (_, attributes) => match blobOf (lastAttribute attributes listNamesAttribute) with
    | some data => listNamesOf data.toList
    | none => .ok []

/-! ## Finding a text -/

/-- The numbers TIA Portal gives the text lists of ProDiag supervisions (the ids are those of
    dotnetprojects/S7CommPlusDriver, `S7CommPlusTextLists.cs`; not seen on a lab CPU). -/
def prodiagLists : List (String × Nat) := [
  ("SYSTEM_Global_ProDiag_SupervisionCategories", 0x8200),
  ("SYSTEM_Global_ProDiag_SupervisionSubCategories1", 0x8201),
  ("SYSTEM_Global_ProDiag_SupervisionSubCategories2", 0x8202),
  ("SYSTEM_Global_ProDiag_SupervisionTypes", 0x8203)]

/-- The text lists of a PLC (s7commplus `TextLists`). -/
structure TextLists where
  languages : List Nat
  lists : List TextList
  names : List (String × Nat) := prodiagLists

/-- The text of a value in the first list with this number and language. -/
def TextLists.text? (lists : TextLists) (number value language : Nat) : Option ByteArray :=
  (lists.lists.find? fun l => l.number == number && l.languageId == language).bind fun l =>
    (l.texts.find? (·.1 == value)).map (·.2)

/-- The text of a value in a list, or else that in the list of no language. -/
def TextLists.find (lists : TextLists) (list : AlarmText.ListName) (value : Nat) (language : Nat := 0) :
    Option ByteArray := do
  let number ← match list with
    | .number number => some number
    | .name name => (lists.names.find? (·.1 == String.ofList name)).map (·.2)
  (lists.text? number value language).or (lists.text? number value 0)

/-- The lists as the alarm texts use them. -/
def TextLists.forAlarms (lists : TextLists) : AlarmText.Lists :=
  { languages := lists.languages
    lookup := fun language list value => (lists.find list value language).map AlarmText.utf8Text }

/-- A text that a language does not have is that of no language. -/
theorem find_fallback (lists : TextLists) (number value language : Nat)
    (h : lists.text? number value language = none) :
    lists.find (.number number) value language = lists.text? number value 0 := by
  simp [TextLists.find, h]

end TextLibrary
end LeanS7CommPlus
