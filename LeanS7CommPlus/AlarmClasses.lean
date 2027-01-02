import LeanS7CommPlus.Session
import LeanS7CommPlus.TextLibrary

/-!
# Alarm classes and the HMI information of an alarm

What s7commplus reads of the alarm classes of a project (`alarm.parse_alarm_classes`): each
block that raises alarms carries attribute 7853, a sparse array of XML documents, and one of
them is an `AlarmClassList` with the classes the block uses. The classes 33 and 34, which every
project has, are added when no block lists them.

`HmiInfo` is attribute 7813 of an alarm (`alarm.parse_hmi_info`), big-endian: the syntax and the
version (UInt16 each), the alarm's number in TIA Portal (UInt32) and its priority; from syntax
258 on also three reserved bytes, the alarm class (UInt16), the producer, the group and flags.

The layouts are controller evidence: a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU
1512SP F-1 PN FW V4.1.6. `hmiInfo_encode` says that every HMI information reads back.
-/

namespace LeanS7CommPlus
namespace AlarmClasses

open LeanS7

/-! ## HMI information -/

/-- The fields an alarm has from syntax 258 on. -/
structure HmiDetails where
  alarmClass : UInt16
  producer : UInt8
  groupId : UInt8
  flags : UInt8
  deriving BEq, DecidableEq, Repr

structure HmiInfo where
  syntaxId : UInt16
  version : UInt16
  clientAlarmId : UInt32
  priority : UInt8
  details : Option HmiDetails
  deriving BEq, DecidableEq, Repr

def encodeHmiInfo (info : HmiInfo) : List UInt8 :=
  (uint16BE info.syntaxId ++ uint16BE info.version ++ uint32BE info.clientAlarmId).toList ++ [info.priority] ++
    match info.details with
    | some d => [0, 0, 0] ++ (uint16BE d.alarmClass).toList ++ [d.producer, d.groupId, d.flags]
    | none => []

def word (a b : UInt8) : UInt16 := UInt16.ofNat (256 * a.toNat + b.toNat)
def dword (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat)

/-- The HMI information in the bytes of an alarm, `none` when they have another layout. -/
def hmiInfo : List UInt8 → Option HmiInfo
  | a :: b :: c :: d :: e :: f :: g :: h :: priority :: rest =>
    let syntaxId := word a b
    if syntaxId < 256 then none
    else
      let info (details : Option HmiDetails) : HmiInfo :=
        { syntaxId, version := word c d, clientAlarmId := dword e f g h, priority, details }
      if syntaxId < 258 then some (info none)
      else match rest with
        | _ :: _ :: _ :: i :: j :: producer :: groupId :: flags :: _ =>
          some (info (some { alarmClass := word i j, producer, groupId, flags }))
        | _ => none
  | _ => none

theorem word_uint16BE (x : UInt16) : ∃ a b, (uint16BE x).toList = [a, b] ∧ word a b = x := by
  refine ⟨UInt8.ofNat (x.toNat / 256), x.toUInt8, ?_, ?_⟩
  · simp [uint16BE, byteArray_toList_data]
  · apply UInt16.toNat_inj.mp
    have := x.toNat_lt
    simp [word, Nat.shiftRight_eq_div_pow]
    omega

theorem dword_uint32BE (x : UInt32) :
    ∃ a b c d, (uint32BE x).toList = [a, b, c, d] ∧ dword a b c d = x := by
  refine ⟨UInt8.ofNat (x.toNat / 16777216), UInt8.ofNat (x.toNat / 65536), UInt8.ofNat (x.toNat / 256), x.toUInt8, ?_, ?_⟩
  · simp [uint32BE, byteArray_toList_data]
  · apply UInt32.toNat_inj.mp
    have := x.toNat_lt
    simp [dword, Nat.shiftRight_eq_div_pow]
    omega

/-- Every HMI information reads back: with details exactly when its syntax has them. -/
theorem hmiInfo_encode (info : HmiInfo) (h : 256 ≤ info.syntaxId)
    (hd : info.details.isSome = true ↔ 258 ≤ info.syntaxId) : hmiInfo (encodeHmiInfo info) = some info := by
  obtain ⟨syntaxId, version, clientAlarmId, priority, details⟩ := info
  obtain ⟨a, b, h₁, h₁'⟩ := word_uint16BE syntaxId
  obtain ⟨c, d, h₂, h₂'⟩ := word_uint16BE version
  obtain ⟨e, f, g, i, h₃, h₃'⟩ := dword_uint32BE clientAlarmId
  simp only [byteArray_toList_data] at h₁ h₂ h₃
  have hlow : ¬ syntaxId < 256 := UInt16.not_lt.mpr h
  cases details with
  | none =>
    have hold : syntaxId < 258 := by
      rcases UInt16.lt_or_le syntaxId 258 with h | h
      · exact h
      · simp at hd; exact absurd (hd) (UInt16.not_lt.mpr h)
    simp [encodeHmiInfo, byteArray_toList_data, h₁, h₂, h₃, hmiInfo, h₁', h₂', h₃', hlow, hold]
  | some x =>
    obtain ⟨alarmClass, producer, groupId, flags⟩ := x
    obtain ⟨j, k, h₄, h₄'⟩ := word_uint16BE alarmClass
    simp only [byteArray_toList_data] at h₄
    have hhigh : ¬ syntaxId < 258 := UInt16.not_lt.mpr (hd.mp rfl)
    simp [encodeHmiInfo, byteArray_toList_data, h₁, h₂, h₃, h₄, hmiInfo, h₁', h₂', h₃', h₄', hlow, hhigh]

/-! ## Alarm classes -/

/-- The attribute of a block with the XML documents on its alarms. -/
def descriptionAttribute : UInt32 := 7853

structure AlarmClass where
  id : Int
  name : String
  /-- `none` when the PLC does not say. -/
  priority : Option Int
  acknowledge : Option Bool
  /-- The display and short names by LCID. -/
  displayNames : List (Int × String) := []
  shortNames : List (Int × String) := []
  deriving BEq, Repr

/-- The classes every TIA project has (s7commplus `STANDARD_ALARM_CLASSES`). -/
def standardClasses : List AlarmClass := [
  { id := 33, name := "Acknowledgement", priority := some 0, acknowledge := some true },
  { id := 34, name := "No Acknowledgement", priority := some 0, acknowledge := some false }]

/-- An object of a reply: its relation id, its class and its own attributes. -/
structure Object where
  relationId : UInt32
  classId : UInt32
  attributes : List (UInt32 × Value)

/-- Every object from the first object `relationId` down, outermost first. -/
def objectsIn (relationId : UInt32) : List Item → List Object
  | [] => []
  | .objectStart id classId _ _ _ :: rest =>
    if id = relationId then { relationId := id, classId, attributes := directAttributes 0 rest } :: go 1 rest
    else objectsIn relationId rest
  | _ :: rest => objectsIn relationId rest
where
  /-- The objects until `depth` objects and structs are closed. -/
  go : Nat → List Item → List Object
    | 0, _ => []
    | _, [] => []
    | depth + 1, .objectEnd :: rest => go depth rest
    | depth + 1, .structEnd :: rest => go depth rest
    | depth, .objectStart id classId _ _ _ :: rest =>
      { relationId := id, classId, attributes := directAttributes 0 rest } :: go (depth + 1) rest
    | depth, .attributeStruct .. :: rest => go (depth + 1) rest
    | depth, .memberStruct .. :: rest => go (depth + 1) rest
    | depth, _ :: rest => go depth rest

def integer (what : String) (text : String) : Except String Int :=
  match BlockInterface.pyInt text with
  | some n => .ok n
  | none => .error s!"{what} {text} is no number"

def names (element : Xml.Element) (tag : String) : Except String (List (Int × String)) := do
  let found ← (element.children.filter (·.tag == tag)).mapM fun e => do
    .ok (← integer "LCID" ((e.attr "LCID").getD "0"), e.text.getD "")
  .ok (dictOf found)

def classOf (element : Xml.Element) : Except String AlarmClass := do
  let id ← integer "alarm class" ((element.attr "Id").getD "")
  let priority ← (element.attr "Prio").mapM (integer "priority")
  .ok { id, name := (element.attr "Name").getD "", priority
        acknowledge := (element.attr "Ack").map fun ack => ["true", "1"].contains ack.toLower
        displayNames := ← names element "DisplayName", shortNames := ← names element "ShortName" }

/-- Add a class to those known, which keep the names it does not have. -/
def addClass (known : List AlarmClass) (new : AlarmClass) : List AlarmClass :=
  match known.find? (·.id == new.id) with
  | some old =>
    let new := { new with displayNames := dictOf (old.displayNames ++ new.displayNames),
                          shortNames := dictOf (old.shortNames ++ new.shortNames) }
    known.map fun c => if c.id == new.id then new else c
  | none => known ++ [new]

/-- Whether `part` starts somewhere in `data`. -/
def holds (part : List UInt8) : List UInt8 → Bool
  | [] => part.isEmpty
  | b :: rest => part.isPrefixOf (b :: rest) || holds part rest

def classListTag : List UInt8 := "<AlarmClassList".toUTF8.toList

/-- The alarm classes of the program, by id, from an EXPLORE reply of it for
    `descriptionAttribute` (s7commplus `parse_alarm_classes`). -/
def alarmClasses (items : List Item) : Except String (List AlarmClass) := do
  let objects := objectsIn ObjectId.thePlcProgram items
  if objects.isEmpty then .error "EXPLORE reply holds no program"
  let documents := objects.flatMap fun object =>
    match TextLibrary.lastAttribute object.attributes descriptionAttribute with
    | some (.sparse _ entries) => (dictOf entries).filterMap (blobData ·.2)
    | _ => []
  let lists ← (documents.filter fun d => holds classListTag d.toList).mapM fun document =>
    match String.fromUTF8? document with
    | some text => Xml.document text
    | none => .error "the alarm classes are not UTF-8"
  let found ← (lists.flatMap fun root => root.children.filter (·.tag == "AlarmClass")).mapM classOf
  .ok ((found.foldl addClass standardClasses).mergeSort fun a b => a.id ≤ b.id)

theorem addClass_id (known : List AlarmClass) (new : AlarmClass) : new.id ∈ (addClass known new).map (·.id) := by
  unfold addClass
  split
  · rename_i old h
    have hid := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact ⟨old, hm, by simp [hid]⟩
  · simp

end AlarmClasses
end LeanS7CommPlus
