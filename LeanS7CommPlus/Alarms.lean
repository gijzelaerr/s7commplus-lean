import LeanS7CommPlus.Access
import LeanS7CommPlus.Tree
import LeanS7CommPlus.Subscription

/-!
# Alarm subscriptions and alarm records

An alarm subscription is a CreateObject of a Subscription object (class 1001, function
class 2) in the session's subscription container, holding an alarm reference object
(class 2662) that relates to the alarm subsystem (object 8). `encodeAlarmSubscription`
builds the payload of s7commplus `build_alarm_subscription_request`
(s7commplus/alarm.py); `Tests.lean` and the fuzzer's `alarmsub` kind compare it with
s7commplus byte for byte. With `textsAndDomainFilter := false` the reference object leaves
out the domain filter, the text languages and SendTexts, which a CPU 1214C FW V4.2 and a
CPU 1211C FW V4.7 refuse (s7commplus#173). A V3 session's IntegrityId goes after the
11-byte request set (`alarmRequestSet_size`), as s7commplus sends it with
`integrity_tail=len(payload) - 11`. The subscription is deleted like a data subscription
(`Subscription.encodeDeleteSubscription`, the same bytes as
`build_delete_alarm_subscription_request`).

`alarmExplorePayload` is the EXPLORE of the alarm subsystem's active alarms
(`build_alarm_explore_request`): object 8, request id 2667 and the alarm attributes.

`alarmRecord` reads one alarm object (class 2681) as s7commplus `_alarm_from_object` does:
the five integer fields as `int()` reads them (0 when absent, refused when not an
integer), the name, the state (`coming` when attribute 2673 is present, else `going`, and
`unknown` when the state attribute is absent or NULL), the timestamps and associated values
of the state struct, the HMI info and the texts, grouped by language as `_alarm_texts`
groups them. The name and the texts are the raw UTF-8 bytes (s7commplus decodes them with
replacement characters), and the texts still hold their tokens: s7commplus replaces each `@N%fmt@` with the
associated value N through Python's `%` formatting, which `LeanS7CommPlus.AlarmText` does.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## The alarm subscription request -/

/-- An alarm subscription as `build_alarm_subscription_request` takes it, with its
    defaults applied: no languages (`language_ids=None`) and the domain filter `[0xFFFF]`
    (`domains=None`). -/
structure AlarmSubscription where
  containerId : UInt32
  languages : List UInt32 := []
  domains : List UInt16 := [0xFFFF]
  /-- The credit limit as an INT's bits; s7commplus allows -1 (unlimited) to 255. -/
  creditLimit : UInt16 := 10
  textsAndDomainFilter : Bool := true
  deriving BEq, Repr

def alarmSubscriptionRelationId : UInt32 := 0x7FFFC001
def alarmReferenceRelationId : UInt32 := 0x51010001
def alarmReferenceClass : UInt32 := 2662
def alarmSubsystemId : UInt32 := 8

/-- The request set before the object: the container id, a UDInt 0 (`00 04 00`) and four
    zero bytes. -/
def alarmRequestSet (containerId : UInt32) : ByteArray :=
  uint32BE containerId ++ bytes #[0x00, DataType.udint, 0x00] ++ uint32BE 0

theorem alarmRequestSet_size (containerId : UInt32) : (alarmRequestSet containerId).size = 11 := by
  simp [alarmRequestSet, ByteArray.size_append, uint32BE_size, bytes]
  rfl

/-- A UInt or UDInt array attribute with flags `0x20`, written as s7commplus's `_uint_array`
    and `_udint_array` write it: a VLQ count and the elements. -/
def uint16ArrayAttribute (id : UInt32) (values : List UInt16) : ByteArray :=
  bytes #[0xa3] ++ Vlq.encodeUInt32 id ++ bytes #[0x20, DataType.uint] ++
    Vlq.encodeUInt32 (UInt32.ofNat values.length) ++
    values.foldl (fun acc value => acc ++ uint16BE value) ByteArray.empty

def udintArrayAttribute (id : UInt32) (values : List UInt32) : ByteArray :=
  bytes #[0xa3] ++ Vlq.encodeUInt32 id ++ bytes #[0x20, DataType.udint] ++
    Vlq.encodeUInt32 (UInt32.ofNat values.length) ++ encodeVlqList values

/-- The subscription object's start and attributes up to its reference list. -/
def alarmSubscriptionHead : List Item :=
  [.objectStart alarmSubscriptionRelationId Subscription.subscriptionClass 0 0 0,
   .attribute 233 (.scalar (.wstring ("Subscription_" ++ toString alarmSubscriptionRelationId.toNat).toUTF8)),
   .attribute 1082 (.scalar (.usint 2)),
   .attribute 1002 (.scalar (.uint 0)),
   .attribute 1003 (.scalar (.lint 0)),
   .attribute 1040 (.scalar (.usint 2)),
   .attribute 1041 (.scalar (.bool 1))]

/-- The subscription's attributes after its reference list, the start of the alarm
    reference object and its attributes before the filters. -/
def alarmSubscriptionMiddle (creditLimit : UInt16) : List Item :=
  [.attribute 1049 (.scalar (.udint 0)),
   .attribute 1050 (.scalar (.udint 0)),
   .attribute 1051 (.scalar (.usint 0)),
   .attribute 1052 (.scalar (.usint 0)),
   .attribute 1053 (.scalar (.int creditLimit)),
   .attribute 1054 (.scalar (.uint 0xFFFF)),
   .objectStart alarmReferenceRelationId alarmReferenceClass 0 0 0,
   .attribute 233 (.scalar (.wstring "S7pDriver_Alarming".toUTF8)),
   .attribute 1005 (.scalar (.usint 3)),
   .attribute 2659 (.array DataType.uint (ByteArray.mk (Array.replicate 20 0)))]

/-- The domain filter (7731), the text languages (8181) and SendTexts (8173). -/
def alarmFilters (s : AlarmSubscription) : ByteArray :=
  if s.textsAndDomainFilter then
    uint16ArrayAttribute 7731 s.domains ++ udintArrayAttribute 8181 s.languages ++
      Item.encode (.attribute 8173 (.scalar (.bool 1)))
  else ByteArray.empty

/-- The relation to the alarm subsystem and both object ends. -/
def alarmSubscriptionTail : List Item :=
  [.relation 2660 alarmSubsystemId, .objectEnd, .objectEnd]

/-- The object part of the payload, after the request set. -/
def alarmSubscriptionObject (s : AlarmSubscription) : ByteArray :=
  encodeItems alarmSubscriptionHead ++ udintArrayAttribute 1048 [0x80010000, 0, 0] ++
    encodeItems (alarmSubscriptionMiddle s.creditLimit) ++ alarmFilters s ++
    encodeItems alarmSubscriptionTail ++ uint32BE 0

/-- The CreateObject payload of `build_alarm_subscription_request`. -/
def encodeAlarmSubscription (s : AlarmSubscription) : ByteArray :=
  alarmRequestSet s.containerId ++ alarmSubscriptionObject s

/-- The payload is the 11-byte request set, then the object: a V3 session's IntegrityId
    goes between them. -/
theorem encodeAlarmSubscription_split (s : AlarmSubscription) :
    (encodeAlarmSubscription s).extract 0 11 = alarmRequestSet s.containerId ∧
      (encodeAlarmSubscription s).extract 11 (encodeAlarmSubscription s).size =
        alarmSubscriptionObject s := by
  have h := alarmRequestSet_size s.containerId
  constructor
  · rw [encodeAlarmSubscription, ← h, ByteArray.extract_append_eq_left rfl]
  · rw [encodeAlarmSubscription, ← h, ByteArray.size_append,
      ByteArray.extract_append_eq_right rfl rfl]

/-! ## The alarm EXPLORE -/

def alarmExploreRequestId : UInt32 := 2667

/-- The attributes `build_alarm_explore_request` asks for. -/
def alarmExploreAttributes : List UInt32 :=
  [2670, 2671, 2672, 2673, 2677, 4079, 7813, 233, 7917, 2715]

/-- The EXPLORE payload of `build_alarm_explore_request`. -/
def alarmExplorePayload : ByteArray :=
  uint32BE alarmSubsystemId ++ Vlq.encodeUInt32 alarmExploreRequestId ++ bytes #[1, 1, 0, 0] ++
    Vlq.encodeUInt32 (UInt32.ofNat alarmExploreAttributes.length) ++
    encodeVlqList alarmExploreAttributes ++ uint32BE 0 ++ bytes #[0x00]

/-! ## Alarm records -/

/-- A Python integer as `int()` reads a decoded scalar (`bool` is an `int`), or `none`
    for a value `int()` refuses or that is not an `int` (REAL, LREAL, a string, a BLOB, a
    NULL or an array). -/
def pythonInt : Value → Option Int
  | .scalar value =>
    match value with
    | .bool raw => some (if raw = 0 then 0 else 1)
    | .usint x | .byte x => some x.toNat
    | .sint bits => some (if bits.toNat < 128 then bits.toNat else (bits.toNat : Int) - 256)
    | .uint x | .word x => some x.toNat
    | .int bits => some (if bits.toNat < 32768 then bits.toNat else (bits.toNat : Int) - 65536)
    | .udint x | .aid x | .dword x | .rid x => some x.toNat
    | .dint x => some x.toInt
    | .ulint x | .lword x | .timestamp x => some x.toNat
    | .lint x | .timespan x => some x.toInt
    | _ => none
  | _ => none

/-- A top-level attribute's value: a value, or a struct with its members in order (`none`
    for a member that is itself a struct). -/
inductive AttrValue where
  | value (v : Value)
  | struct (members : List (UInt32 × Option Value))

/-- The top-level attributes of an object's items, latest first, with the members of a
    top-level struct attribute. Child objects and deeper structs are skipped. -/
def alarmAttributes (items : List Item) : List (UInt32 × AttrValue) :=
  go [] [] items
where
  go : List Frame → List (UInt32 × AttrValue) → List Item → List (UInt32 × AttrValue)
    | _, acc, [] => acc
    | stack, acc, item :: rest =>
      let acc' : List (UInt32 × AttrValue) :=
        match stack, item, acc with
        | [.object], .attribute id v, _ => (id, .value v) :: acc
        | [.object], .attributeStruct id _, _ => (id, .struct []) :: acc
        | [.struct, .object], .member key v, (id, .struct members) :: older =>
          (id, .struct (members ++ [(key, some v)])) :: older
        | [.struct, .object], .memberStruct key _, (id, .struct members) :: older =>
          (id, .struct (members ++ [(key, none)])) :: older
        | _, _, _ => acc
      go ((step stack item).getD []) acc' rest

/-- Python's `dict` built from key-value pairs: a repeated key keeps its first position and
    takes its last value. -/
def dictOf {κ α : Type} [BEq κ] (pairs : List (κ × α)) : List (κ × α) :=
  pairs.foldl (fun acc (k, v) =>
    if acc.any (·.1 == k) then acc.map (fun (k', v') => if k' == k then (k', v) else (k', v'))
    else acc ++ [(k, v)]) []

/-- The texts of one language: `info_text` (text id 1), `alarm_text` (2) and the nine
    additional texts (3 to 11), each empty when absent. -/
structure AlarmTexts where
  languageId : Nat
  infoText : ByteArray
  alarmText : ByteArray
  additionalTexts : List ByteArray

/-- s7commplus's `Alarm`, with the name and the texts as raw UTF-8 bytes. `name` is `none`
    when attribute 233 holds a value that is not a string. -/
structure AlarmRecord where
  cpuAlarmId : Int
  allStatesInfo : Int
  domain : Int
  messageType : Int
  sequenceCounter : Int
  name : Option ByteArray
  state : String
  timestamp : Option Int
  acknowledgeTimestamp : Option Int
  hmiInfo : ByteArray
  /-- The associated values: each BLOB's root id, which names its datatype, and its bytes. -/
  associated : List (UInt32 × ByteArray)
  texts : List AlarmTexts

def AlarmRecord.associatedValues (record : AlarmRecord) : List ByteArray := record.associated.map (·.2)

def blobData : PValue → Option ByteArray
  | .blob _ data => some data
  | .typedBlob _ _ _ data => some data
  | .typedBlobMembers _ _ members => some members
  | _ => none

/-- A BLOB's root id and bytes. -/
def blobParts : PValue → Option (UInt32 × ByteArray)
  | .blob root data => some (root, data)
  | .typedBlob root _ _ data => some (root, data)
  | .typedBlobMembers root _ members => some (root, members)
  | _ => none

/-- The value of a member of a struct attribute (the last one with the key), or `none`. -/
def memberValue (members : List (UInt32 × Option Value)) (key : UInt32) : Option (Option Value) :=
  (members.reverse.find? (·.1 == key)).map (·.2)

/-- `_alarm_texts` without a language filter: the BLOB entries of a sparse array or a
    struct, keyed by `language << 16 | text id`, grouped by language in the order the
    languages first appear. -/
def alarmTexts (value : Option AttrValue) : List AlarmTexts :=
  let entries : List (UInt32 × Option PValue) :=
    match value with
    | some (.value (.sparse _ entries)) => entries.map fun (k, v) => (k, some v)
    | some (.struct members) =>
      -- A struct's dict has its struct id under key 0 first, which is no BLOB.
      (0, none) :: members.map fun (k, v) =>
        (k, match v with | some (.scalar p) => some p | _ => none)
    | _ => []
  let blobs : List (UInt32 × ByteArray) := (dictOf entries).filterMap fun (k, v) =>
    match v.bind blobData with
    | some data => some (k, data)
    | none => none
  let languages : List (Nat × List (Nat × ByteArray)) :=
    dictOf (blobs.map fun (k, _) => ((k >>> 16).toNat, ([] : List (Nat × ByteArray)))) |>.map
      fun (lang, _) => (lang, dictOf ((blobs.filter fun (k, _) => (k >>> 16).toNat == lang).map
        fun (k, data) => ((k &&& 0xFFFF).toNat, data)))
  languages.map fun (lang, texts) =>
    let text (id : Nat) : ByteArray := ((texts.find? (·.1 == id)).map (·.2)).getD ByteArray.empty
    { languageId := lang, infoText := text 1, alarmText := text 2,
      additionalTexts := (List.range 9).map fun i => text (i + 3) }

def alarmComing : UInt32 := 2673
def alarmGoing : UInt32 := 2677

/-- One alarm object's record as `_alarm_from_object` reads it, or `none` when one of the
    five integer fields is not an integer and `int()` would fail. -/
def alarmRecord (items : List Item) : Option AlarmRecord := do
  let attributes := alarmAttributes items
  let attr (id : UInt32) : Option AttrValue := (attributes.find? (·.1 == id)).map (·.2)
  let field (id : UInt32) : Option Int :=
    match attr id with
    | none => some 0
    | some (.value v) => pythonInt v
    | some (.struct _) => none
  let cpuAlarmId ← field 2670
  let allStatesInfo ← field 2671
  let domain ← field 2672
  let messageType ← field 4079
  let sequenceCounter ← field 7917
  let stateId := if (attr alarmComing).isSome then alarmComing else alarmGoing
  let stateValue := match attr stateId with
    | some (.value (.scalar .null)) => none
    | other => other
  let members := match stateValue with
    | some (.struct members) => members
    | _ => []
  let memberInt (key : UInt32) : Option Int :=
    match memberValue members key with
    | some (some v) => pythonInt v
    | _ => none
  let associated := match memberValue members 3476 with
    | some (some (.blobArray values)) => values.filterMap blobParts
    | _ => []
  let name := match attr 233 with
    | none => some ByteArray.empty
    | some (.value (.scalar (.wstring utf8))) => some utf8
    | _ => none
  let hmiInfo := match attr 7813 with
    | some (.value (.scalar p)) => (blobData p).getD ByteArray.empty
    | _ => ByteArray.empty
  pure {
    cpuAlarmId, allStatesInfo, domain, messageType, sequenceCounter, name
    state := if stateValue.isNone then "unknown" else if stateId = alarmComing then "coming" else "going"
    timestamp := memberInt 3475
    acknowledgeTimestamp := memberInt 3646
    hmiInfo
    associated
    texts := alarmTexts (attr 2715) }

/-- The items of consecutive trees split into one list per top-level object. -/
def topObjects (items : List Item) : List (List Item) :=
  go [] [] items
where
  go : List Frame → List Item → List Item → List (List Item)
    | _, current, [] => if current.isEmpty then [] else [current.reverse]
    | stack, current, item :: rest =>
      let next := (step stack item).getD []
      if next.isEmpty then (item :: current).reverse :: go [] [] rest
      else go next (item :: current) rest

def alarmObjectClass : UInt32 := 2681

def isAlarmClass : List Item → Bool
  | .objectStart _ classId .. :: _ => classId == alarmObjectClass
  | _ => false

/-- The alarms among the top-level objects of an EXPLORE reply or a notification, as
    `parse_alarm_explore_response` keeps them, or `none` when one is unreadable. -/
def alarmRecords (items : List Item) : Option (List AlarmRecord) :=
  ((topObjects items).filter isAlarmClass).mapM alarmRecord

/-! ## Properties -/

/-- An alarm object without attributes reads as all zeros, state `unknown`. -/
theorem alarmRecord_empty (relationId classFlags attributeId attributeFlags : UInt32) :
    (alarmRecord [.objectStart relationId alarmObjectClass classFlags attributeId attributeFlags,
      .objectEnd]).map (fun r => (r.cpuAlarmId, r.state, r.texts.length)) = some (0, "unknown", 0) := by
  rfl

end LeanS7CommPlus
