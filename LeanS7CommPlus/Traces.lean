import LeanS7CommPlus.AlarmClasses
import LeanS7CommPlus.Notification
import LeanS7CommPlus.Session

/-!
# Trace jobs and block watch jobs

What s7commplus's `trace` module reads and builds. A trace job records tags in the PLC when its
trigger comes, as TIA Portal's trace editor shows it; a watch job reports the values inside a
block while it runs. What a job records, and when, is in byte strings of an unpublished format
(the request, the trigger and a trace's interpretation), which are sent and returned as they
are.

- RID 7 holds the trace jobs (class 8138), RID 116 the measurements saved on the memory card
  (class 8143). Writing attribute 2687 enables a job.
- A watch job (class 2709) is an object of the session. It reports through a subscription of
  function class 1, which sends one notification for each credit it is given.

The object and attribute ids, the layout of the subscription and the meaning of the first bytes
of a result are those of dotnetprojects/S7CommPlusDriver. A CPU 1211C FW V4.7, a CPU 1511-1 PN
FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6 answer the read of RID 7 with an empty container;
nothing else here was run on a PLC. `traceJob_decode` and
`watchJob_decode` say that the objects sent read back as the trees they are built from.
-/

namespace LeanS7CommPlus
namespace Traces

open LeanS7

def jobContainerId : UInt32 := 7
def measurementContainerId : UInt32 := 116
def traceClass : UInt32 := 8138
def measurementClass : UInt32 := 8143
def watchClass : UInt32 := 2709
def enabledConfigured : UInt32 := 2687
def enabledAttribute : UInt32 := 2688
def interpretationAttribute : UInt32 := 8140

/-- What a read of the trace jobs asks for, and what it asks for as well to have the results. -/
def traceAttributes : List UInt32 := [233, 2687, 2688, 2689, 2690, 2693, 2694, 7647, 7648, 8140]
def traceResultAttributes : List UInt32 := [2695, 8142]
def measurementAttributes : List UInt32 := [233, 8145, 8147, 8149, 8150, 8151, 8153, 8154]
def measurementResultAttributes : List UInt32 := [8152, 8148]

/-! ## Reading -/

structure Trace where
  objectId : UInt32
  name : String
  /-- Whether it waits for its trigger or records; `none` when the PLC does not say. -/
  enabled : Option Bool
  /-- Whether it stays when the connection that made it ends. -/
  permanent : Option Bool
  /-- Nanoseconds since 1970 UTC. -/
  created : Option UInt64
  bufferSize : Option Int
  request : ByteArray
  trigger : ByteArray
  interpretation : ByteArray
  clientData : ByteArray
  result : ByteArray
  samples : ByteArray

/-- A measurement of a trace, saved on the memory card. -/
structure Measurement where
  objectId : UInt32
  name : String
  activated : Option UInt64
  saved : Option UInt64
  sequenceNumber : Option Int
  bufferSize : Option Int
  request : ByteArray
  trigger : ByteArray
  interpretation : ByteArray
  result : ByteArray
  samples : ByteArray

/-- Whether the trigger came and the recording ended, by the first bytes of a result. -/
def completed (result : ByteArray) : Bool :=
  match result.toList with
  | 0x0C :: rest => match rest.drop 15 with
    | a :: b :: c :: _ => a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
    | _ => false
  | _ => false

def valueOf (object : AlarmClasses.Object) (id : UInt32) : Option Value :=
  TextLibrary.lastAttribute object.attributes id

/-- A BLOB attribute, or the first BLOB of a sparse array, by key, that holds something. -/
def bytesOf (object : AlarmClasses.Object) (id : UInt32) : ByteArray :=
  let blobs : List (Option ByteArray) := match valueOf object id with
    | some (.scalar value) => [blobData value]
    | some (.sparse _ entries) => ((dictOf entries).mergeSort fun a b => a.1 ≤ b.1).map (blobData ·.2)
    | _ => []
  ((blobs.filterMap fun blob => blob).find? (·.size ≠ 0)).getD ByteArray.empty

def nameOf (object : AlarmClasses.Object) : String :=
  match valueOf object 233 with
  | some (.scalar (.wstring name)) => String.ofList (AlarmText.utf8Text name)
  | _ => ""

def boolOf (object : AlarmClasses.Object) (id : UInt32) : Option Bool :=
  match valueOf object id with
  | some (.scalar (.bool raw)) => some (raw ≠ 0)
  | _ => none

/-- A Timestamp; a zero is no time. -/
def timeOf (object : AlarmClasses.Object) (id : UInt32) : Option UInt64 :=
  match valueOf object id with
  | some (.scalar (.timestamp time)) => if time = 0 then none else some time
  | _ => none

def integerOf (object : AlarmClasses.Object) (id : UInt32) : Option Int :=
  match valueOf object id with
  | some (.scalar (.bool _)) => none
  | some value => pythonInt value
  | none => none

def traceOf (object : AlarmClasses.Object) : Trace :=
  { objectId := object.relationId, name := nameOf object
    enabled := (boolOf object 2688).or (boolOf object 2687), permanent := boolOf object 2689
    created := timeOf object 2690, bufferSize := integerOf object 7647
    request := bytesOf object 2693, trigger := bytesOf object 2694
    interpretation := bytesOf object 8140, clientData := bytesOf object 7648
    result := bytesOf object 2695, samples := bytesOf object 8142 }

def measurementOf (object : AlarmClasses.Object) : Measurement :=
  { objectId := object.relationId, name := nameOf object
    activated := timeOf object 8145, saved := timeOf object 8153
    sequenceNumber := integerOf object 8150, bufferSize := integerOf object 8149
    request := bytesOf object 8151, trigger := bytesOf object 8154
    interpretation := bytesOf object 8147, result := bytesOf object 8152, samples := bytesOf object 8148 }

/-- The trace jobs, from an EXPLORE reply of `jobContainerId` (s7commplus `parse_traces`): the
    class is said to differ by firmware, so every job with an interpretation counts. -/
def traces (items : List Item) : Except String (List Trace) :=
  match AlarmClasses.objectsIn jobContainerId items with
  | [] => .error "EXPLORE reply holds no trace jobs"
  | objects => .ok ((objects.filter fun object =>
      object.classId == traceClass || (valueOf object interpretationAttribute).isSome).map traceOf)

/-- The saved measurements, from an EXPLORE reply of `measurementContainerId` (s7commplus
    `parse_stored_traces`). -/
def measurements (items : List Item) : Except String (List Measurement) :=
  match AlarmClasses.objectsIn measurementContainerId items with
  | [] => .error "EXPLORE reply holds no trace measurements"
  | objects => .ok ((objects.filter (·.classId == measurementClass)).map measurementOf)

/-! ## The objects of new jobs -/

structure TraceJob where
  name : String
  request : ByteArray
  trigger : ByteArray
  interpretation : ByteArray
  bufferSize : UInt32
  clientData : Option ByteArray := none
  permanent : Bool := true

structure WatchJob where
  name : String
  request : ByteArray
  trigger : ByteArray

/-- The relation id that asks the PLC for a new one. -/
def newId : UInt32 := 211

def text (id : UInt32) (value : String) : Item := .attribute id (.scalar (.wstring value.toUTF8))
def blob (id : UInt32) (value : ByteArray) : Item := .attribute id (.scalar (.blob 0 value))

def traceItems (job : TraceJob) : List Item :=
  [.objectStart newId traceClass 0x20 0 0, text 233 job.name, blob 2693 job.request, blob 2694 job.trigger,
   .attribute 7647 (.scalar (.udint job.bufferSize)), blob 8140 job.interpretation] ++
    (job.clientData.map (blob 7648)).toList ++
    (if job.permanent then [] else [.attribute 2689 (.scalar (.bool 0))]) ++ [.objectEnd]

def watchItems (job : WatchJob) : List Item :=
  [.objectStart newId watchClass 0 0 0, text 233 job.name, blob 2693 job.request, blob 2694 job.trigger,
   .attribute 2691 (.scalar (.bool 0)), .objectEnd]

/-- The references of a watch's subscription: its result, its credit and whether it is enabled. -/
def resultReference : UInt32 := 9
def creditReference : UInt32 := 10
def enabledReference : UInt32 := 11

def references (session job : UInt32) : List UInt32 :=
  [0x80010000, 0, 3,
   0x80120001, resultReference, session, job, 0, 2695,
   0x80120001, creditReference, session, job, 0, 2692,
   0x80120001, enabledReference, session, job, 0, 2688]

/-- The subscription to a watch job: its attributes before and after the reference list. -/
def subscriptionHead (name : String) : List Item :=
  [.objectStart 0x7FFFC001 Subscription.subscriptionClass 0 0 0, text 233 ("Subscription_" ++ name),
   .attribute 1082 (.scalar (.usint 1)), .attribute 1002 (.scalar (.uint 0)), .attribute 1003 (.scalar (.lint 0)),
   .attribute 1040 (.scalar (.usint 1)), .attribute 1041 (.scalar (.bool 1))]

def subscriptionTail (name : String) (job : UInt32) : List Item :=
  [.attribute 1049 (.scalar (.udint 0)), .attribute 1051 (.scalar (.usint 0)), .attribute 1052 (.scalar (.usint 0)),
   .attribute 1053 (.scalar (.int 0xFFFF)), .attribute 1054 (.scalar (.uint 0xFFFF)), .attribute 1055 (.scalar (.usint 0)),
   .objectStart newId 2712 0 0 0, text 233 ("TisSubscriptionRef_" ++ name),
   .attribute 1005 (.scalar (.usint 1)), .attribute 2711 (.scalar (.usint 0)), .relation 2697 job,
   .objectEnd, .objectEnd]

/-- The objects as `Request.createIn` sends them, with the fill. -/
def traceObject (job : TraceJob) : ByteArray := encodeItems (traceItems job) ++ uint32BE 0
def watchObject (job : WatchJob) : ByteArray := encodeItems (watchItems job) ++ uint32BE 0
def watchSubscription (name : String) (session job : UInt32) : ByteArray :=
  encodeItems (subscriptionHead name) ++ udintArrayAttribute 1048 (references session job) ++
    encodeItems (subscriptionTail name job) ++ uint32BE 0

/-- Why a job is refused before anything is sent. -/
def checkBytes (parts : List (String × ByteArray)) : Except String Unit :=
  match parts.find? (·.2.size = 0) with
  | some (name, _) => .error s!"a job needs a {name}"
  | none => .ok ()

/-! ## Reports of a watch -/

/-- A watch in a session: its subscription, its job and the object that takes credits. -/
structure Watch where
  id : UInt32
  job : UInt32
  reference : UInt32
  deriving BEq, DecidableEq, Repr

structure WatchResult where
  sequenceNumber : UInt32
  enabled : Option Bool
  /-- The values, at the offsets the job's request gave them. -/
  data : ByteArray

/-- The bytes a notification holds for a reference, the last one sent. -/
def referenceBytes (notification : Notification) (reference : UInt32) : Option ByteArray :=
  (notification.items.reverse.findSome? fun
    | .value id value | .valueVlq id value => if id = reference then some value.rawBytes else none
    | _ => none)

def watchResult (notification : Notification) : WatchResult :=
  { sequenceNumber := notification.sequenceNumber
    enabled := (referenceBytes notification enabledReference).bind fun raw => raw.toList.head?.map (· ≠ 0)
    data := (referenceBytes notification resultReference).getD ByteArray.empty }

/-- The word of the watch point at an offset, or `none` when the data ends before it. -/
def WatchResult.word (result : WatchResult) (offset : Nat) : Option Nat :=
  (TextLibrary.slice result.data offset 4).map fun bytes => bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- The result of logic operation of a watch point; `some none` when it was not reached. -/
def WatchResult.rlo (result : WatchResult) (offset : Nat) : Option (Option Bool) :=
  (result.word offset).map fun word => if word = 0 then none else some (2 ^ 31 ≤ word)

/-- How often a watch point was reached. -/
def WatchResult.executions (result : WatchResult) (offset : Nat) : Option Nat :=
  (result.word offset).map (· % 2 ^ 30)

/-! ## Theorems -/

/-- The object of a trace job reads back as its tree. -/
theorem traceJob_decode (job : TraceJob) (hfits : ∀ item ∈ traceItems job, item.Fits) :
    decodeTree { data := traceObject job, offset := 0 } =
      .ok (traceItems job, { data := traceObject job, offset := (encodeItems (traceItems job)).size }) := by
  have hcloses : Closes [] (traceItems job) := by
    obtain ⟨name, request, trigger, interpretation, bufferSize, clientData, permanent⟩ := job
    cases clientData <;> cases permanent <;> simp [traceItems, text, blob, Closes, step]
  simpa [traceObject] using decodeTree_encode (traceItems job) hcloses hfits ByteArray.empty (uint32BE 0)

/-- The object of a watch job reads back as its tree. -/
theorem watchJob_decode (job : WatchJob) (hfits : ∀ item ∈ watchItems job, item.Fits) :
    decodeTree { data := watchObject job, offset := 0 } =
      .ok (watchItems job, { data := watchObject job, offset := (encodeItems (watchItems job)).size }) := by
  have hcloses : Closes [] (watchItems job) := by simp [watchItems, text, blob, Closes, step]
  simpa [watchObject] using decodeTree_encode (watchItems job) hcloses hfits ByteArray.empty (uint32BE 0)

/-- Every trace job reported is an object of the reply with the class of one or an
    interpretation. -/
theorem traces_sound {items : List Item} {found : List Trace} (h : traces items = .ok found) :
    ∀ trace ∈ found, ∃ object ∈ AlarmClasses.objectsIn jobContainerId items, trace = traceOf object ∧
      (object.classId = traceClass ∨ (valueOf object interpretationAttribute).isSome = true) := by
  unfold traces at h
  split at h
  · cases h
  · cases h
    intro trace ht
    obtain ⟨object, hm, he⟩ := List.mem_map.mp ht
    obtain ⟨hm, hc⟩ := List.mem_filter.mp hm
    exact ⟨object, hm, he.symm, by simpa using hc⟩

end Traces
end LeanS7CommPlus
