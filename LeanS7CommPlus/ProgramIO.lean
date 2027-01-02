import LeanS7CommPlus.Client
import LeanS7CommPlus.CpuUsage
import LeanS7CommPlus.ProgramStructure
import LeanS7CommPlus.Snapshot
import LeanS7CommPlus.TextLibrary

/-!
# Operations on the texts, the program, the CPU and its jobs

The operations of s7commplus's clients that `TextLibrary`, `AlarmClasses`, `ProgramStructure`,
`CpuUsage`, `Snapshot` and `Traces` read the replies of. They run on any `SessionOps`, so the
plain client, the TLS client and the recorded traces of `OperationsIO` share them; call them as
`(PlcSession.ops σ).readLimits session`.
-/

namespace LeanS7CommPlus
namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- One request whose reply body `read` reads. -/
def readWith {α : Type} (session : σ) (request : Request) (read : ByteArray → Except String α) : m (σ × α) := do
  let (session, body) ← ops.request session request
  let value ← orFailTextW (read body)
  pure (session, value)

/-- One EXPLORE whose objects `read` reads. -/
def exploreWith {α : Type} (session : σ) (object : UInt32) (attributes : List UInt32)
    (read : List Item → Except String α) : m (σ × α) := do
  let (session, items) ← ops.explore session object attributes
  let value ← orFailTextW (read items)
  pure (session, value)

/-! ## The CPU -/

/-- The cycle times (s7commplus `get_cycle_time`). -/
def readCycleTime (session : σ) : m (σ × CpuUsage.CycleTime) :=
  ops.readWith session
    (.readVariables CpuUsage.execUnitId CpuUsage.cycleTimeVariables (ops.qualifierForm session)) CpuUsage.cycleTime

/-- The memory usage (s7commplus `get_memory_usage`). A PLC may refuse the card. -/
def readMemoryUsage (session : σ) : m (σ × CpuUsage.MemoryUsage) := do
  let form := ops.qualifierForm session
  let (session, values) ← ops.request session (.readVariables CpuUsage.cpuCommonId CpuUsage.memoryVariables form)
  let (session, card) ← ops.request session (.readVariables CpuUsage.cardReaderId CpuUsage.cardVariables form)
  let usage ← orFailTextW (CpuUsage.memoryUsage values card)
  pure (session, usage)

/-- What the CPU lets its clients ask for (s7commplus `get_communication_limits`). -/
def readLimits (session : σ) : m (σ × CpuUsage.Limits) :=
  ops.readWith session (.read (CpuUsage.limitsRequest (ops.qualifierForm session))) CpuUsage.limits

/-! ## The program and its texts -/

/-- The blocks and tag tables with their folders (s7commplus `get_program_structure`). -/
def readProgramStructure (session : σ) : m (σ × ProgramStructure.Program) :=
  ops.exploreWith session ProgramStructure.structureId [ProgramStructure.structureAttribute]
    ProgramStructure.programStructure

/-- The alarm classes of the program (s7commplus `get_alarm_classes`). -/
def readAlarmClasses (session : σ) : m (σ × List AlarmClasses.AlarmClass) :=
  ops.exploreWith session ObjectId.thePlcProgram [AlarmClasses.descriptionAttribute] AlarmClasses.alarmClasses

/-- The LCIDs of the project languages (s7commplus `get_languages`). -/
def readLanguages (session : σ) : m (σ × List Nat) :=
  ops.exploreWith session TextLibrary.containerId [TextLibrary.languagesAttribute] TextLibrary.languages

/-- One EXPLORE of an object; the PLC need not have it when it is `optional`. -/
def exploreOptional {α : Type} (session : σ) (object : UInt32) (attributes : List UInt32) (optional : Bool)
    (absent : α) (read : List Item → Except String α) : m (σ × α) :=
  if optional then do
    let (session, items) ← ops.tryExplore session object attributes
    let value ← orFailTextW (match items with | some items => read items | none => .ok absent)
    pure (session, value)
  else ops.exploreWith session object attributes read

/-- What `read` reads of each language's object, one EXPLORE after the other. -/
def exploreLanguages {α : Type} (object : Nat → UInt32) (optional : Nat → Bool)
    (read : Nat → List Item → Except String (List α)) : σ → List Nat → m (σ × List (Nat × List α))
  | session, [] => pure (session, [])
  | session, language :: rest => do
    let (session, found) ← ops.exploreOptional session (object language) [] (optional language) [] (read language)
    let (session, others) ← exploreLanguages object optional read session rest
    pure (session, (language, found) :: others)

/-- The languages asked for, or those of the project. -/
def languagesOr (session : σ) : Option (List Nat) → m (σ × List Nat)
  | some languages => pure (session, languages)
  | none => ops.readLanguages session

/-- The text lists of the project and of the system diagnostics, with those of no language
    (s7commplus `get_text_lists`). Without `languages`, those of the project, and a language
    without lists is passed over. -/
def readTextLists (session : σ) (languages : Option (List Nat) := none) : m (σ × TextLibrary.TextLists) := do
  let (session, found) ← ops.languagesOr session languages
  let (session, lists) ← ops.exploreLanguages TextLibrary.textListsId (fun l => languages.isNone || l == 0)
    TextLibrary.textLists session (0 :: (found.filter (· ≠ 0)).eraseDups)
  let (session, names) ← ops.exploreOptional session TextLibrary.diagnosticsId [TextLibrary.listNamesAttribute] true []
    TextLibrary.listNames
  pure (session, { languages := found, lists := lists.flatMap (·.2)
                   names := dictOf (TextLibrary.prodiagLists ++ names) })

/-- The texts of every alarm the PLC can raise, by language and alarm id (s7commplus
    `get_alarm_texts`). -/
def readAlarmTexts (session : σ) (languages : Option (List Nat) := none) :
    m (σ × List (Nat × List (Nat × AlarmTexts))) := do
  let (session, found) ← ops.languagesOr session languages
  ops.exploreLanguages TextLibrary.alarmTextsId (fun _ => languages.isNone) TextLibrary.configuredAlarmTexts session found

/-! ## Snapshots -/

/-- All actual or start values of a data block. -/
def readBlockValues (session : σ) (number : UInt16) (values : UInt32) : m (σ × Snapshot.DataBlock) := do
  let (session, typeInfoRid) ← ops.readWith session (Snapshot.readTypeInfo number) Snapshot.typeInfoOf
  let (session, layoutStamp) ← ops.readWith session (Snapshot.readLayoutStamp number) Snapshot.layoutStampOf
  let (session, classic) ← ops.readWith session (Snapshot.readPart number values .classic) Snapshot.partOf
  let (session, retain) ← ops.readWith session (Snapshot.readPart number values .retain) Snapshot.partOf
  let (session, volatile) ← ops.readWith session (Snapshot.readPart number values .volatile) Snapshot.partOf
  pure (session, { number, typeInfoRid, layoutStamp, classic, retain, volatile })

/-- Read all values of a data block at once (s7commplus `take_snapshot`). -/
def takeSnapshot (session : σ) (number : UInt16) : m (σ × Snapshot.DataBlock) :=
  ops.readBlockValues session number Snapshot.actualValues

/-- The reply bodies of requests, sent one after the other. -/
def requestEach : σ → List Request → m (σ × List ByteArray)
  | session, [] => pure (session, [])
  | session, request :: rest => do
    let (session, body) ← ops.request session request
    let (session, bodies) ← requestEach session rest
    pure (session, body :: bodies)

/-- Write the parts of a snapshot until the PLC refuses one. -/
def writeParts (block : Snapshot.DataBlock) : σ → List Snapshot.Part → m (σ × Except String Unit)
  | session, [] => pure (session, .ok ())
  | session, part :: rest => do
    let (session, body) ← ops.request session (Snapshot.writePart block part)
    match accepted s!"the write of the {part.name} values of DB{block.number}; the ones before them were written" body with
    | .error message => pure (session, .error message)
    | .ok () => writeParts block session rest

/-- Write all values of a snapshot back to its data block (s7commplus `load_snapshot`). It
    overwrites every value of the block, also while the program runs: use it only on a
    controller where that is safe. The session needs role 1. The block must still have the
    snapshot's layout and every part must fit in a request of `maxRequestBytes` (0: no
    limit), or nothing is written. A write is never sent twice. -/
def loadSnapshot (session : σ) (block : Snapshot.DataBlock) (maxRequestBytes : Nat := 900) : m σ := do
  match Snapshot.tooLarge block maxRequestBytes (ops.frameOverhead session) with
  | some part => failW s!"the {part.name} values of DB{block.number} do not fit in a request of {maxRequestBytes} bytes"
  | none =>
    let (session, ()) ← ops.readWith session (Snapshot.beginLoad (ops.sessionObject session))
      (accepted "the start of loading values; nothing was written, and it needs session role 1, so it")
    let (session, bodies) ← ops.requestEach session (Snapshot.layoutRequests block.number)
    let (session, result) ← match Snapshot.mayLoad block bodies with
      | .error message => pure (session, .error message)
      | .ok () => ops.writeParts block session Snapshot.parts
    let (session, ending) ← ops.request session (Snapshot.endLoad (ops.sessionObject session))
    orFailTextW result
    orFailTextW (accepted "the end of loading values; the values were written, but it" ending)
    pure session

/-- Set all values of a data block to its start values (s7commplus `reset_to_start_values`),
    as `loadSnapshot` writes a snapshot. -/
def resetToStartValues (session : σ) (number : UInt16) (maxRequestBytes : Nat := 900) : m σ := do
  let (session, block) ← ops.readBlockValues session number Snapshot.startValues
  ops.loadSnapshot session block maxRequestBytes

/-! ## Trace jobs -/

/-- The trace jobs in the PLC (s7commplus `get_traces`). -/
def readTraces (session : σ) (withResults : Bool := false) : m (σ × List Traces.Trace) :=
  ops.exploreWith session Traces.jobContainerId
    (Traces.traceAttributes ++ if withResults then Traces.traceResultAttributes else []) Traces.traces

/-- The trace measurements on the memory card (s7commplus `get_stored_traces`); none on a PLC
    without the object that holds them. -/
def readMeasurements (session : σ) (withResults : Bool := false) : m (σ × List Traces.Measurement) :=
  ops.exploreOptional session Traces.measurementContainerId
    (Traces.measurementAttributes ++ if withResults then Traces.measurementResultAttributes else []) true []
    Traces.measurements

/-- Have a trace job wait for its trigger, or stop it (s7commplus `set_trace_enabled`). It
    changes the PLC and was never run on one. -/
def setTraceEnabled (session : σ) (trace : UInt32) (enabled : Bool) : m σ := do
  let (session, ()) ← ops.readWith session
    (.setVariableOf trace Traces.enabledConfigured (PValue.bool (if enabled then 1 else 0)).encode)
    (accepted "enabling or disabling the trace")
  pure session

/-- Install a trace job (s7commplus `create_trace`): its object id. It takes memory and cycle
    time of the PLC until it is deleted, and was never run on one. -/
def createTrace (session : σ) (job : Traces.TraceJob) : m (σ × UInt32) := do
  orFailTextW (Traces.checkBytes
    [("request", job.request), ("trigger", job.trigger), ("interpretation", job.interpretation)])
  let (session, ids) ← ops.readWith session (.createIn Traces.jobContainerId (Traces.traceObject job)) createdObjectIds
  match ids with
  | id :: _ => pure (session, id)
  | [] => failW "no object id of the trace"

/-- Delete a trace job or a measurement that the PLC lists. -/
def deleteListed (session : σ) (object : UInt32) (listed : List UInt32) : m σ := do
  if !listed.contains object then failW s!"the PLC has no trace {object}"
  let (session, ()) ← ops.readWith session (.deleteSubscription object (ops.qualifierForm session))
    (accepted "the deletion of the trace")
  pure session

/-- Delete a trace job and its recording (s7commplus `delete_trace`). -/
def deleteTrace (session : σ) (trace : UInt32) : m σ := do
  let (session, traces) ← ops.readTraces session
  ops.deleteListed session trace (traces.map (·.objectId))

/-- Delete a measurement from the memory card (s7commplus `delete_stored_trace`). -/
def deleteMeasurement (session : σ) (measurement : UInt32) : m σ := do
  let (session, measurements) ← ops.readMeasurements session
  ops.deleteListed session measurement (measurements.map (·.objectId))

end SessionOps
end LeanS7CommPlus
