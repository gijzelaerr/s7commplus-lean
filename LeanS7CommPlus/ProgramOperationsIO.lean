import LeanS7CommPlus.OperationsIO
import LeanS7CommPlus.ProgramIO

/-!
# What the operations on texts, program, CPU and jobs do on the wire

The operations of `ProgramIO` on the plain client's exchanges over a recorded trace, as
`OperationsIO` has those of the data blocks:

* `readWith_sends` and `exploreWith_sends`, and the operations made of them: each sends the
  one frame of its request, whatever the controller answers.
* `readWith_ok` and `exploreWith_ok`: a returned value is what the operation's pure reader
  makes of the reply to that one request.
* `loadSnapshot_tooLarge`, `deleteListed_unlisted` and `createTrace_malformed`: a snapshot
  with a part too large for one request, an object the PLC does not list and a trace job with
  malformed bytes are refused before anything is sent.
-/

namespace LeanS7CommPlus
namespace OperationsIO

open LeanS7 ClientIO SessionOps

theorem request_sends (client : Client) (request : Request) :
    Sends (traceOps.request client request) (frameOf client request) :=
  sends_bind (sends_step _ _ (fun _ => none)) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem request_ok {client next : Client} {request : Request} {body : ByteArray} {t t' : Trace}
    (h : traceOps.request client request t = .ok (next, body) t') :
    ∃ payload t₁, stepOf client request t = .ok (next, payload) t₁ ∧
      next.replyBody request.function payload = .ok body := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨value, t₂, hb, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₁, hs, (orFailTextW_ok hb).1⟩

theorem readWith_sends (client : Client) (request : Request) (read : ByteArray → Except String α) :
    Sends (traceOps.readWith client request read) (frameOf client request) :=
  sends_bind (request_sends _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readWith_ok {client next : Client} {request : Request} {read : ByteArray → Except String α} {value : α}
    {t t' : Trace} (h : traceOps.readWith client request read t = .ok (next, value) t') :
    ∃ payload t₁ body, stepOf client request t = .ok (next, payload) t₁ ∧
      next.replyBody request.function payload = .ok body ∧ read body = .ok value := by
  obtain ⟨⟨stepped, body⟩, t₁, hr, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hb⟩ := request_ok hr
  obtain ⟨value', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, body, hs, hb, (orFailTextW_ok hc).1⟩

theorem exploreWith_sends (client : Client) (object : UInt32) (attributes : List UInt32)
    (read : List Item → Except String α) :
    Sends (traceOps.exploreWith client object attributes read) (frameOf client (.explore object attributes)) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem exploreWith_ok {client next : Client} {object : UInt32} {attributes : List UInt32}
    {read : List Item → Except String α} {value : α} {t t' : Trace}
    (h : traceOps.exploreWith client object attributes read t = .ok (next, value) t') :
    ∃ payload t₁ items, stepOf client (.explore object attributes) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧ read items = .ok value := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨value', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, (orFailTextW_ok hc).1⟩

/-! ## The operations of one request -/

theorem readCycleTime_sends (client : Client) :
    Sends (traceOps.readCycleTime client)
      (frameOf client (.readVariables CpuUsage.execUnitId CpuUsage.cycleTimeVariables (traceOps.qualifierForm client))) :=
  readWith_sends _ _ _

theorem readLimits_sends (client : Client) :
    Sends (traceOps.readLimits client)
      (frameOf client (.read (CpuUsage.limitsRequest (traceOps.qualifierForm client)))) :=
  readWith_sends _ _ _

theorem readProgramStructure_sends (client : Client) :
    Sends (traceOps.readProgramStructure client)
      (frameOf client (.explore ProgramStructure.structureId [ProgramStructure.structureAttribute])) :=
  exploreWith_sends _ _ _ _

theorem readAlarmClasses_sends (client : Client) :
    Sends (traceOps.readAlarmClasses client)
      (frameOf client (.explore ObjectId.thePlcProgram [AlarmClasses.descriptionAttribute])) :=
  exploreWith_sends _ _ _ _

theorem readLanguages_sends (client : Client) :
    Sends (traceOps.readLanguages client)
      (frameOf client (.explore TextLibrary.containerId [TextLibrary.languagesAttribute])) :=
  exploreWith_sends _ _ _ _

theorem readTraces_sends (client : Client) (withResults : Bool) :
    Sends (traceOps.readTraces client withResults)
      (frameOf client (.explore Traces.jobContainerId
        (Traces.traceAttributes ++ if withResults then Traces.traceResultAttributes else []))) :=
  exploreWith_sends _ _ _ _

/-- Enabling or disabling a trace job is one SetVariable of its enabled variable. -/
theorem setTraceEnabled_sends (client : Client) (trace : UInt32) (enabled : Bool) :
    Sends (traceOps.setTraceEnabled client trace enabled)
      (frameOf client (.setVariableOf trace Traces.enabledConfigured
        (PValue.bool (if enabled then 1 else 0)).encode)) :=
  sends_bind (readWith_sends _ _ _) fun _ => silent_pure _

/-! ## What is refused before anything is sent -/

/-- A snapshot with a part that does not fit in one request is refused with nothing sent. -/
theorem loadSnapshot_tooLarge (client : Client) (block : Snapshot.DataBlock) (maxRequestBytes : Nat)
    {part : Snapshot.Part} (h : Snapshot.tooLarge block maxRequestBytes (traceOps.frameOverhead client) = some part) :
    Silent (traceOps.loadSnapshot client block maxRequestBytes) := by
  unfold SessionOps.loadSnapshot
  rw [h]
  exact silent_failW _

/-- Deleting an object the PLC did not list sends nothing. -/
theorem deleteListed_unlisted (client : Client) (object : UInt32) (listed : List UInt32)
    (h : listed.contains object = false) : Silent (traceOps.deleteListed client object listed) := by
  intro t
  unfold SessionOps.deleteListed
  simp only [h, Bool.not_false, ite_true]
  rfl

/-- A trace job whose bytes `Traces.checkBytes` refuses is not sent. -/
theorem createTrace_malformed (client : Client) (job : Traces.TraceJob) {message : String}
    (h : Traces.checkBytes [("request", job.request), ("trigger", job.trigger),
      ("interpretation", job.interpretation)] = .error message) :
    Silent (traceOps.createTrace client job) := by
  intro t
  unfold SessionOps.createTrace
  rw [h]
  rfl

end OperationsIO
end LeanS7CommPlus
