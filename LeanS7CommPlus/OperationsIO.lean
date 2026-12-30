import LeanS7CommPlus.ClientIO

/-!
# What the client's operations do on the wire

The operations of `SessionOps` (`readDb`, `writeDb`, `readArea`, `writeArea`,
`readSymbolicResult`, `listDataBlocks`, `readCpuState`, `readBlockProperties`, `readClock`,
`setClock`, `requestOperatingState`, `typeInformation`) are written once, for any monad.
`PlcSession.readDb` and the rest run them in `IO` on a session's own exchanges; here they run
on the plain client's exchanges over a recorded trace (`Client.wireOps traceWire`), so these
theorems are about the code the client runs, for every reply a controller or an attacker
can send:

* `OperationsIO.readBlob_sends` and its siblings — each operation sends exactly one frame,
  the one `Client.prepare` makes of the operation's request (a GetMultiVariables of the
  address, a SetMultiVariables of the bytes as one BLOB, an EXPLORE of the object with its
  attribute list, a GetVarSubstreamed or SetVariable of the address), whether it then
  succeeds or fails; a request the session's phase does not allow sends nothing.
* `OperationsIO.readBlob_ok` and its siblings — when an operation succeeds, it took one
  step (`ClientIO.step_ok` then says what reply that step accepted), and its result is what
  the operation's pure reader (`blobOfResults`, `writeReplyAccepted`, `symbolicOfResults`,
  `exploreItems` with `readCpuState`, `blockProperties` or `collectDataBlocks`,
  `clockOfReply`, `clockWriteAccepted`, `operatingStateReturnValue`) makes of that reply.
  In particular a write returns only when the reply's return value is zero and it lists no
  item error, and a read returns only the bytes of a single BLOB result.

The operations that take several requests are in `MultiIO` and `SubscriptionIO`
(including `PlcSession.setOperatingState`, which waits on the clock).
-/

namespace LeanS7CommPlus
namespace OperationsIO

open LeanS7 ClientIO

/-- The plain client's operations on a recorded trace. -/
abbrev traceOps : SessionOps Client TraceM := Client.wireOps traceWire

/-- `x` sends `frame?`'s frame once, or nothing, whatever it receives. -/
def Sends (x : TraceM α) (frame? : Option ByteArray) : Prop :=
  ∀ t, (after (x t)).sent = match frame? with
    | some frame => t.sent.push frame
    | none => t.sent

theorem sends_bind {x : TraceM α} {f : α → TraceM β} {frame? : Option ByteArray}
    (hx : Sends x frame?) (hf : ∀ a, Silent (f a)) : Sends (x >>= f) frame? := by
  intro t
  show (after (EStateM.bind x f t)).sent = _
  unfold EStateM.bind
  have := hx t
  cases h : x t with
  | ok a t' => simp only [h, after] at this ⊢; exact (hf a t').trans this
  | error e t' => simp only [h, after] at this ⊢; exact this

/-- One step as the operations take it, with no session id read from the reply. -/
abbrev stepOf (client : Client) (request : Request) : TraceM (Client × ByteArray) :=
  client.stepW traceWire request (fun _ => none)

/-- The frame `Client.prepare` makes of a request, if the session's phase allows it. -/
def frameOf (client : Client) (request : Request) : Option ByteArray :=
  (client.prepare request).map (·.1)

theorem sends_step (client : Client) (request : Request) (sessionId : ByteArray → Option UInt32) :
    Sends (client.stepW traceWire request sessionId) (frameOf client request) := by
  intro t
  rw [step_sends]
  unfold frameOf
  cases client.prepare request <;> rfl

theorem silent_orFailW [Repr ε] (label : String) (result : Except ε α) :
    Silent (orFailW label result : TraceM α) := by
  unfold orFailW; split
  · exact silent_pure _
  · exact silent_failW _

theorem orFailW_ok [Repr ε] {label : String} {result : Except ε α} {a : α} {t t' : Trace}
    (h : (orFailW label result : TraceM α) t = .ok a t') : result = .ok a ∧ t' = t := by
  unfold orFailW at h
  cases hr : result with
  | ok value => rw [hr] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | error e => rw [hr] at h; exact absurd h failW_not_ok

theorem orFailTextW_ok {result : Except String α} {a : α} {t t' : Trace}
    (h : (orFailTextW result : TraceM α) t = .ok a t') : result = .ok a ∧ t' = t := by
  unfold orFailTextW at h
  cases hr : result with
  | ok value => rw [hr] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | error e => rw [hr] at h; exact absurd h failW_not_ok

/-! ## The exchanges -/

theorem readExchange_sends (client : Client) (request : ReadRequest) :
    Sends (traceOps.readExchange client request) (frameOf client (.read request)) :=
  sends_bind (sends_step _ _ (fun _ => none)) fun _ =>
    silent_bind (silent_orFailW _ _) fun _ => silent_pure _

theorem readExchange_ok {client next : Client} {request : ReadRequest} {reply : ReadReply} {t t' : Trace}
    (h : traceOps.readExchange client request t = .ok (next, reply) t') :
    ∃ payload t₁, stepOf client (.read request) t = .ok (next, payload) t₁ ∧
      decodeWithIntegrity (next.responseIntegrity FunctionCode.getMultiVariables) decodeReadReply payload =
        .ok reply := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨decoded, t₂, hd, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₁, hs, (orFailW_ok hd).1⟩

theorem writeExchange_sends (client : Client) (request : WriteRequest) :
    Sends (traceOps.writeExchange client request) (frameOf client (.write request)) :=
  sends_bind (sends_step _ _ (fun _ => none)) fun _ =>
    silent_bind (silent_orFailW _ _) fun _ => silent_pure _

theorem writeExchange_ok {client next : Client} {request : WriteRequest} {reply : WriteReply} {t t' : Trace}
    (h : traceOps.writeExchange client request t = .ok (next, reply) t') :
    ∃ payload t₁, stepOf client (.write request) t = .ok (next, payload) t₁ ∧
      decodeWithIntegrity (next.responseIntegrity FunctionCode.setMultiVariables) decodeWriteReply payload =
        .ok reply := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨decoded, t₂, hd, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₁, hs, (orFailW_ok hd).1⟩

theorem explore_sends (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    Sends (traceOps.explore client exploreId attributes) (frameOf client (.explore exploreId attributes)) := by
  refine sends_bind (sends_step _ _ (fun _ => none)) fun ⟨_, _⟩ => ?_
  dsimp only
  split
  · exact silent_pure _
  · exact silent_failW _

theorem explore_ok {client next : Client} {exploreId : UInt32} {attributes : List UInt32} {items : List Item}
    {t t' : Trace} (h : traceOps.explore client exploreId attributes t = .ok (next, items) t') :
    ∃ payload t₁, stepOf client (.explore exploreId attributes) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  refine ⟨payload, t₁, ?_⟩
  dsimp only at h
  cases hx : exploreItems payload (stepped.peer == .controller) stepped.exploreIdentified with
  | ok value =>
    rw [hx] at h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    exact ⟨hs, hx⟩
  | error message => rw [hx] at h; exact absurd h failW_not_ok

theorem getVariable_sends (client : Client) (objectId address : UInt32) :
    Sends (traceOps.getVariable client objectId address) (frameOf client (.getVariableOf objectId address)) :=
  sends_step _ _ (fun _ => none)

theorem setVariable_sends (client : Client) (objectId address : UInt32) (value : ByteArray) :
    Sends (traceOps.setVariable client objectId address value)
      (frameOf client (.setVariableOf objectId address value)) :=
  sends_step _ _ (fun _ => none)

/-! ## Reads and writes of byte ranges -/

theorem readBlob_sends (client : Client) (address : ItemAddress) :
    Sends (traceOps.readBlob client address)
      (frameOf client (.read (blobReadRequest client.qualifierForm address))) :=
  sends_bind (readExchange_sends _ _) fun ⟨_, _⟩ =>
    silent_bind (silent_orFailW _ _) fun _ => silent_bind (silent_orFailText _) fun _ => silent_pure _

/-- A successful read of a byte range took one GetMultiVariables step of exactly the
    address, and returns the bytes of the reply's single BLOB result. -/
theorem readBlob_ok {client next : Client} {address : ItemAddress} {data : ByteArray} {t t' : Trace}
    (h : traceOps.readBlob client address t = .ok (next, data) t') :
    ∃ payload t₁ reply results,
      stepOf client (.read (blobReadRequest client.qualifierForm address)) t = .ok (next, payload) t₁ ∧
      decodeWithIntegrity (next.responseIntegrity FunctionCode.getMultiVariables) decodeReadReply payload =
        .ok reply ∧
      reply.results 1 = .ok results ∧ blobOfResults results = .ok data := by
  obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hd⟩ := readExchange_ok hx
  obtain ⟨results, t₂, hr, h⟩ := bind_ok h
  obtain ⟨data', t₃, hb, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, reply, results, hs, hd, (orFailW_ok hr).1, (orFailTextW_ok hb).1⟩

theorem sizedBytes_ok {size : UInt32} {data out : ByteArray} (h : sizedBytes size data = .ok out) :
    out = data ∧ out.size = size.toNat := by
  unfold sizedBytes at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem readSizedBlob_sends (client : Client) (address : ItemAddress) (size : UInt32) :
    Sends (traceOps.readSizedBlob client address size)
      (frameOf client (.read (blobReadRequest client.qualifierForm address))) :=
  sends_bind (readBlob_sends _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

/-- A successful sized read is a successful `readBlob` that returned exactly `size` bytes. -/
theorem readSizedBlob_ok {client next : Client} {address : ItemAddress} {size : UInt32} {data : ByteArray}
    {t t' : Trace} (h : traceOps.readSizedBlob client address size t = .ok (next, data) t') :
    ∃ t₁, traceOps.readBlob client address t = .ok (next, data) t₁ ∧ data.size = size.toNat := by
  obtain ⟨⟨stepped, raw⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨checked, t₂, hs, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  obtain ⟨rfl, hsize⟩ := sizedBytes_ok (orFailTextW_ok hs).1
  exact ⟨t₁, hx, hsize⟩

theorem readDb_ok_size {client next : Client} {db : UInt16} {start size : UInt32} {data : ByteArray}
    {t t' : Trace} (h : traceOps.readDb client db start size t = .ok (next, data) t') :
    data.size = size.toNat :=
  (readSizedBlob_ok h).choose_spec.2

theorem readArea_ok_size {client next : Client} {area : ControllerArea} {start size : UInt32} {data : ByteArray}
    {t t' : Trace} (h : traceOps.readArea client area start size t = .ok (next, data) t') :
    data.size = size.toNat :=
  (readSizedBlob_ok h).choose_spec.2

theorem readDb_sends (client : Client) (db : UInt16) (start size : UInt32) :
    Sends (traceOps.readDb client db start size)
      (frameOf client (.read (blobReadRequest client.qualifierForm (ItemAddress.db db start size)))) :=
  readSizedBlob_sends _ _ _

theorem readArea_sends (client : Client) (area : ControllerArea) (start size : UInt32) :
    Sends (traceOps.readArea client area start size)
      (frameOf client (.read (blobReadRequest client.qualifierForm (ItemAddress.area area.rid start size)))) :=
  readSizedBlob_sends _ _ _

theorem writeBlob_sends (client : Client) (address : ItemAddress) (data : ByteArray) :
    Sends (traceOps.writeBlob client address data)
      (frameOf client (.write (blobWriteRequest client.qualifierForm address data))) :=
  sends_bind (writeExchange_sends _ _) fun ⟨_, _⟩ =>
    silent_bind (silent_orFailText _) fun _ => silent_pure _

/-- A successful write of a byte range took one SetMultiVariables step that writes exactly
    the bytes, as one BLOB, to the address, and the reply's return value was zero with no
    item error. -/
theorem writeBlob_ok {client next : Client} {address : ItemAddress} {data : ByteArray} {t t' : Trace}
    (h : traceOps.writeBlob client address data t = .ok next t') :
    ∃ payload t₁ reply,
      stepOf client (.write (blobWriteRequest client.qualifierForm address data)) t =
        .ok (next, payload) t₁ ∧
      decodeWithIntegrity (next.responseIntegrity FunctionCode.setMultiVariables) decodeWriteReply payload =
        .ok reply ∧
      writeReplyAccepted reply = .ok () := by
  obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hd⟩ := writeExchange_ok hx
  obtain ⟨u, t₂, ha, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, reply, hs, hd, (orFailTextW_ok ha).1⟩

theorem writeReplyAccepted_ok {reply : WriteReply} (h : writeReplyAccepted reply = .ok ()) :
    reply.returnValue = 0 ∧ reply.errors.head? = none := by
  unfold writeReplyAccepted at h
  split at h
  · cases h
  · rename_i hr
    refine ⟨by simpa using hr, ?_⟩
    cases hh : reply.errors.head? with
    | none => rfl
    | some e => rw [hh] at h; cases h

theorem writeDb_sends (client : Client) (db : UInt16) (start : UInt32) (data : ByteArray) :
    Sends (traceOps.writeDb client db start data)
      (frameOf client (.write (blobWriteRequest client.qualifierForm
        (ItemAddress.db db start (UInt32.ofNat data.size)) data))) :=
  writeBlob_sends _ _ _

theorem writeArea_sends (client : Client) (area : ControllerArea) (start : UInt32) (data : ByteArray) :
    Sends (traceOps.writeArea client area start data)
      (frameOf client (.write (blobWriteRequest client.qualifierForm
        (ItemAddress.area area.rid start (UInt32.ofNat data.size)) data))) :=
  writeBlob_sends _ _ _

theorem readSymbolicResult_sends (client : Client) (accessArea : UInt32) (lids : List UInt32) :
    Sends (traceOps.readSymbolicResult client accessArea lids)
      (frameOf client (.read (blobReadRequest client.qualifierForm (ItemAddress.symbolic accessArea lids)))) :=
  sends_bind (readExchange_sends _ _) fun ⟨_, _⟩ =>
    silent_bind (silent_orFailW _ _) fun _ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readSymbolicResult_ok {client next : Client} {accessArea : UInt32} {lids : List UInt32}
    {result : Except String Value} {t t' : Trace}
    (h : traceOps.readSymbolicResult client accessArea lids t = .ok (next, result) t') :
    ∃ payload t₁ reply results,
      stepOf client (.read (blobReadRequest client.qualifierForm (ItemAddress.symbolic accessArea lids))) t =
        .ok (next, payload) t₁ ∧
      decodeWithIntegrity (next.responseIntegrity FunctionCode.getMultiVariables) decodeReadReply payload =
        .ok reply ∧
      reply.results 1 = .ok results ∧ symbolicOfResults results = .ok result := by
  obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hd⟩ := readExchange_ok hx
  obtain ⟨results, t₂, hr, h⟩ := bind_ok h
  obtain ⟨result', t₃, hb, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, reply, results, hs, hd, (orFailW_ok hr).1, (orFailTextW_ok hb).1⟩

/-! ## Operations on an EXPLORE -/

theorem listDataBlocks_sends (client : Client) :
    Sends (traceOps.listDataBlocks client)
      (frameOf client (.explore ObjectId.thePlcProgram [AttributeId.objectVariableTypeName, AttributeId.blockNumber])) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_pure _

theorem listDataBlocks_ok {client next : Client} {blocks : List (UInt32 × String × UInt32)} {t t' : Trace}
    (h : traceOps.listDataBlocks client t = .ok (next, blocks) t') :
    ∃ payload t₁ items,
      stepOf client
        (.explore ObjectId.thePlcProgram [AttributeId.objectVariableTypeName, AttributeId.blockNumber]) t =
        .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧
      collectDataBlocks items 0 none = blocks := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, rfl⟩

theorem readCpuState_sends (client : Client) :
    Sends (traceOps.readCpuState client) (frameOf client (.explore cpuExecUnitId [])) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readCpuState_ok {client next : Client} {state : CpuState} {t t' : Trace}
    (h : traceOps.readCpuState client t = .ok (next, state) t') :
    ∃ payload t₁ items,
      stepOf client (.explore cpuExecUnitId []) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧
      LeanS7CommPlus.readCpuState items = .ok state := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨state', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, (orFailTextW_ok hc).1⟩

theorem readBlockProperties_sends (client : Client) (relationId : UInt32) :
    Sends (traceOps.readBlockProperties client relationId)
      (frameOf client (.explore relationId blockPropertyAttributes)) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readBlockProperties_ok {client next : Client} {relationId : UInt32} {properties : BlockProperties}
    {t t' : Trace} (h : traceOps.readBlockProperties client relationId t = .ok (next, properties) t') :
    ∃ payload t₁ items,
      stepOf client (.explore relationId blockPropertyAttributes) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧
      LeanS7CommPlus.blockProperties relationId items = .ok properties := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨properties', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, (orFailTextW_ok hc).1⟩

theorem readStationName_sends (client : Client) :
    Sends (traceOps.readStationName client) (frameOf client (.explore Network.stationId [Network.stationNameAttribute])) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readStationName_ok {client next : Client} {name : Option String} {t t' : Trace}
    (h : traceOps.readStationName client t = .ok (next, name) t') :
    ∃ payload t₁ items,
      stepOf client (.explore Network.stationId [Network.stationNameAttribute]) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧
      Network.stationName items = .ok name := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨name', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, (orFailTextW_ok hc).1⟩

theorem readNetworkParameters_sends (client : Client) :
    Sends (traceOps.readNetworkParameters client) (frameOf client (.explore Network.parametersId [Network.parametersAttribute])) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readNetworkParameters_ok {client next : Client} {parameters : Network.Parameters} {t t' : Trace}
    (h : traceOps.readNetworkParameters client t = .ok (next, parameters) t') :
    ∃ payload t₁ items,
      stepOf client (.explore Network.parametersId [Network.parametersAttribute]) t = .ok (next, payload) t₁ ∧
      exploreItems payload (next.peer == .controller) next.exploreIdentified = .ok items ∧
      Network.networkParameters items = .ok parameters := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨payload, t₀, hs, hi⟩ := explore_ok hx
  obtain ⟨parameters', t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₀, items, hs, hi, (orFailTextW_ok hc).1⟩

theorem typeInformation_sends (client : Client) :
    Sends (traceOps.typeInformation client) (frameOf client (.explore ObjectId.typeInfoContainer [])) :=
  sends_bind (explore_sends _ _ _) fun ⟨_, _⟩ => silent_pure _

/-! ## Operations on one variable -/

theorem readClock_sends (client : Client) :
    Sends (traceOps.readClock client) (frameOf client (.getVariableOf cpuCommonObject clockAddress)) :=
  sends_bind (getVariable_sends _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

theorem readClock_ok {client next : Client} {nanoseconds : UInt64} {t t' : Trace}
    (h : traceOps.readClock client t = .ok (next, nanoseconds) t') :
    ∃ payload t₁,
      stepOf client (.getVariableOf cpuCommonObject clockAddress) t = .ok (next, payload) t₁ ∧
      clockOfReply payload = .ok nanoseconds := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨n, t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  exact ⟨payload, t₁, hs, (orFailTextW_ok hc).1⟩

theorem setClock_sends (client : Client) (nanoseconds : UInt64) :
    Sends (traceOps.setClock client nanoseconds)
      (frameOf client (.setVariableOf cpuCommonObject clockAddress (clockWritePayloadValue nanoseconds))) :=
  sends_bind (setVariable_sends _ _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

/-- A successful clock write took one SetVariable step of exactly the encoded time, and the
    controller answered with return value zero. -/
theorem setClock_ok {client next : Client} {nanoseconds : UInt64} {t t' : Trace}
    (h : traceOps.setClock client nanoseconds t = .ok next t') :
    ∃ payload t₁,
      stepOf client (.setVariableOf cpuCommonObject clockAddress (clockWritePayloadValue nanoseconds)) t =
        .ok (next, payload) t₁ ∧
      decodeReturnValue payload = .ok 0 := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨u, t₂, hc, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  cases he
  refine ⟨payload, t₁, hs, ?_⟩
  have hc := (orFailTextW_ok hc).1
  unfold clockWriteAccepted at hc
  split at hc
  · assumption
  · cases hc
  · cases hc

theorem requestOperatingState_sends (client : Client) (request : OperatingStateRequest) :
    Sends (traceOps.requestOperatingState client request)
      (frameOf client (.setVariableOf cpuExecUnitId operatingStateRequestAddress (PValue.dint request.code).encode)) :=
  sends_bind (setVariable_sends _ _ _ _) fun ⟨_, _⟩ => silent_bind (silent_orFailText _) fun _ => silent_pure _

/-! ## The same code in IO

`PlcSession.readDb` and the others are the `SessionOps` operations on `PlcSession.ops`. For
the plain client, each of those exchanges, on the session it is given, is the exchange of
`Client.wireOps` on that client's socket, so the theorems above are about the code it runs
in `IO`. -/

theorem readExchange_io (client : Client) :
    (PlcSession.ops Client).readExchange client = (Client.wireOps client.ioWire).readExchange client := rfl

theorem writeExchange_io (client : Client) :
    (PlcSession.ops Client).writeExchange client = (Client.wireOps client.ioWire).writeExchange client := rfl

theorem explore_io (client : Client) :
    (PlcSession.ops Client).explore client = (Client.wireOps client.ioWire).explore client := rfl

theorem getVariable_io (client : Client) :
    (PlcSession.ops Client).getVariable client = (Client.wireOps client.ioWire).getVariable client := rfl

theorem setVariable_io (client : Client) :
    (PlcSession.ops Client).setVariable client = (Client.wireOps client.ioWire).setVariable client := rfl

theorem qualifierForm_io (client : Client) :
    (PlcSession.ops Client).qualifierForm client = (Client.wireOps client.ioWire).qualifierForm client := rfl

theorem readDb_io (client : Client) (db : UInt16) (start size : UInt32) :
    PlcSession.readDb client db start size = (Client.wireOps client.ioWire).readDb client db start size := by
  unfold PlcSession.readDb SessionOps.readDb SessionOps.readSizedBlob SessionOps.readBlob
  rw [readExchange_io, qualifierForm_io]

theorem writeDb_io (client : Client) (db : UInt16) (start : UInt32) (data : ByteArray) :
    PlcSession.writeDb client db start data = (Client.wireOps client.ioWire).writeDb client db start data := by
  unfold PlcSession.writeDb SessionOps.writeDb SessionOps.writeBlob
  rw [writeExchange_io, qualifierForm_io]

end OperationsIO
end LeanS7CommPlus
