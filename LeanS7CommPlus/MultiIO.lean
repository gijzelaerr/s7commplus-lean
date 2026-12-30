import LeanS7CommPlus.SessionKeyIO
import LeanS7CommPlus.Multi

/-!
# What the multi-request operations do on the wire

The operations that take several requests (batch reads and writes, reads and writes of
tags by name, the tag list, the CPU's identification) are written once, for any monad, on
`SessionOps`, like the single-request ones of `OperationsIO`. Here they run on the plain
client's exchanges over a recorded trace (`OperationsIO.traceOps`), so these theorems are
about the code the client runs, for every reply a controller or an attacker can send. Each
says, for a run that succeeds, exactly which requests went out, in order, as
`SessionKeyIO.SentRequests` (one frame per request, each the frame `Client.prepare`
makes of that request), and what the result was made of:

* `MultiIO.readItems_ok`, `MultiIO.writeItems_ok` — a batch sends the planned requests
  (`planReads`, `planWrites`) for the session's qualifier form and frame overhead, each once
  and in order, and nothing else; a write's every reply listed no error for its request as
  a whole. `MultiIO.readDbMulti_ok` and the other batch operations are these.
* `MultiIO.resolveTagLeaves_ok` — resolving tag names sends the data-block list, one read
  of LID 1 for each data block that can hold one of the tags (`tagBlocks`), and the type
  information, and the result is what `resolveTagsIn` makes of those replies; with
  `MultiIO.resolveTagsIn_only` each tag is the only one of the program with its name.
* `MultiIO.readTags_ok`, `MultiIO.writeTags_ok`, `MultiIO.writeTagsTyped_ok` — the
  resolution, then the planned batch of the resolved variables; a write by raw bytes sends
  nothing after the resolution unless `tagWriteValues` gave every tag its typed value.
* `MultiIO.readTag_ok` — the resolution, then one read. `MultiIO.allTags_ok` — the tag list
  reads LID 1 of exactly the data blocks with a number and an area, in the listed order.
* `MultiIO.readIdentification_ok` — the I&M0 to I&M3 records and the module name, five
  GetVarSubstreamed requests in this order.
* Every run that succeeds leaves the session plain or keyed as it found it (`SameKind`),
  so the qualifier form and the frame overhead the batches are planned with do not change
  between requests.

Subscriptions, alarms and the operating-state change are in `SubscriptionIO`. Not covered
here: the comments and the TLS client's exchanges.
-/

namespace LeanS7CommPlus
namespace MultiIO

open LeanS7 ClientIO OperationsIO SessionKeyIO

/-! ## Sessions of the same kind -/

/-- `next` is plain, keyed or inside TLS as `client` is, so it has the same qualifier form and frame
    overhead. -/
def SameKind (client next : Client) : Prop :=
  next.keyed.isSome = client.keyed.isSome ∧ next.tls.isSome = client.tls.isSome

theorem SameKind.refl (client : Client) : SameKind client client := ⟨rfl, rfl⟩

theorem SameKind.trans {a b c : Client} (h₁ : SameKind a b) (h₂ : SameKind b c) : SameKind a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem SameKind.qualifierForm {a b : Client} (h : SameKind a b) : b.qualifierForm = a.qualifierForm := by
  unfold Client.qualifierForm Client.identified; rw [h.1, h.2]

theorem SameKind.frameOverhead {a b : Client} (h : SameKind a b) : b.frameOverhead = a.frameOverhead := by
  unfold Client.frameOverhead Client.identified; rw [h.1, h.2]

theorem prepare_keyed {client : Client} {request : Request} {frame : ByteArray} {header : RequestHeader}
    {sent : Session} {keyed : Option Keyed} (h : client.prepare request = some (frame, header, sent, keyed)) :
    keyed.isSome = client.keyed.isSome := by
  unfold Client.prepare at h
  cases hk : client.keyed with
  | none =>
    rw [hk] at h
    dsimp only at h
    split at h <;>
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, -, he⟩ := h
      cases he; rfl
  | some k =>
    rw [hk] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, -, he⟩ := h
    cases he; rfl

/-! ## One request -/

theorem sentRequests_silent {t t₁ t' : Trace} {requests : List Request}
    (h : SentRequests t t₁ requests) (h' : t'.sent = t₁.sent) : SentRequests t t' requests := by
  obtain ⟨frames, e, a⟩ := h
  exact ⟨frames, by rw [h', e], a⟩

/-- A step sends its request and keeps the session's kind. -/
theorem step_sent {client next : Client} {request : Request} {sessionId : ByteArray → Option UInt32}
    {t t' : Trace} {payload : ByteArray}
    (h : client.stepW traceWire request sessionId t = .ok (next, payload) t') :
    SentRequests t t' [request] ∧ SameKind client next := by
  refine ⟨sentRequests_step h, ?_⟩
  obtain ⟨_, _, _, _, _, hp, -⟩ := step_ok h
  exact ⟨prepare_keyed hp, by rw [step_tls h]; exact Option.isSome_map⟩

/-- `f` succeeds only after sending `request` of its argument, once, and keeps the
    session's kind. -/
def OneRequest (f : Client → ρ → TraceM (Client × β)) (request : ρ → Request) : Prop :=
  ∀ {client next : Client} {r : ρ} {b : β} {t t' : Trace},
    f client r t = .ok (next, b) t' → SentRequests t t' [request r] ∧ SameKind client next

theorem readExchange_one : OneRequest traceOps.readExchange Request.read := by
  intro client next r b t t' h
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨decoded, t₂, hd, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  obtain ⟨hsent, hk⟩ := step_sent hs
  exact ⟨sentRequests_silent hsent (by rw [← ht, (orFailW_ok hd).2]), hk⟩

theorem writeExchange_one : OneRequest traceOps.writeExchange Request.write := by
  intro client next r b t t' h
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨decoded, t₂, hd, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  obtain ⟨hsent, hk⟩ := step_sent hs
  exact ⟨sentRequests_silent hsent (by rw [← ht, (orFailW_ok hd).2]), hk⟩

theorem explore_sent {client next : Client} {exploreId : UInt32} {attributes : List UInt32} {items : List Item}
    {t t' : Trace} (h : traceOps.explore client exploreId attributes t = .ok (next, items) t') :
    SentRequests t t' [.explore exploreId attributes] ∧ SameKind client next := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨hsent, hk⟩ := step_sent hs
  dsimp only at h
  cases hx : exploreItems payload (stepped.peer == .controller) stepped.exploreIdentified with
  | ok value =>
    rw [hx] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he
    exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩
  | error message => rw [hx] at h; exact absurd h failW_not_ok

theorem getVariable_sent {client next : Client} {objectId address : UInt32} {payload : ByteArray}
    {t t' : Trace} (h : traceOps.getVariable client objectId address t = .ok (next, payload) t') :
    SentRequests t t' [.getVariableOf objectId address] ∧ SameKind client next :=
  step_sent (sessionId := fun _ => none) h

/-- The request that reads LID 1 of an access area: its type-info id. -/
def typeInfoRequest (form : QualifierForm) (area : UInt32) : Request :=
  .read (blobReadRequest form (ItemAddress.symbolic area [1]))

/-- The EXPLORE `listDataBlocks` sends. -/
def dataBlocksRequest : Request :=
  .explore ObjectId.thePlcProgram [AttributeId.objectVariableTypeName, AttributeId.blockNumber]

/-- The EXPLORE `typeInformation` sends. -/
def typeInformationRequest : Request := .explore ObjectId.typeInfoContainer []

theorem listDataBlocks_sent {client next : Client} {blocks : List (UInt32 × String × UInt32)} {t t' : Trace}
    (h : traceOps.listDataBlocks client t = .ok (next, blocks) t') :
    SentRequests t t' [dataBlocksRequest] ∧ SameKind client next := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  obtain ⟨hsent, hk⟩ := explore_sent hx
  exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩

theorem typeInformation_sent {client next : Client} {types : List TypeObject} {t t' : Trace}
    (h : traceOps.typeInformation client t = .ok (next, types) t') :
    SentRequests t t' [typeInformationRequest] ∧ SameKind client next := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  obtain ⟨hsent, hk⟩ := explore_sent hx
  exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩

theorem readSymbolicResult_sent {client next : Client} {area : UInt32} {lids : List UInt32}
    {result : Except String Value} {t t' : Trace}
    (h : traceOps.readSymbolicResult client area lids t = .ok (next, result) t') :
    SentRequests t t' [.read (blobReadRequest client.qualifierForm (ItemAddress.symbolic area lids))] ∧
      SameKind client next := by
  obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨hsent, hk⟩ := readExchange_one hx
  obtain ⟨results, t₂, hr, h⟩ := bind_ok h
  obtain ⟨result', t₃, hb, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  exact ⟨sentRequests_silent hsent (by rw [← ht, (orFailTextW_ok hb).2, (orFailW_ok hr).2]), hk⟩

theorem typeInfoIdResult_sent {client next : Client} {area : UInt32} {result : Except String UInt32}
    {t t' : Trace} (h : traceOps.typeInfoIdResult client area t = .ok (next, result) t') :
    SentRequests t t' [typeInfoRequest client.qualifierForm area] ∧ SameKind client next := by
  obtain ⟨⟨stepped, r⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  obtain ⟨hsent, hk⟩ := readSymbolicResult_sent hx
  exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩

theorem typeInfoId_sent {client next : Client} {area typeId : UInt32} {t t' : Trace}
    (h : traceOps.typeInfoId client area t = .ok (next, typeId) t') :
    SentRequests t t' [typeInfoRequest client.qualifierForm area] ∧ SameKind client next := by
  obtain ⟨⟨stepped, r⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨hsent, hk⟩ := typeInfoIdResult_sent hx
  obtain ⟨id, t₂, hb, h⟩ := bind_ok h
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  exact ⟨sentRequests_silent hsent (by rw [← ht, (orFailTextW_ok hb).2]), hk⟩

/-! ## Batches -/

theorem planOrThrow_ok {ρ : Type} {plan : Except String (List ρ)} {requests : List ρ} {t t' : Trace}
    (h : (planOrThrow plan : TraceM (List ρ)) t = .ok requests t') : plan = .ok requests ∧ t' = t := by
  unfold planOrThrow at h
  cases hp : plan with
  | ok value => rw [hp] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | error e => rw [hp] at h; cases h

theorem orThrow_ok {ε α : Type} [Repr ε] {label : String} {result : Except ε α} {a : α} {t t' : Trace}
    (h : (orThrow label result : TraceM α) t = .ok a t') : result = .ok a ∧ t' = t := by
  unfold orThrow at h
  cases hr : result with
  | ok value => rw [hr] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩
  | error e => rw [hr] at h; cases h

/-- Requests sent one after the other each send their request: all of them, in order. -/
theorem readEach_sent {f : Client → ReadRequest → TraceM (Client × ReadReply)} (hf : OneRequest f Request.read) :
    ∀ {requests : List ReadRequest} {client next : Client} {replies : List (Nat × ReadReply)} {t t' : Trace},
      readEach f client requests t = .ok (next, replies) t' →
      SentRequests t t' (requests.map .read) ∧ SameKind client next ∧
        replies.map Prod.fst = requests.map (·.addresses.length)
  | [], client, next, replies, t, t', h => by
    simp only [readEach] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he; cases ht
    exact ⟨sentRequests_nil rfl, .refl _, rfl⟩
  | request :: rest, client, next, replies, t, t', h => by
    simp only [readEach] at h
    obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
    obtain ⟨⟨last, more⟩, t₂, hr, h⟩ := bind_ok h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he; cases ht
    obtain ⟨s₁, k₁⟩ := hf hx
    obtain ⟨s₂, k₂, l₂⟩ := readEach_sent hf hr
    exact ⟨sentRequests_append s₁ s₂, k₁.trans k₂, by simp [l₂]⟩

theorem tryCatch_ok {x : TraceM α} {handler : IO.Error → TraceM α} {a : α} {t t' : Trace}
    (h : (tryCatch x handler : TraceM α) t = .ok a t') :
    x t = .ok a t' ∨ ∃ e t₁, handler e t₁ = .ok a t' := by
  change EStateM.tryCatch x handler t = _ at h
  unfold EStateM.tryCatch at h
  cases hx : x t with
  | ok a' t₁ => rw [hx] at h; left; exact h
  | error e t₁ => rw [hx] at h; right; exact ⟨e, _, h⟩

theorem throw_not_ok {e : IO.Error} {t t' : Trace} {b : α} :
    (throw e : TraceM α) t ≠ .ok b t' := fun h => by cases h

/-- Write requests sent one after the other each send their request: all of them, in
    order, and each reply listed no error for its request as a whole. -/
theorem writeEach_sent {f : Client → WriteRequest → TraceM (Client × WriteReply)} (hf : OneRequest f Request.write)
    (total : Nat) :
    ∀ {requests : List WriteRequest} {client next : Client} {answered : Nat}
      {replies : List (Nat × WriteReply)} {t t' : Trace},
      writeEach f total client answered requests t = .ok (next, replies) t' →
      SentRequests t t' (requests.map .write) ∧ SameKind client next ∧
        replies.map Prod.fst = requests.map (·.addresses.length) ∧
        ∀ entry ∈ replies, (entry.2.itemErrors entry.1).isOk
  | [], client, next, answered, replies, t, t', h => by
    simp only [writeEach] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he; cases ht
    exact ⟨sentRequests_nil rfl, .refl _, rfl, by simp⟩
  | request :: rest, client, next, answered, replies, t, t', h => by
    simp only [writeEach] at h
    obtain ⟨⟨stepped, reply⟩, t₁, hx, h⟩ := bind_ok h
    obtain ⟨⟨last, more⟩, t₂, hr, h⟩ := bind_ok h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he; cases ht
    have hbody : SentRequests t t₁ [.write request] ∧ SameKind client stepped ∧
        (reply.itemErrors request.addresses.length).isOk := by
      rcases tryCatch_ok hx with hx | ⟨e, t₀, hx⟩
      · obtain ⟨⟨n, r⟩, t₀, hs, hx⟩ := bind_ok hx
        obtain ⟨errors, t₃, hi, hx⟩ := bind_ok hx
        obtain ⟨he, ht⟩ := pure_ok hx
        cases he
        obtain ⟨hok, ht₃⟩ := orThrow_ok hi
        obtain ⟨s, k⟩ := hf hs
        refine ⟨sentRequests_silent s (by rw [← ht, ht₃]), k, ?_⟩
        simp only at hok
        rw [hok]; rfl
      · exfalso
        split at hx
        · exact throw_not_ok hx
        · exact throw_not_ok hx
    obtain ⟨s₁, k₁, e₁⟩ := hbody
    obtain ⟨s₂, k₂, l₂, e₂⟩ := writeEach_sent hf total hr
    refine ⟨sentRequests_append s₁ s₂, k₁.trans k₂, by simp [l₂], ?_⟩
    intro entry hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact e₁
    · exact e₂ entry hm


theorem readBatch_sent {client next : Client} {limits : BatchLimits} {addresses : List ItemAddress}
    {results : List ItemResult} {t t' : Trace}
    (h : readBatchWith client traceOps.readExchange limits client.frameOverhead client.qualifierForm addresses t =
      .ok (next, results) t') :
    ∃ requests replies,
      planReads limits client.frameOverhead client.qualifierForm addresses = .ok requests ∧
      SentRequests t t' (requests.map .read) ∧ SameKind client next ∧
      replies.map Prod.fst = requests.map (·.addresses.length) ∧
      batchReadResults replies = .ok results := by
  unfold readBatchWith at h
  obtain ⟨requests, t₁, hp, h₁⟩ := bind_ok h
  obtain ⟨hp, ht₁⟩ := planOrThrow_ok hp
  obtain ⟨⟨stepped, replies⟩, t₂, hr, h₂⟩ := bind_ok h₁
  obtain ⟨merged, t₃, hm, h₃⟩ := bind_ok h₂
  obtain ⟨hm, ht₃⟩ := orThrow_ok hm
  obtain ⟨he, ht'⟩ := pure_ok h₃
  cases he
  obtain ⟨s, k, l⟩ := readEach_sent readExchange_one hr
  rw [ht₁] at s
  exact ⟨requests, replies, hp, sentRequests_silent s (by rw [← ht', ht₃]), k, l, hm⟩

/-- A batch read sends exactly the planned requests for the session's qualifier form and
    frame overhead, each once and in order, and its results are the merge of their
    replies. -/
theorem readItems_ok {client next : Client} {addresses : List ItemAddress} {limits : BatchLimits}
    {results : List ItemResult} {t t' : Trace}
    (h : traceOps.readItems client addresses limits t = .ok (next, results) t') :
    ∃ requests replies,
      planReads limits client.frameOverhead client.qualifierForm addresses = .ok requests ∧
      SentRequests t t' (requests.map .read) ∧ SameKind client next ∧
      replies.map Prod.fst = requests.map (·.addresses.length) ∧
      batchReadResults replies = .ok results :=
  readBatch_sent h

/-- A batch write sends exactly the planned requests for the session's qualifier form and
    frame overhead, each once and in order; no reply refused its request as a whole, and
    the result is the merge of the replies' item errors. -/
theorem writeItems_ok {client next : Client} {items : List (ItemAddress × Value)} {limits : BatchLimits}
    {errors : List (Option UInt64)} {t t' : Trace}
    (h : traceOps.writeItems client items limits t = .ok (next, errors) t') :
    ∃ requests replies,
      planWrites limits client.frameOverhead client.qualifierForm items = .ok requests ∧
      SentRequests t t' (requests.map .write) ∧ SameKind client next ∧
      replies.map Prod.fst = requests.map (·.addresses.length) ∧
      (∀ entry ∈ replies, (entry.2.itemErrors entry.1).isOk) ∧
      batchWriteErrors replies = .ok errors := by
  unfold SessionOps.writeItems writeBatchWith at h
  obtain ⟨requests, t₁, hp, h₁⟩ := bind_ok h
  obtain ⟨hp, ht₁⟩ := planOrThrow_ok hp
  obtain ⟨⟨stepped, replies⟩, t₂, hr, h₂⟩ := bind_ok h₁
  obtain ⟨merged, t₃, hm, h₃⟩ := bind_ok h₂
  obtain ⟨hm, ht₃⟩ := orThrow_ok hm
  obtain ⟨he, ht'⟩ := pure_ok h₃
  cases he
  obtain ⟨s, k, l, e⟩ := writeEach_sent writeExchange_one _ hr
  rw [ht₁] at s
  exact ⟨requests, replies, hp, sentRequests_silent s (by rw [← ht', ht₃]), k, l, e, hm⟩

/-- What `checkSizes` accepts: every value has the size at its position. -/
theorem checkSizes_ok {sizes : List UInt32} {results : List (Except UInt64 ByteArray)}
    (h : checkSizes sizes results = .ok ()) :
    ∀ entry ∈ sizes.zip results, ∀ data, entry.2 = .ok data → data.size = entry.1.toNat := by
  induction sizes generalizing results with
  | nil => simp
  | cons size sizes ih =>
    cases results with
    | nil => simp
    | cons result results =>
      cases result with
      | error code =>
        intro entry he data hd
        rcases List.mem_cons.mp he with rfl | he
        · cases hd
        · exact ih h entry he data hd
      | ok value =>
        unfold checkSizes at h
        cases hs : sizedBytes size value with
        | error message => rw [hs] at h; cases h
        | ok out =>
          rw [hs] at h
          obtain ⟨rfl, hsize⟩ := OperationsIO.sizedBytes_ok hs
          intro entry he data hd
          rcases List.mem_cons.mp he with rfl | he
          · cases hd; exact hsize
          · exact ih h entry he data hd

theorem readDbMulti_ok {client next : Client} {ranges : List (UInt16 × UInt32 × UInt32)} {limits : BatchLimits}
    {results : List (Except UInt64 ByteArray)} {t t' : Trace}
    (h : traceOps.readDbMulti client ranges limits t = .ok (next, results) t') :
    ∃ requests,
      planReads limits client.frameOverhead client.qualifierForm
        (ranges.map fun (db, start, size) => ItemAddress.db db start size) = .ok requests ∧
      SentRequests t t' (requests.map .read) ∧ SameKind client next ∧
      ∀ entry ∈ (ranges.map fun (_, _, size) => size).zip results, ∀ data,
        entry.2 = .ok data → data.size = entry.1.toNat := by
  unfold SessionOps.readDbMulti at h
  obtain ⟨⟨stepped, items⟩, t₁, hr, h₁⟩ := bind_ok h
  obtain ⟨_, t₂, hc, h₂⟩ := bind_ok h₁
  obtain ⟨hc, ht₂⟩ := orFailTextW_ok hc
  obtain ⟨he, ht'⟩ := pure_ok h₂
  cases he
  obtain ⟨requests, -, hp, s, k, -⟩ := readItems_ok hr
  exact ⟨requests, hp, sentRequests_silent s (by rw [← ht', ht₂]), k, checkSizes_ok hc⟩

theorem writeDbMulti_ok {client next : Client} {items : List (UInt16 × UInt32 × ByteArray)} {limits : BatchLimits}
    {errors : List (Option UInt64)} {t t' : Trace}
    (h : traceOps.writeDbMulti client items limits t = .ok (next, errors) t') :
    ∃ requests,
      planWrites limits client.frameOverhead client.qualifierForm
        (items.map fun (db, start, data) =>
          (ItemAddress.db db start (UInt32.ofNat data.size), .scalar (.blob 0 data))) = .ok requests ∧
      SentRequests t t' (requests.map .write) ∧ SameKind client next := by
  obtain ⟨requests, -, hp, s, k, -⟩ := writeItems_ok h
  exact ⟨requests, hp, s, k⟩

theorem readSymbolicMulti_ok {client next : Client} {variables : List (UInt32 × List UInt32)}
    {limits : BatchLimits} {results : List ItemResult} {t t' : Trace}
    (h : traceOps.readSymbolicMulti client variables limits t = .ok (next, results) t') :
    ∃ requests,
      planReads limits client.frameOverhead client.qualifierForm
        (variables.map fun (area, lids) => ItemAddress.symbolic area lids) = .ok requests ∧
      SentRequests t t' (requests.map .read) ∧ SameKind client next := by
  obtain ⟨requests, -, hp, s, k, -⟩ := readItems_ok h
  exact ⟨requests, hp, s, k⟩

theorem writeSymbolicMulti_ok {client next : Client} {variables : List (UInt32 × List UInt32 × Value)}
    {limits : BatchLimits} {errors : List (Option UInt64)} {t t' : Trace}
    (h : traceOps.writeSymbolicMulti client variables limits t = .ok (next, errors) t') :
    ∃ requests,
      planWrites limits client.frameOverhead client.qualifierForm
        (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value)) = .ok requests ∧
      SentRequests t t' (requests.map .write) ∧ SameKind client next := by
  obtain ⟨requests, -, hp, s, k, -⟩ := writeItems_ok h
  exact ⟨requests, hp, s, k⟩

/-! ## Tags by name -/

/-- The access areas whose LID 1 `leafRoots` reads: those of the listed blocks with a
    number and an area, in the listed order. -/
def leafRootAreas (blocks : List (UInt32 × String × UInt32)) : List UInt32 :=
  (blocks.filter fun (area, _, number) => !(number == 0 || area == 0)).map (·.1)

theorem leafRoots_sent :
    ∀ {blocks : List (UInt32 × String × UInt32)} {client next : Client}
      {roots roots' : List (String × UInt32 × UInt32)} {t t' : Trace},
      SessionOps.leafRoots traceOps client roots blocks t = .ok (next, roots') t' →
      SentRequests t t' ((leafRootAreas blocks).map (typeInfoRequest client.qualifierForm)) ∧ SameKind client next
  | [], client, next, roots, roots', t, t', h => by
    simp only [SessionOps.leafRoots] at h
    obtain ⟨he, ht⟩ := pure_ok h
    cases he
    exact ⟨sentRequests_nil (by rw [ht]), .refl _⟩
  | (area, name, number) :: rest, client, next, roots, roots', t, t', h => by
    simp only [SessionOps.leafRoots] at h
    split at h
    · rename_i hz
      have hc : ¬(¬number = 0 ∧ ¬area = 0) := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hz
        rintro ⟨h₁, h₂⟩
        rcases hz with hz | hz
        · exact h₁ hz
        · exact h₂ hz
      have := leafRoots_sent h
      simpa [leafRootAreas, List.filter_cons, hc] using this
    · rename_i hz
      have hc : ¬number = 0 ∧ ¬area = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
        exact hz
      obtain ⟨⟨c₁, result⟩, t₁, h₁, h₂⟩ := bind_ok h
      obtain ⟨s₁, k₁⟩ := typeInfoIdResult_sent h₁
      obtain ⟨s₂, k₂⟩ := leafRoots_sent h₂
      rw [k₁.qualifierForm] at s₂
      have hs := sentRequests_append s₁ s₂
      refine ⟨?_, k₁.trans k₂⟩
      simpa [leafRootAreas, List.filter_cons, hc] using hs

/-- The requests that resolving `names` sends, the data blocks listed as `blocks`: the
    data-block list, LID 1 of each block that can hold one of the tags, the type information. -/
def resolveRequests (form : QualifierForm) (blocks : List (UInt32 × String × UInt32)) (names : List String) :
    List Request :=
  [dataBlocksRequest] ++ (leafRootAreas (tagBlocks blocks names)).map (typeInfoRequest form) ++ [typeInformationRequest]

/-- Resolving tag names sends the data-block list, then one read of LID 1 for each data block
    that can hold one of them, in the listed order, then the type information, and nothing
    else; its result is what `resolveTagsIn` makes of the type information, the type-info ids
    of those blocks and the process areas. -/
theorem resolveTagLeaves_ok {client next : Client} {names : List String} {tags : List Tag} {t t' : Trace}
    (h : traceOps.resolveTagLeaves client names t = .ok (next, tags) t') :
    ∃ blocks roots types,
      SentRequests t t' (resolveRequests client.qualifierForm blocks names) ∧ SameKind client next ∧
      resolveTagsIn types (roots ++ processAreaRoots) names = .ok tags := by
  unfold SessionOps.resolveTagLeaves at h
  obtain ⟨⟨c₁, blocks⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨⟨c₂, roots⟩, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨⟨c₃, types⟩, t₃, h₃, h⟩ := bind_ok h
  obtain ⟨resolved, t₄, h₄, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  cases he
  obtain ⟨s₁, k₁⟩ := listDataBlocks_sent h₁
  obtain ⟨s₂, k₂⟩ := leafRoots_sent h₂
  obtain ⟨s₃, k₃⟩ := typeInformation_sent h₃
  obtain ⟨hr, ht₄⟩ := orFailTextW_ok h₄
  rw [k₁.qualifierForm] at s₂
  refine ⟨blocks, roots, types, ?_, k₁.trans (k₂.trans k₃), hr⟩
  exact sentRequests_silent (sentRequests_append (sentRequests_append s₁ s₂) s₃) (by rw [ht₄])

/-- `resolveTagsIn` gives, for each name, the tag `resolveTag` gives. -/
theorem resolveTagsIn_eq (types : List TypeObject) (roots : List Root) (names : List String) :
    resolveTagsIn types roots names = names.mapM (resolveTag types roots) := by
  unfold resolveTagsIn
  split
  · rename_i h
    congr 1
    funext name
    simp only [resolveTag, h, ite_true]
    cases findTag types roots name <;> rfl
  · rfl

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {out : List β},
    l.mapM f = .ok out → out.length = l.length ∧ ∀ entry ∈ l.zip out, f entry.1 = .ok entry.2
  | [], out, h => by cases h; simp
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i rest hrest
        cases h
        obtain ⟨h1, h2⟩ := mapM_ok hrest
        refine ⟨by simp [h1], fun entry he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hb
        · exact h2 entry he

/-- **Tags are resolved to the only variables with their names**: each resolved tag is a tag of
    the program with the name asked for, and no other tag of the program has that name. -/
theorem resolveTagsIn_only {types : List TypeObject} (hr : TypesRegular types) {roots : List Root}
    {names : List String} {tags : List Tag} (h : resolveTagsIn types roots names = .ok tags) :
    tags.length = names.length ∧ ∀ entry ∈ names.zip tags,
      entry.2 ∈ programTags types roots ∧ entry.2.name = entry.1 ∧
        ∀ other ∈ programTags types roots, other.name = entry.1 → other = entry.2 := by
  rw [resolveTagsIn_eq] at h
  obtain ⟨h1, h2⟩ := mapM_ok h
  exact ⟨h1, fun entry he => resolveTag_only types hr roots entry.1 entry.2 (h2 entry he)⟩

theorem resolveTags_ok {client next : Client} {names : List String}
    {variables : List (UInt32 × List UInt32)} {t t' : Trace}
    (h : traceOps.resolveTags client names t = .ok (next, variables) t') :
    ∃ blocks roots types tags,
      SentRequests t t' (resolveRequests client.qualifierForm blocks names) ∧ SameKind client next ∧
      resolveTagsIn types (roots ++ processAreaRoots) names = .ok tags ∧
      variables = tags.map fun tag => (tag.area, tag.lids) := by
  unfold SessionOps.resolveTags at h
  obtain ⟨⟨c₁, tags⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  cases he
  obtain ⟨blocks, roots, types, s, k, hr⟩ := resolveTagLeaves_ok h₁
  exact ⟨blocks, roots, types, tags, s, k, hr, rfl⟩

/-- Reading tags by name sends the resolution, then the planned reads of the resolved
    variables, and nothing else. -/
theorem readTags_ok {client next : Client} {tags : List String} {limits : BatchLimits}
    {results : List ItemResult} {t t' : Trace}
    (h : traceOps.readTags client tags limits t = .ok (next, results) t') :
    ∃ blocks roots types leaves requests,
      resolveTagsIn types (roots ++ processAreaRoots) tags = .ok leaves ∧
      planReads limits client.frameOverhead client.qualifierForm
        (leaves.map fun tag => ItemAddress.symbolic tag.area tag.lids) = .ok requests ∧
      SentRequests t t' (resolveRequests client.qualifierForm blocks tags ++ requests.map .read) ∧
      SameKind client next := by
  unfold SessionOps.readTags at h
  obtain ⟨⟨c₁, variables⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨blocks, roots, types, leaves, s₁, k₁, hr, hvar⟩ := resolveTags_ok h₁
  subst hvar
  obtain ⟨requests, hp, s₂, k₂⟩ := readSymbolicMulti_ok h₂
  rw [k₁.qualifierForm, k₁.frameOverhead] at hp
  refine ⟨blocks, roots, types, leaves, requests, hr, ?_, sentRequests_append s₁ s₂, k₁.trans k₂⟩
  simpa [List.map_map, Function.comp_def] using hp

/-- Writing tags by name from raw bytes sends the resolution, then, only when
    `tagWriteValues` gives every tag its typed value, the planned writes of exactly those
    values, and nothing else. -/
theorem writeTags_ok {client next : Client} {values : List (String × ByteArray)} {limits : BatchLimits}
    {errors : List (Option UInt64)} {t t' : Trace}
    (h : traceOps.writeTags client values limits t = .ok (next, errors) t') :
    ∃ blocks roots types leaves variables requests,
      resolveTagsIn types (roots ++ processAreaRoots) (values.map (·.1)) = .ok leaves ∧
      tagWriteValues leaves (values.map (·.2)) = .ok variables ∧
      planWrites limits client.frameOverhead client.qualifierForm
        (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value)) = .ok requests ∧
      SentRequests t t' (resolveRequests client.qualifierForm blocks (values.map (·.1)) ++ requests.map .write) ∧
      SameKind client next := by
  unfold SessionOps.writeTags at h
  obtain ⟨⟨c₁, leaves⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨blocks, roots, types, s₁, k₁, hr⟩ := resolveTagLeaves_ok h₁
  obtain ⟨variables, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨hv, ht₂⟩ := orFailTextW_ok h₂
  cases ht₂
  obtain ⟨requests, hp, s₂, k₂⟩ := writeSymbolicMulti_ok h
  rw [k₁.qualifierForm, k₁.frameOverhead] at hp
  exact ⟨blocks, roots, types, leaves, variables, requests, hr, hv, hp, sentRequests_append s₁ s₂, k₁.trans k₂⟩

/-- Writing typed values to tags by name sends the resolution, then the planned writes of
    the given values to the resolved variables, and nothing else. -/
theorem writeTagsTyped_ok {client next : Client} {values : List (String × Value)} {limits : BatchLimits}
    {errors : List (Option UInt64)} {t t' : Trace}
    (h : traceOps.writeTagsTyped client values limits t = .ok (next, errors) t') :
    ∃ blocks roots types leaves requests,
      resolveTagsIn types (roots ++ processAreaRoots) (values.map (·.1)) = .ok leaves ∧
      planWrites limits client.frameOverhead client.qualifierForm
        ((typedTagVariables (leaves.map fun tag => (tag.area, tag.lids)) values).map
          fun (area, lids, value) => (ItemAddress.symbolic area lids, value)) = .ok requests ∧
      SentRequests t t' (resolveRequests client.qualifierForm blocks (values.map (·.1)) ++ requests.map .write) ∧
      SameKind client next := by
  unfold SessionOps.writeTagsTyped at h
  obtain ⟨⟨c₁, variables⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨blocks, roots, types, leaves, s₁, k₁, hr, hvar⟩ := resolveTags_ok h₁
  subst hvar
  obtain ⟨requests, hp, s₂, k₂⟩ := writeSymbolicMulti_ok h₂
  rw [k₁.qualifierForm, k₁.frameOverhead] at hp
  exact ⟨blocks, roots, types, leaves, requests, hr, hp, sentRequests_append s₁ s₂, k₁.trans k₂⟩

/-! ## One tag, and the tag list -/

/-- Reading one tag by name sends the resolution, then one symbolic read of the LIDs of the
    tag it gave, and nothing else. -/
theorem readTag_ok {client next : Client} {name : String} {value : Value} {t t' : Trace}
    (h : traceOps.readTag client name t = .ok (next, value) t') :
    ∃ blocks roots types tag,
      resolveTagsIn types (roots ++ processAreaRoots) [name] = .ok [tag] ∧
      SentRequests t t' (resolveRequests client.qualifierForm blocks [name] ++
        [.read (blobReadRequest client.qualifierForm (ItemAddress.symbolic tag.area tag.lids))]) ∧
      SameKind client next := by
  unfold SessionOps.readTag at h
  obtain ⟨⟨c₁, tags⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨blocks, roots, types, s₁, k₁, hr⟩ := resolveTagLeaves_ok h₁
  dsimp only at h₂
  split at h₂
  · rename_i tag
    unfold SessionOps.readSymbolic at h₂
    obtain ⟨⟨c₂, result⟩, t₂, h₃, h₄⟩ := bind_ok h₂
    obtain ⟨s₂, k₂⟩ := readSymbolicResult_sent h₃
    obtain ⟨v, t₃, h₅, h₆⟩ := bind_ok h₄
    obtain ⟨he, ht'⟩ := pure_ok h₆
    cases he
    rw [k₁.qualifierForm] at s₂
    exact ⟨blocks, roots, types, tag, hr,
      sentRequests_silent (sentRequests_append s₁ s₂) (by rw [← ht', (orFailTextW_ok h₅).2]), k₁.trans k₂⟩
  · exact absurd h₂ failW_not_ok

/-- Listing every tag sends the data-block list, one read of LID 1 for each listed block
    with a number and an area, in the listed order, then the type information, and
    nothing else. -/
theorem allTags_ok {client next : Client} {tags : List Tag} {t t' : Trace}
    (h : traceOps.allTags client t = .ok (next, tags) t') :
    ∃ blocks roots types,
      SentRequests t t'
        ([dataBlocksRequest] ++ (leafRootAreas blocks).map (typeInfoRequest client.qualifierForm) ++
          [typeInformationRequest]) ∧
      SameKind client next ∧ tags = programTags types (roots ++ processAreaRoots) := by
  unfold SessionOps.allTags at h
  obtain ⟨⟨c₁, blocks⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨⟨c₂, roots⟩, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨⟨c₃, types⟩, t₃, h₅, h₆⟩ := bind_ok h₄
  obtain ⟨he, ht'⟩ := pure_ok h₆
  cases he
  obtain ⟨s₁, k₁⟩ := listDataBlocks_sent h₁
  obtain ⟨s₂, k₂⟩ := leafRoots_sent h₃
  obtain ⟨s₃, k₃⟩ := typeInformation_sent h₅
  rw [k₁.qualifierForm] at s₂
  exact ⟨blocks, roots, types,
    sentRequests_silent (sentRequests_append (sentRequests_append s₁ s₂) s₃) (by rw [ht']),
    k₁.trans (k₂.trans k₃), rfl⟩

/-! ## Identification -/

theorem readVariableOrRefused_sent {client next : Client} {objectId address : UInt32}
    {value : Option (UInt8 × ByteArray)} {t t' : Trace}
    (h : traceOps.readVariableOrRefused client objectId address t = .ok (next, value) t') :
    SentRequests t t' [.getVariableOf objectId address] ∧ SameKind client next ∧
      ∃ payload, variableOrRefused payload = .ok value := by
  unfold SessionOps.readVariableOrRefused at h
  obtain ⟨⟨c₁, payload⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨s, k⟩ := getVariable_sent h₁
  obtain ⟨v, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨he, ht'⟩ := pure_ok h₄
  cases he
  obtain ⟨hv, ht₂⟩ := orFailTextW_ok h₃
  exact ⟨sentRequests_silent s (by rw [← ht', ht₂]), k, payload, hv⟩

theorem readImRecord_sent {client next : Client} {address : UInt32} {record : Option ByteArray} {t t' : Trace}
    (h : traceOps.readImRecord client address t = .ok (next, record) t') :
    SentRequests t t' [.getVariableOf imDataObject address] ∧ SameKind client next := by
  unfold SessionOps.readImRecord at h
  obtain ⟨⟨c₁, value⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨s, k, -⟩ := readVariableOrRefused_sent h₁
  obtain ⟨r, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨he, ht'⟩ := pure_ok h₄
  cases he
  exact ⟨sentRequests_silent s (by rw [← ht', (orFailTextW_ok h₃).2]), k⟩

/-- The requests `readIdentification` sends: the I&M0 to I&M3 records of object 49, then
    the module name of theCPUcommon. -/
def identificationRequests : List Request :=
  [.getVariableOf imDataObject im0Address, .getVariableOf imDataObject im1Address,
    .getVariableOf imDataObject im2Address, .getVariableOf imDataObject im3Address,
    .getVariableOf cpuCommonObject moduleNameAddress]

/-- Reading the CPU's identification sends exactly the five GetVarSubstreamed requests of
    `identificationRequests`, in that order, and its result is what `identificationOf`
    makes of the replies. -/
theorem readIdentification_ok {client next : Client} {identification : Identification} {t t' : Trace}
    (h : traceOps.readIdentification client t = .ok (next, identification) t') :
    SentRequests t t' identificationRequests ∧ SameKind client next ∧
      ∃ im0 im1 im2 im3 moduleName, identificationOf im0 im1 im2 im3 moduleName = .ok identification := by
  unfold SessionOps.readIdentification at h
  obtain ⟨⟨c₁, im0⟩, t₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨⟨c₂, im1⟩, t₂, h₃, h₄⟩ := bind_ok h₂
  obtain ⟨⟨c₃, im2⟩, t₃, h₅, h₆⟩ := bind_ok h₄
  obtain ⟨⟨c₄, im3⟩, t₄, h₇, h₈⟩ := bind_ok h₆
  obtain ⟨⟨c₅, name⟩, t₅, h₉, h₁₀⟩ := bind_ok h₈
  obtain ⟨moduleName, t₆, h₁₁, h₁₂⟩ := bind_ok h₁₀
  obtain ⟨ident, t₇, h₁₃, h₁₄⟩ := bind_ok h₁₂
  obtain ⟨he, ht'⟩ := pure_ok h₁₄
  cases he
  obtain ⟨s₁, k₁⟩ := readImRecord_sent h₁
  obtain ⟨s₂, k₂⟩ := readImRecord_sent h₃
  obtain ⟨s₃, k₃⟩ := readImRecord_sent h₅
  obtain ⟨s₄, k₄⟩ := readImRecord_sent h₇
  obtain ⟨s₅, k₅, -⟩ := readVariableOrRefused_sent h₉
  obtain ⟨-, ht₆⟩ := orFailTextW_ok h₁₁
  obtain ⟨hi, ht₇⟩ := orFailTextW_ok h₁₃
  refine ⟨?_, k₁.trans (k₂.trans (k₃.trans (k₄.trans k₅))), im0, im1, im2, im3, moduleName, hi⟩
  have := sentRequests_append (sentRequests_append (sentRequests_append (sentRequests_append s₁ s₂) s₃) s₄) s₅
  exact sentRequests_silent this (by rw [← ht', ht₇, ht₆])

end MultiIO
end LeanS7CommPlus
