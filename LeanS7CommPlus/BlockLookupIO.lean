import LeanS7CommPlus.BlockLookup
import LeanS7CommPlus.MultiIO

/-!
# What finding a block sends

* `BlockLookup.findObject_ok`, `BlockLookup.findDataBlock_ok`: the block found has the type and
  the name or number asked for.
* `BlockLookup.readProperties_ok`: reading a block's properties sends at most one EXPLORE to
  find it, then the EXPLORE of the block, and nothing else.
-/

namespace LeanS7CommPlus
namespace BlockLookup

open LeanS7 LeanS7CommPlus.SessionKeyIO LeanS7CommPlus.ClientIO LeanS7CommPlus.OperationsIO LeanS7CommPlus.MultiIO

/-- What `isNamed` says of an object. -/
theorem isNamed_iff (object : ProgramObject) (type : BlockType) (block : BlockName) :
    object.isNamed type block = true ↔
      blockTypeOf object.classId object.relationId = some type.name ∧
        match block with
        | .name name => object.name = name
        | .number number => object.number = some number := by
  cases block <;> simp [ProgramObject.isNamed]

/-- The object found is a block of the type asked for, or a system block when no block of that type
    is, with the name or number asked for. -/
theorem findObject_ok {type : BlockType} {block : BlockName} {objects : List ProgramObject} {relationId : UInt32}
    (h : findObject type block objects = .ok relationId) :
    ∃ object ∈ objects, object.relationId = relationId ∧
      (object.isNamed type block = true ∨
        (∀ other ∈ objects, other.isNamed type block = false) ∧
          ∃ system, type.system = some system ∧ object.isNamed system block = true) := by
  unfold findObject at h
  split at h
  · rename_i object hf
    cases h
    rcases Option.or_eq_some_iff.mp hf with hf | ⟨hn, hf⟩
    · exact ⟨object, List.mem_of_find?_eq_some hf, rfl, .inl (by simpa using List.find?_some hf)⟩
    · obtain ⟨system, hs, hf⟩ := Option.bind_eq_some_iff.mp hf
      refine ⟨object, List.mem_of_find?_eq_some hf, rfl, .inr ⟨fun other ho => ?_, system, hs, ?_⟩⟩
      · simpa using List.find?_eq_none.mp hn other ho
      · simpa using List.find?_some hf
  · split at h <;> cases h

theorem findDataBlock_ok {name : String} {blocks : List BlockEntry} {relationId : UInt32}
    (h : findDataBlock name blocks = .ok relationId) : ∃ number, (relationId, name, number) ∈ blocks := by
  unfold findDataBlock at h
  split at h
  · rename_i id text number hf
    cases h
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    subst hp
    exact ⟨number, List.mem_of_find?_eq_some hf⟩
  · cases h

/-- The request that finds a block, if any. -/
def lookupRequests (type : BlockType) (block : BlockName) : List Request :=
  match type, block with
  | .db, .number _ => []
  | .db, .name _ => [dataBlocksRequest]
  | _, _ => [.explore ObjectId.thePlcProgram programObjectAttributes]

theorem findBlock_ok {client next : Client} {type : BlockType} {block : BlockName} {relationId : UInt32} {t t' : Trace}
    (h : traceOps.findBlock client type block t = .ok (next, relationId) t') :
    SentRequests t t' (lookupRequests type block) ∧ SameKind client next := by
  unfold SessionOps.findBlock at h
  obtain ⟨_, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨-, ht₁⟩ := orFailTextW_ok h₁
  cases ht₁
  have code : ∀ {type : BlockType} {block : BlockName}, (do
      let (session, items) ← traceOps.explore client ObjectId.thePlcProgram programObjectAttributes
      let relationId ← orFailTextW (findObject type block (programObjects items))
      pure (session, relationId) : TraceM _) t = .ok (next, relationId) t' →
      SentRequests t t' [.explore ObjectId.thePlcProgram programObjectAttributes] ∧ SameKind client next := by
    intro type block h
    obtain ⟨⟨stepped, items⟩, t₂, h₂, h⟩ := bind_ok h
    obtain ⟨id, t₃, h₃, h⟩ := bind_ok h
    obtain ⟨he, rfl⟩ := pure_ok h
    cases he
    obtain ⟨s, k⟩ := explore_sent h₂
    exact ⟨sentRequests_silent s (by rw [(orFailTextW_ok h₃).2]), k⟩
  split at h
  · obtain ⟨he, rfl⟩ := pure_ok h
    cases he
    exact ⟨sentRequests_nil rfl, .refl _⟩
  · obtain ⟨⟨stepped, blocks⟩, t₂, h₂, h⟩ := bind_ok h
    obtain ⟨id, t₃, h₃, h⟩ := bind_ok h
    obtain ⟨he, rfl⟩ := pure_ok h
    cases he
    obtain ⟨s, k⟩ := listDataBlocks_sent h₂
    exact ⟨sentRequests_silent s (by rw [(orFailTextW_ok h₃).2]), k⟩
  · rename_i hnumber hname
    have hl : lookupRequests type block = [.explore ObjectId.thePlcProgram programObjectAttributes] := by
      cases type <;> cases block <;> first | rfl | simp at hnumber | simp at hname
    rw [hl]
    exact code h

/-- Reading a block's properties by its name or number sends at most one EXPLORE to find it,
    then the EXPLORE of the block found, and nothing else. -/
theorem readProperties_ok {client next : Client} {type : BlockType} {block : BlockName} {properties : BlockProperties}
    {t t' : Trace} (h : traceOps.readProperties client type block t = .ok (next, properties) t') :
    ∃ relationId,
      SentRequests t t' (lookupRequests type block ++ [.explore relationId blockPropertyAttributes]) ∧
      SameKind client next := by
  unfold SessionOps.readProperties at h
  obtain ⟨⟨c₁, relationId⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨s₁, k₁⟩ := findBlock_ok h₁
  obtain ⟨⟨stepped, items⟩, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨out, t₃, h₃, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  cases he
  obtain ⟨s₂, k₂⟩ := explore_sent h₂
  exact ⟨relationId, sentRequests_silent (sentRequests_append s₁ s₂) (by rw [(orFailTextW_ok h₃).2]), k₁.trans k₂⟩

end BlockLookup

end LeanS7CommPlus
