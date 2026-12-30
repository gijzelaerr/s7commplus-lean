import LeanS7CommPlus.NamedValues
import LeanS7CommPlus.MultiIO

/-!
# What reading and writing values by name does

* `planValue_ok`: a name stands for the only tag with that name or, when no tag has it, for
  exactly the program's tags inside it, in the program's order; `programTags_valueBlocks`: the
  data blocks left out hold none of them.
* `readValues_ok`: `readValues` sends the resolution and the planned reads of those tags, and
  its values are put together from bytes read for them (`assembleValues`).
* `writeValues_ok`: `writeValues` sends the resolution, then the planned writes, each of a tag
  of one of the names, no tag twice; `writeValues_refused`: a value that does not fit its name
  is refused before any write.
* `encode_assemble`: what was read for a name can be written back, and reads as the same value.
-/

namespace LeanS7CommPlus.NamedValuesIO

open LeanS7 LeanS7CommPlus.SessionKeyIO LeanS7CommPlus.ClientIO LeanS7CommPlus.OperationsIO LeanS7CommPlus.MultiIO
open TagStructures (Tree LeafValue LeafTag)

/-! ## Names -/

theorem planValue_ok {types : List TypeObject} {roots : List Root} {name : String} {plan : ValuePlan}
    (h : planValue types roots name = .ok plan) :
    plan.name = name ∧
      ((plan.leaf = true ∧ ∃ tag, resolveTag types roots name = .ok tag ∧ plan.tags = [tag]) ∨
        (plan.leaf = false ∧ findTag types roots name = none ∧ plan.tags ≠ [] ∧
          plan.tags = (programTags types roots).filter (goesOn name.toList ·.name.toList))) := by
  unfold planValue at h
  split at h
  · rename_i tag hr
    cases h
    exact ⟨rfl, .inl ⟨rfl, tag, hr, rfl⟩⟩
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨rfl, .inr ⟨rfl, hf, hne, tagsInside_eq _ _ _⟩⟩

/-- **A name means one thing**: the tags it stands for are tags of the program that have the
    name or lie inside it, and never both kinds. -/
theorem planValue_tags {types : List TypeObject} (hr : TypesRegular types) {roots : List Root} {name : String}
    {plan : ValuePlan} (h : planValue types roots name = .ok plan) :
    ∀ tag ∈ plan.tags, tag ∈ programTags types roots ∧
      if plan.leaf then tag.name = name else goesOn name.toList tag.name.toList = true := by
  obtain ⟨-, ⟨hl, tag, ht, htags⟩ | ⟨hl, -, -, htags⟩⟩ := planValue_ok h
  · intro t hm
    rw [htags] at hm
    cases List.mem_singleton.mp hm
    obtain ⟨h1, h2, -⟩ := resolveTag_only types hr roots name _ ht
    simp [hl, h1, h2]
  · intro t hm
    rw [htags] at hm
    simpa [hl] using hm

/-- A data block left out by `valueBlocks` has no tag of any of the names, and none inside them. -/
theorem programTags_valueBlocks (types : List TypeObject) (roots : List Root) (name : String) (tag : Tag)
    (hname : tag.name = name ∨ goesOn name.toList tag.name.toList = true) :
    tag ∈ programTags types roots ↔
      tag ∈ programTags types (roots.filter fun root => rootHolds root.1 name || goesOn name.toList root.1.toList) := by
  unfold programTags
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨root, hroot, ht⟩
    refine ⟨root, ⟨hroot, ?_⟩, ht⟩
    obtain ⟨rest, h1, h2⟩ := tagsBelow_name types _ _ tag ht
    rw [show (Root.place root).name = root.1 from rfl] at h1
    have hm : ∃ more, partEnds more = true ∧ tag.name.toList = name.toList ++ more := by
      rcases hname with h | h
      · exact ⟨[], rfl, by simp [h]⟩
      · obtain ⟨more, -, hp, he⟩ := goesOn_iff.mp h
        exact ⟨more, hp, he⟩
    obtain ⟨more, hp, he⟩ := hm
    unfold rootHolds
    rcases meet_of_append h2 hp (h1.symm.trans he) with h | h | h
    · simp [String.toList_inj.mp h]
    · simp [h]
    · simp [h]
  · rintro ⟨root, ⟨hroot, -⟩, ht⟩
    exact ⟨root, hroot, ht⟩

/-! ## What a write touches -/

theorem writes_spec {plan : ValuePlan} {value : Tree LeafValue} {writes : List (Tag × ByteArray)}
    (h : plan.writes value = .ok writes) : ∀ entry ∈ writes, entry.1 ∈ plan.tags := by
  unfold ValuePlan.writes at h
  split at h
  · cases h
  · cases h
    intro entry he
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at he
    obtain ⟨_, -, tag, ht, rfl⟩ := he
    exact List.mem_of_find?_eq_some ht

/-- Every written tag is a tag of one of the names, and none is written twice. -/
theorem encodeValues_ok {plans : List ValuePlan} {values : List (Tree LeafValue)} {writes : List (Tag × ByteArray)}
    (h : encodeValues plans values = .ok writes) :
    (writes.map (·.1.name)).Nodup ∧ ∀ entry ∈ writes, ∃ plan ∈ plans, entry.1 ∈ plan.tags := by
  simp only [encodeValues, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i parts hparts
    split at h
    · rename_i hn
      cases h
      refine ⟨hn, fun entry he => ?_⟩
      obtain ⟨part, hp, he⟩ := List.mem_flatten.mp he
      obtain ⟨hl, hz⟩ := mapM_ok hparts
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < (plans.zip values).length := hl ▸ hi
      have hw := hz ((plans.zip values)[i], parts[i]) (by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [List.length_zip] at *; omega, by simp⟩)
      exact ⟨_, (List.of_mem_zip (List.getElem_mem hi')).1, writes_spec hw entry he⟩
    · cases h

/-! ## Reading and writing back -/

/-- **What was read for a name can be written back.** The value read for a tag, struct or array
    is written as one entry per tag, and those bytes read as the same value. As for
    `TagStructures.writeStructure_readStructure`, the bytes read must hold values of their types,
    and a DTL a date and time of whole microseconds. -/
theorem encode_assemble (plan : ValuePlan) (raws : List (List UInt8)) (value : Tree LeafValue)
    (h : plan.assemble raws = some value) (hne : plan.tags ≠ [])
    (hnames : (plan.tags.map (·.name)).Nodup)
    (hfits : ∀ tag raw, (tag, raw) ∈ (plan.tags.map Tag.leafTag).zip raws → ∃ value raw',
      TagValues.decodeTagValue tag.softdatatype raw = some value ∧
      TagValues.encodeTagValue tag.softdatatype tag.stringLength value = some raw')
    (hexact : ∀ entries, TagStructures.leafEntries plan.name
      (TagStructures.decodeLeaves (plan.tags.map Tag.leafTag) raws) = some entries → TagStructures.DtlsExact entries) :
    ∃ raws', plan.encode value = some ((plan.tags.map (·.name)).zip raws') ∧ plan.assemble raws' = some value := by
  unfold ValuePlan.assemble at h
  split at h
  · rename_i hl
    split at h
    · rename_i tag raw ht
      cases h
      obtain ⟨v, raw', hv, he⟩ := hfits tag.leafTag raw (by simp [ht])
      refine ⟨[raw'], ?_, ?_⟩
      · simp [ValuePlan.encode, hl, ht, TagStructures.LeafTag.decode, hv, TagStructures.encodeLeaf, he]
      · simp [ValuePlan.assemble, hl, ht, TagStructures.LeafTag.decode, hv, TagValues.encode_decode _ _ _ _ he]
    · cases h
  · rename_i hl
    have hmap : (plan.tags.map Tag.leafTag).map (·.name) = plan.tags.map (·.name) := by
      simp [List.map_map, Function.comp_def, Tag.leafTag]
    obtain ⟨raws', h1, h2⟩ := TagStructures.writeStructure_readStructure plan.name (plan.tags.map Tag.leafTag) raws value h
      (by simpa using hne) (by rw [hmap]; exact hnames) hfits hexact
    exact ⟨raws', by simp [ValuePlan.encode, hl, h1, hmap], by simp [ValuePlan.assemble, hl, h2]⟩

/-! ## What is sent -/

/-- The requests that resolving `names` sends, the data blocks listed as `blocks`. -/
def planRequests (form : QualifierForm) (blocks : List (UInt32 × String × UInt32)) (names : List String) :
    List Request :=
  [dataBlocksRequest] ++ (leafRootAreas (valueBlocks blocks names)).map (typeInfoRequest form) ++ [typeInformationRequest]

theorem planValues_ok {client next : Client} {names : List String} {plans : List ValuePlan} {t t' : Trace}
    (h : traceOps.planValues client names t = .ok (next, plans) t') :
    ∃ blocks roots types,
      SentRequests t t' (planRequests client.qualifierForm blocks names) ∧ SameKind client next ∧
      names.mapM (planValue types (roots ++ processAreaRoots)) = .ok plans := by
  unfold SessionOps.planValues at h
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

/-- Reading values by name sends the resolution, then the planned reads of the tags of the
    names, and nothing else; the values are put together from bytes read for those tags. -/
theorem readValues_ok {client next : Client} {names : List String} {limits : BatchLimits}
    {values : List (Tree LeafValue)} {t t' : Trace}
    (h : traceOps.readValues client names limits t = .ok (next, values) t') :
    ∃ blocks roots types plans requests results raws,
      names.mapM (planValue types (roots ++ processAreaRoots)) = .ok plans ∧
      planReads limits client.frameOverhead client.qualifierForm
        ((plans.flatMap (·.tags)).map fun tag => ItemAddress.symbolic tag.area tag.lids) = .ok requests ∧
      readBytes (plans.flatMap (·.tags)) results = .ok raws ∧ assembleValues plans raws = .ok values ∧
      SentRequests t t' (planRequests client.qualifierForm blocks names ++ requests.map .read) ∧
      SameKind client next := by
  unfold SessionOps.readValues at h
  obtain ⟨⟨c₁, plans⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨⟨c₂, results⟩, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨raws, t₃, h₃, h⟩ := bind_ok h
  obtain ⟨out, t₄, h₄, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  cases he
  obtain ⟨blocks, roots, types, s₁, k₁, hp⟩ := planValues_ok h₁
  obtain ⟨requests, hq, s₂, k₂⟩ := readSymbolicMulti_ok h₂
  obtain ⟨hr, ht₃⟩ := orFailTextW_ok h₃
  obtain ⟨ha, ht₄⟩ := orFailTextW_ok h₄
  rw [k₁.qualifierForm, k₁.frameOverhead] at hq
  refine ⟨blocks, roots, types, plans, requests, results, raws, hp, ?_, hr, ha, ?_, k₁.trans k₂⟩
  · simpa [List.map_map, Function.comp_def] using hq
  · exact sentRequests_silent (sentRequests_append s₁ s₂) (by rw [ht₄, ht₃])

/-- Writing values by name sends the resolution, then the planned writes of the encoded values,
    and nothing else. `encodeValues_ok` says which tags those are. -/
theorem writeValues_ok {client next : Client} {values : List (String × Tree LeafValue)} {limits : BatchLimits}
    {t t' : Trace} (h : traceOps.writeValues client values limits t = .ok next t') :
    ∃ blocks roots types plans writes variables requests,
      (values.map (·.1)).mapM (planValue types (roots ++ processAreaRoots)) = .ok plans ∧
      encodeValues plans (values.map (·.2)) = .ok writes ∧
      tagWriteValues (writes.map (·.1)) (writes.map (·.2)) = .ok variables ∧
      planWrites limits client.frameOverhead client.qualifierForm
        (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value)) = .ok requests ∧
      SentRequests t t' (planRequests client.qualifierForm blocks (values.map (·.1)) ++ requests.map .write) ∧
      SameKind client next := by
  unfold SessionOps.writeValues at h
  obtain ⟨⟨c₁, plans⟩, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨writes, t₂, h₂, h⟩ := bind_ok h
  obtain ⟨variables, t₃, h₃, h⟩ := bind_ok h
  obtain ⟨⟨c₂, errors⟩, t₄, h₄, h⟩ := bind_ok h
  obtain ⟨_, t₅, h₅, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := pure_ok h
  cases he
  obtain ⟨blocks, roots, types, s₁, k₁, hp⟩ := planValues_ok h₁
  obtain ⟨he, ht₂⟩ := orFailTextW_ok h₂
  obtain ⟨hv, ht₃⟩ := orFailTextW_ok h₃
  cases ht₂
  cases ht₃
  obtain ⟨requests, hq, s₂, k₂⟩ := writeSymbolicMulti_ok h₄
  obtain ⟨-, ht₅⟩ := orFailTextW_ok h₅
  rw [k₁.qualifierForm, k₁.frameOverhead] at hq
  exact ⟨blocks, roots, types, plans, writes, variables, requests, hp, he, hv, hq,
    sentRequests_silent (sentRequests_append s₁ s₂) (by rw [ht₅]), k₁.trans k₂⟩

/-- **Nothing is written unless every value fits**: when one does not, the write fails with
    nothing sent after the resolution. -/
theorem writeValues_refused {client c₁ : Client} {values : List (String × Tree LeafValue)} {limits : BatchLimits}
    {plans : List ValuePlan} {message : String} {t t₁ : Trace}
    (h : traceOps.planValues client (values.map (·.1)) t = .ok (c₁, plans) t₁)
    (he : encodeValues plans (values.map (·.2)) = .error message) :
    ∃ error, traceOps.writeValues client values limits t = .error error t₁ := by
  unfold SessionOps.writeValues
  refine ⟨IO.userError message, ?_⟩
  simp only [bind, EStateM.bind, h, he]
  rfl

end LeanS7CommPlus.NamedValuesIO
