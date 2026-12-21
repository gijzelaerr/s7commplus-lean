import LeanS7CommPlus.Symbols

/-!
# Every leaf resolves to its own LIDs

`leaves` enumerates a data block's tags as s7commplus `browse()` lists them, and
`resolveSteps` turns a tag name, split into steps, back into LIDs. This module proves that
the two agree: for every leaf there are name steps that print as the leaf's name and that
`resolveSteps` resolves to exactly the leaf's LIDs and software datatype.

Two conditions on the type information are needed, and both hold for what TIA Portal
writes: the members of a type object have distinct names (`find?` takes the first
member with a name), and every member is a scalar, a struct or an array with dimensions
and at least one element (`leaves` lists an unsupported member, or an array with no
element, under its bare name, which `resolveSteps` refuses).

That `parseName` splits the printed name back into these steps is proved in
`NameTextAssurance` (`parseName_stepsText`, `leaves_resolve_name`).
-/

namespace LeanS7CommPlus

/-- A step as a tag name writes it: `.name`, then the indices in brackets. -/
def NameStep.render (step : NameStep) : String :=
  "." ++ step.name ++
    (if step.indices.isEmpty then "" else "[" ++ ",".intercalate (step.indices.map toString) ++ "]")

/-- A tag name below its data block, as `leaves` writes it (with a leading `.`). -/
def renderSteps : List NameStep → String
  | [] => ""
  | step :: rest => step.render ++ renderSteps rest

/-- What `leaves` and `resolveSteps` both handle: a scalar, a struct, or an array with
    dimensions and at least one element. -/
def Shape.Supported : Shape → Prop
  | .scalar => True
  | .struct _ => True
  | .array dimensions total _ => dimensions ≠ [] ∧ (allPositions dimensions).take total ≠ []
  | .unsupported _ => False

/-- The type information names each type object's members distinctly and has only
    supported members. -/
def TypesResolvable (types : List TypeObject) : Prop :=
  ∀ type ∈ types, (type.members.map (·.2)).Nodup ∧ ∀ member ∈ type.members, member.1.shape.Supported

instance (shape : Shape) : Decidable shape.Supported := by
  cases shape <;> unfold Shape.Supported <;> infer_instance

instance (types : List TypeObject) : Decidable (TypesResolvable types) := by
  unfold TypesResolvable; infer_instance

/-- A position fits the dimensions: one place per dimension, each below its count. -/
def Fits : List (Int × Nat) → List Nat → Prop
  | [], [] => True
  | (_, count) :: dimensions, place :: places => place < count ∧ Fits dimensions places
  | _, _ => False

theorem allPositions_fits : ∀ (dimensions : List (Int × Nat)) (place : List Nat),
    place ∈ allPositions dimensions → Fits dimensions place
  | [], place, h => by
    simp [allPositions] at h; subst h; simp [Fits]
  | (lower, count) :: higher, place, h => by
    simp only [allPositions, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨rest, hrest, first, hfirst, rfl⟩ := h
    exact ⟨hfirst, allPositions_fits higher rest hrest⟩

theorem Fits.length : ∀ {dimensions : List (Int × Nat)} {place : List Nat},
    Fits dimensions place → place.length = dimensions.length
  | [], [], _ => rfl
  | (_, _) :: _, _ :: _, h => by simp [Fits.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The indices of a position, as a tag name writes them (last dimension first). -/
def indicesOf (dimensions : List (Int × Nat)) (place : List Nat) : List Int :=
  ((dimensions.zip place).map fun ((lower, _), position) => lower + position).reverse

theorem positions_mapM : ∀ (dimensions : List (Int × Nat)) (place : List Nat), Fits dimensions place →
    ((dimensions.zip ((dimensions.zip place).map fun x => x.1.1 + (x.2 : Int))).mapM
      fun x => if x.1.1 ≤ x.2 ∧ x.2 - x.1.1 < (x.1.2 : Int) then some (x.2 - x.1.1).toNat else none) = some place
  | [], [], _ => rfl
  | (lower, count) :: dimensions, position :: places, h => by
    have hrest := positions_mapM dimensions places h.2
    have hlt : (position : Int) < count := by exact_mod_cast h.1
    have hle : lower ≤ lower + (position : Int) := by omega
    have hsub : lower + (position : Int) - lower = position := by omega
    simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons, hrest]
    simp [hle, hsub, hlt]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem positions_indicesOf (dimensions : List (Int × Nat)) (place : List Nat) (h : Fits dimensions place) :
    positions dimensions (indicesOf dimensions place) = some place := by
  have hlen : (indicesOf dimensions place).length = dimensions.length := by
    simp [indicesOf, h.length]
  have := positions_mapM dimensions place h
  have hmin : min dimensions.length place.length = dimensions.length := by simp [h.length]
  simpa [positions, indicesOf, hmin] using this

theorem indicesOf_ne_nil (dimensions : List (Int × Nat)) (place : List Nat) (h : Fits dimensions place)
    (hd : dimensions ≠ []) : indicesOf dimensions place ≠ [] := by
  intro hnil
  have : (indicesOf dimensions place).length = dimensions.length := by simp [indicesOf, h.length]
  rw [hnil] at this
  exact hd (List.length_eq_zero_iff.mp this.symm)

theorem elementLabel_eq (dimensions : List (Int × Nat)) (place : List Nat) :
    elementLabel dimensions place = "[" ++ ",".intercalate ((indicesOf dimensions place).map toString) ++ "]" := by
  simp only [elementLabel, indicesOf, List.map_reverse, List.map_map]
  rfl

theorem find?_member : ∀ (members : List (VartypeElement × String)) (element : VartypeElement) (name : String),
    (members.map (·.2)).Nodup → (element, name) ∈ members →
      members.find? (·.2 == name) = some (element, name)
  | [], _, _, _, h => by simp at h
  | (element', name') :: rest, element, name, hnodup, h => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [List.find?_cons]
    by_cases hname : name' = name
    · subst hname
      rcases List.mem_cons.mp h with h | h
      · simp [h]
      · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnodup.1
    · have : (name' == name) = false := by simpa using hname
      simp only [this]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hname
      · exact find?_member rest element name hnodup.2 h

theorem findType_mem {types : List TypeObject} {typeId : UInt32} {type : TypeObject}
    (h : findType types typeId = some type) : type ∈ types :=
  List.mem_of_find?_eq_some h

/-- `resolveSteps` on the steps of a struct member: the member's LID, then what the rest
    resolves to in the struct's type object. -/
theorem resolveSteps_struct (types : List TypeObject) (fuel : Nat) (typeId next : UInt32) (type : TypeObject)
    (element : VartypeElement) (step : NameStep) (rest : List NameStep) (lids : List UInt32)
    (softdatatype : UInt8)
    (htype : findType types typeId = some type) (hfind : type.members.find? (·.2 == step.name) = some (element, step.name))
    (hshape : element.shape = .struct next) (hindices : step.indices = []) (hrest : rest ≠ [])
    (hnext : resolveSteps types fuel next rest = .ok (lids, softdatatype)) :
    resolveSteps types (fuel + 1) typeId (step :: rest) = .ok (element.lid :: lids, softdatatype) := by
  cases rest with
  | nil => exact absurd rfl hrest
  | cons r rs =>
    simp only [resolveSteps, htype, hfind, hshape, hindices, List.isEmpty_cons, Bool.false_eq_true, ite_false, hnext]
    rfl

theorem renderSteps_singleton_scalar (name : String) :
    renderSteps [{ name, indices := [] }] = "." ++ name := by
  simp [renderSteps, NameStep.render]

/-- `name` is the name of a member of some type object of `types`. -/
abbrev MemberName (types : List TypeObject) (name : String) : Prop :=
  ∃ type ∈ types, ∃ element, (element, name) ∈ type.members

/-- Every leaf `leavesOf` lists below a type object has name steps that print as its name
    after the prefix and that `resolveSteps` resolves, with any fuel at least their number,
    to its LIDs after the prefix and its software datatype. -/
theorem leavesOf_resolve (types : List TypeObject) (hr : TypesResolvable types) :
    ∀ (fuel : Nat) (typeId : UInt32) (namePrefix : String) (lidPrefix : List UInt32) (leaf : Leaf),
      leaf ∈ leavesOf types fuel typeId namePrefix lidPrefix →
      ∃ (steps : List NameStep) (lids : List UInt32), steps ≠ [] ∧ (∀ s ∈ steps, MemberName types s.name) ∧
        leaf.name = namePrefix ++ renderSteps steps ∧ leaf.lids = lidPrefix ++ lids ∧
        ∀ f, steps.length ≤ f → resolveSteps types f typeId steps = .ok (lids, leaf.softdatatype) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [leavesOf] at h
  | succ fuel ih =>
    intro typeId namePrefix lidPrefix leaf h
    cases htype : findType types typeId with
    | none => simp [leavesOf, htype] at h
    | some type =>
      simp only [leavesOf, htype, List.mem_flatMap] at h
      obtain ⟨⟨element, name⟩, hmem, h⟩ := h
      obtain ⟨hnodup, hsup⟩ := hr type (findType_mem htype)
      have hfind := find?_member _ _ _ hnodup hmem
      have hs := hsup _ hmem
      cases hsh : element.shape with
      | unsupported selector => simp [hsh, Shape.Supported] at hs
      | scalar =>
        simp only [hsh, List.mem_singleton] at h
        subst h
        refine ⟨[{ name, indices := [] }], [element.lid], by simp, by simp; exact ⟨type, findType_mem htype, element, hmem⟩, ?_, rfl, ?_⟩
        · simp [renderSteps, NameStep.render, String.append_assoc]
        · intro f hf
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
          simp [resolveSteps, htype, hfind, hsh, pure, Except.pure]
      | struct next =>
        simp only [hsh] at h
        cases hnext : findType types next with
        | none =>
          simp only [hnext, Option.isSome_none, Bool.false_eq_true, ite_false, List.mem_singleton] at h
          subst h
          refine ⟨[{ name, indices := [] }], [element.lid], by simp, by simp; exact ⟨type, findType_mem htype, element, hmem⟩, ?_, rfl, ?_⟩
          · simp [renderSteps, NameStep.render, String.append_assoc]
          · intro f hf
            obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
            simp [resolveSteps, htype, hfind, hsh, hnext, pure, Except.pure]
        | some nextType =>
          simp only [hnext, Option.isSome_some, ite_true] at h
          obtain ⟨steps, lids, hne, hmn, hname, hlids, hres⟩ := ih next _ _ leaf h
          refine ⟨{ name, indices := [] } :: steps, element.lid :: lids, by simp, (by
            intro s hs; simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact ⟨type, findType_mem htype, element, hmem⟩
            · exact hmn s hs), ?_, ?_, ?_⟩
          · rw [hname]; simp [renderSteps, NameStep.render, String.append_assoc]
          · rw [hlids]; simp
          · intro f hf
            obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
            exact resolveSteps_struct types f' typeId next type element { name, indices := [] } steps lids
              leaf.softdatatype htype hfind hsh rfl hne (hres f' (by simp at hf; omega))
      | array dimensions total elementType =>
        simp only [Shape.Supported, hsh] at hs
        obtain ⟨hdims, hplaces⟩ := hs
        have hempty : ((allPositions dimensions).take total).isEmpty = false := by
          simpa using hplaces
        simp only [hsh, hempty, Bool.false_eq_true, ite_false, List.mem_flatMap] at h
        obtain ⟨place, hplace, h⟩ := h
        have hfits := allPositions_fits dimensions place (List.mem_of_mem_take hplace)
        obtain ⟨index, more, hidx⟩ : ∃ index more, indicesOf dimensions place = index :: more := by
          cases hi : indicesOf dimensions place with
          | nil => exact absurd hi (indicesOf_ne_nil dimensions place hfits hdims)
          | cons index more => exact ⟨index, more, rfl⟩
        have hpos : positions dimensions (index :: more) = some place := hidx ▸ positions_indicesOf dimensions place hfits
        have hrender : NameStep.render { name, indices := indicesOf dimensions place } =
            "." ++ name ++ elementLabel dimensions place := by
          rw [elementLabel_eq, NameStep.render, hidx]; simp
        cases elementType with
        | none =>
          simp only [List.mem_singleton] at h
          subst h
          refine ⟨[{ name, indices := indicesOf dimensions place }],
            [element.lid, UInt32.ofNat (accessId (dimensions.length > 1 && isBoolType element.softdatatype)
              dimensions place)], by simp, by simp; exact ⟨type, findType_mem htype, element, hmem⟩, ?_, by simp, ?_⟩
          · simp [renderSteps, hrender, String.append_assoc]
          · intro f hf
            obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
            simp [resolveSteps, htype, hfind, hsh, hidx, hpos, pure, Except.pure]
        | some next =>
          cases hnext : findType types next with
          | none =>
            simp only [hnext, Option.isSome_none, Bool.false_eq_true, ite_false, List.mem_singleton] at h
            subst h
            refine ⟨[{ name, indices := indicesOf dimensions place }],
              [element.lid, UInt32.ofNat (accessId (dimensions.length > 1 && isBoolType element.softdatatype)
                dimensions place), 1], by simp, by simp; exact ⟨type, findType_mem htype, element, hmem⟩, ?_, by simp, ?_⟩
            · simp [renderSteps, hrender, String.append_assoc]
            · intro f hf
              obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
              simp [resolveSteps, htype, hfind, hsh, hidx, hpos, hnext, pure, Except.pure]
          | some nextType =>
            simp only [hnext, Option.isSome_some, ite_true] at h
            obtain ⟨steps, lids, hne, hmn, hname, hlids, hres⟩ := ih next _ _ leaf h
            refine ⟨{ name, indices := indicesOf dimensions place } :: steps,
              [element.lid, UInt32.ofNat (accessId (dimensions.length > 1 && isBoolType element.softdatatype)
                dimensions place), 1] ++ lids, by simp, (by
            intro s hs; simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact ⟨type, findType_mem htype, element, hmem⟩
            · exact hmn s hs), ?_, ?_, ?_⟩
            · rw [hname]; simp [renderSteps, hrender, String.append_assoc]
            · rw [hlids]; simp
            · intro f hf
              obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
              cases steps with
              | nil => exact absurd rfl hne
              | cons s ss =>
                have hnextres := hres f' (by simp at hf ⊢; omega)
                simp [resolveSteps, htype, hfind, hsh, hidx, hpos, hnextres]; rfl

/-- **Every tag `leaves` lists resolves to its own LIDs.** For every leaf of a data block
    there are name steps that print as its name, and any text `parseName` splits into those
    steps resolves (`resolveLeaf`) to the leaf's LIDs and software datatype. -/
theorem leaves_resolve (types : List TypeObject) (hr : TypesResolvable types) (typeId : UInt32) (leaf : Leaf)
    (h : leaf ∈ leaves types typeId) :
    ∃ steps : List NameStep, leaf.name = renderSteps steps ∧
      ∀ text, parseName text = some steps → resolveLeaf types typeId text = .ok (leaf.lids, leaf.softdatatype) := by
  obtain ⟨steps, lids, _, _, hname, hlids, hres⟩ := leavesOf_resolve types hr _ typeId "" [] leaf h
  refine ⟨steps, by simpa using hname, ?_⟩
  intro text hparse
  simp only [List.nil_append] at hlids
  simp [resolveLeaf, hparse, hres (steps.length + 1) (by omega), hlids]

end LeanS7CommPlus
