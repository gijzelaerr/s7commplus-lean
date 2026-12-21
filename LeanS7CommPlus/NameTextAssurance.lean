import LeanS7CommPlus.SymbolsAssurance

/-!
# Splitting a tag name inverts printing it

`parseName` splits tag-name text such as `A.B[1].C[2,3]` into steps; `stepsText` prints
steps the way `leaves` names a tag (without the leading `.`). This module proves that
`parseName` gives back exactly the steps that `stepsText` printed, for steps whose member
names contain neither `.` nor `[` (`NameStep.Plain`), and so that every tag `leaves` lists
resolves by its own name (`leaves_resolve_name`).

The parser works on the characters of the text with `List.splitOn`, whose lemmas the
toolchain has; integers are read by `parseIntChars`, which accepts what `String.toInt?`
accepts (digits with single underscores between them and an optional `-`).
-/

namespace LeanS7CommPlus

/-! ## Integers -/

theorem decimalChars_digits : ∀ (afterDigit : Bool) (chars : List Char),
    chars ≠ [] → (∀ c ∈ chars, c.isDigit = true) → decimalChars afterDigit chars = true
  | _, [], hne, _ => absurd rfl hne
  | _, [c], _, hd => by
    have hc : c.isDigit = true := hd c (by simp)
    have hu : c ≠ '_' := by intro h; subst h; simp at hc
    simp [decimalChars, hu, hc]
  | _, c :: c' :: rest, _, hd => by
    have hc : c.isDigit = true := hd c (by simp)
    have hu : c ≠ '_' := by intro h; subst h; simp at hc
    simp only [decimalChars, hu, hc, ite_false, ite_true]
    exact decimalChars_digits true (c' :: rest) (by simp) (fun x hx => hd x (by simp_all))

theorem foldl_digits : ∀ (chars : List Char) (init : Nat), (∀ c ∈ chars, c.isDigit = true) →
    chars.foldl (fun n c => if c = '_' then n else 10 * n + (c.toNat - '0'.toNat)) init =
      Nat.ofDigitChars 10 chars init
  | [], _, _ => by simp
  | c :: rest, init, hd => by
    have hc : c.isDigit = true := hd c (by simp)
    have hu : c ≠ '_' := by intro h; subst h; simp at hc
    simp only [List.foldl_cons, hu, ite_false, Nat.ofDigitChars_cons]
    exact foldl_digits rest _ (fun x hx => hd x (by simp [hx]))

theorem isDigit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ n.repr.toList) : c.isDigit = true := by
  rw [Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- `parseNatChars` reads back what `Nat.repr` prints. -/
theorem parseNatChars_repr (n : Nat) : parseNatChars n.repr.toList = some n := by
  have hd : ∀ c ∈ n.repr.toList, c.isDigit = true := fun _ h => isDigit_of_mem_repr h
  have hne : n.repr.toList ≠ [] := by rw [Nat.toList_repr]; exact Nat.toDigits_ne_nil
  simp only [parseNatChars, decimalChars_digits false _ hne hd, ite_true, foldl_digits _ _ hd]
  rw [Nat.toList_repr, Nat.ofDigitChars_ten_toDigits]

theorem parseIntChars_of_head (chars : List Char) (h : chars.head? ≠ some '-') :
    parseIntChars chars = (parseNatChars chars).map Int.ofNat := by
  match chars, h with
  | [], _ => rfl
  | c :: rest, h =>
    have hc : c ≠ '-' := by intro e; subst e; simp at h
    simp [parseIntChars, hc]

/-- `parseIntChars` reads back what `toString` prints for an integer. -/
theorem parseIntChars_toString (i : Int) : parseIntChars (toString i).toList = some i := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · rename_i hi
    have hhead : (i.toNat.repr).toList.head? ≠ some '-' := by
      intro e
      have hm : '-' ∈ (i.toNat.repr).toList := List.mem_of_mem_head? e
      have := isDigit_of_mem_repr hm
      simp at this
    rw [parseIntChars_of_head _ hhead, parseNatChars_repr]
    simp only [Option.map_some, Option.some.injEq]
    exact Int.toNat_of_nonneg hi
  · rename_i hi
    simp only [String.toList_append]
    show (parseNatChars ((-i).toNat.repr).toList).map Int.negOfNat = some i
    rw [parseNatChars_repr]
    simp only [Option.map_some, Option.some.injEq, Int.negOfNat_eq]
    have : (((-i).toNat : Nat) : Int) = -i := Int.toNat_of_nonneg (by omega)
    simp only [Int.ofNat_eq_natCast, this, Int.neg_neg]

theorem mem_toString_int {i : Int} {c : Char} (h : c ∈ (toString i).toList) :
    c = '-' ∨ c.isDigit = true := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite] at h
  split at h
  · exact .inr (isDigit_of_mem_repr h)
  · simp only [String.toList_append, List.mem_append] at h
    rcases h with h | h
    · left; simpa using h
    · exact .inr (isDigit_of_mem_repr h)

theorem not_isWhitespace_of_toString {i : Int} {c : Char} (h : c ∈ (toString i).toList) :
    c.isWhitespace = false := by
  rcases mem_toString_int h with rfl | hd
  · decide
  · cases hw : c.isWhitespace
    · rfl
    · simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp at hd

theorem not_mem_toString_int {i : Int} {c : Char} (hc : c ≠ '-') (hd : c.isDigit = false) :
    c ∉ (toString i).toList := by
  intro h
  rcases mem_toString_int h with e | e
  · exact hc e
  · rw [hd] at e; exact Bool.false_ne_true e

theorem dropWhile_of_head {p : Char → Bool} : ∀ {chars : List Char}, (∀ c ∈ chars, p c = false) →
    chars.dropWhile p = chars
  | [], _ => rfl
  | c :: _, h => by simp [h c (by simp)]

theorem trimAsciiChars_of_no_whitespace {chars : List Char} (h : ∀ c ∈ chars, c.isWhitespace = false) :
    trimAsciiChars chars = chars := by
  simp only [trimAsciiChars, dropWhile_of_head h]
  rw [dropWhile_of_head (by simpa using h), List.reverse_reverse]

theorem parseIndices_toString : ∀ indices : List Int,
    (indices.map fun i => (toString i).toList).mapM (fun index => parseIntChars (trimAsciiChars index)) =
      some indices
  | [] => rfl
  | i :: rest => by
    simp only [List.map_cons, List.mapM_cons,
      trimAsciiChars_of_no_whitespace (fun _ h => not_isWhitespace_of_toString h),
      parseIntChars_toString, parseIndices_toString rest]
    rfl

/-! ## Steps -/

/-- A step as tag-name text writes it, without the leading `.`. -/
def NameStep.text (step : NameStep) : String :=
  step.name ++
    (if step.indices.isEmpty then "" else "[" ++ ",".intercalate (step.indices.map toString) ++ "]")

/-- A tag name below its data block, as `Client.readTag` takes it: the steps' texts joined
    by `.`. -/
def stepsText (steps : List NameStep) : String :=
  ".".intercalate (steps.map NameStep.text)

/-- A member name that tag-name text can carry: no `.` and no `[`. -/
def NameStep.Plain (step : NameStep) : Prop :=
  '.' ∉ step.name.toList ∧ '[' ∉ step.name.toList

theorem renderSteps_eq_stepsText : ∀ steps : List NameStep, steps ≠ [] →
    renderSteps steps = "." ++ stepsText steps
  | [], h => absurd rfl h
  | [step], _ => by simp [renderSteps, stepsText, NameStep.render, NameStep.text, String.append_assoc]
  | step :: s :: rest, _ => by
    rw [renderSteps, renderSteps_eq_stepsText (s :: rest) (by simp)]
    simp [stepsText, String.intercalate_cons_cons, NameStep.render, NameStep.text, String.append_assoc]

theorem indicesText_toList (indices : List Int) :
    (",".intercalate (indices.map toString)).toList =
      [','].intercalate (indices.map fun i => (toString i).toList) := by
  simp [String.toList_intercalate, List.map_map, Function.comp_def]

theorem mem_intercalate_singleton {α : Type} {sep a : α} : ∀ {ls : List (List α)},
    a ∈ [sep].intercalate ls → a = sep ∨ ∃ l ∈ ls, a ∈ l
  | [], h => by simp at h
  | [l], h => .inr ⟨l, by simp, by simpa using h⟩
  | l :: l' :: rest, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · exact .inr ⟨l, by simp, h⟩
    · exact .inl h
    · rcases mem_intercalate_singleton h with e | ⟨m, hm, hx⟩
      · exact .inl e
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hx⟩

theorem not_mem_indicesText {indices : List Int} {c : Char} (hc : c ≠ '-') (hd : c.isDigit = false)
    (hcomma : c ≠ ',') : c ∉ (",".intercalate (indices.map toString)).toList := by
  rw [indicesText_toList]
  intro h
  rcases mem_intercalate_singleton h with hm | ⟨l, hl, hm⟩
  · exact hcomma hm
  · simp only [List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    exact not_mem_toString_int hc hd hm

/-- **One step**: `parseStepChars` reads back the text of a step with a plain name. -/
theorem parseStepChars_text (step : NameStep) (h : step.Plain) :
    parseStepChars step.text.toList = some step := by
  obtain ⟨name, indices⟩ := step
  cases indices with
  | nil =>
    simp only [NameStep.text, List.isEmpty_nil, ite_true, String.append_empty]
    simp [parseStepChars, List.splitOn_eq_singleton h.2, String.ofList_toList]
  | cons i rest =>
    have hindices := not_mem_indicesText (indices := i :: rest) (c := '[') (by decide) (by decide) (by decide)
    have hrest : '[' ∉ ((",".intercalate ((i :: rest).map toString)).toList ++ [']']) := by
      simp only [List.mem_append, List.mem_singleton]; intro e
      rcases e with e | e
      · exact hindices e
      · exact absurd e (by decide)
    simp only [NameStep.text, List.isEmpty_cons, ite_false, Bool.false_eq_true, String.toList_append]
    have hcomma : ∀ l ∈ ((i :: rest).map fun i => (toString i).toList), ',' ∉ l := by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨j, _, rfl⟩ := hl
      exact not_mem_toString_int (by decide) (by decide)
    have key : name.toList ++ ("[".toList ++ (",".intercalate ((i :: rest).map toString)).toList ++ "]".toList) =
        name.toList ++ '[' :: ((",".intercalate ((i :: rest).map toString)).toList ++ [']']) := by simp
    rw [key]
    simp only [parseStepChars]
    rw [List.splitOn_append_cons_self_of_not_mem h.2, List.splitOn_eq_singleton hrest]
    simp only [List.getLast?_concat, bne_self_eq_false, Bool.false_eq_true, ite_false, List.dropLast_concat,
      indicesText_toList, List.splitOn_intercalate ',' hcomma (by simp), parseIndices_toString,
      Option.map_some, String.ofList_toList]

/-! ## Names -/

theorem not_mem_text {step : NameStep} {c : Char} (hname : c ∉ step.name.toList) (hc : c ≠ '-')
    (hd : c.isDigit = false) (hcomma : c ≠ ',') (hopen : c ≠ '[') (hclose : c ≠ ']') :
    c ∉ step.text.toList := by
  simp only [NameStep.text]
  split
  · simpa using hname
  · have h1 : c ∉ "[".toList := by simpa using hopen
    have h2 : c ∉ "]".toList := by simpa using hclose
    have h3 := not_mem_indicesText (indices := step.indices) hc hd hcomma
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨hname, ⟨h1, h3⟩, h2⟩

/-- **Splitting inverts printing.** `parseName` reads back exactly the steps whose text
    `stepsText` printed, when no member name contains `.` or `[`. -/
theorem parseName_stepsText (steps : List NameStep) (hne : steps ≠ []) (hplain : ∀ s ∈ steps, s.Plain) :
    parseName (stepsText steps) = some steps := by
  have hdot : ∀ l ∈ steps.map fun s => s.text.toList, '.' ∉ l := by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨s, hs, rfl⟩ := hl
    exact not_mem_text (hplain s hs).1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have htext : (stepsText steps).toList = ['.'].intercalate (steps.map fun s => s.text.toList) := by
    simp [stepsText, String.toList_intercalate, List.map_map, Function.comp_def]
  rw [parseName, htext, List.splitOn_intercalate '.' hdot (by simpa using hne)]
  clear htext hdot hne
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.mapM_cons, parseStepChars_text s (hplain s (by simp)),
      ih (fun x hx => hplain x (by simp [hx]))]
    rfl

/-- Member names that tag-name text can carry: none contains `.` or `[`. TIA Portal names
    are identifiers or quoted names without these characters. -/
def NamesPlain (types : List TypeObject) : Prop :=
  ∀ type ∈ types, ∀ member ∈ type.members, '.' ∉ member.2.toList ∧ '[' ∉ member.2.toList

instance (types : List TypeObject) : Decidable (NamesPlain types) := by
  unfold NamesPlain; infer_instance

/-- **Every tag `leaves` lists resolves by its own name.** For every leaf of a data block,
    its name is `.` followed by text that `resolveLeaf` resolves to the leaf's LIDs and
    software datatype: printing, splitting and resolving a tag name are proved together. -/
theorem leaves_resolve_name (types : List TypeObject) (hr : TypesResolvable types) (hp : NamesPlain types)
    (typeId : UInt32) (leaf : Leaf) (h : leaf ∈ leaves types typeId) :
    ∃ text, leaf.name = "." ++ text ∧ resolveLeaf types typeId text = .ok (leaf.lids, leaf.softdatatype) := by
  obtain ⟨steps, lids, hne, hmn, hname, hlids, hres⟩ := leavesOf_resolve types hr _ typeId "" [] leaf h
  have hplain : ∀ s ∈ steps, s.Plain := by
    intro s hs
    obtain ⟨type, htype, element, hmem⟩ := hmn s hs
    exact hp type htype _ hmem
  refine ⟨stepsText steps, by rw [hname, renderSteps_eq_stepsText steps hne]; simp, ?_⟩
  simp only [List.nil_append] at hlids
  simp [resolveLeaf, parseName_stepsText steps hne hplain, hres (steps.length + 1) (by omega), hlids]

end LeanS7CommPlus
