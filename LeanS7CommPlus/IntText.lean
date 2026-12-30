import Init

/-!
# Integers as text

An integer written in decimal, as `toString` prints it, and a reader that gives it back
(`parseIntChars_toString`). The reader accepts what `String.toInt?` accepts: digits with
single underscores between them and an optional `-`. It works on characters, whose lemmas
the toolchain has.
-/

namespace LeanS7CommPlus

/-- Whether `chars` is a decimal number as `String.isNat` reads it: digits, with single
    underscores between them. `afterDigit` says whether the previous character was a digit. -/
def decimalChars : Bool → List Char → Bool
  | afterDigit, [] => afterDigit
  | afterDigit, c :: rest =>
    if c = '_' then afterDigit && decimalChars false rest
    else if c.isDigit then decimalChars true rest
    else false

/-- A natural number written in decimal, as `String.toNat?` reads it (underscores between
    digits are skipped). -/
def parseNatChars (chars : List Char) : Option Nat :=
  if decimalChars false chars then
    some (chars.foldl (fun n c => if c = '_' then n else 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- An integer written in decimal with an optional `-`, as `String.toInt?` reads it. -/
def parseIntChars : List Char → Option Int
  | '-' :: rest => (parseNatChars rest).map Int.negOfNat
  | chars => (parseNatChars chars).map Int.ofNat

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

theorem not_mem_toString_int {i : Int} {c : Char} (hc : c ≠ '-') (hd : c.isDigit = false) :
    c ∉ (toString i).toList := by
  intro h
  rcases mem_toString_int h with e | e
  · exact hc e
  · rw [hd] at e; exact Bool.false_ne_true e

/-! ## Lists of integers -/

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

/-- Integers separated by commas are read back. -/
theorem parseInts_text : ∀ indices : List Int, indices ≠ [] →
    ((",".intercalate (indices.map toString)).toList.splitOn ',').mapM parseIntChars = some indices := by
  intro indices hne
  rw [indicesText_toList, List.splitOn_intercalate ',' _ (by simpa using hne)]
  · clear hne
    induction indices with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.mapM_cons, parseIntChars_toString, ih]; rfl
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨i, -, rfl⟩ := hl
    exact not_mem_toString_int (by decide) (by decide)

end LeanS7CommPlus
