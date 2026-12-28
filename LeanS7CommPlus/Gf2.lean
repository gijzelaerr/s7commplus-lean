/-!
# Polynomials over GF(2)

A natural number stands for the polynomial whose coefficient of x^i is bit `i`: addition is
`^^^`. `Gf2.product` is the schoolbook product (`Gf2.product_testBit` states its coefficients),
and `IsRemainder m r v` says that `r` is `v` modulo `m`: of lower degree, and `v - r` a multiple
of `m`. `IsRemainder.unique`: there is only one, so a function that returns such a remainder
computes multiplication in GF(2)[x]/m.
-/
namespace LeanS7CommPlus.Gf2

/-- `a · b`: the sum of `a · x^i` over the coefficients `i` that are 1 in `b`. -/
def product (a b : Nat) : Nat :=
  if h : b = 0 then 0
  else (if b % 2 = 1 then a else 0) ^^^ 2 * product a (b / 2)
termination_by b
decreasing_by omega

/-- `r` is `v` modulo the polynomial `m` of degree `degree`. -/
def IsRemainder (degree m r v : Nat) : Prop :=
  r < 2 ^ degree ∧ ∃ q, v = r ^^^ product m q

theorem product_zero (a : Nat) : product a 0 = 0 := by rw [product]; simp

theorem product_step (a b : Nat) :
    product a b = (if b % 2 = 1 then a else 0) ^^^ 2 * product a (b / 2) := by
  by_cases h : b = 0
  · subst h; simp [product_zero]
  · rw [product]; simp [h]

private theorem two_mul_xor (a b : Nat) : 2 * (a ^^^ b) = 2 * a ^^^ 2 * b := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i <;> simp [Nat.testBit_succ, Nat.testBit_xor, Nat.xor_div_two]

theorem zero_product (b : Nat) : product 0 b = 0 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : b = 0
    · rw [h, product_zero]
    · rw [product_step, ih (b / 2) (by omega)]; simp

theorem product_one (a : Nat) : product a 1 = a := by
  rw [product_step]; simp [product_zero]

theorem two_product (a b : Nat) : product (2 * a) b = 2 * product a b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : b = 0
    · subst h; simp [product_zero]
    · rw [product_step, ih (b / 2) (by omega), product_step a b, two_mul_xor]
      split <;> simp

theorem xor_product (a c b : Nat) : product (a ^^^ c) b = product a b ^^^ product c b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : b = 0
    · subst h; simp [product_zero]
    · rw [product_step, ih (b / 2) (by omega), product_step a b, product_step c b, two_mul_xor]
      split
      · simp only [Nat.xor_assoc]; congr 1
        rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_comm c]
      · simp

theorem product_xor (a b c : Nat) : product a (b ^^^ c) = product a b ^^^ product a c := by
  induction b using Nat.strongRecOn generalizing c with
  | ind b ih =>
    by_cases h : b = 0
    · subst h; simp [product_zero]
    · rw [product_step, Nat.xor_div_two, ih (b / 2) (by omega), product_step a b, product_step a c, two_mul_xor]
      have parity : (b ^^^ c) % 2 = (b % 2 + c % 2) % 2 := by
        have := Nat.testBit_xor b c 0
        simp only [Nat.testBit_zero] at this
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
          rcases Nat.mod_two_eq_zero_or_one (b ^^^ c) with hd | hd <;> simp_all
      rw [parity]
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp only [hb, hc] <;>
        apply Nat.eq_of_testBit_eq <;> intro i <;> simp [Nat.testBit_xor] <;>
        cases a.testBit i <;> simp

theorem product_two (a b : Nat) : product a (2 * b) = 2 * product a b := by
  rw [product_step]; simp

/-- The coefficient of x^n in the product is the sum of `a_{n-i} · b_i`. -/
theorem product_testBit (a b n : Nat) :
    (product a b).testBit n =
      (List.range (n + 1)).foldr (fun i sum => (a.testBit (n - i) && b.testBit i) ^^ sum) false := by
  induction n generalizing b with
  | zero =>
    rw [product_step]
    by_cases h : b % 2 = 1 <;> simp [h, Nat.testBit_zero]
  | succ n ih =>
    rw [product_step, Nat.testBit_xor, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have shift : (2 * product a (b / 2)).testBit (n + 1) = (product a (b / 2)).testBit n := by
      rw [Nat.testBit_succ]; simp
    rw [shift, ih]
    congr 1
    · by_cases h : b % 2 = 1 <;> simp [h, Nat.testBit_zero]
    · congr 1; funext i sum; simp [Nat.testBit_succ]

/-- A multiple of a polynomial of degree `degree` is 0 or has a term of at least that degree. -/
theorem product_degree {degree m q : Nat} (top : m.testBit degree = true) (below : m < 2 ^ (degree + 1))
    (nonzero : q ≠ 0) : ∃ k, degree ≤ k ∧ (product m q).testBit k = true := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [product_step]
    by_cases h : q / 2 = 0
    · have : q % 2 = 1 := by omega
      exact ⟨degree, Nat.le_refl _, by simp [this, h, product_zero, top]⟩
    · obtain ⟨k, hk, bit⟩ := ih (q / 2) (by omega) h
      refine ⟨k + 1, by omega, ?_⟩
      have high : m.testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le below (Nat.pow_le_pow_right (by omega) (by omega)))
      have shift : (2 * product m (q / 2)).testBit (k + 1) = true := by
        rw [Nat.testBit_succ]; simpa using bit
      rw [Nat.testBit_xor, shift]
      split <;> simp [high]

/-- A value has one remainder modulo `m`. -/
theorem IsRemainder.unique {degree m r s v : Nat} (top : m.testBit degree = true) (below : m < 2 ^ (degree + 1))
    (first : IsRemainder degree m r v) (second : IsRemainder degree m s v) : r = s := by
  obtain ⟨hr, q, hq⟩ := first
  obtain ⟨hs, t, ht⟩ := second
  have same : r ^^^ s = product m (q ^^^ t) := by
    rw [product_xor]
    have both : r ^^^ product m q = s ^^^ product m t := by rw [← hq, ← ht]
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (·.testBit i) both
    simp only [Nat.testBit_xor] at this ⊢
    revert this
    cases r.testBit i <;> cases s.testBit i <;> cases (product m q).testBit i <;>
      cases (product m t).testBit i <;> simp
  have small : r ^^^ s < 2 ^ degree := Nat.xor_lt_two_pow hr hs
  by_cases zero : q ^^^ t = 0
  · rw [zero, product_zero] at same
    exact Nat.eq_of_testBit_eq fun i => by
      have := congrArg (·.testBit i) same
      simpa [Nat.testBit_xor] using this
  · obtain ⟨k, hk, bit⟩ := product_degree top below zero
    rw [← same, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) hk))] at bit
    cases bit

/-- Adding a multiple of `m` to the value keeps the remainder. -/
theorem IsRemainder.add_multiple {degree m r v : Nat} (h : IsRemainder degree m r v) (q : Nat) :
    IsRemainder degree m r (v ^^^ product m q) := by
  obtain ⟨hr, t, ht⟩ := h
  exact ⟨hr, t ^^^ q, by rw [product_xor, ht, Nat.xor_assoc]⟩

end LeanS7CommPlus.Gf2
