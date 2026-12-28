import LeanS7CommPlus.Gf2
import LeanS7CommPlus.Plcsim

/-!
# The SessionKey checksums multiply in GF(2¹²⁸)

`Checksum.multiply` (the blob of real controllers) returns the product of two polynomials over
GF(2) modulo x¹²⁸ + x³² + x¹⁵ + x² + 1, and `Plcsim.Ghash.mul` (PLCSIM) the product modulo
GCM's x¹²⁸ + x⁷ + x² + x + 1, where a block's most significant bit is the coefficient of x⁰
(NIST SP 800-38D, 6.3). `Gf2.IsRemainder.unique` makes each the only such value.
-/
namespace LeanS7CommPlus
open Gf2

namespace Checksum

/-- `2 · a`, reduced once. -/
private def double (a : Nat) : Nat := if 2 ^ 128 ≤ a * 2 then a * 2 ^^^ polynomial else a * 2

private theorem double_eq (a : Nat) :
    double a = 2 * a ^^^ product polynomial (if 2 ^ 128 ≤ a * 2 then 1 else 0) := by
  unfold double; split <;> simp [product_one, product_zero, Nat.mul_comm]

private theorem double_lt {a : Nat} (h : a < 2 ^ 128) : double a < 2 ^ 128 := by
  unfold double; split
  · rename_i big
    apply Nat.lt_pow_two_of_testBit; intro i hi
    rw [Nat.testBit_xor]
    by_cases top : i = 128
    · subst top
      have set : (a * 2).testBit 128 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : a * 2 / 2 ^ 128 = 1 := by omega
        simp [this]
      rw [set]; decide +kernel
    · have more : 2 ^ 129 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a * 2 < 2 ^ 129 by omega) more),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show polynomial < 2 ^ 129 by decide) more)]
      rfl
  · omega

private def step (state : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (if state.2.2 % 2 = 1 then state.1 ^^^ state.2.1 else state.1, double state.2.1, state.2.2 / 2)

private theorem step_value (p a b : Nat) :
    p ^^^ product a b = (step (p, a, b)).1 ^^^ product (step (p, a, b)).2.1 (step (p, a, b)).2.2 ^^^
      product polynomial (if 2 ^ 128 ≤ a * 2 then b / 2 else 0) := by
  simp only [step, double_eq, xor_product, two_product]
  rw [product_step a b]
  have move : product (product polynomial (if 2 ^ 128 ≤ a * 2 then 1 else 0)) (b / 2) =
      product polynomial (if 2 ^ 128 ≤ a * 2 then b / 2 else 0) := by
    split <;> simp [product_one, product_zero, zero_product]
  rw [move]
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  split <;> simp [Nat.xor_assoc]

private theorem loop {α : Type} (items : List α) (p a b : Nat) (hp : p < 2 ^ 128) (ha : a < 2 ^ 128)
    (hb : b < 2 ^ items.length) :
    IsRemainder 128 polynomial (Id.run (forIn items (p, a, b) fun _ state =>
      if state.2.2 = 0 then pure (ForInStep.done state) else pure (ForInStep.yield (step state)))).1
      (p ^^^ product a b) := by
  induction items generalizing p a b with
  | nil =>
    have : b = 0 := by simp at hb; omega
    subst this
    exact ⟨hp, 0, by simp [product_zero, Id.run, pure]⟩
  | cons _ rest ih =>
    rw [List.forIn_cons]
    by_cases zero : b = 0
    · subst zero
      exact ⟨by show p < 2 ^ 128; exact hp, 0, by show p ^^^ product a 0 = p ^^^ _; simp [product_zero]⟩
    · rw [step_value]
      have next := ih (step (p, a, b)).1 (step (p, a, b)).2.1 (step (p, a, b)).2.2
        (by simp only [step]; split
            · exact Nat.xor_lt_two_pow hp ha
            · exact hp)
        (double_lt ha)
        (by simp only [step]; simp only [List.length_cons, Nat.pow_succ] at hb; omega)
      have added := next.add_multiple (if 2 ^ 128 ≤ a * 2 then b / 2 else 0)
      simpa [zero] using added

/-- `multiply a b` is `a · b` in GF(2)[x] modulo x¹²⁸ + x³² + x¹⁵ + x² + 1. -/
theorem multiply_eq {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    IsRemainder 128 polynomial (multiply a b) (product a b) := by
  have run := loop (List.range' 0 129) 0 a b (by decide) ha (by simp only [List.length_range']; omega)
  rw [Nat.zero_xor] at run
  have same : multiply a b = (Id.run (forIn (List.range' 0 129) (0, a, b) fun _ state =>
      if state.2.2 = 0 then pure (ForInStep.done state) else pure (ForInStep.yield (step state)))).1 := by
    simp only [multiply, Id.run]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    simp only [bind, pure]
    congr 1
    congr 1
    funext _ state
    simp only [step, double, ge_iff_le]
    split
    · rfl
    · split <;> split <;> rfl
  rw [same]; exact run

/-- A value of lower degree that differs from the product by a multiple of the polynomial is
    `multiply a b`. -/
theorem multiply_unique {a b r : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : IsRemainder 128 polynomial r (product a b)) : r = multiply a b :=
  h.unique (by decide +kernel) (by decide) (multiply_eq ha hb)

end Checksum

namespace Plcsim.Ghash

/-- GCM's polynomial, with bit `i` the coefficient of x^i. -/
def gcmPolynomial : Nat := 2 ^ 128 + 2 ^ 7 + 2 ^ 2 + 2 + 1

/-- The polynomial a block stands for: its most significant bit is the coefficient of x⁰. -/
def blockPolynomial (block : Nat) : Nat := (BitVec.ofNat 128 block).reverse.toNat

theorem blockPolynomial_testBit (block i : Nat) :
    (blockPolynomial block).testBit i = (decide (i < 128) && block.testBit (127 - i)) := by
  rw [blockPolynomial, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  by_cases h : i < 128
  · simp [h, BitVec.getLsbD_ofNat]; intro _; omega
  · simp [h]

private theorem blockPolynomial_xor (a b : Nat) :
    blockPolynomial (a ^^^ b) = blockPolynomial a ^^^ blockPolynomial b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [blockPolynomial_testBit, Nat.testBit_xor]
  cases decide (i < 128) <;> simp

private theorem blockPolynomial_lt (block : Nat) : blockPolynomial block < 2 ^ 128 := BitVec.isLt _

/-- `timesX` multiplies by x and reduces. -/
theorem blockPolynomial_timesX {v : Nat} (h : v < 2 ^ 128) :
    blockPolynomial (timesX v) = 2 * blockPolynomial v ^^^ product gcmPolynomial (v % 2) := by
  have constants : ∀ i < 128, reduction.testBit (127 - i) = gcmPolynomial.testBit i := by decide +kernel
  have odd : product gcmPolynomial (v % 2) = if v % 2 = 1 then gcmPolynomial else 0 := by
    split
    · rename_i one; rw [one, product_one]
    · rw [show v % 2 = 0 by omega, product_zero]
  have low : v.testBit 0 = decide (v % 2 = 1) := Nat.testBit_zero v
  rw [odd]
  apply Nat.eq_of_testBit_eq; intro i
  rw [blockPolynomial_testBit, timesX, Nat.testBit_xor, Nat.testBit_xor]
  have left : (2 * blockPolynomial v).testBit i = (decide (0 < i ∧ i < 129) && v.testBit (128 - i)) := by
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega), blockPolynomial_testBit]
      rw [show 128 - (i + 1) = 127 - i by omega]
      congr 1
  have shifted : (v / 2).testBit (127 - i) = v.testBit (127 - i + 1) := (Nat.testBit_succ v _).symm
  rw [left, shifted]
  by_cases small : i < 128
  · have wide : i < 129 := by omega
    rw [show 127 - i + 1 = 128 - i by omega]
    by_cases first : i = 0
    · subst first
      rw [Nat.testBit_lt_two_pow h]
      split <;> simp [constants 0 (by omega)]
    · have positive : 0 < i := by omega
      split <;> simp [small, wide, positive, constants i small]
  · by_cases top : i = 128
    · subst top
      rw [show 128 - 128 = 0 from rfl, low]
      by_cases one : v % 2 = 1 <;> simp [one] <;> decide +kernel
    · have more : 2 ^ 129 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have none : gcmPolynomial.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) more)
      have beyond : ¬ i < 129 := by omega
      split <;> simp [small, beyond, none]

private theorem timesX_lt {v : Nat} (h : v < 2 ^ 128) : timesX v < 2 ^ 128 := by
  unfold timesX
  apply Nat.xor_lt_two_pow (by omega)
  split <;> decide

private theorem loop (a count start p v : Nat) (whole : start + count = 128) (hp : p < 2 ^ 128) (hv : v < 2 ^ 128) :
    IsRemainder 128 gcmPolynomial
      (blockPolynomial (Id.run (forIn (List.range' start count) (p, v) fun i state =>
        pure (ForInStep.yield ((if a / 2 ^ (127 - i) % 2 = 1 then state.1 ^^^ state.2 else state.1),
          timesX state.2)))).1)
      (blockPolynomial p ^^^ product (blockPolynomial v) (blockPolynomial a / 2 ^ start)) := by
  induction count generalizing start p v with
  | zero =>
    have : blockPolynomial a / 2 ^ start = 0 := by
      rw [show start = 128 by omega]; exact Nat.div_eq_of_lt (blockPolynomial_lt a)
    rw [this]
    exact ⟨blockPolynomial_lt _, 0, by simp [product_zero, Id.run, pure]⟩
  | succ count ih =>
    rw [List.range'_succ, List.forIn_cons]
    have next := ih (start + 1) (if a / 2 ^ (127 - start) % 2 = 1 then p ^^^ v else p) (timesX v) (by omega)
      (by split
          · exact Nat.xor_lt_two_pow hp hv
          · exact hp) (timesX_lt hv)
    have bit : (blockPolynomial a / 2 ^ start % 2 = 1) ↔ (a / 2 ^ (127 - start) % 2 = 1) := by
      have := blockPolynomial_testBit a start
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at this
      simpa [show start < 128 by omega] using this
    have value : blockPolynomial p ^^^ product (blockPolynomial v) (blockPolynomial a / 2 ^ start) =
        blockPolynomial (if a / 2 ^ (127 - start) % 2 = 1 then p ^^^ v else p) ^^^
          product (blockPolynomial (timesX v)) (blockPolynomial a / 2 ^ (start + 1)) ^^^
          product gcmPolynomial (if v % 2 = 1 then blockPolynomial a / 2 ^ (start + 1) else 0) := by
      rw [blockPolynomial_timesX hv, xor_product, two_product, product_step (blockPolynomial v),
        Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have move : product (product gcmPolynomial (v % 2)) (blockPolynomial a / 2 ^ (start + 1)) =
          product gcmPolynomial (if v % 2 = 1 then blockPolynomial a / 2 ^ (start + 1) else 0) := by
        split
        · rename_i one; rw [one, product_one]
        · rw [show v % 2 = 0 by omega, product_zero, zero_product]
      rw [move]
      simp only [bit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      split <;> simp [blockPolynomial_xor, Nat.xor_assoc]
    rw [value]
    exact next.add_multiple _

/-- `mul a b` is `a · b` in GCM's field: the product of the blocks' polynomials modulo
    x¹²⁸ + x⁷ + x² + x + 1. -/
theorem mul_eq (a : Nat) {b : Nat} (hb : b < 2 ^ 128) :
    IsRemainder 128 gcmPolynomial (blockPolynomial (mul a b)) (product (blockPolynomial b) (blockPolynomial a)) := by
  have run := loop a 128 0 0 b rfl (by decide) hb
  have zero : blockPolynomial 0 = 0 := by decide +kernel
  rw [zero, Nat.zero_xor, Nat.pow_zero, Nat.div_one] at run
  have same : mul a b = (Id.run (forIn (List.range' 0 128) (0, b) fun i state =>
      pure (ForInStep.yield ((if a / 2 ^ (127 - i) % 2 = 1 then state.1 ^^^ state.2 else state.1),
        timesX state.2)))).1 := by
    simp only [mul, Id.run]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    refine congrArg Prod.fst (congrArg (forIn (m := Id) (List.range' 0 128) (0, b)) ?_)
    funext i state
    split <;> rfl
  rw [same]; exact run

end Plcsim.Ghash
end LeanS7CommPlus
