import LeanS7CommPlus.Plcsim
import LeanS7CommPlus.CurveGroup
import LeanS7CommPlus.CurveModuli

/-!
# PLCSIM's P-256 arithmetic computes multiples of a point

`P256.add` is the textbook addition of `CurveGroup` on `y² = x³ − 3x + b` modulo the P-256 prime
(`P256.point_add`), and `P256.mul k P` is the sum of `k` copies of `P`, for every 256-bit `k`
and every point `P` of the curve (`P256.point_mul`).
-/
namespace LeanS7CommPlus.Plcsim.P256
open Lean.Grind PrimeField CurveGroup
attribute [local instance] Semiring.natCast Ring.intCast

/-- The integers modulo the P-256 prime. -/
abbrev Base := Residue p256Modulus

theorem p_eq : p = p256Modulus := by decide +kernel

private theorem cast_mod (n : Nat) : ((n % p : Nat) : Base) = (n : Base) := by
  rw [p_eq]; exact IsCharP.natCast_emod p256Modulus n

private theorem cast_zero_iff {n : Nat} : ((n : Nat) : Base) = 0 ↔ n % p = 0 := by
  rw [p_eq]; exact IsCharP.natCast_eq_zero_iff p256Modulus n

private theorem cast_inj {m n : Nat} (hm : m < p) (hn : n < p) : ((m : Nat) : Base) = (n : Base) ↔ m = n := by
  rw [p_eq] at hm hn; exact IsCharP.natCast_eq_iff_of_lt p256Modulus hm hn

private theorem cast_p : ((p : Nat) : Base) = 0 := cast_zero_iff.mpr (Nat.mod_self p)

private theorem cast_complement {n : Nat} (h : n ≤ p) : ((p - n : Nat) : Base) = -(n : Base) := by
  have sum : ((p - n + n : Nat) : Base) = 0 := by rw [Nat.sub_add_cancel h]; exact cast_p
  rw [Semiring.natCast_add] at sum
  grind

private theorem cast_two : ((2 : Nat) : Base) = 2 := (Semiring.ofNat_eq_natCast 2).symm
private theorem cast_three : ((3 : Nat) : Base) = 3 := (Semiring.ofNat_eq_natCast 3).symm

private theorem cast_inv (n : Nat) : ((inv n : Nat) : Base) = (n : Base)⁻¹ := by
  unfold inv
  rw [power_eq _ _ _ _ (by decide +kernel), cast_mod, Semiring.natCast_pow, p_eq]; rfl

/-- P-256 (FIPS 186-4, D.1.2.3). -/
def curve : CurveGroup.Curve Base where
  a := -3
  b := (b : Base)
  two := by
    intro zero
    have := (IsCharP.ofNat_eq_zero_iff_of_lt (α := Base) p256Modulus (x := 2) (by decide +kernel)).mp zero
    omega
  smooth := by
    intro x on flat
    have six : (3 : Base) ≠ 0 := by
      intro zero
      have := (IsCharP.ofNat_eq_zero_iff_of_lt (α := Base) p256Modulus (x := 3) (by decide +kernel)).mp zero
      omega
    have square : x * x = 1 := by
      have : 3 * (x * x - 1) = 0 := by grind
      grind
    have singular : (b : Base) * (b : Base) = 4 := by grind
    have cast : ((b * b : Nat) : Base) = ((4 : Nat) : Base) := by
      rw [Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 4]; exact singular
    exact absurd ((IsCharP.natCast_ext_iff p256Modulus).mp cast) (by decide +kernel)

/-- The point that a pair of coordinates stands for. -/
def point : Point → CurveGroup.Point Base
  | none => .infinity
  | some (x, y) => .affine (x : Base) (y : Base)

/-- Coordinates below the prime, of a point on the curve. -/
def Valid : Point → Prop
  | none => True
  | some (x, y) => x < p ∧ y < p ∧ curve.On (.affine (x : Base) (y : Base))

theorem Valid.on {q : Point} (h : Valid q) : curve.On (point q) := by
  cases q with
  | none => trivial
  | some q => exact h.2.2

private theorem mod_lt (n : Nat) : n % p < p := Nat.mod_lt _ (by decide +kernel)

/-- The code's formula for the third point, for any slope. -/
private theorem third_eq (l x1 y1 x2 x3 : Nat) (hy : y1 < p) (top : ((x3 : Nat) : Base) = l * l - x1 - x2)
    (small : x3 < p) :
    CurveGroup.Point.affine (x3 : Base) (((l * (x1 + p - x3) + p - y1) % p : Nat) : Base) =
      CurveGroup.Curve.third (l : Base) x1 y1 x2 := by
  simp only [CurveGroup.Curve.third, CurveGroup.Point.affine.injEq]
  refine ⟨top, ?_⟩
  rw [cast_mod, show l * (x1 + p - x3) + p - y1 = l * (x1 + (p - x3)) + (p - y1) by
      rw [Nat.add_sub_assoc (Nat.le_of_lt small)]; omega,
    Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_add, cast_complement (Nat.le_of_lt small),
    cast_complement (Nat.le_of_lt hy), top]
  grind

theorem point_double {q : Point} (h : Valid q) : point (double q) = curve.add (point q) (point q) := by
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨x, y⟩ := q
    obtain ⟨hx, hy, on⟩ := h
    have two := curve.two
    have zero : ((y : Nat) : Base) = 0 ↔ y = 0 := by rw [cast_zero_iff, Nat.mod_eq_of_lt hy]
    simp only [double, point, CurveGroup.Curve.add, ite_true]
    by_cases flat : y = 0
    · rw [ite_eq_left flat, ite_eq_left (by have := zero.mpr flat; grind)]
    · have nonzero : ((y : Nat) : Base) ≠ 0 := fun h => flat (zero.mp h)
      rw [ite_eq_right flat, ite_eq_right (by grind)]
      dsimp only
      rw [third_eq _ x y x _ hy _ (mod_lt _)]
      · refine congrArg (fun l => CurveGroup.Curve.third l _ _ _) ?_
        rw [cast_mod, Semiring.natCast_mul, cast_mod, cast_inv, cast_mod]
        simp only [Semiring.natCast_add, Semiring.natCast_mul, cast_two, cast_three,
          cast_complement (show 1 ≤ p by decide +kernel), Semiring.natCast_one, Field.div_eq_mul_inv, curve]
        congr 1
      · rw [cast_mod]
        simp only [Semiring.natCast_add, Semiring.natCast_mul, cast_two, cast_complement (Nat.le_of_lt hx)]
        grind

theorem point_add {q r : Point} (hq : Valid q) (hr : Valid r) :
    point (add q r) = curve.add (point q) (point r) := by
  cases q with
  | none => simp only [add, point]; exact (curve.infinity_add _).symm
  | some q =>
  cases r with
  | none => simp only [add, point]; exact (curve.add_infinity _).symm
  | some r =>
    have doubled := point_double hq
    obtain ⟨x1, y1⟩ := q
    obtain ⟨x2, y2⟩ := r
    obtain ⟨hx1, hy1, on1⟩ := hq
    obtain ⟨hx2, hy2, on2⟩ := hr
    have two := curve.two
    simp only [add]
    by_cases same : x1 = x2
    · subst same
      have opposite : ((y1 : Nat) : Base) = -(y2 : Base) ↔ (y1 + y2) % p = 0 := by
        rw [← cast_zero_iff, Semiring.natCast_add]; constructor <;> intro h <;> grind
      rw [ite_eq_left rfl]
      by_cases zero : (y1 + y2) % p = 0
      · rw [ite_eq_left zero]
        simp only [point, CurveGroup.Curve.add, ite_true]
        rw [ite_eq_left (opposite.mpr zero)]
      · rw [ite_eq_right zero, doubled]
        have apart : ((y1 : Nat) : Base) ≠ -(y2 : Base) := fun h => zero (opposite.mp h)
        simp only [CurveGroup.Curve.On] at on1 on2
        have equal : ((y1 : Nat) : Base) = (y2 : Base) := by
          have : ((y1 : Base) - (y2 : Base)) * ((y1 : Base) + (y2 : Base)) = 0 := by grind
          grind
        rw [(cast_inj hy1 hy2).mp equal]
    · have differ : ((x1 : Nat) : Base) ≠ (x2 : Base) := fun h => same ((cast_inj hx1 hx2).mp h)
      rw [ite_eq_right same]
      simp only [point, CurveGroup.Curve.add]
      rw [ite_eq_right differ, third_eq _ x1 y1 x2 _ hy1 _ (mod_lt _)]
      · refine congrArg (fun l => CurveGroup.Curve.third l _ _ _) ?_
        rw [cast_mod, Semiring.natCast_mul, cast_mod, cast_inv, cast_mod,
          Nat.add_sub_assoc (Nat.le_of_lt hy1), Nat.add_sub_assoc (Nat.le_of_lt hx1),
          Semiring.natCast_add, Semiring.natCast_add, cast_complement (Nat.le_of_lt hy1),
          cast_complement (Nat.le_of_lt hx1), Field.div_eq_mul_inv, Ring.sub_eq_add_neg, Ring.sub_eq_add_neg]
      · rw [cast_mod]
        generalize (y2 + p - y1) % p * inv ((x2 + p - x1) % p) % p = l
        rw [show l * l + 2 * p - x1 - x2 = l * l + ((p - x1) + (p - x2)) by omega,
          Semiring.natCast_add, Semiring.natCast_add, Semiring.natCast_mul,
          cast_complement (Nat.le_of_lt hx1), cast_complement (Nat.le_of_lt hx2)]
        grind

private theorem valid_of_point {q : Point} (small : ∀ x y, q = some (x, y) → x < p ∧ y < p) (on : curve.On (point q)) :
    Valid q := by
  cases q with
  | none => trivial
  | some q => exact ⟨(small q.1 q.2 rfl).1, (small q.1 q.2 rfl).2, on⟩

theorem double_valid {q : Point} (h : Valid q) : Valid (double q) := by
  apply valid_of_point
  · intro x y equal
    unfold double at equal
    split at equal
    · cases equal
    · split at equal
      · cases equal
      · cases equal; exact ⟨mod_lt _, mod_lt _⟩
  · rw [point_double h]; exact curve.on_add h.on h.on

theorem add_valid {q r : Point} (hq : Valid q) (hr : Valid r) : Valid (add q r) := by
  apply valid_of_point
  · intro x y equal
    unfold add at equal
    split at equal
    · subst equal; exact ⟨hr.1, hr.2.1⟩
    · subst equal; exact ⟨hq.1, hq.2.1⟩
    · split at equal
      · split at equal
        · cases equal
        · have := double_valid hq
          rw [equal] at this; exact ⟨this.1, this.2.1⟩
      · cases equal; exact ⟨mod_lt _, mod_lt _⟩
  · rw [point_add hq hr]; exact curve.on_add hq.on hr.on

private def step (k : Nat) (q : Point) (result : Point) (i : Nat) : Point :=
  if k / 2 ^ (255 - i) % 2 = 1 then add (double result) q else double result

private theorem loop {q : Point} (hq : Valid q) (k count start : Nat) (whole : start + count = 256) (result : Point)
    (valid : Valid result) (h : point result = curve.multiple (point q) (k / 2 ^ (256 - start))) :
    Valid ((List.range' start count).foldl (step k q) result) ∧
      point ((List.range' start count).foldl (step k q) result) = curve.multiple (point q) k := by
  induction count generalizing start result with
  | zero => rw [show 256 - start = 0 by omega] at h; exact ⟨valid, by simpa using h⟩
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons]
    have twice := double_valid valid
    have halves : k / 2 ^ (256 - start) = k / 2 ^ (255 - start) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
    have doubled : point (double result) = curve.multiple (point q) (2 * (k / 2 ^ (255 - start) / 2)) := by
      rw [point_double valid, h, curve.multiple_add hq.on, halves, Nat.two_mul]
    apply ih (start + 1) (by omega)
    · unfold step; split
      · exact add_valid twice hq
      · exact twice
    · rw [show 256 - (start + 1) = 255 - start by omega]
      unfold step
      split
      · rename_i odd
        rw [point_add twice hq, doubled,
          show k / 2 ^ (255 - start) = 2 * (k / 2 ^ (255 - start) / 2) + 1 by omega]
        rw [show (2 * (k / 2 ^ (255 - start) / 2) + 1) / 2 = k / 2 ^ (255 - start) / 2 by omega]; rfl
      · rename_i even
        rw [doubled]; congr 1; omega

private theorem mul_loop (k : Nat) (q : Point) : mul k q = (List.range' 0 256).foldl (step k q) none := by
  refine Eq.trans ?_ (List.forIn_pure_yield_eq_foldl (m := Id) ..)
  unfold mul
  simp only [Id.run]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine congrArg (forIn (m := Id) (List.range' 0 256) none) ?_
  funext i result
  simp only [step, pure]
  split <;> rfl

/-- `mul k q` is the sum of `k` copies of `q`, for a 256-bit `k` and a point of the curve. -/
theorem point_mul {k : Nat} (hk : k < 2 ^ 256) {q : Point} (hq : Valid q) :
    Valid (mul k q) ∧ point (mul k q) = curve.multiple (point q) k := by
  rw [mul_loop]
  exact loop hq k 256 0 rfl none trivial (by rw [Nat.sub_zero, Nat.div_eq_of_lt hk]; rfl)

/-- A pair that passes the code's check is a point of the curve. -/
theorem valid_of_onCurve {x y : Nat} (h : onCurve x y = true) : Valid (some (x, y)) := by
  simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, equation⟩ := h
  refine ⟨hx, hy, ?_⟩
  have cast := congrArg (fun n : Nat => (n : Base)) equation
  simp only [cast_mod, Semiring.natCast_add, Semiring.natCast_mul, cast_three,
    cast_complement (show 1 ≤ p by decide +kernel), Semiring.natCast_one] at cast
  simp only [CurveGroup.Curve.On, curve]
  grind

theorem generator_valid : Valid generator := valid_of_onCurve generator_onCurve

end LeanS7CommPlus.Plcsim.P256
