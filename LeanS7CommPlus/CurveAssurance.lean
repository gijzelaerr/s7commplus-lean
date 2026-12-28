import LeanS7CommPlus.Blob
import LeanS7CommPlus.CurveGroup
import LeanS7CommPlus.CurveModuli

/-!
# The SessionKey ladder computes multiples of a point

`Curve.xMultiply scalar x` is the x-coordinate of `scalar · P` on `y² = x³ − x + b` modulo
2¹⁶⁰ − 47, for a point `P` with x-coordinate `x` (`Curve.xMultiply_eq`): `scalar · P` is the sum
of `scalar` copies of `P` under the textbook addition of `CurveGroup`. The point at infinity
gives 0.
-/
namespace LeanS7CommPlus
open Lean.Grind PrimeField CurveGroup
attribute [local instance] Semiring.natCast Ring.intCast

namespace CurveGroup.Curve
variable {F : Type} [Field F] [DecidableEq F] (c : Curve F)

/-- `x / z` is the x-coordinate of the point, and `z = 0` the point at infinity. -/
def Projective (x z : F) : Point F → Prop
  | .infinity => z = 0 ∧ x ≠ 0
  | .affine u _ => z ≠ 0 ∧ x = u * z

/-- The ladder's doubling, for `a = −1`. -/
theorem projective_double {x z : F} {p : Point F} (minus : c.a = -1) (hp : c.On p) (h : Projective x z p) :
    Projective ((x * x + z * z) * (x * x + z * z) - 8 * c.b * x * z * (z * z))
      (4 * z * (x * (x * x) - x * (z * z) + c.b * z * (z * z))) (c.add p p) := by
  have two := c.two
  cases p with
  | infinity =>
    obtain ⟨rfl, nonzero⟩ := h
    simp only [add, Projective]
    constructor
    · grind
    · have : x * x ≠ 0 := by grind
      have : (x * x) * (x * x) ≠ 0 := by grind
      grind
  | affine u v =>
    obtain ⟨nonzero, rfl⟩ := h
    simp only [On] at hp
    by_cases zero : v = 0
    · subst zero
      have flat := c.smooth u (by grind)
      simp only [add, ite_true]
      rw [ite_eq_left (by grind)]
      constructor
      · grind
      · have square : (u * z * (u * z) + z * z) * (u * z * (u * z) + z * z) - 8 * c.b * (u * z) * z * (z * z) =
            ((3 * u * u + c.a) * (z * z)) * ((3 * u * u + c.a) * (z * z)) := by grind
        rw [square]
        have : z * z ≠ 0 := by grind
        have : (3 * u * u + c.a) * (z * z) ≠ 0 := by grind
        grind
    · have : 2 * v ≠ 0 := by grind
      simp only [add, ite_true]
      rw [ite_eq_right (by grind)]
      simp only [third, Projective]
      obtain ⟨l, slope⟩ : ∃ l, l = (3 * u * u + c.a) / (2 * v) := ⟨_, rfl⟩
      have tangent : l * (2 * v) = 3 * u * u + c.a := by grind
      rw [← slope]
      have bottom : 4 * z * (u * z * (u * z * (u * z)) - u * z * (z * z) + c.b * z * (z * z)) =
          (z * z) * (z * z) * ((2 * v) * (2 * v)) := by grind
      rw [bottom]
      constructor
      · have : z * z ≠ 0 := by grind
        have : (z * z) * (z * z) ≠ 0 := by grind
        have : (2 * v) * (2 * v) ≠ 0 := by grind
        grind
      · have : (l * l - u - u) * ((2 * v) * (2 * v)) =
            (3 * u * u + c.a) * (3 * u * u + c.a) - 2 * u * ((2 * v) * (2 * v)) := by grind
        grind

omit [DecidableEq F] in
/-- The two chords through points of the curve and one mirrored point. -/
private theorem chords {a b s t u1 v1 u2 v2 d : F} (first : s * (u2 - u1) = v2 - v1) (second : t * (u2 - u1) = v2 + v1)
    (dist : t * t - u1 - u2 = d) (on1 : v1 * v1 = u1 * u1 * u1 + a * u1 + b) (on2 : v2 * v2 = u2 * u2 * u2 + a * u2 + b)
    (minus : a = -1) :
    (s * s - u1 - u2 + d) * ((u2 - u1) * (u2 - u1)) = 2 * (u1 + u2) * (u1 * u2 - 1) + 4 * b := by
  have split : (s * s - u1 - u2 + d) * ((u2 - u1) * (u2 - u1)) = s * (u2 - u1) * (s * (u2 - u1)) +
      t * (u2 - u1) * (t * (u2 - u1)) - 2 * (u1 + u2) * ((u2 - u1) * (u2 - u1)) := by rw [← dist]; grind
  have squares : (v2 - v1) * (v2 - v1) + (v2 + v1) * (v2 + v1) = 2 * (v1 * v1) + 2 * (v2 * v2) := by grind
  rw [split, first, second, squares, on1, on2, minus]; grind

omit [DecidableEq F] in
private theorem negated_square {a : F} (h : a ≠ 0) : -a * -a ≠ 0 := by grind

omit [DecidableEq F] in
private theorem scaled {b z1 z2 u1 u2 d w : F}
    (h : (w + d) * ((u2 - u1) * (u2 - u1)) = 2 * (u1 + u2) * (u1 * u2 - 1) + 4 * b) :
    2 * (u1 * z1 * z2 + u2 * z2 * z1) * (u1 * z1 * (u2 * z2) - z1 * z2) + 4 * b * ((z1 * z2) * (z1 * z2)) -
        d * -((u2 - u1) * (z1 * z2)) * -((u2 - u1) * (z1 * z2)) =
      w * (-((u2 - u1) * (z1 * z2)) * -((u2 - u1) * (z1 * z2))) := by
  have : 2 * (u1 * z1 * z2 + u2 * z2 * z1) * (u1 * z1 * (u2 * z2) - z1 * z2) + 4 * b * ((z1 * z2) * (z1 * z2)) =
      (2 * (u1 + u2) * (u1 * u2 - 1) + 4 * b) * ((z1 * z2) * (z1 * z2)) := by grind
  rw [this, ← h]; grind

/-- The ladder's addition of two points whose difference is `(d, e)`, for `a = −1`. -/
theorem projective_add {x1 z1 x2 z2 d e : F} {p q : Point F} (minus : c.a = -1) (hp : c.On p) (hq : c.On q)
    (difference : c.add (neg p) q = .affine d e) (h1 : Projective x1 z1 p) (h2 : Projective x2 z2 q) :
    Projective (2 * (x1 * z2 + x2 * z1) * (x1 * x2 - z1 * z2) + 4 * c.b * ((z1 * z2) * (z1 * z2)) -
        d * (x1 * z2 - x2 * z1) * (x1 * z2 - x2 * z1))
      ((x1 * z2 - x2 * z1) * (x1 * z2 - x2 * z1)) (c.add p q) := by
  have two := c.two
  cases p with
  | infinity =>
    rw [neg, infinity_add] at difference
    subst difference
    obtain ⟨rfl, nonzero1⟩ := h1
    obtain ⟨nonzero2, rfl⟩ := h2
    rw [infinity_add]
    have : x1 * z2 ≠ 0 := by grind
    constructor <;> grind
  | affine u1 v1 =>
    obtain ⟨nonzero1, rfl⟩ := h1
    cases q with
    | infinity =>
      rw [neg, add_infinity] at difference
      obtain ⟨rfl, nonzero2⟩ := h2
      cases difference
      rw [add_infinity]
      have : x2 * z1 ≠ 0 := by grind
      constructor <;> grind
    | affine u2 v2 =>
      obtain ⟨nonzero2, rfl⟩ := h2
      have scale : z1 * z2 ≠ 0 := by grind
      have on1 := hp
      have on2 := hq
      simp only [On] at on1 on2
      have differ : ¬ (u1 = u2 ∧ v1 = v2) := by
        rintro ⟨rfl, rfl⟩; rw [neg_add] at difference; cases difference
      by_cases opposite : u1 = u2
      · subst opposite
        have mirrored : v1 = -v2 := by
          have : (v1 - v2) * (v1 + v2) = 0 := by grind
          grind
        have nonzero : v2 ≠ 0 := by grind
        simp only [add, ite_true]
        rw [ite_eq_left mirrored]
        constructor
        · grind
        · have value : 2 * (u1 * z1 * z2 + u1 * z2 * z1) * (u1 * z1 * (u1 * z2) - z1 * z2) +
              4 * c.b * ((z1 * z2) * (z1 * z2)) - d * (u1 * z1 * z2 - u1 * z2 * z1) * (u1 * z1 * z2 - u1 * z2 * z1) =
              (2 * v2 * (z1 * z2)) * (2 * v2 * (z1 * z2)) := by grind
          rw [value]
          have : 2 * v2 ≠ 0 := by grind
          have : 2 * v2 * (z1 * z2) ≠ 0 := by grind
          grind
      · have apart : u2 - u1 ≠ 0 := by grind
        simp only [neg, add, opposite, ite_false, third, Point.affine.injEq] at difference
        simp only [add, opposite, ite_false, third, Projective]
        obtain ⟨s, sum⟩ : ∃ s, s = (v2 - v1) / (u2 - u1) := ⟨_, rfl⟩
        obtain ⟨t, minusSlope⟩ : ∃ t, t = (v2 - -v1) / (u2 - u1) := ⟨_, rfl⟩
        rw [← minusSlope] at difference
        rw [← sum]
        have first : s * (u2 - u1) = v2 - v1 := by grind
        have second : t * (u2 - u1) = v2 + v1 := by grind
        have dist := difference.1
        have cross : u1 * z1 * z2 - u2 * z2 * z1 = -((u2 - u1) * (z1 * z2)) := by grind
        rw [cross]
        have wide : (u2 - u1) * (z1 * z2) ≠ 0 := by grind
        exact ⟨negated_square wide, scaled (chords first second dist on1 on2 minus)⟩

end CurveGroup.Curve

namespace Curve

/-- The integers modulo 2¹⁶⁰ − 47. -/
abbrev Blob := Residue blobModulus

/-- The curve of the SessionKey blob, `y² = x³ − x + b`. -/
def blobCurve : CurveGroup.Curve Blob where
  a := -1
  b := ((b : Int) : Blob)
  two := by
    intro zero
    have := (IsCharP.ofNat_eq_zero_iff_of_lt (α := Blob) blobModulus (x := 2) (by decide +kernel)).mp zero
    omega
  smooth := by
    intro x on flat
    have singular : 27 * ((b : Int) : Blob) * ((b : Int) : Blob) = 4 := by grind
    have cast : ((27 * b * b : Int) : Blob) = ((4 : Int) : Blob) := by
      rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_ofNat, Ring.intCast_ofNat]; exact singular
    exact absurd ((IsCharP.intCast_ext_iff blobModulus).mp cast) (by decide +kernel)

private theorem cast_modP (v : Int) : ((modP v : Int) : Blob) = (v : Blob) := IsCharP.intCast_emod blobModulus v

private theorem cast_two : ((2 : Int) : Blob) = 2 := Ring.intCast_ofNat 2
private theorem cast_four : ((4 : Int) : Blob) = 4 := Ring.intCast_ofNat 4
private theorem cast_eight : ((8 : Int) : Blob) = 8 := Ring.intCast_ofNat 8

private theorem cast_double (x z : Int) :
    (((double x z).1 : Int) : Blob) = ((x : Blob) * x + z * z) * ((x : Blob) * x + z * z) - 8 * blobCurve.b * x * z * (z * z) ∧
    (((double x z).2 : Int) : Blob) = 4 * (z : Blob) * (x * (x * x) - x * (z * z) + blobCurve.b * z * (z * z)) := by
  simp only [double, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_add, cast_modP,
    cast_four, cast_eight, Semiring.pow_two, blobCurve, and_self]

private theorem cast_add (x1 z1 x2 z2 d : Int) :
    (((add x1 z1 x2 z2 d).1 : Int) : Blob) = 2 * ((x1 : Blob) * z2 + x2 * z1) * ((x1 : Blob) * x2 - z1 * z2) +
      4 * blobCurve.b * (((z1 : Blob) * z2) * (z1 * z2)) - d * ((x1 : Blob) * z2 - x2 * z1) * (x1 * z2 - x2 * z1) ∧
    (((add x1 z1 x2 z2 d).2 : Int) : Blob) = ((x1 : Blob) * z2 - x2 * z1) * (x1 * z2 - x2 * z1) := by
  simp only [add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_add, cast_two,
    cast_four, Semiring.pow_two, blobCurve, and_self]

/-- One step of the ladder on a bit of the scalar, before the reduction. -/
private def step (x : Int) (bit : Prop) [Decidable bit] (state : (Int × Int) × (Int × Int)) :
    (Int × Int) × (Int × Int) :=
  let total := add state.1.1 state.1.2 state.2.1 state.2.2 x
  let next := if bit then (total, double state.2.1 state.2.2) else (double state.1.1 state.1.2, total)
  ((modP next.1.1, modP next.1.2), (modP next.2.1, modP next.2.2))

/-- `low` holds `m · P` and `high` holds `(m + 1) · P`. -/
private def Holds (point : Point Blob) (m : Nat) (state : (Int × Int) × (Int × Int)) : Prop :=
  CurveGroup.Curve.Projective ((state.1.1 : Int) : Blob) ((state.1.2 : Int) : Blob) (blobCurve.multiple point m) ∧
  CurveGroup.Curve.Projective ((state.2.1 : Int) : Blob) ((state.2.2 : Int) : Blob) (blobCurve.multiple point (m + 1))

private theorem step_holds {x : Int} {y : Blob} {m : Nat} {state : (Int × Int) × (Int × Int)} (bit : Prop) [Decidable bit]
    (on : blobCurve.On (.affine (x : Blob) y)) (h : Holds (.affine (x : Blob) y) m state) :
    Holds (.affine (x : Blob) y) (2 * m + if bit then 1 else 0) (step x bit state) := by
  obtain ⟨low, high⟩ := h
  have onLow := blobCurve.on_multiple on m
  have onHigh := blobCurve.on_multiple on (m + 1)
  have difference : blobCurve.add (CurveGroup.Curve.neg (blobCurve.multiple (.affine (x : Blob) y) m))
      (blobCurve.multiple (.affine (x : Blob) y) (m + 1)) = .affine (x : Blob) y :=
    blobCurve.neg_add_cancel onLow on
  have total := blobCurve.projective_add rfl onLow onHigh difference low high
  rw [← (cast_add _ _ _ _ _).1, ← (cast_add _ _ _ _ _).2, blobCurve.multiple_add on] at total
  have lowTwice := blobCurve.projective_double rfl onLow low
  rw [← (cast_double _ _).1, ← (cast_double _ _).2, blobCurve.multiple_add on] at lowTwice
  have highTwice := blobCurve.projective_double rfl onHigh high
  rw [← (cast_double _ _).1, ← (cast_double _ _).2, blobCurve.multiple_add on] at highTwice
  unfold Holds step
  by_cases set : bit
  · simp only [set, ite_true, cast_modP]
    rw [show 2 * m + 1 = m + (m + 1) by omega, show m + (m + 1) + 1 = m + 1 + (m + 1) by omega]
    exact ⟨total, highTwice⟩
  · simp only [set, ite_false, cast_modP]
    rw [show 2 * m + 0 = m + m by omega, show m + m + 1 = m + (m + 1) by omega]
    exact ⟨lowTwice, total⟩

private theorem loop_holds {x : Int} {y : Blob} (on : blobCurve.On (.affine (x : Blob) y)) (scalar bits : Nat)
    (count start : Nat) (whole : start + count = bits) (state : (Int × Int) × (Int × Int))
    (h : Holds (.affine (x : Blob) y) (scalar / 2 ^ (bits - start)) state) :
    Holds (.affine (x : Blob) y) scalar ((List.range' start count).foldl
      (fun state i => step x (scalar / 2 ^ (bits - 1 - i) % 2 = 1) state) state) := by
  induction count generalizing start state with
  | zero => rw [show bits - start = 0 by omega] at h; simpa using h
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons]
    apply ih (start + 1) (by omega)
    have next := step_holds (scalar / 2 ^ (bits - 1 - start) % 2 = 1) on h
    have halves : scalar / 2 ^ (bits - start) = scalar / 2 ^ (bits - 1 - start) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
    rw [halves] at next
    rw [show bits - (start + 1) = bits - 1 - start by omega]
    have parts : 2 * (scalar / 2 ^ (bits - 1 - start) / 2) +
        (if scalar / 2 ^ (bits - 1 - start) % 2 = 1 then 1 else 0) = scalar / 2 ^ (bits - 1 - start) := by
      split <;> omega
    rwa [parts] at next

/-- The x-coordinate of a point, and 0 for the point at infinity. -/
def xOf : Point Blob → Blob
  | .infinity => 0
  | .affine u _ => u

/-- The scalar's bits. -/
private def width (scalar : Nat) : Nat := if scalar = 0 then 0 else Nat.log2 scalar + 1

private def ladder (scalar x : Nat) : (Int × Int) × (Int × Int) :=
  (List.range' 0 (width scalar)).foldl
    (fun state i => step ((x % p : Nat) : Int) (scalar / 2 ^ (width scalar - 1 - i) % 2 = 1) state)
    ((1, 0), (((x % p : Nat) : Int), 1))

private def Reduced (v : Int) : Prop := 0 ≤ v ∧ v < (p : Int)

private theorem modP_reduced (v : Int) : Reduced (modP v) :=
  ⟨Int.emod_nonneg _ (by decide +kernel), Int.emod_lt_of_pos _ (by decide +kernel)⟩

private theorem ladder_reduced (scalar x : Nat) :
    Reduced (ladder scalar x).1.1 ∧ Reduced (ladder scalar x).1.2 := by
  unfold ladder
  have all : ∀ (indexes : List Nat) (state : (Int × Int) × (Int × Int)), Reduced state.1.1 ∧ Reduced state.1.2 →
      Reduced (indexes.foldl (fun state i =>
        step ((x % p : Nat) : Int) (scalar / 2 ^ (width scalar - 1 - i) % 2 = 1) state) state).1.1 ∧
      Reduced (indexes.foldl (fun state i =>
        step ((x % p : Nat) : Int) (scalar / 2 ^ (width scalar - 1 - i) % 2 = 1) state) state).1.2 := by
    intro indexes
    induction indexes with
    | nil => exact fun _ h => h
    | cons i rest ih => exact fun state _ => ih _ ⟨modP_reduced _, modP_reduced _⟩
  have one : Reduced 1 := by unfold Reduced; decide +kernel
  have zero : Reduced 0 := by unfold Reduced; decide +kernel
  exact all _ _ ⟨one, zero⟩

private theorem xMultiply_ladder (scalar x : Nat) : xMultiply scalar x =
    if (ladder scalar x).1.2.toNat = 0 then 0
    else (ladder scalar x).1.1.toNat * power p 160 (ladder scalar x).1.2.toNat (p - 2) % p := by
  have loop : ladder scalar x = forIn (m := Id) (List.range' 0 (width scalar)) ((1, 0), (((x % p : Nat) : Int), 1))
      fun i state => ForInStep.yield
        (step ((x % p : Nat) : Int) (scalar / 2 ^ (width scalar - 1 - i) % 2 = 1) state) :=
    (List.forIn_pure_yield_eq_foldl (m := Id) ..).symm
  rw [loop]
  unfold xMultiply
  simp only [Id.run]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp only [bind, pure]
  have body : ∀ (state : (Int × Int) × (Int × Int)) (i : Nat),
      (if scalar / 2 ^ (width scalar - 1 - i) % 2 = 1 then
        ((ForInStep.yield (((modP (add state.1.1 state.1.2 state.2.1 state.2.2 ((x % p : Nat) : Int)).1,
          modP (add state.1.1 state.1.2 state.2.1 state.2.2 ((x % p : Nat) : Int)).2)),
          (modP (double state.2.1 state.2.2).1, modP (double state.2.1 state.2.2).2))))
      else ForInStep.yield ((modP (double state.1.1 state.1.2).1, modP (double state.1.1 state.1.2).2),
          (modP (add state.1.1 state.1.2 state.2.1 state.2.2 ((x % p : Nat) : Int)).1,
          modP (add state.1.1 state.1.2 state.2.1 state.2.2 ((x % p : Nat) : Int)).2))) =
      ForInStep.yield (step ((x % p : Nat) : Int) (scalar / 2 ^ (width scalar - 1 - i) % 2 = 1) state) := by
    intro state i; unfold step; split <;> rfl
  simp only [show (if scalar = 0 then 0 else Nat.log2 scalar + 1) = width scalar from rfl,
    show (width scalar - 0 + 1 - 1) / 1 = width scalar by rw [Nat.div_one]; omega, body]

theorem xMultiply_lt (scalar x : Nat) : xMultiply scalar x < p := by
  rw [xMultiply_ladder]
  split
  · decide +kernel
  · exact Nat.mod_lt _ (by decide +kernel)

/-- `xMultiply scalar x` is the x-coordinate of `scalar · P`, for `P` on the curve with
    x-coordinate `x`. -/
theorem xMultiply_eq (scalar x : Nat) (y : Blob) (on : blobCurve.On (.affine ((x : Nat) : Blob) y)) :
    ((xMultiply scalar x : Nat) : Blob) = xOf (blobCurve.multiple (.affine ((x : Nat) : Blob) y) scalar) := by
  have large : 0 < p := by decide +kernel
  have cast_p : ∀ n : Nat, ((n % p : Nat) : Blob) = (n : Blob) := IsCharP.natCast_emod blobModulus
  have start : (((x % p : Nat) : Int) : Blob) = ((x : Nat) : Blob) := by
    rw [Ring.intCast_natCast]; exact cast_p x
  have on' : blobCurve.On (.affine (((x % p : Nat) : Int) : Blob) y) := by rw [start]; exact on
  have zero_div : scalar / 2 ^ (width scalar - 0) = 0 := by
    unfold width
    split
    · rename_i zero; simp [zero]
    · rename_i nonzero; exact Nat.div_eq_of_lt Nat.lt_log2_self
  have held : Holds (.affine (((x % p : Nat) : Int) : Blob) y) scalar (ladder scalar x) := by
    apply loop_holds on' scalar (width scalar) (width scalar) 0 (by omega)
    rw [zero_div]
    refine ⟨⟨Ring.intCast_zero, ?_⟩, ?_⟩
    · show ((1 : Int) : Blob) ≠ 0
      rw [Ring.intCast_one]; exact fun same => Field.zero_ne_one same.symm
    · rw [Nat.zero_add, blobCurve.multiple_one]
      show ((1 : Int) : Blob) ≠ 0 ∧ _ = _ * ((1 : Int) : Blob)
      rw [Ring.intCast_one]
      exact ⟨fun same => Field.zero_ne_one same.symm, (Semiring.mul_one _).symm⟩
  obtain ⟨⟨xLow, xHigh⟩, zLow, zHigh⟩ := ladder_reduced scalar x
  rw [start] at held
  have low := held.1
  rw [xMultiply_ladder]
  generalize (ladder scalar x).1.1 = top at low xLow xHigh
  generalize (ladder scalar x).1.2 = bottom at low zLow zHigh
  obtain ⟨top, rfl⟩ := Int.eq_ofNat_of_zero_le xLow
  obtain ⟨bottom, rfl⟩ := Int.eq_ofNat_of_zero_le zLow
  rw [Ring.intCast_natCast, Ring.intCast_natCast] at low
  simp only [Int.toNat_natCast]
  have vanish : ((bottom : Nat) : Blob) = 0 ↔ bottom = 0 :=
    IsCharP.natCast_eq_zero_iff_of_lt blobModulus (show bottom < p by omega)
  cases result : blobCurve.multiple (.affine ((x : Nat) : Blob) y) scalar with
  | infinity =>
    rw [result] at low
    rw [ite_eq_left (vanish.mp low.1)]; exact Semiring.natCast_zero
  | affine u v =>
    rw [result] at low
    obtain ⟨nonzero, value⟩ := low
    rw [ite_eq_right (fun zero => nonzero (vanish.mpr zero)), cast_p, Semiring.natCast_mul, value,
      power_eq _ _ _ _ (by decide +kernel), cast_p, Semiring.natCast_pow]
    have inverse := Field.mul_inv_cancel nonzero
    show u * (bottom : Blob) * (bottom : Blob)⁻¹ = u
    rw [Semiring.mul_assoc, inverse, Semiring.mul_one]

/-- The blob's base point: its x-coordinate, with the smaller of the two y-coordinates. -/
def generator : Point Blob := .affine ((generatorX : Nat) : Blob) ((0x57a735e99d694cfe6c7fe8f788bcf113cd8c673b : Nat) : Blob)

theorem generator_on : blobCurve.On generator := by
  have cast : ((0x57a735e99d694cfe6c7fe8f788bcf113cd8c673b * 0x57a735e99d694cfe6c7fe8f788bcf113cd8c673b : Nat) : Int) % (blobModulus : Int) =
      ((generatorX * generatorX * generatorX : Nat) + -1 * (generatorX : Int) + b) % (blobModulus : Int) := by
    decide +kernel
  have equal := (IsCharP.intCast_ext_iff (α := Blob) blobModulus).mpr cast
  rw [Ring.intCast_add, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_natCast,
    Ring.intCast_natCast, Ring.intCast_neg_one, Semiring.natCast_mul, Semiring.natCast_mul, Semiring.natCast_mul] at equal
  exact equal

/-- The Diffie-Hellman exchange of the seed: if the controller's public x-coordinate is that of
    `secret · G`, the ladder gives the x-coordinate of `secret · scalar · G`, which the
    controller computes from the ephemeral `scalar · G` in the same way. -/
theorem xMultiply_shared (scalar secret publicX : Nat) (y : Blob)
    (h : blobCurve.multiple generator secret = .affine ((publicX : Nat) : Blob) y) :
    ((xMultiply scalar publicX : Nat) : Blob) = xOf (blobCurve.multiple generator (secret * scalar)) := by
  have on := blobCurve.on_multiple generator_on secret
  rw [h] at on
  rw [xMultiply_eq scalar publicX y on, ← h, blobCurve.multiple_mul generator_on]

end Curve
end LeanS7CommPlus
