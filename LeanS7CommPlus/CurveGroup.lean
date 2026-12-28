/-!
# The group of points of an elliptic curve

Points of `y² = x³ + a·x + b` over a field in which 2 ≠ 0, with the textbook chord and tangent
addition (`Curve.add`; FIPS 186-4, D.1, SEC 1, 2.2.1). `Curve.add_assoc` proves the addition
associative, so `multiple n P`, the sum of `n` copies of `P`, does not depend on how the copies
are grouped (`Curve.multiple_add`). `CurveAssurance` uses this for the ladder of the SessionKey
blob and for PLCSIM's P-256.

The proof of associativity goes by slopes. `Joined P Q l` says that `l` is the slope of the line
through `P` and `Q`, or of the tangent if they are equal. If `l` joins `P` and `Q`, and `m ≠ l`
joins `Q` and `R`, then `w - l` joins `P + Q` and `R` and `w - m` joins `P` and `Q + R`, for
`w = (x_P - x_R) / (l - m)`; that makes both sums the same point.
-/
namespace LeanS7CommPlus.CurveGroup
open Lean.Grind

variable {F : Type} [Field F] [DecidableEq F]

inductive Point (F : Type) where
  | infinity
  | affine (x y : F)
deriving DecidableEq

/-- `y² = x³ + a·x + b` without singular points. -/
structure Curve (F : Type) [Field F] where
  a : F
  b : F
  two : (2 : F) ≠ 0
  smooth : ∀ x : F, x * x * x + a * x + b = 0 → 3 * x * x + a ≠ 0

namespace Curve
variable (c : Curve F)

def On : Point F → Prop
  | .infinity => True
  | .affine x y => y * y = x * x * x + c.a * x + c.b

def neg : Point F → Point F
  | .infinity => .infinity
  | .affine x y => .affine x (-y)

/-- The third point on the line of slope `l` through a point, mirrored in the x-axis. -/
def third (l x1 y1 x2 : F) : Point F :=
  .affine (l * l - x1 - x2) (l * (x1 - (l * l - x1 - x2)) - y1)

def add : Point F → Point F → Point F
  | .infinity, q => q
  | p, .infinity => p
  | .affine x1 y1, .affine x2 y2 =>
    if x1 = x2 then
      if y1 = -y2 then .infinity
      else third ((3 * x1 * x1 + c.a) / (2 * y1)) x1 y1 x2
    else third ((y2 - y1) / (x2 - x1)) x1 y1 x2

/-- `P + P + ... + P`, `n` times. -/
def multiple (p : Point F) : Nat → Point F
  | 0 => .infinity
  | n + 1 => c.add (multiple p n) p

/-! ## Slopes -/

/-- `l` is the slope of the line through two points of the curve, or of the tangent. -/
structure Joined (l x1 y1 x2 y2 : F) : Prop where
  chord : y1 - y2 = l * (x1 - x2)
  curve : l * (y1 + y2) = x1 * x1 + x1 * x2 + x2 * x2 + c.a

omit [DecidableEq F] in
private theorem Joined.symm {c : Curve F} {l x1 y1 x2 y2 : F} (h : c.Joined l x1 y1 x2 y2) :
    c.Joined l x2 y2 x1 y1 := ⟨by grind [h.chord], by grind [h.curve]⟩

omit [DecidableEq F] in
/-- Joined points are not each other's mirror image. -/
private theorem Joined.not_opposite {c : Curve F} {l x1 y1 x2 y2 : F} (h : c.Joined l x1 y1 x2 y2)
    (on : c.On (.affine x1 y1)) : ¬ (x1 = x2 ∧ y1 = -y2) := by
  rintro ⟨rfl, same⟩
  have chord := h.chord
  have curve := h.curve
  have zero : y2 = 0 := by have := c.two; grind
  have flat := c.smooth x1
  simp only [On] at on
  grind

private theorem add_joined {l x1 y1 x2 y2 : F} (h : c.Joined l x1 y1 x2 y2) (on : c.On (.affine x1 y1)) :
    c.add (.affine x1 y1) (.affine x2 y2) = third l x1 y1 x2 := by
  have apart := h.not_opposite on
  have chord := h.chord
  have curve := h.curve
  have two := c.two
  simp only [add]
  split
  · rename_i same
    subst same
    split
    · rename_i opposite; exact absurd ⟨rfl, opposite⟩ apart
    · have equal : y1 = y2 := by grind
      subst equal
      have nonzero : 2 * y1 ≠ 0 := by grind
      rw [show (3 * x1 * x1 + c.a) / (2 * y1) = l by grind]
  · rename_i differ
    have nonzero : x2 - x1 ≠ 0 := by grind
    rw [show (y2 - y1) / (x2 - x1) = l by grind]

private theorem joined_or_opposite {x1 y1 x2 y2 : F} (first : c.On (.affine x1 y1)) (second : c.On (.affine x2 y2)) :
    (x1 = x2 ∧ y1 = -y2) ∨ ∃ l, c.Joined l x1 y1 x2 y2 := by
  simp only [On] at first second
  have two := c.two
  by_cases same : x1 = x2
  · subst same
    by_cases opposite : y1 = -y2
    · exact Or.inl ⟨rfl, opposite⟩
    · have equal : y1 = y2 := by
        have : (y1 - y2) * (y1 + y2) = 0 := by grind
        grind
      subst equal
      have nonzero : 2 * y1 ≠ 0 := by grind
      exact Or.inr ⟨(3 * x1 * x1 + c.a) / (2 * y1), by grind, by grind⟩
  · have nonzero : x1 - x2 ≠ 0 := by grind
    exact Or.inr ⟨(y1 - y2) / (x1 - x2), by grind, by grind⟩

omit [DecidableEq F] in
private theorem on_third {l x1 y1 x2 y2 : F} (h : c.Joined l x1 y1 x2 y2) (on : c.On (.affine x1 y1)) :
    c.On (third l x1 y1 x2) := by
  have chord := h.chord
  have curve := h.curve
  simp only [On, third] at on ⊢
  grind

theorem on_add {p q : Point F} (hp : c.On p) (hq : c.On q) : c.On (c.add p q) := by
  cases p with
  | infinity => exact hq
  | affine x1 y1 =>
    cases q with
    | infinity => exact hp
    | affine x2 y2 =>
      rcases c.joined_or_opposite hp hq with ⟨rfl, rfl⟩ | ⟨l, joined⟩
      · simp [add, On]
      · rw [c.add_joined joined hp]; exact c.on_third joined hp

omit [DecidableEq F] in
theorem on_neg {p : Point F} (hp : c.On p) : c.On (neg p) := by
  cases p with
  | infinity => trivial
  | affine x y => simp only [On, neg] at hp ⊢; grind

theorem add_infinity (p : Point F) : c.add p .infinity = p := by cases p <;> rfl

theorem infinity_add (p : Point F) : c.add .infinity p = p := by cases p <;> rfl

theorem add_neg (p : Point F) : c.add p (neg p) = .infinity := by
  cases p with
  | infinity => rfl
  | affine x y => simp only [add, neg, ite_true]; rw [ite_eq_left (by grind)]

theorem neg_add (p : Point F) : c.add (neg p) p = .infinity := by
  cases p with
  | infinity => rfl
  | affine x y => simp [add, neg]

theorem add_comm {p q : Point F} (hp : c.On p) (hq : c.On q) : c.add p q = c.add q p := by
  cases p with
  | infinity => rw [infinity_add, add_infinity]
  | affine x1 y1 =>
    cases q with
    | infinity => rw [infinity_add, add_infinity]
    | affine x2 y2 =>
      rcases c.joined_or_opposite hp hq with ⟨rfl, rfl⟩ | ⟨l, joined⟩
      · exact (c.neg_add (.affine x1 y2)).trans (c.add_neg (.affine x1 y2)).symm
      · have chord := joined.chord
        rw [c.add_joined joined hp, c.add_joined joined.symm hq]
        simp only [third, Point.affine.injEq]
        constructor <;> grind

/-- `-P + (P + Q) = Q`. -/
theorem neg_add_cancel {p q : Point F} (hp : c.On p) (hq : c.On q) : c.add (neg p) (c.add p q) = q := by
  cases p with
  | infinity => simp [neg, infinity_add]
  | affine x1 y1 =>
    cases q with
    | infinity => rw [add_infinity, neg_add]
    | affine x2 y2 =>
      rcases c.joined_or_opposite hp hq with ⟨rfl, rfl⟩ | ⟨l, joined⟩
      · have : c.add (.affine x1 (-y2)) (.affine x1 y2) = .infinity := c.neg_add (.affine x1 y2)
        rw [this, add_infinity]; simp only [neg, Point.affine.injEq]; grind
      · have chord := joined.chord
        have curve := joined.curve
        rw [c.add_joined joined hp]
        have back : c.Joined (-l) x1 (-y1) (l * l - x1 - x2) (l * (x1 - (l * l - x1 - x2)) - y1) :=
          ⟨by grind, by grind⟩
        rw [neg, third, c.add_joined back (c.on_neg hp)]
        simp only [third, Point.affine.injEq]
        constructor <;> grind

theorem add_assoc {p q r : Point F} (hp : c.On p) (hq : c.On q) (hr : c.On r) :
    c.add (c.add p q) r = c.add p (c.add q r) := by
  cases p with
  | infinity => rw [infinity_add, infinity_add]
  | affine x1 y1 =>
  cases q with
  | infinity => rw [infinity_add, add_infinity]
  | affine x2 y2 =>
  cases r with
  | infinity => rw [add_infinity, add_infinity]
  | affine x3 y3 =>
  rcases c.joined_or_opposite hp hq with ⟨rfl, rfl⟩ | ⟨l, first⟩
  · have cancel := c.neg_add_cancel hq hr
    have zero : c.add (.affine x1 (-y2)) (.affine x1 y2) = .infinity := c.neg_add (.affine x1 y2)
    rw [zero, infinity_add]; exact cancel.symm
  rcases c.joined_or_opposite hq hr with ⟨rfl, rfl⟩ | ⟨m, second⟩
  · have onSum := c.on_add hp hq
    have zero : c.add (.affine x2 (-y3)) (.affine x2 y3) = .infinity := c.neg_add (.affine x2 y3)
    rw [zero, add_infinity, c.add_comm onSum hr, c.add_comm hp hq]
    have cancel := c.neg_add_cancel hq hp
    rwa [neg, show - -y3 = y3 by grind] at cancel
  have chord1 := first.chord
  have curve1 := first.curve
  have chord2 := second.chord
  have curve2 := second.curve
  by_cases parallel : l = m
  · subst parallel
    have either : (x1 - x3) * (l * l - x1 - x2 - x3) = 0 := by grind
    by_cases same : x1 = x3
    · subst same
      have : y1 = y3 := by grind
      subst this
      rw [c.add_comm (c.on_add hp hq) hr, c.add_comm hp hq]
    · have sum : l * l - x1 - x2 - x3 = 0 := by grind
      rw [c.add_joined first hp, c.add_joined second hq]
      have left : third l x1 y1 x2 = neg (.affine x3 y3) := by
        simp only [third, neg, Point.affine.injEq]; constructor <;> grind
      have right : third l x2 y2 x3 = neg (.affine x1 y1) := by
        simp only [third, neg, Point.affine.injEq]; constructor <;> grind
      rw [left, right, neg_add, add_neg]
  · have nonzero : l - m ≠ 0 := by grind
    obtain ⟨w, hw⟩ : ∃ w, w * (l - m) = x1 - x3 := ⟨(x1 - x3) / (l - m), by grind⟩
    rw [c.add_joined first hp, c.add_joined second hq]
    have left : c.Joined (w - l) (l * l - x1 - x2) (l * (x1 - (l * l - x1 - x2)) - y1) x3 y3 :=
      ⟨by grind, by grind⟩
    have right : c.Joined (w - m) x1 y1 (m * m - x2 - x3) (m * (x2 - (m * m - x2 - x3)) - y2) :=
      ⟨by grind, by grind⟩
    have onLeft := c.on_third first hp
    simp only [third] at onLeft ⊢
    rw [c.add_joined left onLeft, c.add_joined right hp]
    simp only [third, Point.affine.injEq]
    constructor <;> grind

theorem on_multiple {p : Point F} (hp : c.On p) (n : Nat) : c.On (c.multiple p n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact c.on_add ih hp

/-- `m·P + n·P = (m + n)·P`. -/
theorem multiple_add {p : Point F} (hp : c.On p) (m n : Nat) :
    c.add (c.multiple p m) (c.multiple p n) = c.multiple p (m + n) := by
  induction n with
  | zero => exact c.add_infinity _
  | succ n ih =>
    rw [multiple, ← c.add_assoc (c.on_multiple hp m) (c.on_multiple hp n) hp, ih]; rfl

/-- `n·(m·P) = (m·n)·P`: both sides of a Diffie-Hellman exchange reach the same point. -/
theorem multiple_mul {p : Point F} (hp : c.On p) (m n : Nat) :
    c.multiple (c.multiple p m) n = c.multiple p (m * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [multiple, ih, c.multiple_add hp, Nat.mul_succ]

theorem multiple_one (p : Point F) : c.multiple p 1 = p := c.infinity_add p

end Curve
end LeanS7CommPlus.CurveGroup
