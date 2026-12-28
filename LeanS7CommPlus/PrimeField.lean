/-!
# Prime fields

A primitive root proves a number prime: `Certificate.valid` checks that `root ^ (p - 1) = 1`
modulo `p` and that no smaller exponent `(p - 1) / q` gives 1, for `p - 1` the product of the
primes `q` (Lucas, Pratt). `Certificate.prime` gives primality and `Certificate.fermat` that
`z ^ (p - 1) = 1` for every `z` that is not a multiple of `p`, so that `z ^ (p - 2)` is its
inverse, as the curve code computes it.
-/
namespace LeanS7CommPlus.PrimeField

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `base ^ exponent % modulus` by squaring, for an exponent of at most `bits` bits. -/
def power (modulus : Nat) : (bits base exponent : Nat) → Nat
  | 0, _, _ => 1 % modulus
  | bits + 1, base, exponent =>
    let rest := power modulus bits (base * base % modulus) (exponent / 2)
    if exponent % 2 = 1 then base * rest % modulus else rest

theorem power_eq (modulus bits base exponent : Nat) (h : exponent < 2 ^ bits) :
    power modulus bits base exponent = base ^ exponent % modulus := by
  induction bits generalizing base exponent with
  | zero => simp at h; simp [power, h]
  | succ bits ih =>
    have half : exponent / 2 < 2 ^ bits := by rw [Nat.pow_succ] at h; omega
    have square : (base * base % modulus) ^ (exponent / 2) % modulus = base ^ (2 * (exponent / 2)) % modulus := by
      rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
    simp only [power, ih _ _ half, square]
    split
    · rename_i odd
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', show (2 * (exponent / 2)).succ = exponent by omega]
    · rw [show 2 * (exponent / 2) = exponent by omega]

private theorem prime_factor {m : Nat} (large : 1 < m) (factors : List Nat) (primes : ∀ q ∈ factors, IsPrime q)
    (divides : m ∣ factors.foldr (· * ·) 1) : ∃ q ∈ factors, q ∣ m := by
  induction factors with
  | nil => simp at divides; omega
  | cons q rest ih =>
    by_cases here : q ∣ m
    · exact ⟨q, by simp, here⟩
    · have apart : Nat.Coprime m q := by
        rcases (primes q (by simp)).2 _ (Nat.gcd_dvd_right m q) with one | whole
        · exact one
        · exact absurd (whole ▸ Nat.gcd_dvd_left m q) here
      obtain ⟨r, member, found⟩ := ih (fun r hr => primes r (by simp [hr])) (apart.dvd_of_dvd_mul_left divides)
      exact ⟨r, by simp [member], found⟩

/-- An injection of `0 .. n-1` into itself reaches every value. -/
private theorem reaches (n : Nat) (f : Nat → Nat) (inside : ∀ i < n, f i < n)
    (apart : ∀ i < n, ∀ j < n, f i = f j → i = j) : ∀ v < n, ∃ i < n, f i = v := by
  induction n generalizing f with
  | zero => intro v hv; omega
  | succ n ih =>
    let g := fun i => if f i = n then f n else f i
    have gInside : ∀ i < n, g i < n := by
      intro i hi
      have a := inside i (by omega)
      have b := inside n (by omega)
      show (if f i = n then f n else f i) < n
      split
      · rename_i top
        have : f n ≠ n := fun same => by have := apart i (by omega) n (by omega) (by rw [top, same]); omega
        omega
      · omega
    have gApart : ∀ i < n, ∀ j < n, g i = g j → i = j := by
      intro i hi j hj
      show (if f i = n then f n else f i) = (if f j = n then f n else f j) → i = j
      have last := fun k (hk : k < n) (same : f k = f n) =>
        show False by have := apart k (by omega) n (by omega) same; omega
      split <;> split <;> intro same
      · rename_i a b; exact apart i (by omega) j (by omega) (by rw [a, b])
      · exact (last j hj same.symm).elim
      · exact (last i hi same).elim
      · exact apart i (by omega) j (by omega) same
    have gReaches := ih g gInside gApart
    intro v hv
    by_cases top : f n = v
    · exact ⟨n, by omega, top⟩
    · have pull : ∀ w < n, ∃ i < n + 1, f i = w ∨ (f i = n ∧ f n = w) := by
        intro w hw
        obtain ⟨i, hi, found⟩ := gReaches w hw
        refine ⟨i, by omega, ?_⟩
        change (if f i = n then f n else f i) = w at found
        split at found
        · rename_i a; exact Or.inr ⟨a, found⟩
        · exact Or.inl found
      by_cases big : v = n
      · subst big
        have less : f v < v := by have := inside v (by omega); omega
        obtain ⟨i, hi, found | found⟩ := pull (f v) less
        · obtain ⟨j, hj, back⟩ := gReaches (f v) less
          change (if f j = v then f v else f j) = f v at back
          split at back
          · rename_i a; exact ⟨j, by omega, a⟩
          · have := apart j (by omega) v (by omega) back; omega
        · exact ⟨i, hi, found.1⟩
      · obtain ⟨i, hi, found | found⟩ := pull v (by omega)
        · exact ⟨i, hi, found⟩
        · exact absurd found.2 top

structure Certificate where
  modulus : Nat
  root : Nat
  /-- The primes whose product is `modulus - 1`, each as often as it divides it. -/
  factors : List Nat

/-- The arithmetic of the certificate, for a modulus of at most 256 bits. -/
def Certificate.valid (c : Certificate) : Bool :=
  2 ≤ c.modulus && c.modulus < 2 ^ 256 && c.factors.foldr (· * ·) 1 == c.modulus - 1 &&
    power c.modulus 256 c.root (c.modulus - 1) == 1 &&
    c.factors.all fun q => power c.modulus 256 c.root ((c.modulus - 1) / q) != 1

section
variable {p a : Nat}

private theorem pow_split (e d : Nat) (one : a ^ d % p = 1) : a ^ e % p = a ^ (e % d) % p := by
  have := Nat.div_add_mod e d
  have multiple : a ^ (d * (e / d)) % p = 1 % p := by rw [Nat.pow_mul, Nat.pow_mod, one, Nat.one_pow]
  rw [← this, Nat.pow_add, Nat.mul_mod, multiple, ← Nat.mul_mod, Nat.one_mul, this]

private theorem order (large : 2 ≤ p) (factors : List Nat) (primes : ∀ q ∈ factors, IsPrime q)
    (whole : factors.foldr (· * ·) 1 = p - 1) (one : a ^ (p - 1) % p = 1)
    (smaller : ∀ q ∈ factors, a ^ ((p - 1) / q) % p ≠ 1) :
    ∀ e, 0 < e → e < p - 1 → a ^ e % p ≠ 1 := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro positive less same
    have divides : e ∣ p - 1 := by
      rcases Nat.eq_zero_or_pos ((p - 1) % e) with zero | rest
      · exact Nat.dvd_of_mod_eq_zero zero
      · have small := Nat.mod_lt (p - 1) positive
        exact absurd (by rw [← pow_split (p - 1) e same, one]) (ih _ small rest (by omega))
    obtain ⟨m, hm⟩ := divides
    have more : 1 < m := by
      rcases Nat.lt_or_ge 1 m with h | h
      · exact h
      · have : e * m ≤ e * 1 := Nat.mul_le_mul_left e h
        omega
    obtain ⟨q, member, k, hk⟩ := prime_factor more factors primes ⟨e, by rw [whole, hm, Nat.mul_comm]⟩
    have positive_q : 0 < q := by have := (primes q member).1; omega
    apply smaller q member
    rw [hm, hk, show e * (q * k) = q * (e * k) by rw [Nat.mul_left_comm], Nat.mul_div_cancel_left _ positive_q,
      Nat.pow_mul, Nat.pow_mod, same, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]

end

/-- Every residue but 0 is a power of the root. -/
private theorem Certificate.powers {c : Certificate} (h : c.valid = true) (primes : ∀ q ∈ c.factors, IsPrime q)
    {z : Nat} (nonzero : z % c.modulus ≠ 0) :
    ∃ i < c.modulus - 1, c.root ^ i % c.modulus = z % c.modulus := by
  obtain ⟨p, a, factors⟩ := c
  simp only [Certificate.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨large, bounded⟩, whole⟩, one⟩, smaller⟩ := h
  simp only at primes nonzero ⊢
  rw [power_eq _ _ _ _ (by omega)] at one
  have smaller : ∀ q ∈ factors, a ^ ((p - 1) / q) % p ≠ 1 := fun q hq => by
    have := smaller q hq
    rwa [power_eq _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at this
  have least := order large factors primes whole one smaller
  have undo : ∀ i ≤ p - 1, a ^ i * a ^ (p - 1 - i) % p = 1 := fun i hi => by
    rw [← Nat.pow_add, show i + (p - 1 - i) = p - 1 by omega, one]
  have positive : ∀ i ≤ p - 1, a ^ i % p ≠ 0 := fun i hi zero => by
    have := undo i hi
    rw [Nat.mul_mod, zero, Nat.zero_mul, Nat.zero_mod] at this; omega
  have ordered : ∀ i j, i < j → j < p - 1 → a ^ i % p ≠ a ^ j % p := fun i j less hj same => by
    apply least (j - i) (by omega) (by omega)
    have first := undo i (by omega)
    rw [Nat.mul_mod, same, ← Nat.mul_mod, ← Nat.pow_add, show j + (p - 1 - i) = p - 1 + (j - i) by omega,
      Nat.pow_add, Nat.mul_mod, one, Nat.one_mul, Nat.mod_mod] at first
    exact first
  have bound := fun v => Nat.mod_lt v (show 0 < p by omega)
  obtain ⟨i, hi, found⟩ := reaches (p - 1) (fun i => a ^ i % p - 1)
    (fun i hi => by have := positive i (by omega); have := bound (a ^ i); omega)
    (fun i hi j hj same => by
      have := positive i (by omega); have := positive j (by omega)
      rcases Nat.lt_trichotomy i j with less | equal | more
      · exact absurd (by omega) (ordered i j less hj)
      · exact equal
      · exact absurd (by omega) (ordered j i more hi))
    (z % p - 1) (by have := bound z; omega)
  exact ⟨i, hi, by have := positive i (by omega); omega⟩

/-- Fermat's little theorem for a certified modulus. -/
theorem Certificate.fermat {c : Certificate} (h : c.valid = true) (primes : ∀ q ∈ c.factors, IsPrime q)
    {z : Nat} (nonzero : z % c.modulus ≠ 0) : z ^ (c.modulus - 1) % c.modulus = 1 := by
  obtain ⟨i, _, found⟩ := Certificate.powers h primes nonzero
  simp only [Certificate.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have one := h.1.2
  rw [power_eq _ _ _ _ (by omega)] at one
  rw [Nat.pow_mod, ← found, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, one, Nat.one_pow,
    Nat.mod_eq_of_lt (by omega)]

theorem Certificate.prime {c : Certificate} (h : c.valid = true) (primes : ∀ q ∈ c.factors, IsPrime q) :
    IsPrime c.modulus := by
  have large : 2 ≤ c.modulus := by
    simp only [Certificate.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  refine ⟨large, fun d divides => ?_⟩
  by_cases whole : d = c.modulus
  · exact Or.inr whole
  · left
    have less : d < c.modulus := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) divides) whole
    have positive : 0 < d := Nat.pos_of_dvd_of_pos divides (by omega)
    have one := Certificate.fermat h primes (z := d) (by rw [Nat.mod_eq_of_lt less]; omega)
    have both : d ∣ d ^ (c.modulus - 1) :=
      ⟨d ^ (c.modulus - 2), by rw [← Nat.pow_succ']; congr 1; omega⟩
    have remainder : d ∣ d ^ (c.modulus - 1) % c.modulus := (Nat.dvd_mod_iff divides).mpr both
    rw [one] at remainder
    exact Nat.dvd_one.mp remainder

/-- Small primes by trial. -/
theorem isPrime_of_trial {p : Nat} (h : (decide (2 ≤ p) && (List.range p).all fun d => d < 2 || p % d != 0) = true) :
    IsPrime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne] at h
  refine ⟨h.1, fun d divides => ?_⟩
  have positive : 0 < d := Nat.pos_of_dvd_of_pos divides (by omega)
  have most := Nat.le_of_dvd (by omega) divides
  by_cases whole : d = p
  · exact Or.inr whole
  · rcases h.2 d (by omega) with small | rest
    · left; omega
    · exact absurd (Nat.mod_eq_zero_of_dvd divides) rest

/-- A list of certificates in which the factors of each are below 1000 and prime, or certified
    earlier in the list. -/
def chainValid : List Certificate → List Nat → Bool
  | [], _ => true
  | c :: rest, known => c.valid && c.factors.all (known.contains ·) && chainValid rest (c.modulus :: known)

theorem chain_prime (chain : List Certificate) (known : List Nat) (primes : ∀ q ∈ known, IsPrime q)
    (h : chainValid chain known = true) : ∀ c ∈ chain, c.valid = true ∧ ∀ q ∈ c.factors, IsPrime q := by
  induction chain generalizing known with
  | nil => intro c hc; cases hc
  | cons first rest ih =>
    simp only [chainValid, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨valid, inside⟩, more⟩ := h
    have factors : ∀ q ∈ first.factors, IsPrime q := fun q hq => primes q (by simpa using inside q hq)
    intro c hc
    rcases List.mem_cons.mp hc with same | later
    · subst same; exact ⟨valid, factors⟩
    · refine ih _ ?_ more c later
      intro q hq
      rcases List.mem_cons.mp hq with same | old
      · subst same; exact Certificate.prime valid factors
      · exact primes q old

/-! ## The field of residues -/

/-- A modulus whose residues are a field in which 2 ≠ 0. -/
class PrimeModulus (p : Nat) : Prop where
  prime : IsPrime p
  large : 3 ≤ p
  fermat : ∀ z, z % p ≠ 0 → z ^ (p - 1) % p = 1

/-- The integers modulo `p`. -/
def Residue (p : Nat) : Type := Fin p

namespace Residue
open Lean.Grind
variable {p : Nat} [prime : PrimeModulus p]

instance : NeZero p := ⟨by have := prime.large; omega⟩
instance : DecidableEq (Residue p) := inferInstanceAs (DecidableEq (Fin p))
instance : CommRing (Residue p) := inferInstanceAs (CommRing (Fin p))
instance : IsCharP (Residue p) p := inferInstanceAs (IsCharP (Fin p) p)

attribute [local instance] Semiring.natCast Ring.intCast

theorem exists_natCast (z : Residue p) : ∃ n : Nat, n < p ∧ z = (n : Residue p) :=
  ⟨z.val, z.isLt, Fin.ext (Nat.mod_eq_of_lt z.isLt).symm⟩

private theorem mul_power {z : Residue p} (nonzero : z ≠ 0) : z * z ^ (p - 2) = 1 := by
  obtain ⟨n, _, rfl⟩ := exists_natCast z
  have rest : n % p ≠ 0 := fun zero => nonzero ((IsCharP.natCast_eq_zero_iff p n).mpr zero)
  have large := prime.large
  rw [CommSemiring.mul_comm, ← Semiring.pow_succ, show p - 2 + 1 = p - 1 by omega, ← Semiring.natCast_pow,
    ← Semiring.natCast_one (α := Residue p), IsCharP.natCast_ext_iff p, prime.fermat n rest, Nat.mod_eq_of_lt (by omega)]

private def intPower (z : Residue p) : Int → Residue p
  | .ofNat n => z ^ n
  | .negSucc n => (z ^ (n + 1)) ^ (p - 2)

private theorem zero_power {n : Nat} (h : 0 < n) : (0 : Residue p) ^ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Semiring.pow_succ, Semiring.mul_zero]

private theorem zero_ne_one' : (0 : Residue p) ≠ 1 := by
  have large := prime.large
  intro same
  have := (IsCharP.natCast_ext_iff (α := Residue p) p (x := 0) (y := 1)).mp
    (by rw [Semiring.natCast_zero, Semiring.natCast_one, same])
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this; omega

private theorem unique_inverse {a b c : Residue p} (first : a * b = 1) (second : a * c = 1) : b = c := by
  have : b * (a * c) = c * (a * b) := by grind
  rw [first, second, Semiring.mul_one, Semiring.mul_one] at this; exact this

private theorem inverse_inverse (z : Residue p) : (z ^ (p - 2)) ^ (p - 2) = z := by
  have large := prime.large
  by_cases zero : z = 0
  · subst zero; rw [zero_power (by omega), zero_power (by omega)]
  · have first := mul_power zero
    have nonzero : z ^ (p - 2) ≠ 0 := fun h => by
      rw [h, Semiring.mul_zero] at first; exact zero_ne_one' first
    exact unique_inverse (mul_power nonzero) (by rw [CommSemiring.mul_comm]; exact first)

/-- The residues are a field: the inverse of `z` is `z ^ (p - 2)`. -/
instance : Field (Residue p) where
  inv z := z ^ (p - 2)
  div x y := x * y ^ (p - 2)
  zpow := ⟨intPower⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one'
  inv_zero := zero_power (by have := prime.large; omega)
  mul_inv_cancel := mul_power
  zpow_zero z := Semiring.pow_zero z
  zpow_succ z n := Semiring.pow_succ z n
  zpow_neg z n := by
    have large := prime.large
    match n with
    | .ofNat 0 =>
      show z ^ (0 : Nat) = (z ^ (0 : Nat)) ^ (p - 2)
      rw [Semiring.pow_zero, Semiring.one_pow]
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (inverse_inverse (z ^ (n + 1))).symm

end Residue
end LeanS7CommPlus.PrimeField
