import LeanS7CommPlus.Blob

/-!
# Structure of the PRESENT-80 variant

The pieces that make the SessionKey blob's PRESENT a block cipher: the S-box and the
P-layer are permutations, the key schedule gives 31 round keys plus the whitening key,
and the byte reversal around the block and the key register undoes itself. That
it is the published cipher but for three constants is `Present80Assurance`.
-/
namespace LeanS7CommPlus
open LeanS7

private def digits (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i % 256)
private def readLe (l : List UInt8) : Nat := l.foldr (fun byte acc => acc * 256 + byte.toNat) 0

private theorem digits_succ (n v : Nat) : digits (n + 1) v = UInt8.ofNat (v % 256) :: digits n (v / 256) := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left; intro i _
  simp [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

private theorem readLe_digits (n v : Nat) : readLe (digits n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [digits, readLe, Nat.mod_one]
  | succ n ih =>
    rw [digits_succ]; simp only [readLe, List.foldr_cons] at ih ⊢
    rw [ih]
    have h8 : (UInt8.ofNat (v % 256)).toNat = v % 256 := by simp [UInt8.toNat_ofNat']
    rw [h8, Nat.pow_succ', Nat.mod_mul]; omega

private theorem digits_readLe (l : List UInt8) : digits l.length (readLe l) = l := by
  induction l with
  | nil => simp [digits]
  | cons b t ih =>
    rw [List.length_cons, digits_succ]
    have hr : readLe (b :: t) = readLe t * 256 + b.toNat := rfl
    have hb := b.toNat_lt
    rw [hr, show (readLe t * 256 + b.toNat) % 256 = b.toNat by omega,
      show (readLe t * 256 + b.toNat) / 256 = readLe t by omega, ih]
    simp

theorem Present.byteReverse_eq (n v : Nat) : Present.byteReverse n v = readLe (digits n v).reverse := by
  simp only [Present.byteReverse, readLe, List.foldr_reverse, digits, List.foldl_map]
  congr 1; funext acc i; simp [UInt8.toNat_ofNat']

/-- Reversing the byte order twice gives the value back. -/
theorem Present.byteReverse_byteReverse (n v : Nat) (h : v < 256 ^ n) :
    Present.byteReverse n (Present.byteReverse n v) = v := by
  rw [Present.byteReverse_eq n (Present.byteReverse n v), Present.byteReverse_eq n v]
  have hl : (digits n v).reverse.length = n := by simp [digits]
  have hd := digits_readLe (digits n v).reverse
  rw [hl] at hd
  rw [hd, List.reverse_reverse, readLe_digits, Nat.mod_eq_of_lt h]

theorem Present.byteReverse_lt (n v : Nat) : Present.byteReverse n v < 256 ^ n := by
  rw [Present.byteReverse_eq]
  have bound : ∀ l : List UInt8, readLe l < 256 ^ l.length := by
    intro l
    induction l with
    | nil => simp [readLe]
    | cons b t ih =>
      have hr : readLe (b :: t) = readLe t * 256 + b.toNat := rfl
      have hb := b.toNat_lt
      rw [hr, List.length_cons, Nat.pow_succ]; omega
  have hl : (digits n v).reverse.length = n := by simp [digits]
  have := bound (digits n v).reverse
  rwa [hl] at this

/-- The S-box is a permutation of the 16 nibbles. -/
theorem Present.sbox_perm : (∀ x < 16, Present.sbox[x]! < 16) ∧
    ∀ x < 16, ∀ y < 16, Present.sbox[x]! = Present.sbox[y]! → x = y := by
  decide +kernel

/-- The P-layer is a permutation of the 64 bit positions. -/
theorem Present.pLayerBit_perm : (∀ x < 64, Present.pLayerBit x < 64) ∧
    ∀ x < 64, ∀ y < 64, Present.pLayerBit x = Present.pLayerBit y → x = y := by
  decide +kernel

private theorem foldl_grow_length {α : Type} (f : List Nat × α → Nat → List Nat × α)
    (hf : ∀ s c, (f s c).1.length = s.1.length + 1) (l : List Nat) (init : List Nat × α) :
    (l.foldl f init).1.length = init.1.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons c t ih => rw [List.foldl_cons, ih, hf]; simp; omega

/-- PRESENT runs 31 rounds and a final whitening key: 32 round keys. -/
theorem Present.roundKeys_length (key : Nat) : (Present.roundKeys key).length = 32 := by
  simp only [Present.roundKeys, Id.run]
  simp
  simp only [pure]
  rw [foldl_grow_length _ (fun _ _ => by simp)]
  simp
end LeanS7CommPlus
