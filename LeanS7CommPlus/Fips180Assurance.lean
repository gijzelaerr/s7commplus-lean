import LeanS7CommPlus.Fips180
import LeanS7CommPlus.Sha256

/-!
# `Sha256.hash` and `Sha1.hash` are those of FIPS 180-4

`sha256_eq` and `sha1_eq`: for every byte string, the bits of the computed hash
are the hash that `Fips180` defines on its bits. The standard
defines a hash for fewer than 2⁶⁴ message bits; beyond that both write the length modulo 2⁶⁴.

The constants are checked against their definition too: the fractional parts of the cube and square roots of the first primes
(`k256_roots`, `initial256_roots`), and `zeros_least` that the padding is the shortest.
-/

namespace LeanS7CommPlus.Fips180

open LeanS7

/-! ## The constants -/

theorem primes_first : primes = (List.range 312).filter fun n =>
    decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || decide (n % d ≠ 0) := by
  decide +kernel

/-- `RootFraction` with the whole part among the first twenty numbers, which can be checked. -/
def rootCheck (degree n : Nat) (word : Word) : Bool :=
  (List.range 20).any fun w => decide ((w * 2 ^ 32 + word.toNat) ^ degree ≤ n * 2 ^ (32 * degree)) &&
    decide (n * 2 ^ (32 * degree) < (w * 2 ^ 32 + word.toNat + 1) ^ degree)

theorem rootCheck_sound {degree n : Nat} {word : Word} (h : rootCheck degree n word = true) :
    RootFraction degree n word := by
  obtain ⟨w, -, holds⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  exact ⟨w, holds⟩

/-- Section 4.2.2: the constants of SHA-256 are the first 32 bits of the fractional parts of
    the cube roots of the first sixty-four primes. -/
theorem k256_roots (t : Nat) (h : t < 64) : RootFraction 3 (primes.getD t 0) (k256.getD t 0) := by
  have all : ∀ t < 64, rootCheck 3 (primes.getD t 0) (k256.getD t 0) = true := by decide +kernel
  exact rootCheck_sound (all t h)

/-- Section 5.3.3: the initial hash value of SHA-256 is the first 32 bits of the fractional
    parts of the square roots of the first eight primes. -/
theorem initial256_roots :
    RootFraction 2 2 initial256.a ∧ RootFraction 2 3 initial256.b ∧ RootFraction 2 5 initial256.c ∧
    RootFraction 2 7 initial256.d ∧ RootFraction 2 11 initial256.e ∧ RootFraction 2 13 initial256.f ∧
    RootFraction 2 17 initial256.g ∧ RootFraction 2 19 initial256.h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact rootCheck_sound (by decide +kernel)

/-- Section 5.1.1: `zeros` is the smallest solution of `length + 1 + k ≡ 448 mod 512`. -/
theorem zeros_least (length : Nat) : (length + 1 + zeros length) % 512 = 448 ∧
    ∀ k, (length + 1 + k) % 512 = 448 → zeros length ≤ k := by
  unfold zeros
  constructor
  · omega
  · intro k h; omega

/-! ## Bytes and bits -/

/-- The bits of a byte, the most significant first. -/
def byteBits (byte : UInt8) : List Bool := (List.range 8).map byte.toBitVec.getMsbD

/-- The bits of a byte string. -/
def bitsOf (data : ByteArray) : List Bool := data.data.toList.flatMap byteBits

theorem bitsOf_append (a b : ByteArray) : bitsOf (a ++ b) = bitsOf a ++ bitsOf b := by
  simp [bitsOf, ByteArray.data_append]

theorem byteBits_length (byte : UInt8) : (byteBits byte).length = 8 := by simp [byteBits]

theorem flat_length (l : List UInt8) : (l.flatMap byteBits).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.length_append, ih, byteBits_length, List.length_cons]; omega

theorem bitsOf_length (data : ByteArray) : (bitsOf data).length = 8 * data.size := flat_length _

theorem flat_drop (l : List UInt8) (k : Nat) : (l.flatMap byteBits).drop (8 * k) = (l.drop k).flatMap byteBits := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.flatMap_cons, List.drop_append, List.drop_eq_nil_of_le (by rw [byteBits_length]; omega),
        byteBits_length, List.nil_append, List.drop_succ_cons, ← ih]
      congr 1

/-- The number that bits write. -/
def value (n : Nat) (bits : List Bool) : Nat := bits.foldl (fun n bit => 2 * n + bit.toNat) n

theorem value_byte (n : Nat) (byte : UInt8) : value n (byteBits byte) = 256 * n + byte.toNat := by
  have linear : ∀ (bits : List Bool) (n : Nat), value n bits = 2 ^ bits.length * n + value 0 bits := by
    intro bits
    induction bits with
    | nil => intro n; simp [value]
    | cons bit bits ih =>
      intro n
      have h₁ : value n (bit :: bits) = value (2 * n + bit.toNat) bits := rfl
      have h₂ : value 0 (bit :: bits) = value (2 * 0 + bit.toNat) bits := rfl
      rw [h₁, h₂, ih, ih (2 * 0 + bit.toNat), List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_zero,
        Nat.zero_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  have small : ∀ byte : BitVec 8, value 0 (byteBits ⟨byte⟩) = byte.toNat := by decide +kernel
  rw [linear, byteBits_length, small byte.toBitVec]
  rfl

theorem word_bytes (a b c d : UInt8) :
    (a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32).toBitVec =
      wordOf (byteBits a ++ byteBits b ++ byteBits c ++ byteBits d) := by
  have number : value 0 (byteBits a ++ byteBits b ++ byteBits c ++ byteBits d) =
      256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat := by
    have split : ∀ x y n, value n (x ++ y) = value (value n x) y := fun x y n => List.foldl_append
    simp only [split, value_byte]
    omega
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  apply BitVec.eq_of_toNat_eq
  change _ = (value 0 _) % 2 ^ 32
  rw [number]
  have shift : ∀ (x : UInt8) (k : UInt32) (m : Nat), k.toNat = m → m ≤ 24 →
      (x.toUInt32 <<< k).toNat = x.toNat <<< m := by
    intro x k m hk hm
    have hx := x.toNat_lt
    rw [UInt32.toNat_shiftLeft, hk, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    calc x.toNat * 2 ^ m ≤ x.toNat * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm)
      _ < 2 ^ 32 := by omega
  change UInt32.toNat _ = _
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, shift a 24 24 rfl (by omega), shift b 16 16 rfl (by omega),
    shift c 8 8 rfl (by omega), UInt8.toNat_toUInt32]
  have e₁ : a.toNat <<< 24 ||| b.toNat <<< 16 = (256 * a.toNat + b.toNat) <<< 16 := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    simp only [Nat.shiftLeft_eq]; omega
  have e₂ : (256 * a.toNat + b.toNat) <<< 16 ||| c.toNat <<< 8 =
      (256 * (256 * a.toNat + b.toNat) + c.toNat) <<< 8 := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    simp only [Nat.shiftLeft_eq]; omega
  rw [e₁, e₂, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- `Sha256.word` reads the word of the bits at its place. -/
theorem word_bits (data : ByteArray) (offset : Nat) (h : offset + 4 ≤ data.size) :
    (Sha256.word data offset).toBitVec = wordOf (((bitsOf data).drop (8 * offset)).take 32) := by
  have size : data.data.toList.length = data.size := by simp
  have get : ∀ i (hi : i < data.data.toList.length), data.get! i = data.data.toList[i] := by
    intro i hi
    show data.data[i]! = _
    rw [getElem!_pos _ i (by simpa using hi)]
    simp
  unfold Sha256.word
  rw [word_bytes, get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega)]
  congr 1
  rw [bitsOf, flat_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.flatMap_cons, ← List.append_assoc]
  exact (List.take_left' (by simp [byteBits_length])).symm

theorem byteBits_ofNat (n : Nat) : byteBits (UInt8.ofNat n) = (List.range 8).map fun i => n.testBit (7 - i) := by
  unfold byteBits
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  simp only [UInt8.toBitVec_ofNat', BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  have : 8 - 1 - i = 7 - i := by omega
  rw [this]
  simp [hi]
  omega

theorem byteBits_div (n k : Nat) :
    byteBits (UInt8.ofNat (n / 2 ^ k)) = (List.range 8).map fun i => n.testBit (k + (7 - i)) := by
  rw [byteBits_ofNat]
  apply List.map_congr_left
  intro i _
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

theorem uint32BE_bits (word : UInt32) : bitsOf (uint32BE word) = wordBits word.toBitVec := by
  have b₃ := byteBits_div word.toNat 24
  have b₂ := byteBits_div word.toNat 16
  have b₁ := byteBits_div word.toNat 8
  have b₀ := byteBits_div word.toNat 0
  have whole : wordBits word.toBitVec = (List.range 32).map fun i => word.toNat.testBit (31 - i) := by
    unfold wordBits
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    rw [BitVec.getMsbD_eq_getLsbD]
    simp only [hi, decide_true, Bool.true_and]
    rfl
  rw [whole]
  simp only [Nat.pow_zero, Nat.div_one] at b₀
  show byteBits _ ++ (byteBits _ ++ (byteBits _ ++ (byteBits _ ++ []))) = _
  exact (congr (congrArg _ b₃) (congr (congrArg _ b₂) (congr (congrArg _ b₁) (congr (congrArg _ b₀) rfl)))).trans rfl

theorem uint64BE_bits (n : Nat) : bitsOf (uint64BE (UInt64.ofNat n)) = lengthBits n := by
  have bits : lengthBits n = lengthBits (UInt64.ofNat n).toNat := by
    unfold lengthBits
    apply List.map_congr_left
    intro i _
    rw [UInt64.toNat_ofNat', Nat.testBit_mod_two_pow]
    have : 63 - i < 64 := by omega
    simp [this]
  rw [bits]
  generalize (UInt64.ofNat n) = word
  have b (k : Nat) := byteBits_div word.toNat k
  have b₀ := b 0
  simp only [Nat.pow_zero, Nat.div_one] at b₀
  show byteBits _ ++ (byteBits _ ++ (byteBits _ ++ (byteBits _ ++ (byteBits _ ++ (byteBits _ ++ (byteBits _ ++
    (byteBits _ ++ []))))))) = _
  exact (congr (congrArg _ (b 56)) (congr (congrArg _ (b 48)) (congr (congrArg _ (b 40)) (congr (congrArg _ (b 32))
    (congr (congrArg _ (b 24)) (congr (congrArg _ (b 16)) (congr (congrArg _ (b 8)) (congr (congrArg _ b₀)
      rfl)))))))).trans rfl

/-- The padding of `Sha256.pad` is that of the standard. -/
theorem pad_bits (data : ByteArray) : bitsOf (Sha256.pad data data.size) = pad (bitsOf data) := by
  unfold Sha256.pad pad
  rw [bitsOf_append, bitsOf_append, bitsOf_append, uint64BE_bits, bitsOf_length, Nat.mul_comm data.size 8]
  congr 1
  rw [List.append_assoc, List.append_assoc]
  congr 1
  have zeros_eq : zeros (8 * data.size) = 7 + 8 * Sha256.zeroCount data.size := by
    unfold zeros Sha256.zeroCount; omega
  have flat : ∀ k, (List.replicate k (0 : UInt8)).flatMap byteBits = List.replicate (8 * k) false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm (8 * k), ← List.replicate_append_replicate]
      rfl
  have zeroBits : bitsOf (ByteArray.mk (Array.replicate (Sha256.zeroCount data.size) 0)) =
      List.replicate (8 * Sha256.zeroCount data.size) false := by
    rw [← flat]; simp [bitsOf]
  rw [zeroBits, zeros_eq, ← List.replicate_append_replicate]
  rfl

/-! ## Loops -/

theorem fold_range {β : Type} (P : Nat → β → Prop) (f : β → Nat → β) (n start : Nat) (b : β) (first : P start b)
    (step : ∀ k x, start ≤ k → k < start + n → P k x → P (k + 1) (f x k)) :
    P (start + n) ((List.range' start n).foldl f b) := by
  induction n generalizing start b with
  | zero => exact first
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    have := ih (start + 1) (f b start) (step start b (Nat.le_refl _) (by omega) first)
      (fun k x low high holds => step k x (by omega) (by omega) holds)
    rwa [show start + 1 + n = start + (n + 1) by omega] at this

/-- The array holds the first `n` words of `words`. -/
def Holds (words : Nat → Word) (n : Nat) (array : Array UInt32) : Prop :=
  array.size = n ∧ ∀ t < n, array[t]!.toBitVec = words t

theorem Holds.push {words : Nat → Word} {n : Nat} {array : Array UInt32} (h : Holds words n array) {word : UInt32}
    (next : word.toBitVec = words n) : Holds words (n + 1) (array.push word) := by
  obtain ⟨size, all⟩ := h
  refine ⟨by rw [Array.size_push, size], fun t ht => ?_⟩
  rw [getElem!_pos _ t (by rw [Array.size_push]; omega), Array.getElem_push]
  split
  · have := all t (by omega)
    rwa [getElem!_pos _ t (by omega)] at this
  · rw [next]; congr 1; omega

theorem Holds.start {words : Nat → Word} (f : Nat → UInt32) (n : Nat) (h : ∀ t < n, (f t).toBitVec = words t) :
    Holds words n (List.map f (List.range' 0 n)).toArray := by
  refine ⟨by simp, fun t ht => ?_⟩
  rw [getElem!_pos _ t (by simpa using ht)]
  simpa using h t ht

/-! ## SHA-256 -/

theorem schedule_holds (data : ByteArray) (offset : Nat) (block : Nat → Word)
    (h : ∀ t < 16, (Sha256.word data (offset + 4 * t)).toBitVec = block t) :
    Holds (schedule256 block) 64 (Sha256.schedule data offset) := by
  unfold Sha256.schedule
  simp
  refine fold_range (fun k array => Holds (schedule256 block) k array) _ 48 16 _ ?_ ?_
  · refine .start _ 16 fun t ht => ?_
    rw [schedule256, ite_eq_left ht]
    exact h t ht
  · intro k array low high holds
    refine holds.push ?_
    rw [schedule256, ite_eq_right (by omega), ← holds.2 (k - 2) (by omega), ← holds.2 (k - 7) (by omega),
      ← holds.2 (k - 15) (by omega), ← holds.2 (k - 16) (by omega)]
    generalize array[k - 2]! = w₂
    generalize array[k - 7]! = w₇
    generalize array[k - 15]! = w₁₅
    generalize array[k - 16]! = w₁₆
    change w₁₆.toBitVec + smallSigma0 w₁₅.toBitVec + w₇.toBitVec + smallSigma1 w₂.toBitVec = _
    ac_rfl

def vars256 (s : Sha256.State) : Vars256 :=
  ⟨s.h0.toBitVec, s.h1.toBitVec, s.h2.toBitVec, s.h3.toBitVec, s.h4.toBitVec, s.h5.toBitVec, s.h6.toBitVec,
    s.h7.toBitVec⟩

theorem roundConstants_eq : ∀ t < 64, Sha256.roundConstants[t]!.toBitVec = k256.getD t 0 := by decide +kernel

theorem compress_eq (s : Sha256.State) (data : ByteArray) (offset : Nat) (block : Nat → Word)
    (h : ∀ t < 16, (Sha256.word data (offset + 4 * t)).toBitVec = block t) :
    vars256 (Sha256.compress s data offset) = next256 (vars256 s) block := by
  have words := (schedule_holds data offset block h).2
  unfold Sha256.compress
  simp
  generalize final : List.foldl _ _ _ = v
  have holds : vars256 ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1,
      v.2.2.2.2.2.2.2⟩ = rounds256 block (vars256 s) 64 := by
    rw [← final]
    refine fold_range (fun k (v : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) => vars256 ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
      v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩ = rounds256 block (vars256 s) k) _ 64 0 _ rfl ?_
    intro k v _ high now
    rw [rounds256, ← now, ← words k (by omega), ← roundConstants_eq k (by omega)]
    rfl
  unfold next256
  rw [← holds]
  rfl

/-- Two folds over the same list agree through `view` when their steps do. -/
theorem fold_view {α β : Type} (view : α → β) (f : α → Nat → α) (g : β → Nat → β) (list : List Nat) (x : α)
    (step : ∀ i ∈ list, ∀ x, view (f x i) = g (view x) i) : view (list.foldl f x) = list.foldl g (view x) := by
  induction list generalizing x with
  | nil => rfl
  | cons i list ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ fun j hj => step j (List.mem_cons_of_mem _ hj),
      step i List.mem_cons_self]

theorem block_word (padded : ByteArray) (i t : Nat) (whole : i < padded.size / 64) (h : t < 16) :
    (Sha256.word padded (64 * i + 4 * t)).toBitVec = blockWord (bitsOf padded) i t := by
  rw [word_bits _ _ (by omega)]
  unfold blockWord
  rw [show 8 * (64 * i + 4 * t) = 512 * i + 32 * t by omega]

theorem blocks_eq (padded : ByteArray) : (bitsOf padded).length / 512 = padded.size / 64 := by
  rw [bitsOf_length]; omega

/-- `Sha256.hashFrom` continues the standard's computation from any hash value. -/
theorem hashFrom_eq (s : Sha256.State) (data : ByteArray) (total : Nat) :
    vars256 (Sha256.hashFrom s data total) = process256 (vars256 s) (bitsOf (Sha256.pad data total)) := by
  unfold Sha256.hashFrom process256
  rw [blocks_eq]
  exact fold_view vars256 _ _ _ s fun i hi x =>
    compress_eq x _ _ _ fun t ht => block_word _ i t (List.mem_range.mp hi) ht

theorem digest_bits (s : Sha256.State) : bitsOf s.digest = (vars256 s).bits := by
  simp only [Sha256.State.digest, bitsOf_append, uint32BE_bits]
  rfl

/-! ## SHA-1 -/

theorem ch_or (x y z : Word) : ((x &&& y) ||| (~~~x &&& z)) = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ch, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem maj_or (x y z : Word) : ((x &&& y) ||| (x &&& z) ||| (y &&& z)) = maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

def vars1 (s : Array UInt32) : Vars1 :=
  ⟨s[0]!.toBitVec, s[1]!.toBitVec, s[2]!.toBitVec, s[3]!.toBitVec, s[4]!.toBitVec⟩

theorem compress1_eq (s : Array UInt32) (data : ByteArray) (offset : Nat) (block : Nat → Word)
    (h : ∀ t < 16, (Sha256.word data (offset + 4 * t)).toBitVec = block t) :
    vars1 (Sha1.compress s data offset) = next1 (vars1 s) block := by
  unfold Sha1.compress
  simp
  generalize scheduled : @List.foldl (Array UInt32) Nat _ _ _ = w
  have words : Holds (schedule1 block) 80 w := by
    rw [← scheduled]
    refine fold_range (fun k array => Holds (schedule1 block) k array) _ 64 16 _ ?_ ?_
    · refine .start _ 16 fun t ht => ?_
      rw [schedule1, ite_eq_left ht]
      exact h t ht
    · intro k array low high holds
      refine holds.push ?_
      rw [schedule1, ite_eq_right (by omega), ← holds.2 (k - 3) (by omega), ← holds.2 (k - 8) (by omega),
        ← holds.2 (k - 14) (by omega), ← holds.2 (k - 16) (by omega)]
      rfl
  generalize final : List.foldl _ _ _ = v
  have holds : (⟨v.1.toBitVec, v.2.1.toBitVec, v.2.2.1.toBitVec, v.2.2.2.1.toBitVec, v.2.2.2.2.toBitVec⟩ : Vars1) =
      rounds1 block (vars1 s) 80 := by
    rw [← final]
    refine fold_range (fun k (v : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) =>
      (⟨v.1.toBitVec, v.2.1.toBitVec, v.2.2.1.toBitVec, v.2.2.2.1.toBitVec, v.2.2.2.2.toBitVec⟩ : Vars1) =
        rounds1 block (vars1 s) k) _ 80 0 _ rfl ?_
    intro k v _ high now
    rw [rounds1, ← now, ← words.2 k (by omega)]
    unfold round1 f1 k1
    split
    · rw [← ch_or]; rfl
    split
    · rfl
    split
    · rw [← maj_or]; rfl
    · rfl
  unfold next1
  rw [← holds]
  rfl

theorem compress1_size (s : Array UInt32) (data : ByteArray) (offset : Nat) :
    (Sha1.compress s data offset).size = 5 := by
  unfold Sha1.compress
  simp

theorem digest1_bits (s : Array UInt32) (size : s.size = 5) :
    bitsOf (s.foldl (fun acc word => acc ++ uint32BE word) ByteArray.empty) = (vars1 s).bits := by
  obtain ⟨list⟩ := s
  match list, size with
  | [a, b, c, d, e], _ =>
    simp only [List.foldl_toArray, List.foldl_cons, List.foldl_nil, bitsOf_append, uint32BE_bits]
    rfl

/-- Section 6.1: `Sha1.hash` is SHA-1. -/
theorem sha1_eq (data : ByteArray) : bitsOf (Sha1.hash data) = sha1 (bitsOf data) := by
  unfold Sha1.hash sha1 process1
  dsimp only
  rw [digest1_bits, ← pad_bits, blocks_eq]
  · congr 1
    exact fold_view vars1 _ _ _ _ fun i hi x =>
      compress1_eq x _ _ _ fun t ht => block_word _ i t (List.mem_range.mp hi) ht
  · generalize List.range _ = blocks
    have keeps : ∀ (blocks : List Nat) (s : Array UInt32), s.size = 5 → (blocks.foldl (fun state block =>
        Sha1.compress state (Sha256.pad data data.size) (64 * block)) s).size = 5 := by
      intro blocks
      induction blocks with
      | nil => exact fun s h => h
      | cons i blocks ih => exact fun s _ => ih _ (compress1_size _ _ _)
    exact keeps blocks _ rfl

/-- Section 6.2: `Sha256.hash` is SHA-256. -/
theorem sha256_eq (data : ByteArray) : bitsOf (Sha256.hash data) = sha256 (bitsOf data) := by
  unfold Sha256.hash sha256
  rw [digest_bits, hashFrom_eq, pad_bits]
  rfl

/-- Byte strings with the same bits are the same, so the two theorems above determine every
    byte of the computed hashes. -/
theorem bitsOf_injective {a b : ByteArray} (h : bitsOf a = bitsOf b) : a = b := by
  have byte : ∀ x y : UInt8, byteBits x = byteBits y → x = y := by
    intro x y same
    have := congrArg (value 0) same
    rw [value_byte, value_byte] at this
    exact UInt8.toNat_inj.mp (by omega)
  have lists : ∀ x y : List UInt8, x.flatMap byteBits = y.flatMap byteBits → x = y := by
    intro x
    induction x with
    | nil =>
      intro y same
      have := congrArg List.length same
      rw [flat_length, flat_length] at this
      rw [List.length_nil] at this
      exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    | cons x xs ih =>
      intro y same
      cases y with
      | nil =>
        have := congrArg List.length same
        rw [flat_length, flat_length] at this
        simp at this
      | cons y ys =>
        rw [List.flatMap_cons, List.flatMap_cons] at same
        obtain ⟨first, rest⟩ := List.append_inj same (by rw [byteBits_length, byteBits_length])
        rw [byte x y first, ih ys rest]
  apply ByteArray.ext
  exact Array.toList_inj.mp (lists _ _ h)

end LeanS7CommPlus.Fips180
