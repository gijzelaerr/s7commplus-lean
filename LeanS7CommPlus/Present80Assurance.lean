import LeanS7CommPlus.Present80
import LeanS7CommPlus.PresentAssurance

/-!
# The PRESENT code computes PRESENT-80 with three fixed deviations

`Present` (the SessionKey blob's cipher) works on numbers; `Present80` is the published cipher
on bits. `Present80.rounds_eq` proves the rounds equal, and that the key schedule differs from
the published one in exactly the three constants of `Present80.blobDeviation`. The published
definition itself is checked against the paper's four test vectors.
-/
namespace LeanS7CommPlus.Present80

/-- The paper's test vectors (appendix I). -/
theorem paper_vectors :
    encrypt 0 0 = 0x5579C1387B228445 ∧
    encrypt 0 0xFFFFFFFFFFFFFFFFFFFF = 0xE72C46C0F5945049 ∧
    encrypt 0xFFFFFFFFFFFFFFFF 0 = 0xA112FFC72F68417B ∧
    encrypt 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFFFFFF = 0x3333DCD3213210D2 := by
  decide +kernel

theorem ofBits_getLsbD (width : Nat) (bit : Nat → Bool) (i : Nat) :
    (ofBits width bit).getLsbD i = (decide (i < width) && bit i) := by
  induction width with
  | zero => simp [ofBits]
  | succ width ih =>
    rw [ofBits, BitVec.getLsbD_cons, ih]
    by_cases same : i = width
    · simp [same]
    · by_cases less : i < width
      · simp [same, less, Nat.lt_succ_of_lt less]
      · simp [same, less, show ¬ i < width + 1 by omega]

/-- `pLayer` moves bit `i` to position `target i`, as the paper's table says. -/
theorem pLayer_target (state : BitVec 64) {i : Nat} (h : i < 64) :
    (pLayer state).getLsbD (target i) = state.getLsbD i := by
  have positions : ∀ i < 64, target i < 64 ∧
      (if target i = 63 then 63 else 4 * target i % 63) = i := by decide +kernel
  obtain ⟨small, back⟩ := positions i h
  rw [pLayer, ofBits_getLsbD, back]; simp [small]

/-! ## The layers -/

private theorem sbox_eq : ∀ x < 16, Present.sbox[x]! = (sBox (BitVec.ofNat 4 x)).toNat := by decide +kernel

private theorem set_bit {value k : Nat} (clear : value.testBit k = false) (i : Nat) :
    (value + 2 ^ k).testBit i = (value.testBit i || decide (i = k)) := by
  have low : value % 2 ^ (k + 1) < 2 ^ k := by
    have whole : value % 2 ^ (k + 1) = value % 2 ^ k + 2 ^ k * (value / 2 ^ k % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    rw [Nat.testBit_eq_decide_div_mod_eq] at clear
    have even : value / 2 ^ k % 2 = 0 := by
      have := of_decide_eq_false clear; omega
    rw [whole, even, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have parts : value = 2 ^ (k + 1) * (value / 2 ^ (k + 1)) + value % 2 ^ (k + 1) := (Nat.div_add_mod _ _).symm
  generalize value / 2 ^ (k + 1) = high at parts
  generalize value % 2 ^ (k + 1) = rest at parts low
  subst parts
  have wide : rest < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have sum : 2 ^ k + rest < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rw [Nat.add_assoc, Nat.add_comm rest, Nat.testBit_two_pow_mul_add _ sum, Nat.testBit_two_pow_mul_add _ wide]
  by_cases below : i < k + 1
  · simp only [below, ite_true]
    by_cases same : i = k
    · subst same; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow low]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [same]
  · simp [below, show i ≠ k by omega]

private theorem place_bits (bit : Nat → Nat) (place : Nat → Nat) (small : ∀ i, bit i < 2) (count : Nat)
    (apart : ∀ x < count, ∀ y < count, place x = place y → x = y) (j : Nat) :
    ((List.range count).foldl (fun acc i => acc + bit i * 2 ^ place i) 0).testBit j =
      (List.range count).any fun i => decide (place i = j) && decide (bit i = 1) := by
  induction count generalizing j with
  | zero => simp
  | succ count ih =>
    have before := ih (fun x hx y hy => apart x (by omega) y (by omega))
    rw [List.range_succ, List.foldl_append, List.any_append]
    simp only [List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [← before]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (small count) with zero | one
    · have : bit count = 0 := by omega
      simp [this]
    · rw [one, Nat.one_mul, set_bit]
      · by_cases same : j = place count
        · simp [same]
        · simp [same, Ne.symm same]
      · rw [before, List.any_eq_false]
        intro i hi
        have less : i < count := List.mem_range.mp hi
        have differ : place i ≠ place count := fun same => by
          have := apart i (by omega) count (by omega) same; omega
        simp [differ]

private theorem place_nibbles (nibble : Nat → Nat) (small : ∀ i, nibble i < 16) (count : Nat) :
    (List.range count).foldl (fun acc k => acc + nibble k * 16 ^ k) 0 < 16 ^ count ∧ ∀ j < 4 * count,
      ((List.range count).foldl (fun acc k => acc + nibble k * 16 ^ k) 0).testBit j =
        (nibble (j / 4)).testBit (j % 4) := by
  induction count with
  | zero => simp
  | succ count ih =>
    obtain ⟨size, bits⟩ := ih
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range count).foldl (fun acc k => acc + nibble k * 16 ^ k) 0 = value at size bits
    have this := small count
    constructor
    · rw [Nat.pow_succ]
      have := Nat.mul_le_mul_right (16 ^ count) (show nibble count ≤ 15 by omega)
      omega
    · intro j hj
      have power : 16 ^ count = 2 ^ (4 * count) := by rw [Nat.pow_mul]
      rw [power] at size ⊢
      rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ size]
      split
      · rename_i less; exact bits j less
      · have at_count : j / 4 = count := by omega
        rw [at_count, show j - 4 * count = j % 4 by omega]

private theorem spLayer_eq (state : BitVec 64) :
    Present.spLayer state.toNat = (pLayer (sBoxLayer state)).toNat := by
  have nibble_eq : ∀ k, Present.sbox[state.toNat / 16 ^ k % 16]! = (sBox (state.extractLsb' (4 * k) 4)).toNat := by
    intro k
    rw [sbox_eq _ (Nat.mod_lt _ (by decide))]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  unfold Present.spLayer
  simp only [nibble_eq]
  obtain ⟨_, bits⟩ := place_nibbles (fun k => (sBox (state.extractLsb' (4 * k) 4)).toNat) (fun _ => BitVec.isLt _) 16
  generalize (List.range 16).foldl (fun acc k => acc + (sBox (state.extractLsb' (4 * k) 4)).toNat * 16 ^ k) 0 =
    substituted at bits
  apply Nat.eq_of_testBit_eq; intro j
  rw [place_bits (fun bit => substituted / 2 ^ bit % 2) Present.pLayerBit (fun _ => Nat.mod_lt _ (by decide)) 64
    Present.pLayerBit_perm.2, BitVec.testBit_toNat, pLayer, ofBits_getLsbD]
  by_cases inside : j < 64
  · have places : ∀ j < 64, (if j = 63 then 63 else 4 * j % 63) < 64 ∧
        Present.pLayerBit (if j = 63 then 63 else 4 * j % 63) = j := by decide +kernel
    obtain ⟨small, back⟩ := places j inside
    generalize (if j = 63 then 63 else 4 * j % 63) = source at small back
    have only : ((List.range 64).any fun i => decide (Present.pLayerBit i = j) &&
        decide (substituted / 2 ^ i % 2 = 1)) = substituted.testBit source := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨i, member, found⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at found
        have := Present.pLayerBit_perm.2 i (List.mem_range.mp member) source small (by rw [found.1, back])
        subst this; simpa using found.2
      · intro found
        exact ⟨source, List.mem_range.mpr small, by simpa [back] using found⟩
    rw [only, bits source small, sBoxLayer, ofBits_getLsbD]
    simp [inside, small, BitVec.testBit_toNat]
  · have none : ∀ i ∈ List.range 64, Present.pLayerBit i ≠ j := fun i member same =>
      inside (same ▸ Present.pLayerBit_perm.1 i (List.mem_range.mp member))
    rw [show decide (j < 64) = false by simp [inside], Bool.false_and, List.any_eq_false]
    intro i member; simp [none i member]

/-! ## The key schedule -/

private theorem update_eq (register : BitVec 80) {counter : Nat} (small : counter < 32) :
    Present.update register.toNat counter = (updateRegister register counter).toNat := by
  have rotated : (register.toNat * 2 ^ 61 + register.toNat / 2 ^ 19) % 2 ^ 80 = (register.rotateLeft 61).toNat := by
    rw [BitVec.toNat_rotateLeft]
    have := register.isLt
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show 61 % 80 = 61 from rfl, show 80 - 61 = 19 from rfl]
    rw [show register.toNat * 2 ^ 61 % 2 ^ 80 = 2 ^ 61 * (register.toNat % 2 ^ 19) by omega,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  unfold Present.update updateRegister
  simp only [rotated]
  generalize register.rotateLeft 61 = turned
  have := turned.isLt
  rw [sbox_eq _ (by omega)]
  rw [BitVec.toNat_xor, BitVec.toNat_append, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  congr 1
  · rw [Nat.shiftLeft_eq, Nat.mul_comm (sBox (BitVec.ofNat 4 _)).toNat, Nat.mul_comm _ (2 ^ 76),
      ← Nat.two_pow_add_eq_or_of_lt (BitVec.isLt _)]
    congr 1
    · congr 3
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · rw [Nat.shiftLeft_eq]; omega

/-- What the blob's cipher adds to PRESENT-80's key schedule. -/
def blobDeviation : Deviation where
  register := 0x87ca995217ba31853dce
  firstRoundKey := 0x81000000000
  secondUpdate := 0x40

private theorem roundKeys_loop (key : BitVec 80) (count start : Nat) (positive : 0 < start)
    (limit : start + count ≤ 32) (keys : List Nat) :
    ((List.range' start count).foldl (fun (state : List Nat × Nat) counter =>
      (state.1 ++ [state.2 / 2 ^ 16],
        Present.update state.2 (counter + 1) ^^^ if counter = 1 then 64 else 0))
      (keys, (registerAfter blobDeviation key start).toNat)).1 =
    keys ++ (List.range' start count).map fun index => (roundKey blobDeviation key index).toNat := by
  induction count generalizing start keys with
  | zero => simp
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons, List.map_cons]
    by_cases last : count = 0
    · subst last
      simp [roundKey, show start ≠ 0 by omega, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have := (registerAfter blobDeviation key start).isLt; omega
    · have next : Present.update (registerAfter blobDeviation key start).toNat (start + 1) ^^^
          (if start = 1 then 64 else 0) = (registerAfter blobDeviation key (start + 1)).toNat := by
        rw [update_eq _ (by omega), registerAfter, BitVec.toNat_xor]
        congr 1
        by_cases one : start = 1 <;> simp [one, blobDeviation]
      simp only [next]
      rw [ih (start + 1) (by omega) (by omega)]
      have key_eq : (registerAfter blobDeviation key start).toNat / 2 ^ 16 =
          (roundKey blobDeviation key start).toNat := by
        simp [roundKey, show start ≠ 0 by omega, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have := (registerAfter blobDeviation key start).isLt; omega
      rw [key_eq]; simp

/-- The round keys are PRESENT-80's, but for `blobDeviation`. -/
theorem roundKeys_eq (key : BitVec 80) :
    Present.roundKeys key.toNat = (List.range 32).map fun index => (roundKey blobDeviation key index).toNat := by
  have first : key.toNat / 2 ^ 16 ^^^ Present.firstRoundKeyOffset = (roundKey blobDeviation key 0).toNat := by
    have := key.isLt
    rw [roundKey, ite_eq_left rfl, BitVec.toNat_xor, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have start : Present.update (key.toNat ^^^ Present.keyOffset) 1 = (registerAfter blobDeviation key 1).toNat := by
    have offset : key.toNat ^^^ Present.keyOffset = (key ^^^ blobDeviation.register).toNat := by
      rw [BitVec.toNat_xor]; rfl
    rw [offset, update_eq _ (by omega)]; simp [registerAfter]
  have run := roundKeys_loop key 31 1 (by omega) (by omega) [(roundKey blobDeviation key 0).toNat]
  simp only [Present.roundKeys, Id.run]
  simp only [first, start]
  simp
  simp at run
  exact run

private theorem getLast_eq (keys : List Nat) (last : Nat) : (keys ++ [last]).getLast! = last := by
  simp [List.getLast!_eq_getLast?_getD]

/-- `Present.rounds` with `Present.roundKeys` is PRESENT-80 with the blob's three changes to the
    key schedule. -/
theorem rounds_eq (block : BitVec 64) (key : BitVec 80) :
    Present.rounds block.toNat (Present.roundKeys key.toNat) = (encryptWith blobDeviation block key).toNat := by
  have run : ∀ (indexes : List Nat) (state : BitVec 64),
      (indexes.map fun index => (roundKey blobDeviation key index).toNat).foldl
        (fun state key => Present.spLayer (state ^^^ key)) state.toNat =
      (indexes.foldl (fun state index => pLayer (sBoxLayer (state ^^^ roundKey blobDeviation key index))) state).toNat := by
    intro indexes
    induction indexes with
    | nil => intro state; rfl
    | cons index rest ih =>
      intro state
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← BitVec.toNat_xor, spLayer_eq, ih]
  rw [roundKeys_eq, List.range_succ, List.map_append, Present.rounds, List.map_singleton, List.dropLast_concat,
    getLast_eq, run, encryptWith, BitVec.toNat_xor]

/-- The blob's cipher is that, on the byte-reversed block. -/
theorem encrypt_eq (block : Nat) (key : BitVec 80) :
    Present.encrypt block key.toNat =
      Present.byteReverse 8 (encryptWith blobDeviation (BitVec.ofNat 64 (Present.byteReverse 8 block)) key).toNat := by
  have small : Present.byteReverse 8 block < 2 ^ 64 := Present.byteReverse_lt 8 block
  rw [← rounds_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl

end LeanS7CommPlus.Present80
