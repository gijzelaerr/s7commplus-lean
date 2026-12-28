import LeanS7CommPlus.AesInverse
import LeanS7CommPlus.Fips197

/-!
# `Aes.encryptBlock` and `Aes.encryptBlock256` are the ciphers of FIPS 197

`aes128_eq` and `aes256_eq`: for every key and block, the encryption is the state that
`Fips197.encrypt` defines, column by column. `sbox_eq` checks the S-box table against its
definition, the inverse in GF(2⁸) followed by the affine transformation.
-/

namespace LeanS7CommPlus.Fips197

open LeanS7

/-! ## Bytes -/

/-- The bytes of a byte string, as the standard's bytes. -/
def view (data : ByteArray) (i : Nat) : Byte := (data.get! i).toBitVec

/-- The table of `Aes`, on the standard's bytes. -/
def table (a : Byte) : Byte := (Aes.sub ⟨a⟩).toBitVec

/-- The inverse as a power: a²⁵⁴. -/
def inverse (a : Byte) : Byte :=
  let a2 := mul a a
  let a4 := mul a2 a2
  let a8 := mul a4 a4
  let a16 := mul a8 a8
  let a32 := mul a16 a16
  let a64 := mul a32 a32
  mul (mul (mul (mul (mul (mul a2 a4) a8) a16) a32) a64) (mul a64 a64)

/-- Section 5.1.1: the table is the S-box. -/
theorem sbox_eq : IsSBox table := by
  have all : ∀ a : Byte, (if a = 0 then inverse a = 0 else mul a (inverse a) = 1) ∧ table a = affine (inverse a) := by
    decide +kernel
  exact fun a => ⟨inverse a, all a⟩

theorem mul2_eq : ∀ a : UInt8, mul 0x02 a.toBitVec = (Aes.xtime a).toBitVec := by
  have all : ∀ a : Byte, mul 0x02 a = (Aes.xtime ⟨a⟩).toBitVec := by decide +kernel
  exact fun a => all a.toBitVec

theorem mul3_eq : ∀ a : UInt8, mul 0x03 a.toBitVec = (Aes.xtime a ^^^ a).toBitVec := by
  have all : ∀ a : Byte, mul 0x03 a = (Aes.xtime ⟨a⟩ ^^^ ⟨a⟩).toBitVec := by decide +kernel
  exact fun a => all a.toBitVec

/-! ## The state -/

/-- The state an array holds, column by column. -/
def stateOf (state : Array UInt8) : State := fun r c => state[r.val + 4 * c.val]!.toBitVec

theorem built_get (f : Nat → UInt8) (i : Nat) (h : i < 16) : ((List.range 16).toArray.map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem fin4 {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) (x : Fin 4) : P x :=
  match x with
  | 0 => h₀
  | 1 => h₁
  | 2 => h₂
  | 3 => h₃

theorem subShift_eq (state : Array UInt8) :
    stateOf (Aes.subShift state) = shiftRows (subBytes table (stateOf state)) := by
  funext r c
  unfold stateOf Aes.subShift
  rw [built_get _ _ (by omega)]
  revert r c
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> rfl

theorem mixColumns_eq (state : Array UInt8) : stateOf (Aes.mixColumns state) = mixColumns (stateOf state) := by
  funext r c
  unfold stateOf Aes.mixColumns mixColumns
  rw [built_get _ _ (by omega), mul2_eq, mul3_eq]
  revert r c
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- `keys` holds the first `count` words. -/
def Holds (words : Nat → Word) (count : Nat) (keys : ByteArray) : Prop :=
  keys.size = 4 * count ∧ ∀ n < count, ∀ r : Fin 4, (keys.get! (4 * n + r)).toBitVec = words n r

theorem addRoundKey_eq {words : Nat → Word} {count : Nat} {keys : ByteArray} (h : Holds words count keys)
    (state : Array UInt8) (round : Nat) (enough : 4 * round + 4 ≤ count) :
    stateOf (Aes.addRoundKey state keys round) = addRoundKey words round (stateOf state) := by
  funext r c
  unfold stateOf Aes.addRoundKey addRoundKey
  rw [built_get _ _ (by omega), ← h.2 (4 * round + c) (by omega) r,
    show 4 * (4 * round + c.val) + r.val = 16 * round + (r.val + 4 * c.val) by omega]
  rfl

/-! ## The key expansion -/

theorem get_new (w : ByteArray) (a b c d : UInt8) (n : Nat) (size : w.size = 4 * n) (r : Fin 4) :
    (w ++ ByteArray.mk #[a, b, c, d]).get! (4 * n + r) = #[a, b, c, d][r.val]! := by
  rw [← size, Aes.get!_append_right]
  rfl

theorem Holds.add {words : Nat → Word} {n : Nat} {w : ByteArray} (h : Holds words n w) {a b c d : UInt8}
    (h₀ : a.toBitVec = words n 0) (h₁ : b.toBitVec = words n 1) (h₂ : c.toBitVec = words n 2)
    (h₃ : d.toBitVec = words n 3) : Holds words (n + 1) (w ++ ByteArray.mk #[a, b, c, d]) := by
  refine ⟨by rw [ByteArray.size_append, h.1]; rfl, fun m hm r => ?_⟩
  by_cases old : m < n
  · rw [Aes.get!_append_left _ _ _ (by rw [h.1]; omega)]
    exact h.2 m old r
  · have : m = n := by omega
    subst this
    rw [get_new _ _ _ _ _ _ h.1]
    exact fin4 (P := fun r => (#[a, b, c, d][r.val]!).toBitVec = words m r) h₀ h₁ h₂ h₃ r

theorem expansion_later {sbox : Byte → Byte} {nk : Nat} {key : Nat → Byte} {i : Nat} (some : 0 < nk) (low : nk ≤ i) :
    expansion sbox nk key i = fun r => expansion sbox nk key (i - nk) r ^^^
      (if i % nk = 0 then fun r => subWord sbox (rotWord (expansion sbox nk key (i - 1))) r ^^^ rcon (i / nk) r
        else if 6 < nk ∧ i % nk = 4 then subWord sbox (expansion sbox nk key (i - 1))
        else expansion sbox nk key (i - 1)) r := by
  rw [expansion, ite_eq_right (by omega)]

theorem expandStep_eq {nk : Nat} {key : Nat → Byte} {w : ByteArray} {rc : UInt8} {i : Nat} (some : 0 < nk)
    (low : nk ≤ i) (h : Holds (expansion table nk key) i w) (constant : rc.toBitVec = xPower ((i - 1) / nk)) :
    Holds (expansion table nk key) (i + 1) (Aes.expandStep nk (w, rc) i).1 ∧
      (Aes.expandStep nk (w, rc) i).2.toBitVec = xPower ((i + 1 - 1) / nk) := by
  have last := h.2 (i - 1) (by omega)
  have before := h.2 (i - nk) (by omega)
  have next := expansion_later (sbox := table) (key := key) some low
  have quotient : i % nk = 0 → i / nk = (i - 1) / nk + 1 := by
    intro whole
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero whole
    cases q with
    | zero => omega
    | succ q =>
      rw [Nat.mul_div_cancel_left _ some]
      congr 1
      symm
      rw [Nat.div_eq_iff some]
      constructor
      · rw [Nat.mul_comm q nk, Nat.mul_succ]; omega
      · rw [Nat.mul_succ, Nat.mul_comm q nk]; omega
  have same : i % nk ≠ 0 → i / nk = (i - 1) / nk := by
    intro part
    have split := Nat.div_add_mod i nk
    have bound := Nat.mod_lt i some
    symm
    rw [Nat.div_eq_iff some, Nat.mul_comm]
    constructor <;> omega
  unfold Aes.expandStep
  dsimp only
  split
  · rename_i whole
    refine ⟨h.add ?_ ?_ ?_ ?_, ?_⟩
    · rw [next, ite_eq_left whole]
      dsimp only
      rw [← before, quotient whole]
      unfold subWord rotWord rcon
      rw [← last]
      rw [Nat.add_sub_cancel, ite_eq_left rfl, ← constant]
      rfl
    · rw [next, ite_eq_left whole]
      dsimp only
      rw [← before]
      unfold subWord rotWord rcon
      rw [← last, ite_eq_right (by decide), show ∀ x : Byte, x ^^^ 0 = x from fun x => BitVec.xor_zero]
      rfl
    · rw [next, ite_eq_left whole]
      dsimp only
      rw [← before]
      unfold subWord rotWord rcon
      rw [← last, ite_eq_right (by decide), show ∀ x : Byte, x ^^^ 0 = x from fun x => BitVec.xor_zero]
      rfl
    · rw [next, ite_eq_left whole]
      dsimp only
      rw [← before]
      unfold subWord rotWord rcon
      rw [← last, ite_eq_right (by decide), show ∀ x : Byte, x ^^^ 0 = x from fun x => BitVec.xor_zero]
      rfl
    · rw [Nat.add_sub_cancel, quotient whole, xPower, ← constant, mul2_eq]
  · rename_i part
    split
    · rename_i four
      refine ⟨h.add ?_ ?_ ?_ ?_, by rw [Nat.add_sub_cancel, same part]; exact constant⟩ <;>
        (rw [next, ite_eq_right part, ite_eq_left four]
         dsimp only
         rw [← before]
         unfold subWord
         rw [← last]
         rfl)
    · rename_i other
      refine ⟨h.add ?_ ?_ ?_ ?_, by rw [Nat.add_sub_cancel, same part]; exact constant⟩ <;>
        (rw [next, ite_eq_right part, ite_eq_right other]
         dsimp only
         rw [← before, ← last]
         rfl)

theorem expandWords_eq (nk count : Nat) (key : ByteArray) (some : 0 < nk) (size : key.size = 4 * nk) :
    Holds (expansion table nk (view key)) (nk + count) (Aes.expandWords nk count key) := by
  have start : Holds (expansion table nk (view key)) nk (key.extract 0 (4 * nk)) := by
    rw [← size, ByteArray.extract_zero_size]
    refine ⟨size, fun n hn r => ?_⟩
    rw [expansion, ite_eq_left (.inl hn)]
    rfl
  have loop : ∀ (count i : Nat) (state : ByteArray × UInt8), nk ≤ i →
      Holds (expansion table nk (view key)) i state.1 → state.2.toBitVec = xPower ((i - 1) / nk) →
      Holds (expansion table nk (view key)) (i + count) ((List.range' i count).foldl (Aes.expandStep nk) state).1 := by
    intro count
    induction count with
    | zero => exact fun i state _ holds _ => holds
    | succ count ih =>
      intro i state low holds constant
      obtain ⟨holds', constant'⟩ := expandStep_eq some low holds constant
      rw [List.range'_succ, List.foldl_cons, show i + (count + 1) = i + 1 + count by omega]
      exact ih (i + 1) _ (by omega) holds' constant'
  refine loop count nk _ (Nat.le_refl _) start ?_
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

/-! ## The cipher -/

theorem encryptRounds_eq {words : Nat → Word} {nr : Nat} {keys : ByteArray} (h : Holds words (4 * (nr + 1)) keys)
    (some : 0 < nr) (block : ByteArray) :
    stateOf (Aes.encryptRounds keys nr block).data = cipher table nr words (load (view block)) := by
  simp only [Aes.encryptRounds, Id.run]
  simp
  have start : stateOf (Aes.addRoundKey (Array.map (fun i => block.get! i) (Array.range 16)) keys 0) =
      rounds table words (load (view block)) 0 := by
    rw [addRoundKey_eq h _ _ (by omega)]
    unfold rounds
    congr 1
    funext r c
    unfold stateOf
    rw [getElem!_pos _ _ (by simp; omega)]
    simp [load, view]
  have loop : ∀ (count n : Nat) (state : Array UInt8), n + count < nr →
      stateOf state = rounds table words (load (view block)) n →
      stateOf ((List.range' (n + 1) count).foldl
        (fun state round => Aes.addRoundKey (Aes.mixColumns (Aes.subShift state)) keys round) state) =
        rounds table words (load (view block)) (n + count) := by
    intro count
    induction count with
    | zero => exact fun n state _ now => now
    | succ count ih =>
      intro n state few now
      rw [List.range'_succ, List.foldl_cons, show n + (count + 1) = n + 1 + count by omega]
      refine ih (n + 1) _ (by omega) ?_
      rw [addRoundKey_eq h _ _ (by omega), mixColumns_eq, subShift_eq, now]
      rfl
  have whole := loop (nr - 1) 0 _ (by omega) start
  change stateOf (Aes.addRoundKey _ keys nr) = _
  rw [addRoundKey_eq h _ _ (by omega), subShift_eq]
  unfold cipher
  rw [Nat.zero_add (nr - 1)] at whole
  rw [← whole]

/-- AES-128: the encryption of a block, column by column, is what FIPS 197 defines. -/
theorem aes128_eq (key block : ByteArray) (size : key.size = 16) :
    stateOf (Aes.encryptBlock key block).data = encrypt table 4 (view key) (view block) :=
  encryptRounds_eq (nr := 10) (expandWords_eq 4 40 key (by omega) size) (by omega) block

/-- AES-256: the encryption of a block, column by column, is what FIPS 197 defines. -/
theorem aes256_eq (key block : ByteArray) (size : key.size = 32) :
    stateOf (Aes.encryptBlock256 key block).data = encrypt table 8 (view key) (view block) :=
  encryptRounds_eq (nr := 14) (expandWords_eq 8 52 key (by omega) size) (by omega) block

/-- The state determines the block, so the two theorems above fix every byte of it. -/
theorem stateOf_injective {a b : ByteArray} (ha : a.size = 16) (hb : b.size = 16)
    (h : stateOf a.data = stateOf b.data) : a = b := by
  apply ByteArray.ext
  apply Array.ext (by simpa using ha.trans hb.symm)
  intro i hi hi'
  have small : i < 16 := by have : a.data.size = 16 := ha; omega
  have same := congrFun (congrFun h ⟨i % 4, by omega⟩) ⟨i / 4, by omega⟩
  simp only [stateOf, show i % 4 + 4 * (i / 4) = i by omega] at same
  rw [getElem!_pos a.data i hi, getElem!_pos b.data i hi'] at same
  exact UInt8.toBitVec_inj.mp same

end LeanS7CommPlus.Fips197
