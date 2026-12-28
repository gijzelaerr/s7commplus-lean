/-!
# PRESENT-80 as published

The block cipher of Bogdanov, Knudsen, Leander, Paar, Poschmann, Robshaw, Seurin and
Vikkelsoe, "PRESENT: An Ultra-Lightweight Block Cipher" (CHES 2007), with an 80-bit key.
Bit 0 of a `BitVec` is the paper's b₀ and k₀. `Present80Assurance` checks it against the
paper's four test vectors and proves that `Present` computes it.
-/
namespace LeanS7CommPlus.Present80

/-- The S-box (section 3, table 1). -/
def sBox (x : BitVec 4) : BitVec 4 :=
  [0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2].getD x.toNat 0

/-- The word whose bit `i` is `bit i`. -/
def ofBits : (width : Nat) → (bit : Nat → Bool) → BitVec width
  | 0, _ => 0
  | width + 1, bit => BitVec.cons (bit width) (ofBits width bit)

/-- `sBoxLayer`: the S-box on each of the 16 nibbles. -/
def sBoxLayer (state : BitVec 64) : BitVec 64 :=
  ofBits 64 fun k => (sBox (state.extractLsb' (4 * (k / 4)) 4)).getLsbD (k % 4)

/-- Where `pLayer` moves bit `i` (table 2): to 16·i mod 63, and bit 63 stays. -/
def target (i : Nat) : Nat := if i = 63 then 63 else 16 * i % 63

/-- `pLayer`: bit `i` of the state moves to `target i`. Bit `k` of the result therefore is bit
    4·k mod 63 of the state (`pLayer_target`). -/
def pLayer (state : BitVec 64) : BitVec 64 :=
  ofBits 64 fun k => state.getLsbD (if k = 63 then 63 else 4 * k % 63)

/-- The key register's update after round `counter`: rotate left by 61, the S-box on the top
    nibble, and the round counter added to bits 19 to 15. -/
def updateRegister (register : BitVec 80) (counter : Nat) : BitVec 80 :=
  let rotated := register.rotateLeft 61
  let substituted := sBox (rotated.extractLsb' 76 4) ++ rotated.extractLsb' 0 76
  substituted ^^^ (BitVec.ofNat 80 counter <<< 15)

/-- A change to the key schedule: values added to the key register before the first update, to
    the first round key, and to the register after the second update. -/
structure Deviation where
  register : BitVec 80 := 0
  firstRoundKey : BitVec 64 := 0
  secondUpdate : BitVec 80 := 0

/-- The key register after `updates` updates. -/
def registerAfter (deviation : Deviation) (key : BitVec 80) : Nat → BitVec 80
  | 0 => key ^^^ deviation.register
  | updates + 1 =>
    updateRegister (registerAfter deviation key updates) (updates + 1) ^^^
      (if updates + 1 = 2 then deviation.secondUpdate else 0)

/-- Round key `index + 1`: the register's 64 leftmost bits. -/
def roundKey (deviation : Deviation) (key : BitVec 80) (index : Nat) : BitVec 64 :=
  if index = 0 then key.extractLsb' 16 64 ^^^ deviation.firstRoundKey
  else (registerAfter deviation key index).extractLsb' 16 64

/-- 31 rounds of `addRoundKey`, `sBoxLayer` and `pLayer`, then the 32nd round key. -/
def encryptWith (deviation : Deviation) (block : BitVec 64) (key : BitVec 80) : BitVec 64 :=
  (List.range 31).foldl (fun state index => pLayer (sBoxLayer (state ^^^ roundKey deviation key index))) block ^^^
    roundKey deviation key 31

/-- PRESENT-80. -/
def encrypt (block : BitVec 64) (key : BitVec 80) : BitVec 64 := encryptWith {} block key

end LeanS7CommPlus.Present80
