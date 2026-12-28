/-!
# AES as FIPS 197 writes it

The definitions of the Advanced Encryption Standard, with the section each comes from. They
are meant to be compared with the standard, not to be run. `Fips197Assurance` proves that
`Aes.encryptBlock` and `Aes.encryptBlock256` compute them.
-/

namespace LeanS7CommPlus.Fips197

/-- A byte: a polynomial over GF(2) of degree at most 7, bit `i` the coefficient of xⁱ. -/
abbrev Byte := BitVec 8

/-! ## Arithmetic in GF(2⁸) (section 4) -/

/-- The product of two polynomials: the sum of `a·xⁱ` over the terms xⁱ of `b`. -/
def product (a b : Byte) : BitVec 16 :=
  (List.range 8).foldl (fun sum i => if b.getLsbD i then sum ^^^ (a.setWidth 16 <<< i) else sum) 0

/-- The remainder modulo x⁸ + x⁴ + x³ + x + 1: subtract the modulus times xⁱ from the highest
    term down. -/
def reduce (p : BitVec 16) : Byte :=
  ([7, 6, 5, 4, 3, 2, 1, 0].foldl (fun p i => if p.getLsbD (8 + i) then p ^^^ (0x11b <<< i) else p) p).setWidth 8

/-- Multiplication `•` in GF(2⁸) (4.2). -/
def mul (a b : Byte) : Byte := reduce (product a b)

/-- `b` is the inverse that SubBytes takes of `a` (4.4 and 5.1.1): zero for zero. -/
def IsInverse (a b : Byte) : Prop := if a = 0 then b = 0 else mul a b = 1

/-! ## The state (section 3.4) -/

/-- The state: the byte in row `r` and column `c`. Rows and columns are counted modulo 4. -/
abbrev State := Fin 4 → Fin 4 → Byte

/-- A word: its four bytes. -/
abbrev Word := Fin 4 → Byte

/-- s[r, c] = in[r + 4c]. -/
def load (input : Nat → Byte) : State := fun r c => input (r + 4 * c)

/-! ## The transformations (section 5.1) -/

/-- The affine transformation of the S-box (5.1.1): bit `i` is bᵢ ⊕ bᵢ₊₄ ⊕ bᵢ₊₅ ⊕ bᵢ₊₆ ⊕ bᵢ₊₇ ⊕ cᵢ
    with the indices modulo 8 and c = {63}. -/
def affine (b : Byte) : Byte :=
  BitVec.ofBoolListLE ((List.range 8).map fun i =>
    b.getLsbD i ^^ b.getLsbD ((i + 4) % 8) ^^ b.getLsbD ((i + 5) % 8) ^^ b.getLsbD ((i + 6) % 8) ^^
      b.getLsbD ((i + 7) % 8) ^^ (0x63 : Byte).getLsbD i)

/-- `sbox` is the S-box: the inverse, then the affine transformation. -/
def IsSBox (sbox : Byte → Byte) : Prop := ∀ a, ∃ b, IsInverse a b ∧ sbox a = affine b

def subBytes (sbox : Byte → Byte) (s : State) : State := fun r c => sbox (s r c)

/-- Row `r` is shifted by `r` columns (5.1.2). -/
def shiftRows (s : State) : State := fun r c => s r (c + r)

/-- Each column is multiplied by the matrix with rows 02 03 01 01, rotated (5.1.3). -/
def mixColumns (s : State) : State := fun r c =>
  mul 0x02 (s r c) ^^^ mul 0x03 (s (r + 1) c) ^^^ s (r + 2) c ^^^ s (r + 3) c

/-- Column `c` is added to word `4·round + c` of the key schedule (5.1.4). -/
def addRoundKey (words : Nat → Word) (round : Nat) (s : State) : State := fun r c =>
  s r c ^^^ words (4 * round + c) r

/-! ## The key expansion (section 5.2) -/

def rotWord (w : Word) : Word := fun r => w (r + 1)
def subWord (sbox : Byte → Byte) (w : Word) : Word := fun r => sbox (w r)

/-- x to the power `n`. -/
def xPower : Nat → Byte
  | 0 => 1
  | n + 1 => mul 0x02 (xPower n)

/-- Rcon[j] is x^(j-1) followed by three zero bytes. -/
def rcon (j : Nat) : Word := fun r => if r = 0 then xPower (j - 1) else 0

/-- Word `i` of the key schedule of a key of `nk` words. -/
def expansion (sbox : Byte → Byte) (nk : Nat) (key : Nat → Byte) (i : Nat) : Word :=
  if i < nk ∨ nk = 0 then fun r => key (4 * i + r)
  else
    let temp := expansion sbox nk key (i - 1)
    let temp :=
      if i % nk = 0 then fun r => subWord sbox (rotWord temp) r ^^^ rcon (i / nk) r
      else if 6 < nk ∧ i % nk = 4 then subWord sbox temp
      else temp
    fun r => expansion sbox nk key (i - nk) r ^^^ temp r
termination_by i

/-! ## The cipher (section 5.1) -/

/-- The state after the initial key addition and `n` full rounds. -/
def rounds (sbox : Byte → Byte) (words : Nat → Word) (input : State) : Nat → State
  | 0 => addRoundKey words 0 input
  | n + 1 => addRoundKey words (n + 1) (mixColumns (shiftRows (subBytes sbox (rounds sbox words input n))))

/-- The cipher with `nr` rounds; the last one has no MixColumns. -/
def cipher (sbox : Byte → Byte) (nr : Nat) (words : Nat → Word) (input : State) : State :=
  addRoundKey words nr (shiftRows (subBytes sbox (rounds sbox words input (nr - 1))))

/-- AES with a key of `nk` words has `nk + 6` rounds (table 3 of section 5). -/
def encrypt (sbox : Byte → Byte) (nk : Nat) (key input : Nat → Byte) : State :=
  cipher sbox (nk + 6) (expansion sbox nk key) (load input)

end LeanS7CommPlus.Fips197
