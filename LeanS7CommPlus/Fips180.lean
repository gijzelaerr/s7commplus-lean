/-!
# SHA-1 and SHA-256 as FIPS 180-4 writes them

The definitions of the Secure Hash Standard, on bits and 32-bit words, with the section each
comes from. They are meant to be compared with the standard, not to be run: words of the
message schedule and the working variables are recursive functions. `Fips180Assurance` proves
that `Sha256.hash` and `Sha1.hash` compute them.
-/

namespace LeanS7CommPlus.Fips180

/-- A 32-bit word; addition is modulo 2³² (section 2.2.1). -/
abbrev Word := BitVec 32

/-! ## Functions (sections 3.2 and 4.1) -/

def rotr (n : Nat) (x : Word) : Word := (x >>> n) ||| (x <<< (32 - n))
def rotl (n : Nat) (x : Word) : Word := (x <<< n) ||| (x >>> (32 - n))
def shr (n : Nat) (x : Word) : Word := x >>> n

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def parity (x y z : Word) : Word := x ^^^ y ^^^ z
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Σ₀, Σ₁, σ₀ and σ₁ (4.4 to 4.7). -/
def bigSigma0 (x : Word) : Word := rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x
def bigSigma1 (x : Word) : Word := rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x
def smallSigma0 (x : Word) : Word := rotr 7 x ^^^ rotr 18 x ^^^ shr 3 x
def smallSigma1 (x : Word) : Word := rotr 17 x ^^^ rotr 19 x ^^^ shr 10 x

/-! ## Constants (sections 4.2 and 5.3) -/

/-- The first sixty-four prime numbers. -/
def primes : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]

/-- `word` is the first 32 bits of the fractional part of the `degree`-th root of `n`: with
    some whole part `w`, `w + word/2³²` is that root rounded down to 32 fractional bits. -/
def RootFraction (degree n : Nat) (word : Word) : Prop :=
  ∃ w, (w * 2 ^ 32 + word.toNat) ^ degree ≤ n * 2 ^ (32 * degree) ∧
    n * 2 ^ (32 * degree) < (w * 2 ^ 32 + word.toNat + 1) ^ degree

/-- The constants of SHA-256 (4.2.2). -/
def k256 : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The constants of SHA-1 (4.2.1). -/
def k1 (t : Nat) : Word :=
  if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1 else if t < 60 then 0x8f1bbcdc else 0xca62c1d6

/-- The functions of SHA-1 (4.1.1). -/
def f1 (t : Nat) (x y z : Word) : Word :=
  if t < 20 then ch x y z else if t < 40 then parity x y z else if t < 60 then maj x y z else parity x y z

/-! ## Preprocessing (section 5) -/

/-- The smallest `k` with `length + 1 + k ≡ 448 mod 512` (`zeros_least`). -/
def zeros (length : Nat) : Nat := (959 - length % 512) % 512

/-- The number as a 64-bit block, most significant bit first. -/
def lengthBits (n : Nat) : List Bool := (List.range 64).map fun i => n.testBit (63 - i)

/-- The message, a one bit, zeros, and the length of the message in bits (5.1.1). -/
def pad (message : List Bool) : List Bool :=
  message ++ [true] ++ List.replicate (zeros message.length) false ++ lengthBits message.length

/-- The word of these bits, the first of them the most significant (3.1). -/
def wordOf (bits : List Bool) : Word :=
  BitVec.ofNat 32 (bits.foldl (fun n bit => 2 * n + bit.toNat) 0)

/-- Word `t` of the 512-bit block `i` (5.2.1). -/
def blockWord (padded : List Bool) (i t : Nat) : Word :=
  wordOf ((padded.drop (512 * i + 32 * t)).take 32)

/-- The bits of a word, the most significant first. -/
def wordBits (word : Word) : List Bool := (List.range 32).map word.getMsbD

/-! ## SHA-256 (section 6.2) -/

/-- The working variables, or a hash value. -/
structure Vars256 where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

/-- The initial hash value (5.3.3). -/
def initial256 : Vars256 :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The message schedule W of a block (6.2.2 step 1). -/
def schedule256 (block : Nat → Word) (t : Nat) : Word :=
  if t < 16 then block t
  else smallSigma1 (schedule256 block (t - 2)) + schedule256 block (t - 7) +
    smallSigma0 (schedule256 block (t - 15)) + schedule256 block (t - 16)
termination_by t

/-- One round (6.2.2 step 3). -/
def round256 (k w : Word) (v : Vars256) : Vars256 :=
  let t1 := v.h + bigSigma1 v.e + ch v.e v.f v.g + k + w
  let t2 := bigSigma0 v.a + maj v.a v.b v.c
  { a := t1 + t2, b := v.a, c := v.b, d := v.c, e := v.d + t1, f := v.e, g := v.f, h := v.g }

/-- The working variables after `t` rounds. -/
def rounds256 (block : Nat → Word) (value : Vars256) : Nat → Vars256
  | 0 => value
  | t + 1 => round256 (k256.getD t 0) (schedule256 block t) (rounds256 block value t)

/-- The next intermediate hash value (6.2.2 step 4). -/
def next256 (value : Vars256) (block : Nat → Word) : Vars256 :=
  let v := rounds256 block value 64
  ⟨value.a + v.a, value.b + v.b, value.c + v.c, value.d + v.d,
    value.e + v.e, value.f + v.f, value.g + v.g, value.h + v.h⟩

/-- The hash value after the blocks of `padded`, from `value`. -/
def process256 (value : Vars256) (padded : List Bool) : Vars256 :=
  (List.range (padded.length / 512)).foldl (fun value i => next256 value (blockWord padded i)) value

def Vars256.bits (v : Vars256) : List Bool :=
  wordBits v.a ++ wordBits v.b ++ wordBits v.c ++ wordBits v.d ++
    wordBits v.e ++ wordBits v.f ++ wordBits v.g ++ wordBits v.h

/-- SHA-256 of a message. -/
def sha256 (message : List Bool) : List Bool := (process256 initial256 (pad message)).bits

/-! ## SHA-1 (section 6.1) -/

structure Vars1 where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word

/-- The initial hash value (5.3.1). -/
def initial1 : Vars1 := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

/-- The message schedule W of a block (6.1.2 step 1). -/
def schedule1 (block : Nat → Word) (t : Nat) : Word :=
  if t < 16 then block t
  else rotl 1 (schedule1 block (t - 3) ^^^ schedule1 block (t - 8) ^^^ schedule1 block (t - 14) ^^^
    schedule1 block (t - 16))
termination_by t

/-- Round `t` (6.1.2 step 3). -/
def round1 (t : Nat) (w : Word) (v : Vars1) : Vars1 :=
  { a := rotl 5 v.a + f1 t v.b v.c v.d + v.e + k1 t + w, b := v.a, c := rotl 30 v.b, d := v.c, e := v.d }

def rounds1 (block : Nat → Word) (value : Vars1) : Nat → Vars1
  | 0 => value
  | t + 1 => round1 t (schedule1 block t) (rounds1 block value t)

/-- The next intermediate hash value (6.1.2 step 4). -/
def next1 (value : Vars1) (block : Nat → Word) : Vars1 :=
  let v := rounds1 block value 80
  ⟨value.a + v.a, value.b + v.b, value.c + v.c, value.d + v.d, value.e + v.e⟩

def process1 (value : Vars1) (padded : List Bool) : Vars1 :=
  (List.range (padded.length / 512)).foldl (fun value i => next1 value (blockWord padded i)) value

def Vars1.bits (v : Vars1) : List Bool :=
  wordBits v.a ++ wordBits v.b ++ wordBits v.c ++ wordBits v.d ++ wordBits v.e

/-- SHA-1 of a message. -/
def sha1 (message : List Bool) : List Bool := (process1 initial1 (pad message)).bits

end LeanS7CommPlus.Fips180
