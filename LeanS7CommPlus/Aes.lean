import LeanS7.Binary
import LeanS7CommPlus.SessionKey

/-!
# AES-128 and AES-256

AES-128 encryption of one block (FIPS-197), for the ECB blocks of the SessionKey blob
and the GCM-style legitimation answer, and AES-256 in CBC mode with PKCS#7 padding, for
the legitimation over TLS (`LeanS7CommPlus.TlsLegitimation`). The client never decrypts;
`LeanS7CommPlus.AesInverse` has the inverse cipher and the proof that it undoes these, and
`LeanS7CommPlus.Fips197Assurance` the proof that these are the ciphers FIPS-197 defines.
Also checked against the FIPS-197 appendix C.1 and C.3 vectors, the SP 800-38A F.2.5 CBC
vector and Python's `cryptography` (`Tests.lean`). Not constant-time; this is a protocol
model, not a cryptographic library.
-/

namespace LeanS7CommPlus

namespace Aes

/-- The S-box, computed from its definition (multiplicative inverse in GF(2⁸) and the
    affine map) when this table was generated. -/
def sboxTable : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

def sbox : ByteArray := ⟨sboxTable⟩

def sub (byte : UInt8) : UInt8 := sboxTable.getD byte.toNat 0

/-- Multiplication by x in GF(2⁸). -/
def xtime (byte : UInt8) : UInt8 :=
  if byte &&& 0x80 = 0 then byte <<< 1 else (byte <<< 1) ^^^ 0x1b

/-- One step of the key expansion for a key of `nk` words: append word `i` to the words `w`
    before it. `rcon` is the round constant of the next word that takes one. -/
def expandStep (nk : Nat) (state : ByteArray × UInt8) (i : Nat) : ByteArray × UInt8 :=
  let (w, rcon) := state
  let last (k : Nat) := w.get! (4 * (i - 1) + k)
  let before (k : Nat) := w.get! (4 * (i - nk) + k)
  if i % nk = 0 then
    (w ++ ByteArray.mk #[before 0 ^^^ (sub (last 1) ^^^ rcon), before 1 ^^^ sub (last 2), before 2 ^^^ sub (last 3),
      before 3 ^^^ sub (last 0)], xtime rcon)
  else if 6 < nk ∧ i % nk = 4 then
    (w ++ ByteArray.mk #[before 0 ^^^ sub (last 0), before 1 ^^^ sub (last 1), before 2 ^^^ sub (last 2),
      before 3 ^^^ sub (last 3)], rcon)
  else
    (w ++ ByteArray.mk #[before 0 ^^^ last 0, before 1 ^^^ last 1, before 2 ^^^ last 2, before 3 ^^^ last 3], rcon)

/-- The key expansion of FIPS-197 section 5.2: the first `nk` words are the key, `count` more
    follow. -/
def expandWords (nk count : Nat) (key : ByteArray) : ByteArray :=
  ((List.range' nk count).foldl (expandStep nk) (key.extract 0 (4 * nk), 1)).1

/-- The 176 bytes of the 11 round keys of a 16-byte key. -/
def expandKey (key : ByteArray) : ByteArray := expandWords 4 40 key

def addRoundKey (state : Array UInt8) (keys : ByteArray) (round : Nat) : Array UInt8 :=
  (List.range 16).toArray.map fun i => state[i]! ^^^ keys.get! (16 * round + i)

/-- SubBytes and ShiftRows: byte `r + 4c` of the result is S(byte `r + 4(c + r)`). -/
def subShift (state : Array UInt8) : Array UInt8 :=
  (List.range 16).toArray.map fun i =>
    let row := i % 4
    let column := i / 4
    sub state[row + 4 * ((column + row) % 4)]!

def mixColumns (state : Array UInt8) : Array UInt8 :=
  (List.range 16).toArray.map fun i =>
    let row := i % 4
    let base := 4 * (i / 4)
    let a (k : Nat) := state[base + (row + k) % 4]!
    xtime (a 0) ^^^ (xtime (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- Encrypt one 16-byte block with the round keys of `rounds` rounds. -/
def encryptRounds (keys : ByteArray) (rounds : Nat) (block : ByteArray) : ByteArray := Id.run do
  let mut state := addRoundKey ((List.range 16).toArray.map fun i => block.get! i) keys 0
  for round in [1:rounds] do
    state := addRoundKey (mixColumns (subShift state)) keys round
  state := addRoundKey (subShift state) keys rounds
  return ByteArray.mk state

/-- Encrypt one 16-byte block under a 16-byte key. -/
def encryptBlock (key block : ByteArray) : ByteArray := encryptRounds (expandKey key) 10 block

/-- The 240 bytes of the 15 round keys of a 32-byte key (FIPS-197 section 5.2, Nk = 8). -/
def expandKey256 (key : ByteArray) : ByteArray := expandWords 8 52 key

/-- Encrypt one 16-byte block under a 32-byte key. -/
def encryptBlock256 (key block : ByteArray) : ByteArray := encryptRounds (expandKey256 key) 14 block

/-- PKCS#7 padding to 16-byte blocks: `n` bytes of value `n`, `n` from 1 to 16. -/
def pkcs7Pad (data : ByteArray) : ByteArray :=
  let count := 16 - data.size % 16
  data ++ ByteArray.mk (Array.replicate count (UInt8.ofNat count))

/-- The padding adds 1 to 16 bytes and ends on a block boundary. -/
theorem pkcs7Pad_size (data : ByteArray) :
    (pkcs7Pad data).size = data.size + (16 - data.size % 16) ∧ (pkcs7Pad data).size % 16 = 0 ∧
      data.size < (pkcs7Pad data).size := by
  have h : (pkcs7Pad data).size = data.size + (16 - data.size % 16) := by
    simp [pkcs7Pad, ← ByteArray.size_data]
  refine ⟨h, ?_, ?_⟩ <;> omega

/-- The padding keeps the data as a prefix. -/
theorem pkcs7Pad_prefix (data : ByteArray) : (pkcs7Pad data).extract 0 data.size = data :=
  ByteArray.extract_append_eq_left rfl

/-- AES-256 in CBC mode over whole 16-byte blocks: each plaintext block is XORed with
    the previous ciphertext block (the IV for the first) and encrypted. Bytes after the
    last whole block are not encrypted; `pkcs7Pad` leaves none. -/
def cbcEncrypt256 (key iv data : ByteArray) : ByteArray := Id.run do
  let keys := expandKey256 key
  let mut previous := iv
  let mut out := ByteArray.empty
  for index in [0:data.size / 16] do
    let block := ByteArray.mk <| (List.range 16).toArray.map fun i =>
      data.get! (16 * index + i) ^^^ previous.get! i
    previous := encryptRounds keys 14 block
    out := out ++ previous
  return out

end Aes

end LeanS7CommPlus
