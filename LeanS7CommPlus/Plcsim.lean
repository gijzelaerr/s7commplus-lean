import LeanS7CommPlus.Legitimation

/-!
# The V1 SessionKey handshake of S7-PLCSIM (key family 03)

What s7commplus builds for a PLCSIM key (s7commplus/v1_session_key/plcsim/, `aes_gcm.py`,
`ghash.py` and `legitimation.solve_legitimate_challenge_plcsim`, ported from
bonk-dev/HarpoS7, MIT):

- `Gcm24.encrypt`: AES-128-GCM without associated data, with HarpoS7's counter, which
  increments only the low 24 bits of the counter block (bytes 13 to 15). IVs are whole
  16-byte blocks, so the pre-counter block is the GHASH of the IV and its bit length.
- `P256`: the NIST P-256 curve, affine points, with inverses by Fermat's little theorem.
- `encryptSeed`: ECIES over P-256: the ephemeral point `k·G`, then the challenge key
  encrypted with `Gcm24` under the key and IV that `deriveSeedEncryptionKeyAndIv` makes from
  the x coordinate of `k·PK`; 96 bytes.
- `plcsimBlob`: the 216-byte SecurityKeyEncryptedKey blob: the 48-byte metadata, the seed,
  the IV, the challenge's bytes 2 to 17 and key1 encrypted with `Gcm24` under the key derived
  from key2, and the tag; the session key is derived from key1.
- `plcsimLegitimation`: the 284-byte answer to a legitimation challenge.

The random draws (key1, key2, the IVs and the ephemeral scalar) are parameters, so the
oracle kinds `gcm24`, `plcsimblob` and `plcsimlegit` compare these byte for byte with
s7commplus. Proved here: the sizes of every piece and where each field lies; that the
base point is on the curve. `Gf2Assurance` proves GHASH's field multiplication.
Nothing about the secrecy of the scheme is claimed.
-/

namespace LeanS7CommPlus.Plcsim

open LeanS7

/-! ## Big-endian numbers -/

def beNat (data : ByteArray) : Nat := data.toList.foldl (fun acc byte => acc * 256 + byte.toNat) 0

def natBe (count value : Nat) : ByteArray :=
  ((List.range count).reverse.map fun i => UInt8.ofNat (value / 256 ^ i % 256)).toByteArray

def xorBytes (a b : ByteArray) : ByteArray :=
  ((a.toList.zip b.toList).map fun (x, y) => x ^^^ y).toByteArray

/-! ## GHASH and AES-GCM with a 24-bit counter -/

namespace Ghash

/-- GCM's reduction: x^128 = 1 + x + x^2 + x^7, in the reflected order where the most
    significant bit of a 128-bit block is the coefficient of x^0. -/
def reduction : Nat := 0xE1 * 2 ^ 120

/-- Multiply by x: a right shift, reduced when a bit falls off. -/
def timesX (v : Nat) : Nat := v / 2 ^^^ (if v % 2 = 1 then reduction else 0)

/-- `a · b` in GCM's field, bit by bit from `a`'s x^0 coefficient (s7commplus `_multiply`). -/
def mul (a b : Nat) : Nat := Id.run do
  let mut product := 0
  let mut v := b
  for i in [0:128] do
    if a / 2 ^ (127 - i) % 2 = 1 then product := product ^^^ v
    v := timesX v
  return product

end Ghash

namespace Gcm24

/-- Add one to the counter's low 24 bits (bytes 13 to 15), without a carry into byte 12. -/
def increment (counter : ByteArray) : ByteArray :=
  let low := beNat (counter.extract 13 16)
  counter.extract 0 13 ++ natBe 3 ((low + 1) % 2 ^ 24)

/-- The GHASH of whole blocks: `g = (g ⊕ block) · H` for each. -/
def ghash (h : Nat) (start : Nat) (data : ByteArray) : Nat :=
  (List.range (data.size / 16)).foldl (fun g i => Ghash.mul (g ^^^ beNat (data.extract (16 * i) (16 * i + 16))) h) start

/-- The data padded with zeros to whole blocks. -/
def padBlocks (data : ByteArray) : ByteArray :=
  if data.size % 16 = 0 then data else data ++ ByteArray.mk (Array.replicate (16 - data.size % 16) 0)

/-- Encrypt `plaintext` under a 16-byte key and an IV of whole blocks: the ciphertext and the
    16-byte tag (s7commplus `AesGcm24`: `start`, `encrypt` over the whole plaintext, `tag`). -/
def encrypt (key iv plaintext : ByteArray) : ByteArray × ByteArray := Id.run do
  let h := beNat (Aes.encryptBlock key (ByteArray.mk (Array.replicate 16 0)))
  let j0 := natBe 16 (Ghash.mul (ghash h 0 iv ^^^ 8 * iv.size) h)
  let mut counter := j0
  let mut cipher := ByteArray.empty
  for i in [0:(plaintext.size + 15) / 16] do
    counter := increment counter
    let block := plaintext.extract (16 * i) (16 * i + 16)
    cipher := cipher ++ xorBytes block (Aes.encryptBlock key counter)
  let g := ghash h 0 (padBlocks cipher)
  let g := Ghash.mul (g ^^^ 8 * cipher.size) h
  return (cipher, xorBytes (natBe 16 g) (Aes.encryptBlock key j0))

end Gcm24

/-! ## P-256 -/

namespace P256

def p : Nat := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
def b : Nat := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
def n : Nat := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
def gx : Nat := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
def gy : Nat := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5

/-- `y² = x³ - 3x + b` modulo p, for coordinates below p. -/
def onCurve (x y : Nat) : Bool :=
  x < p && y < p && (y * y) % p == (x * x * x + 3 * (p - 1) * x + b) % p

/-- `base ^ exponent % modulus` by squaring. -/
def powMod (base exponent modulus : Nat) : Nat := Id.run do
  let mut result := 1 % modulus
  let mut square := base % modulus
  let mut e := exponent
  for _ in [0:256] do
    if e % 2 = 1 then result := result * square % modulus
    square := square * square % modulus
    e := e / 2
  return result

def inv (a : Nat) : Nat := powMod a (p - 2) p

/-- An affine point, `none` the point at infinity. -/
abbrev Point := Option (Nat × Nat)

def double : Point → Point
  | none => none
  | some (x, y) =>
    if y = 0 then none else
    let l := (3 * x * x + 3 * (p - 1)) % p * inv (2 * y % p) % p
    let x3 := (l * l + 2 * (p - x)) % p
    some (x3, (l * (x + p - x3) + p - y) % p)

def add : Point → Point → Point
  | none, q => q
  | q, none => q
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if (y1 + y2) % p = 0 then none else double (some (x1, y1))
    else
      let l := (y2 + p - y1) % p * inv ((x2 + p - x1) % p) % p
      let x3 := (l * l + 2 * p - x1 - x2) % p
      some (x3, (l * (x1 + p - x3) + p - y1) % p)

/-- `k · P`, double and add from the top bit of a 256-bit scalar. -/
def mul (k : Nat) (point : Point) : Point := Id.run do
  let mut result : Point := none
  for i in [0:256] do
    result := double result
    if k / 2 ^ (255 - i) % 2 = 1 then result := add result point
  return result

def generator : Point := some (gx, gy)

end P256

/-! ## The seed, the blob and the legitimation answer -/

/-- The 96-byte seed for a 16-byte challenge key under a 64-byte public key (`x ‖ y`) and an
    ephemeral scalar in `1 … n-1` (s7commplus `encrypt_seed`); `none` for a key that is not on
    the curve or a scalar out of range. -/
def encryptSeed (publicKey challengeKey : ByteArray) (scalar : Nat) : Option ByteArray := do
  if publicKey.size ≠ 64 ∨ challengeKey.size ≠ 16 then none
  if scalar = 0 ∨ scalar ≥ P256.n then none
  let px := beNat (publicKey.extract 0 32)
  let py := beNat (publicKey.extract 32 64)
  unless P256.onCurve px py do none
  let (ex, ey) ← P256.mul scalar P256.generator
  let (sx, _) ← P256.mul scalar (some (px, py))
  let ephemeral := natBe 32 ex ++ natBe 32 ey
  let keyIv := deriveSeedEncryptionKeyAndIv (natBe 32 sx).toList.reverse.toByteArray ephemeral
  let (cipher, tag) := Gcm24.encrypt (keyIv.extract 0 16) (keyIv.extract 32 48) challengeKey
  pure (ephemeral ++ cipher ++ tag)

/-- The 48-byte metadata of the PLCSIM blob (s7commplus `write_metadata`): magic, the blob
    length 216, two ones, then the key id and flags of key1 and of the public key. -/
def metadata (publicKey key1 : ByteArray) : ByteArray :=
  natLe 4 0xfee1dead ++ natLe 4 216 ++ natLe 4 1 ++ natLe 4 1 ++
    natLe 8 (keyId key1).toNat ++ natLe 4 KeyFamily.plcsim.symmetricKeyFlags.toNat ++ natLe 4 0 ++
    natLe 8 (keyId publicKey).toNat ++ natLe 4 KeyFamily.plcsim.publicKeyFlags.toNat ++ natLe 4 0

/-- The 216-byte blob and the 24-byte session key (s7commplus `plcsim.authenticator.authenticate`),
    from the challenge (at least 18 bytes), the public key and the draws key1, key2 (24
    bytes), the IV (16) and the seed's scalar. -/
def plcsimBlob (publicKey challenge key1 key2 iv : ByteArray) (scalar : Nat) :
    Option (ByteArray × ByteArray) := do
  if challenge.size < 18 ∨ key1.size ≠ 24 ∨ key2.size ≠ 24 ∨ iv.size ≠ 16 then none
  let challengeKey := deriveChallengeEncryptionKey key2
  let seed ← encryptSeed publicKey challengeKey scalar
  let (cipher, tag) := Gcm24.encrypt challengeKey iv (challenge.extract 2 18 ++ key1)
  pure (metadata publicKey key1 ++ seed ++ iv ++ cipher ++ tag, deriveSessionKey key1 challenge)

/-- The 64-byte header before the legitimation seed, for a PLCSIM key: the seed is 96
    bytes and the symmetric key flags are the family's (s7commplus `_write_seed_beef_metadata`). -/
def legitimationHeader (publicKey symmetricKey : ByteArray) : ByteArray :=
  deadbeef ++ natLe 4 (0x40 + 96) ++ natLe 4 1 ++ natLe 4 2 ++ natLe 5 0 ++ ByteArray.mk #[0x04] ++
    natLe 6 0 ++ natLe 8 (keyId publicKey).toNat ++ natLe 4 KeyFamily.plcsim.publicKeyFlags.toNat ++
    natLe 4 0 ++ natLe 8 (keyId symmetricKey).toNat ++ natLe 4 KeyFamily.plcsim.symmetricKeyFlags.toNat ++
    natLe 4 0 ++ natLe 4 96

/-- The 284-byte answer to a legitimation challenge (s7commplus
    `solve_legitimate_challenge_plcsim`): the header, the seed, then under `Gcm24` sixteen zero
    bytes, the SHA-1 of the password and the 20-byte challenge, in fragments, and the tag. -/
def plcsimLegitimation (publicKey sessionKey : ByteArray) (password : String) (challenge iv : ByteArray)
    (scalar : Nat) : Option ByteArray := do
  if challenge.size < 20 ∨ iv.size ≠ 16 then none
  let symmetricKey := deriveLegitimationChallengeKey sessionKey
  let challengeKey := deriveChallengeEncryptionKey symmetricKey
  let seed ← encryptSeed publicKey challengeKey scalar
  let plain := ByteArray.mk (Array.replicate 16 0) ++ Sha1.hash password.toUTF8 ++ challenge.extract 0 20
  let (cipher, tag) := Gcm24.encrypt challengeKey iv plain
  pure (legitimationHeader publicKey symmetricKey ++ seed ++ fragmentHeader 0 0x40 ++ iv ++
    cipher.extract 0 48 ++ fragmentHeader 1 0x18 ++ cipher.extract 48 56 ++ tag ++ fragmentHeader 2 0)

/-! ## The ServerSessionVersion echo -/

/-- The values PLCSIM needs in elements 315 to 318 of the echoed ServerSessionVersion: the
    S7-1500's (s7commplus `_PLCSIM_SERVER_SESSION_VERSION_REWRITES`, verified there against
    PLCSIM Advanced V8, which refuses the legitimation otherwise). -/
def echoRewrite (key : UInt32) : Option ByteArray :=
  if key = 315 ∨ key = 316 then some (ByteArray.mk #[0x84, 0x00])
  else if key = 317 ∨ key = 318 then some (ByteArray.mk #[0x84, 0x81, 0x82, 0x40])
  else none

/-- The elements of a struct value, at their boundaries (s7commplus `iter_struct_elements`):
    the key and the start and end of each value. The walk stops at the terminator, at a
    value it cannot size (only scalar UDInts and length-prefixed WSTRINGs, BLOBs and
    S7STRINGs are sized), or at damage. -/
def structElements (raw : ByteArray) : List (UInt32 × Nat × Nat) :=
  if raw.size < 2 ∨ raw.get! 1 ≠ 0x17 then [] else go raw.size 6
where
  go : Nat → Nat → List (UInt32 × Nat × Nat)
    | 0, _ => []
    | fuel + 1, offset =>
      if offset ≥ raw.size then [] else
      match Vlq.decodeUInt32 { data := raw, offset } with
      | .error _ => []
      | .ok (key, c) =>
        if key = 0 then [] else
        let pos := c.offset
        if pos + 2 > raw.size then [] else
        let flags := raw.get! pos
        let datatype := raw.get! (pos + 1)
        let start := pos + 2
        if flags &&& 0x10 = 0 ∧ datatype = DataType.udint then
          match Vlq.decodeUInt32 { data := raw, offset := start } with
          | .error _ => []
          | .ok (_, v) => (key, start, v.offset) :: go fuel v.offset
        else if flags &&& 0x10 = 0 ∧ (datatype = DataType.wstring ∨ datatype = DataType.blob ∨ datatype = 0x19) then
          match Vlq.decodeUInt32 { data := raw, offset := start } with
          | .error _ => []
          | .ok (length, v) =>
            let stop := v.offset + length.toNat
            if stop > raw.size then [] else (key, start, stop) :: go fuel stop
        else []

/-- The ServerSessionVersion a PLCSIM session echoes in its setup: the values of elements
    315 to 318 replaced, every other byte kept (s7commplus `_patch_plcsim_server_session_version`). -/
def patchServerSessionVersion (raw : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut cursor := 0
  for (key, start, stop) in structElements raw do
    match echoRewrite key with
    | some replacement =>
      out := out ++ raw.extract cursor start ++ replacement
      cursor := stop
    | none => pure ()
  return out ++ raw.extract cursor raw.size

/-! ## Properties -/

theorem natBe_size (count value : Nat) : (natBe count value).size = count := by
  simp [natBe, List.size_toByteArray]

theorem natLe_size' (count value : Nat) : (natLe count value).size = count := by
  simp [natLe, List.size_toByteArray]

theorem metadata_size (publicKey key1 : ByteArray) : (metadata publicKey key1).size = 48 := by
  simp [metadata, natLe_size']

theorem legitimationHeader_size (publicKey symmetricKey : ByteArray) :
    (legitimationHeader publicKey symmetricKey).size = 64 := by
  simp [legitimationHeader, deadbeef, natLe_size']
  rfl

theorem fragmentHeader_size (index length : Nat) : (fragmentHeader index length).size = 12 := by
  simp [fragmentHeader, deadbeef, natLe_size']

/-- The base point is on the curve. -/
theorem generator_onCurve : P256.onCurve P256.gx P256.gy = true := by decide +kernel

/-- GCM's multiplication is the textbook one: a constant check on the reduction. -/
theorem timesX_one : Ghash.timesX 1 = Ghash.reduction := by decide +kernel

/-- Only elements 315 to 318 are rewritten. -/
theorem echoRewrite_keys {key : UInt32} {replacement : ByteArray} (h : echoRewrite key = some replacement) :
    key = 315 ∨ key = 316 ∨ key = 317 ∨ key = 318 := by
  unfold echoRewrite at h
  split at h
  · rename_i hk; rcases hk with hk | hk <;> simp [hk]
  · split at h
    · rename_i hk; rcases hk with hk | hk <;> simp [hk]
    · cases h

/-- A value without elements the walk can size is echoed unchanged. -/
theorem patchServerSessionVersion_noElements {raw : ByteArray} (h : structElements raw = []) :
    patchServerSessionVersion raw = raw := by
  simp [patchServerSessionVersion, h, Id.run]
  rfl

/-- The blob's session key is the one derived from key1 and the challenge (PLCSIM derives
    it from key1, where the controller families derive it from key2), and the blob is the
    metadata, a seed, the IV, a ciphertext and a tag. -/
theorem plcsimBlob_spec {publicKey challenge key1 key2 iv : ByteArray} {scalar : Nat} {blob sessionKey : ByteArray}
    (h : plcsimBlob publicKey challenge key1 key2 iv scalar = some (blob, sessionKey)) :
    sessionKey = deriveSessionKey key1 challenge ∧
      ∃ seed cipher tag, blob = metadata publicKey key1 ++ seed ++ iv ++ cipher ++ tag := by
  unfold plcsimBlob at h
  split at h
  · cases h
  · simp only [bind, Option.bind] at h
    split at h
    · cases h
    · rename_i seed _
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, seed, _, _, h.1.symm⟩

/-- The legitimation answer starts with the 64-byte header for the key derived from the
    session key, then the seed. -/
theorem plcsimLegitimation_spec {publicKey sessionKey : ByteArray} {password : String} {challenge iv : ByteArray}
    {scalar : Nat} {answer : ByteArray}
    (h : plcsimLegitimation publicKey sessionKey password challenge iv scalar = some answer) :
    ∃ seed rest, answer = legitimationHeader publicKey (deriveLegitimationChallengeKey sessionKey) ++ seed ++ rest := by
  unfold plcsimLegitimation at h
  split at h
  · cases h
  · simp only [bind, Option.bind] at h
    split at h
    · cases h
    · rename_i seed _
      simp only [pure, Option.some.injEq] at h
      subst h
      refine ⟨seed, ?rest, ?eq⟩
      case eq =>
        simp only [ByteArray.append_assoc]
        rfl

end LeanS7CommPlus.Plcsim
