import LeanS7.Binary

/-!
# DEFLATE decompression with a preset dictionary

S7-1200 and S7-1500 controllers compress XML documents (comments, interface descriptions,
the IdentES document) as zlib streams against Siemens preset dictionaries. s7commplus reads
them with `zlib.decompressobj(wbits=-15, zdict=...)` after the 6-byte zlib header
(`decompress_blob`, s7commplus/blob_decompressor.py). `inflate` is a total RFC 1951
decoder in the style of Mark Adler's `puff.c`, with zlib's acceptance rules where they
differ:

- a Huffman code may be incomplete only when it is a single code of length 1, or empty;
  an over-subscribed code is refused (zlib `inflate_table`);
- a literal/length or distance symbol of an incomplete code that has no code is refused
  after the bits zlib reads for it; an empty code-length code reads every symbol as a
  zero length, one bit each, as zlib's table does;
- the literal/length code must give symbol 256 (end of block) a length; more than 286
  literal/length or 30 distance codes are refused; symbols 286, 287, 30 and 31 are refused;
- a distance may reach into the dictionary but not before it.

`inflate` returns the output when the final block ends (`InflateResult.done`, bytes after
it are not read), or `truncated` when the input ends first: `decompressobj` then returns
what it decoded so far without an error. The dictionary is a parameter: the Siemens
dictionaries are LGPL-3.0 and are loaded at runtime, never compiled in.

`zlibPreset` reads the zlib header (CMF `0x78`, a FLG with FDICT whose two bytes are a
multiple of 31, and the dictionary's Adler-32) and picks the dictionary by its `adler32`.
-/

namespace LeanS7CommPlus.Inflate

/-- A little-endian bit reader over a byte array, at a bit position. -/
structure Bits where
  data : ByteArray
  pos : Nat := 0

inductive Error where
  | truncated
  | invalid (message : String)
  deriving Repr, BEq

def Bits.bit (b : Bits) : Except Error (Nat × Bits) :=
  if b.pos / 8 < b.data.size then
    .ok ((b.data.get! (b.pos / 8)).toNat >>> (b.pos % 8) % 2, { b with pos := b.pos + 1 })
  else .error .truncated

/-- `n` bits, least significant first. -/
def Bits.read (b : Bits) : Nat → Except Error (Nat × Bits)
  | 0 => .ok (0, b)
  | n + 1 => do
    let (low, b) ← b.bit
    let (high, b) ← b.read n
    pure (low + 2 * high, b)

/-- A canonical Huffman code: the number of codes of each length 0 to 15 and the
    symbols in code order. -/
structure Huffman where
  counts : Array Nat
  symbols : Array Nat

/-- The code of the given lengths, or `none` when it is over-subscribed, or incomplete
    and not allowed to be (zlib `inflate_table`: only an empty code or a single code of
    length 1 may be incomplete, and a code-length code only when empty). -/
def Huffman.build (lengths : Array Nat) (codeLengths : Bool) : Option Huffman := do
  let counts := lengths.foldl (fun c l => if l < 16 then c.modify l (· + 1) else c) (Array.replicate 16 (0 : Nat))
  let maxLen := (List.range 16).foldl (fun m l => if l > 0 && counts[l]! > 0 then l else m) 0
  let (left, over) := (List.range 15).foldl (fun ((left : Int), over) i =>
    let left := 2 * left - (counts[i + 1]! : Int)
    (left, over || left < 0)) ((1 : Int), false)
  if over then none
  if maxLen > 0 && left > 0 && (codeLengths || maxLen != 1) then none
  let symbols := (List.range 16).foldl (fun acc len =>
    if len = 0 then acc
    else acc ++ ((List.range lengths.size).filter (fun s => lengths[s]! = len)).toArray) #[]
  pure { counts := counts.set! 0 0, symbols }

/-- Decode one symbol (`puff.c`'s `decode`). Fails as soon as no longer code is left,
    which is where zlib's table marks an unused code. -/
def Huffman.decode (h : Huffman) (b : Bits) : Except Error (Nat × Bits) :=
  go 15 1 0 0 0 b
where
  go : Nat → Nat → Nat → Nat → Nat → Bits → Except Error (Nat × Bits)
    | 0, _, _, _, _, _ => .error (.invalid "invalid code")
    | fuel + 1, len, code, first, index, b => do
      let (bit, b) ← b.bit
      let code := code ||| bit
      let count := h.counts[len]!
      if code < first + count then
        pure (h.symbols[index + (code - first)]!, b)
      else
        let longer := (List.range 16).foldl (fun s l => if l > len then s + h.counts[l]! else s) 0
        if longer = 0 then .error (.invalid "invalid code")
        else go fuel (len + 1) (code <<< 1) ((first + count) <<< 1) (index + count) b

def lengthBase : Array Nat :=
  #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]
def lengthExtra : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
def distBase : Array Nat :=
  #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
def distExtra : Array Nat :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- The output so far, after the dictionary: distances may reach into the dictionary. -/
structure Window where
  history : ByteArray
  start : Nat

/-- Copy `length` bytes from `distance` back, one at a time (they may overlap). -/
def Window.copy (w : Window) (distance length : Nat) : Window :=
  (List.range length).foldl (fun w _ =>
    { w with history := w.history.push (w.history.get! (w.history.size - distance)) }) w

/-- One symbol of a Huffman block: a literal or a back-reference with the window after it,
    or `none` at the end of the block. -/
def symbol (lit dist : Huffman) (b : Bits) (w : Window) : Except Error (Bits × Window × Bool) := do
  let (sym, b) ← lit.decode b
  if sym < 256 then return (b, { w with history := w.history.push (UInt8.ofNat sym) }, true)
  if sym = 256 then return (b, w, false)
  let i := sym - 257
  if i ≥ 29 then throw (.invalid "invalid literal/length code")
  let (extra, b) ← b.read lengthExtra[i]!
  let length := lengthBase[i]! + extra
  let (dsym, b) ← dist.decode b
  if dsym ≥ 30 then throw (.invalid "invalid distance code")
  let (dextra, b) ← b.read distExtra[dsym]!
  let distance := distBase[dsym]! + dextra
  if distance > w.history.size then throw (.invalid "invalid distance too far back")
  return (b, w.copy distance length, true)

/-- Decode the symbols of one Huffman block until end of block. `fuel` bounds the
    symbols; every symbol takes at least one bit. -/
def codes (lit dist : Huffman) : Nat → Bits → Window → Except Error (Bits × Window)
  | 0, _, _ => .error .truncated
  | fuel + 1, b, w => do
    match ← symbol lit dist b w with
    | (b', w', false) => pure (b', w')
    | (b', w', true) => codes lit dist fuel b' w'

def fixedLit : Huffman :=
  (Huffman.build ((Array.replicate 144 8) ++ (Array.replicate 112 9) ++ (Array.replicate 24 7) ++
    (Array.replicate 8 8)) false).getD { counts := #[], symbols := #[] }

def fixedDist : Huffman :=
  (Huffman.build (Array.replicate 32 5) false).getD { counts := #[], symbols := #[] }

/-- The order code-length code lengths are sent in. -/
def codeLengthOrder : Array Nat := #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Read `count` code lengths with the code-length code (symbols 16, 17 and 18 repeat). -/
def readLengths (clen : Option Huffman) (count : Nat) : Nat → Bits → Array Nat → Except Error (Array Nat × Bits)
  | 0, b, acc => if acc.size ≥ count then .ok (acc, b) else .error .truncated
  | fuel + 1, b, acc =>
    if acc.size ≥ count then .ok (acc, b)
    else do
      let (sym, b) ← match clen with
        | some h => h.decode b
        | none => do let (_, b) ← b.bit; pure (0, b)
      if sym < 16 then readLengths clen count fuel b (acc.push sym)
      else
        let (value, repeatBits, repeatBase) :=
          if sym = 16 then (acc.back?.getD 0, 2, 3) else if sym = 17 then (0, 3, 3) else (0, 7, 11)
        if sym = 16 && acc.isEmpty then throw (.invalid "invalid bit length repeat")
        let (extra, b) ← b.read repeatBits
        let n := repeatBase + extra
        if acc.size + n > count then throw (.invalid "invalid bit length repeat")
        readLengths clen count fuel b (acc ++ Array.replicate n value)

/-- The literal/length and distance codes of a dynamic block. -/
def dynamicCodes (b : Bits) : Except Error (Huffman × Huffman × Bits) := do
  let (nlen, b) ← b.read 5
  let (ndist, b) ← b.read 5
  let (ncode, b) ← b.read 4
  let nlen := nlen + 257
  let ndist := ndist + 1
  let ncode := ncode + 4
  if nlen > 286 || ndist > 30 then throw (.invalid "too many length or distance symbols")
  let (clens, b) ← (List.range ncode).foldlM (fun (acc, b) i => do
    let (l, b) ← b.read 3
    pure (acc.set! codeLengthOrder[i]! l, b)) (Array.replicate 19 0, b)
  let clen ← if clens.all (· = 0) then pure none
    else match Huffman.build clens true with
      | some h => pure (some h)
      | none => throw (.invalid "invalid code lengths set")
  let (lengths, b) ← readLengths clen (nlen + ndist) (nlen + ndist) b #[]
  if lengths[256]! = 0 then throw (.invalid "invalid code -- missing end-of-block")
  let some lit := Huffman.build (lengths.extract 0 nlen) false
    | throw (.invalid "invalid literal/lengths set")
  let some dist := Huffman.build (lengths.extract nlen (nlen + ndist)) false
    | throw (.invalid "invalid distances set")
  pure (lit, dist, b)

/-- A stored block: LEN and its complement after the byte boundary, then LEN bytes. -/
def stored (b : Bits) (w : Window) : Except Error (Bits × Window) := do
  let byte := (b.pos + 7) / 8
  if byte + 4 > b.data.size then throw .truncated
  let len := (b.data.get! byte).toNat + 256 * (b.data.get! (byte + 1)).toNat
  let nlen := (b.data.get! (byte + 2)).toNat + 256 * (b.data.get! (byte + 3)).toNat
  if len + nlen != 0xFFFF then throw (.invalid "invalid stored block lengths")
  if byte + 4 + len > b.data.size then throw .truncated
  pure ({ b with pos := 8 * (byte + 4 + len) },
    { w with history := w.history ++ b.data.extract (byte + 4) (byte + 4 + len) })

/-- One block of the given kind (BTYPE). -/
def block (kind : Nat) (b : Bits) (w : Window) : Except Error (Bits × Window) :=
  match kind with
  | 0 => stored b w
  | 1 => codes fixedLit fixedDist (8 * b.data.size + 1) b w
  | 2 => do
    let (lit, dist, b) ← dynamicCodes b
    codes lit dist (8 * b.data.size + 1) b w
  | _ => throw (.invalid "invalid block type")

/-- Decode blocks until the final one ends. `fuel` bounds the blocks; each takes bits. -/
def blocks : Nat → Bits → Window → Except Error (Bits × Window)
  | 0, _, _ => .error .truncated
  | fuel + 1, b, w => do
    let (last, b) ← b.bit
    let (kind, b) ← b.read 2
    let (b, w) ← block kind b w
    if last = 1 then pure (b, w) else blocks fuel b w

inductive InflateResult where
  /-- The final block ended: the output and the bytes the stream took. -/
  | done (output : ByteArray) (consumed : Nat)
  /-- The input ended first: the stream so far is valid. -/
  | truncated
  /-- The stream is invalid. -/
  | invalid (message : String)

/-- Inflate a raw DEFLATE stream with a preset dictionary. -/
def inflate (dictionary data : ByteArray) : InflateResult :=
  match blocks (8 * data.size + 1) { data } { history := dictionary, start := dictionary.size } with
  | .ok (b, w) => .done (w.history.extract w.start w.history.size) ((b.pos + 7) / 8)
  | .error .truncated => .truncated
  | .error (.invalid message) => .invalid message

/-! ## The zlib header and Adler-32 -/

/-- Adler-32 (RFC 1950). -/
def adler32 (data : ByteArray) : UInt32 :=
  let (a, b) := data.foldl (fun (a, b) byte =>
    let a := (a + byte.toNat) % 65521
    (a, (b + a) % 65521)) (1, 0)
  UInt32.ofNat (b * 65536 + a)

/-- Whether `data` has a preset-dictionary zlib header at `offset`, as s7commplus
    `iter_preset_headers` checks it: CMF `0x78`, FDICT set and the header a multiple of
    31; its dictionary's Adler-32. -/
def presetHeader (data : ByteArray) (offset : Nat) : Option UInt32 :=
  if offset + 6 ≤ data.size && data.get! offset == 0x78 && data.get! (offset + 1) &&& 0x20 != 0 &&
      ((data.get! offset).toNat * 256 + (data.get! (offset + 1)).toNat) % 31 == 0 then
    some (UInt32.ofNat ((data.get! (offset + 2)).toNat <<< 24 ||| (data.get! (offset + 3)).toNat <<< 16 |||
      (data.get! (offset + 4)).toNat <<< 8 ||| (data.get! (offset + 5)).toNat))
  else none

/-- Inflate the preset-dictionary zlib stream at `offset` with the dictionary whose
    Adler-32 its header names (s7commplus `decompress_blob`), or `none` without a header
    or a known dictionary. -/
def zlibPreset (dictionaries : List ByteArray) (data : ByteArray) (offset : Nat) : Option InflateResult := do
  let id ← presetHeader data offset
  let dictionary ← dictionaries.find? (adler32 · == id)
  pure (inflate dictionary (data.extract (offset + 6) data.size))

/-! ## Streams without an end

The program structure (`ProgramStructure`) is a zlib stream without a preset dictionary that
ends after a block that is not the final one, without the checksum. -/

/-- The flag of the final block and the kind of a block. -/
def blockHeader (b : Bits) : Except Error (Nat × Nat × Bits) := do
  let (last, b) ← b.bit
  let (kind, b) ← b.read 2
  pure (last, kind, b)

/-- Decode blocks until the final one ends, or the input does between two blocks; the
    position after the final block, if there was one. -/
def completedBlocks : Nat → Bits → Window → Except Error (Window × Option Bits)
  | 0, _, _ => .error .truncated
  | fuel + 1, b, w =>
    match blockHeader b with
    | .error .truncated => .ok (w, none)
    | .error e => .error e
    | .ok (last, kind, b) => do
      let (b, w) ← block kind b w
      if last = 1 then pure (w, some b) else completedBlocks fuel b w

/-- Inflate a zlib stream without a preset dictionary that may lack its final block and
    checksum. Unlike `zlib.decompressobj`, which returns what it has, a stream that ends
    within a block is an error. -/
def zlibStream (data : ByteArray) : Except String ByteArray :=
  if data.size < 2 then .error "no zlib header"
  else
    let cmf := (data.get! 0).toNat
    let flags := (data.get! 1).toNat
    if cmf % 16 ≠ 8 ∨ 7 < cmf / 16 ∨ flags / 32 % 2 = 1 ∨ (cmf * 256 + flags) % 31 ≠ 0 then .error "invalid zlib header"
    else
      match completedBlocks (8 * data.size + 1) { data := data.extract 2 data.size } { history := .empty, start := 0 } with
      | .error .truncated => .error "the stream ends within a block"
      | .error (.invalid message) => .error message
      | .ok (w, none) => .ok w.history
      | .ok (w, some b) =>
        let tail := ((data.extract 2 data.size).extract ((b.pos + 7) / 8) ((b.pos + 7) / 8 + 4)).toList
        if tail.length = 4 ∧ tail.foldl (fun n b => 256 * n + b.toNat) 0 ≠ (adler32 w.history).toNat then
          .error "the checksum is wrong"
        else .ok w.history

/-! ## Properties -/

/-- Blocks that end with a final one are decoded as `blocks` decodes them. -/
theorem completedBlocks_blocks (fuel : Nat) (b b' : Bits) (w w' : Window)
    (h : blocks fuel b w = .ok (b', w')) : completedBlocks fuel b w = .ok (w', some b') := by
  induction fuel generalizing b w with
  | zero => simp [blocks] at h
  | succ fuel ih =>
    simp only [blocks, bind, Except.bind, pure, Except.pure] at h
    simp only [completedBlocks, blockHeader, bind, Except.bind, pure, Except.pure]
    cases h₁ : b.bit with
    | error e => simp [h₁] at h
    | ok r₁ =>
      cases h₂ : r₁.2.read 2 with
      | error e => simp [h₁, h₂] at h
      | ok r₂ =>
        cases h₃ : block r₂.1 r₂.2 w with
        | error e => simp [h₁, h₂, h₃] at h
        | ok r₃ =>
          simp only [h₁, h₂, h₃] at h ⊢
          split at h
          · rename_i hlast
            simp only [Except.ok.injEq] at h
            cases h
            rw [ite_eq_left hlast]
          · rename_i hlast
            rw [ite_eq_right hlast]
            exact ih _ _ h

/-- A stored final block of fewer than 65536 bytes. -/
def storedBlock (payload : ByteArray) : ByteArray :=
  let len := payload.size
  ByteArray.mk #[0x01, UInt8.ofNat (len % 256), UInt8.ofNat (len / 256),
    UInt8.ofNat ((0xFFFF - len) % 256), UInt8.ofNat ((0xFFFF - len) / 256)] ++ payload

theorem adler32_empty : adler32 ByteArray.empty = 1 := by decide

end LeanS7CommPlus.Inflate

namespace LeanS7CommPlus.Inflate

/-- Adler-32 known answer (RFC 1950's example string from Wikipedia). -/
theorem adler32_wikipedia : adler32 (ByteArray.mk #[0x57, 0x69, 0x6b, 0x69, 0x70, 0x65, 0x64, 0x69, 0x61]) = 0x11E60398 := by
  decide +kernel

/-- A back-reference copy appends exactly `length` bytes. -/
theorem Window.copy_extends (w : Window) (distance length : Nat) :
    (w.copy distance length).start = w.start ∧
      ∃ suffix, (w.copy distance length).history = w.history ++ suffix ∧ suffix.size = length := by
  unfold Window.copy
  induction length with
  | zero => exact ⟨rfl, ByteArray.empty, by simp, rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    generalize hp : List.foldl (fun (w : Window) (_ : Nat) =>
      ({ w with history := w.history.push (w.history.get! (w.history.size - distance)) } : Window)) w
      (List.range n) = p at ih ⊢
    obtain ⟨hs, suffix, hh, hsize⟩ := ih
    refine ⟨by simpa using hs, suffix.push (p.history.get! (p.history.size - distance)), ?_, by simp [hsize]⟩
    simp only [List.foldl_cons, List.foldl_nil, hh]
    apply ByteArray.ext
    simp [ByteArray.push, ByteArray.data_append]

/-- One window extends another: the same start, and the history only grows at its end. -/
def Window.Extends (w w' : Window) : Prop :=
  w'.start = w.start ∧ ∃ suffix, w'.history = w.history ++ suffix

theorem Window.Extends.refl (w : Window) : w.Extends w := ⟨rfl, ByteArray.empty, by simp⟩

theorem Window.Extends.trans {a b c : Window} (h₁ : a.Extends b) (h₂ : b.Extends c) : a.Extends c := by
  obtain ⟨s₁, x, hx⟩ := h₁
  obtain ⟨s₂, y, hy⟩ := h₂
  exact ⟨s₂.trans s₁, x ++ y, by rw [hy, hx, ByteArray.append_assoc]⟩

theorem Window.Extends.push (w : Window) (byte : UInt8) :
    w.Extends { w with history := w.history.push byte } := by
  refine ⟨rfl, ByteArray.mk #[byte], ?_⟩
  apply ByteArray.ext
  simp [ByteArray.push, ByteArray.data_append]

theorem Window.Extends.append (w : Window) (data : ByteArray) :
    w.Extends { w with history := w.history ++ data } := ⟨rfl, data, rfl⟩

theorem symbol_extends (lit dist : Huffman) (b b' : Bits) (w w' : Window) (more : Bool)
    (h : symbol lit dist b w = .ok (b', w', more)) : w.Extends w' := by
  unfold symbol at h
  rcases hd : lit.decode b with _ | ⟨sym, b₁⟩ <;> simp only [hd, bind, Except.bind] at h
  · cases h
  by_cases h256 : sym < 256
  · simp only [h256, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact Window.Extends.push _ _
  simp only [h256, ↓reduceIte] at h
  by_cases he : sym = 256
  · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact Window.Extends.refl _
  simp only [he, ↓reduceIte] at h
  by_cases hi : sym - 257 ≥ 29
  · simp [hi, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
  simp only [hi, ↓reduceIte] at h
  rcases hr : b₁.read lengthExtra[sym - 257]! with _ | ⟨extra, b₂⟩ <;> simp only [hr] at h
  · cases h
  rcases hd2 : dist.decode b₂ with _ | ⟨dsym, b₃⟩ <;> simp only [hd2] at h
  · cases h
  by_cases hds : dsym ≥ 30
  · simp [hds, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
  simp only [hds, ↓reduceIte] at h
  rcases hr2 : b₃.read distExtra[dsym]! with _ | ⟨dextra, b₄⟩ <;> simp only [hr2] at h
  · cases h
  by_cases hfar : distBase[dsym]! + dextra > w.history.size
  · simp [hfar, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
  simp only [hfar, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  obtain ⟨hs, x, hx, -⟩ := Window.copy_extends w (distBase[dsym]! + dextra) (lengthBase[sym - 257]! + extra)
  exact ⟨hs, x, hx⟩

theorem codes_extends (lit dist : Huffman) (fuel : Nat) (b b' : Bits) (w w' : Window)
    (h : codes lit dist fuel b w = .ok (b', w')) : w.Extends w' := by
  induction fuel generalizing b w with
  | zero => simp [codes] at h
  | succ fuel ih =>
    unfold codes at h
    rcases hs : symbol lit dist b w with _ | ⟨b₁, w₁, _ | _⟩ <;> simp only [hs, bind, Except.bind] at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact symbol_extends _ _ _ _ _ _ _ hs
    · exact (symbol_extends _ _ _ _ _ _ _ hs).trans (ih _ _ h)

theorem stored_extends (b b' : Bits) (w w' : Window) (h : stored b w = .ok (b', w')) :
    w.Extends w' := by
  unfold stored at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact Window.Extends.append _ _

theorem block_extends (kind : Nat) (b b' : Bits) (w w' : Window)
    (h : block kind b w = .ok (b', w')) : w.Extends w' := by
  unfold block at h
  split at h
  · exact stored_extends _ _ _ _ h
  · exact codes_extends _ _ _ _ _ _ _ h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · exact codes_extends _ _ _ _ _ _ _ h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem blocks_extends (fuel : Nat) (b b' : Bits) (w w' : Window)
    (h : blocks fuel b w = .ok (b', w')) : w.Extends w' := by
  induction fuel generalizing b w with
  | zero => simp [blocks] at h
  | succ fuel ih =>
    unfold blocks at h
    rcases h1 : b.bit with _ | ⟨last, b₁⟩ <;> simp only [h1, bind, Except.bind] at h
    · cases h
    rcases h2 : b₁.read 2 with _ | ⟨kind, b₂⟩ <;> simp only [h2] at h
    · cases h
    rcases h3 : block kind b₂ w with _ | ⟨b₃, w₃⟩ <;> simp only [h3] at h
    · cases h
    have hw := block_extends _ _ _ _ _ h3
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hw
    · exact hw.trans (ih _ _ h)

/-- A finished stream's output is exactly what the decoder appended after the dictionary:
    the dictionary is never rewritten. -/
theorem inflate_done (dictionary data output : ByteArray) (consumed : Nat)
    (h : inflate dictionary data = .done output consumed) :
    ∃ b w, blocks (8 * data.size + 1) { data } { history := dictionary, start := dictionary.size } =
      .ok (b, w) ∧ w.history = dictionary ++ output := by
  unfold inflate at h
  split at h
  · rename_i b w hb
    simp only [InflateResult.done.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hs, x, hx⟩ := blocks_extends _ _ _ _ _ hb
    refine ⟨b, w, hb, ?_⟩
    simp only at hs hx
    rw [hx, hs, ByteArray.size_append, ByteArray.extract_append_eq_right rfl rfl]
  · cases h
  · cases h

theorem Bits.bit_pos (b b' : Bits) (bit : Nat) (h : b.bit = .ok (bit, b')) :
    b'.pos = b.pos + 1 ∧ b'.data = b.data := by
  unfold Bits.bit at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · cases h

/-- Decoding a symbol reads between 1 and 15 bits of the same data. -/
theorem Huffman.decode_advances (h : Huffman) (b b' : Bits) (sym : Nat)
    (hd : h.decode b = .ok (sym, b')) :
    b.pos < b'.pos ∧ b'.pos ≤ b.pos + 15 ∧ b'.data = b.data := by
  unfold Huffman.decode at hd
  suffices ∀ fuel len code first index (b : Bits), Huffman.decode.go h fuel len code first index b = .ok (sym, b') →
      b.pos < b'.pos ∧ b'.pos ≤ b.pos + fuel ∧ b'.data = b.data from this 15 1 0 0 0 b hd
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hg; simp [Huffman.decode.go] at hg
  | succ fuel ih =>
    intro len code first index b hg
    unfold Huffman.decode.go at hg
    rcases hb : b.bit with _ | ⟨bit, b₁⟩ <;> simp only [hb, bind, Except.bind] at hg
    · cases hg
    obtain ⟨hp, hdata⟩ := Bits.bit_pos _ _ _ hb
    split at hg
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
      obtain ⟨-, rfl⟩ := hg
      exact ⟨by omega, by omega, hdata⟩
    · split at hg
      · cases hg
      · obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ hg
        exact ⟨by omega, by omega, h3.trans hdata⟩

end LeanS7CommPlus.Inflate
