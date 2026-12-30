import LeanS7CommPlus.BlockInterface
import LeanS7CommPlus.Comments
import LeanS7CommPlus.IntText

/-!
# Tags, block interfaces and data blocks from one EXPLORE reply

The first S7-1200 firmware that answered EXPLORE is read without type information: an
input, output or memory area answers with an `<IdentContainer>` document (`IntfDescTag`
dictionary) whose tags carry their address, a block with its interface document, and the
program with a `PlcContentInfo` document that lists its blocks. s7commplus reads them with
`tags_from_explore` and `datablocks_from_explore` (s7commplus/tag_browser.py) and
`BlockInterface.from_explore` (s7commplus/block_interface.py); `areaTags`, `dataBlocks` and
`interfaceFromExplore` do the same.

Two things are refused here that Python lets through. A stream cut short gives Python the part
that was decoded (`Inflate` says why that is no document). A number written with characters
outside ASCII may be a number to Python's `int()`.

The preset dictionaries (LGPL-3.0) are passed in at run time, never compiled in.
-/

namespace LeanS7CommPlus.ExploreTags

open Inflate BlockInterface

/-! ## The stream to read -/

/-- The first preset-dictionary stream of the most preferred kind (`find_preset_stream`). -/
def firstStream (data : ByteArray) (kinds : List String) : Option (Nat × Comments.PresetIdentity) :=
  let headers := Comments.presetHeaders data
  kinds.findSome? fun kind => headers.find? (·.2.kind == kind)

/-- The document of a preset-dictionary stream (`decompress_blob` at its offset). -/
def streamText (dictionaries : List ByteArray) (data : ByteArray) (offset : Nat)
    (preset : Comments.PresetIdentity) : Except String String :=
  match dictionaries.find? (adler32 · == preset.adler) with
  | none => .error s!"unknown preset dictionary {preset.adler}"
  | some dictionary =>
    match inflate dictionary (data.extract (offset + 6) data.size) with
    | .done output _ =>
      match String.fromUTF8? output with
      | some text => .ok text
      | none => .error "the document is not UTF-8"
    | .truncated => .error "the stream is cut short"
    | .invalid _ => .error "the stream does not decompress"

/-- The kinds of a block interface, most preferred first. -/
def interfaceKinds : List String := ["DebugInfo IntfDesc", "IntfDesc"]

/-- `BlockInterface.from_explore`: the interface in a block's EXPLORE reply, empty without one. -/
def interfaceFromExplore (dictionaries : List ByteArray) (data : ByteArray) (limits : Limits := {}) :
    Except String Interface :=
  match firstStream data interfaceKinds with
  | none => .ok { members := [], source := none, kind := none, references := [] }
  | some (offset, preset) => do fromXml (← streamText dictionaries data offset preset) limits

/-! ## Tags of a process area -/

/-- A tag with its address (`Tag` in s7commplus/tag_browser.py). -/
structure AreaTag where
  name : String
  dataType : String
  address : String
  lid : Int
  byteOffset : Int
  bitOffset : Option Int
  deriving BEq, Repr, DecidableEq

def rangeLetter (range : String) : Char :=
  if range == "Input" then 'I' else if range == "Output" then 'Q' else if range == "Memory" then 'M' else '?'

def widthSuffix (width : String) : List Char :=
  if width == "Byte" then ['B'] else if width == "Word" then ['W'] else if width == "DWord" then ['D']
  else if width == "LWord" then ['L'] else []

/-- An address as TIA Portal writes it: `%I0.0`, `%MW102` (`_address`). -/
def addressText (range width : String) (byte : Int) (bit : Option Int) : String :=
  if width == "Bit" then
    String.ofList (['%', rangeLetter range] ++ (toString byte).toList ++ ['.'] ++ (toString (bit.getD 0)).toList)
  else String.ofList (['%', rangeLetter range] ++ widthSuffix width ++ (toString byte).toList)

/-- `int()` of an attribute, or the error Python raises. -/
def number (e : Xml.Element) (key : String) : Except String Int :=
  match pyInt ((e.attr key).getD "0") with
  | some n => .ok n
  | none => .error s!"{key} is not a number"

/-- `ident.find("./Access/SimpleAccess")`. -/
def simpleAccess (ident : Xml.Element) : Option Xml.Element :=
  ((ident.children.filter (·.tag == "Access")).flatMap fun a =>
    a.children.filter (·.tag == "SimpleAccess")).head?

/-- One `<Ident>` with a direct address. -/
def areaTag (ident access : Xml.Element) : Except String AreaTag := do
  let byte ← number access "ByteNumber"
  let bit ← match access.attr "BitNumber" with
    | none => pure none
    | some _ => some <$> number access "BitNumber"
  let lid ← number ident "LID"
  pure {
    name := (ident.attr "Name").getD ""
    dataType := ((ident.children.find? (·.tag == "SimpleType")).bind (·.text)).getD ""
    address := addressText ((access.attr "Range").getD "") ((access.attr "Width").getD "") byte bit
    lid, byteOffset := byte, bitOffset := bit }

/-- The `<Ident>` children that carry a direct address, with it. -/
def addressed (root : Xml.Element) : List (Xml.Element × Xml.Element) :=
  (root.children.filter (·.tag == "Ident")).filterMap fun ident => (simpleAccess ident).map (ident, ·)

/-- `parse_ident_container`. -/
def identTags (text : String) : Except String (List AreaTag) := do
  (addressed (← Xml.document text)).mapM fun (ident, access) => areaTag ident access

/-- `tags_from_explore`: the tags in an input, output or memory area's EXPLORE reply. -/
def areaTags (dictionaries : List ByteArray) (data : ByteArray) : Except String (List AreaTag) :=
  match firstStream data ["IntfDescTag"] with
  | none => .ok []
  | some (offset, preset) => do identTags (← streamText dictionaries data offset preset)

/-! ## The list of data blocks -/

/-- A data block of the program's content list (`DataBlock` in s7commplus/tag_browser.py). -/
structure ListedBlock where
  name : String
  number : Int
  rid : Int
  deriving BEq, Repr, DecidableEq

/-- Whether a zlib header without a preset dictionary starts at `offset`. -/
def standardHeader (data : ByteArray) (offset : Nat) : Bool :=
  data.get! offset == 0x78 && data.get! (offset + 1) &&& 0x20 == 0 &&
    ((data.get! offset).toNat * 256 + (data.get! (offset + 1)).toNat) % 31 == 0

/-- `_find_zlib_stream`: the first standard zlib header. -/
def standardStream (data : ByteArray) : Option Nat :=
  (List.range (data.size - 1)).find? (standardHeader data)

/-- The number in an attribute (`0` without it): `none` where `int()` raises. A number with a
    character outside ASCII is refused. -/
def listedNumber (e : Xml.Element) (key : String) : Except String (Option Int) :=
  let text := (e.attr key).getD "0"
  if text.toList.any (·.toNat ≥ 0x80) then .error s!"{key} is not written in ASCII" else .ok (pyInt text)

/-- The data block an `<Entity Id="Block">` lists, if it lists one. -/
def listedBlock (entity : Xml.Element) : Except String (Option ListedBlock) :=
  match entity.children.find? (·.tag == "Header") with
  | none => .ok none
  | some header =>
    if header.attr "Type" != some "DB" then .ok none else do
      let number ← listedNumber header "Number"
      let rid ← listedNumber entity "Rid"
      match number, rid with
      | some number, some rid => pure (some { name := (header.attr "Name").getD "", number, rid })
      | _, _ => pure none

/-- The entities of the content list that are blocks, in document order. -/
def blockEntities (root : Xml.Element) : List Xml.Element :=
  (Xml.Element.descendantsList root.children).filter fun e => e.tag == "Entity" && e.attr "Id" == some "Block"

/-- The data blocks of a `PlcContentInfo` document. -/
def contentBlocks (text : String) : Except String (List ListedBlock) := do
  let listed ← (blockEntities (← Xml.document text)).mapM listedBlock
  pure (listed.filterMap id)

/-- `datablocks_from_explore`: the data blocks the program's EXPLORE reply lists. -/
def dataBlocks (data : ByteArray) : Except String (List ListedBlock) :=
  match standardStream data with
  | none => .ok []
  | some offset =>
    match inflate ByteArray.empty (data.extract (offset + 2) data.size) with
    | .invalid _ => .ok []
    | .truncated => .error "the block list is cut short"
    | .done output _ =>
      match String.fromUTF8? output with
      | some text => contentBlocks text
      | none => .error "the block list is not UTF-8"

/-! ## Properties: the stream -/

/-- The chosen stream is a known preset-dictionary header of a kind asked for. -/
theorem firstStream_header {data : ByteArray} {kinds : List String} {offset : Nat}
    {preset : Comments.PresetIdentity} (h : firstStream data kinds = some (offset, preset)) :
    presetHeader data offset = some preset.adler ∧ preset ∈ Comments.presetIdentities ∧ preset.kind ∈ kinds := by
  obtain ⟨kind, hk, hf⟩ := List.exists_of_findSome?_eq_some h
  have hm := Comments.presetHeaders_header data offset preset (List.mem_of_find?_eq_some hf)
  have he := List.find?_some hf
  simp only [beq_iff_eq] at he
  exact ⟨hm.1, hm.2, he ▸ hk⟩

/-- No stream is chosen only when the reply has none of any kind asked for. -/
theorem firstStream_none {data : ByteArray} {kinds : List String} (h : firstStream data kinds = none) :
    ∀ header ∈ Comments.presetHeaders data, header.2.kind ∉ kinds := by
  intro header hh hk
  simp only [firstStream, List.findSome?_eq_none_iff] at h
  have := List.find?_eq_none.mp (h _ hk) header hh
  simp at this

/-- The standard interface is read only when the reply has no optimized one. -/
theorem firstStream_preferred {data : ByteArray} {kind : String} {rest : List String} {offset : Nat}
    {preset : Comments.PresetIdentity} (h : firstStream data (kind :: rest) = some (offset, preset))
    (hk : preset.kind ≠ kind) : ∀ header ∈ Comments.presetHeaders data, header.2.kind ≠ kind := by
  intro header hh he
  simp only [firstStream, List.findSome?_cons] at h
  split at h
  · rename_i hf
    have := List.find?_some hf
    simp only [Option.some.injEq] at h
    subst h
    exact hk (by simpa using this)
  · rename_i hf
    have := List.find?_eq_none.mp hf header hh
    simp [he] at this

/-- The block list is read at the first standard zlib header of the reply. -/
theorem standardStream_first {data : ByteArray} {offset : Nat} (h : standardStream data = some offset) :
    offset + 1 < data.size ∧ standardHeader data offset = true ∧
      ∀ earlier < offset, standardHeader data earlier = false := by
  simp only [standardStream, List.find?_range_eq_some] at h
  obtain ⟨hs, hm, he⟩ := h
  refine ⟨by simp only [List.mem_range] at hm; omega, hs, fun e hl => by simpa using he e hl⟩

/-! ## Properties: addresses -/

/-- An address read back: the area's letter, the width's letter if any, the byte and the bit. -/
def addressParts (text : String) : Option (Char × Option Char × Int × Option Int) :=
  match text.toList with
  | '%' :: letter :: rest =>
    let (width, rest) := match rest with
      | c :: tail => if c == 'B' || c == 'W' || c == 'D' || c == 'L' then (some c, tail) else (none, rest)
      | [] => (none, [])
    match rest.splitOn '.' with
    | [byte] => (parseIntChars byte).map fun b => (letter, width, b, none)
    | [byte, bit] => do pure (letter, width, ← parseIntChars byte, some (← parseIntChars bit))
    | _ => none
  | _ => none

theorem toString_int_cons (i : Int) : ∃ c rest, (toString i).toList = c :: rest ∧ (c = '-' ∨ c.isDigit = true) := by
  cases h : (toString i).toList with
  | nil => have := parseIntChars_toString i; rw [h] at this; simp [parseIntChars, parseNatChars, decimalChars] at this
  | cons c rest => exact ⟨c, rest, rfl, mem_toString_int (i := i) (by rw [h]; simp)⟩

theorem not_width {c : Char} (h : c = '-' ∨ c.isDigit = true) :
    (c == 'B' || c == 'W' || c == 'D' || c == 'L') = false := by
  rcases h with rfl | h
  · decide
  · rw [Bool.eq_false_iff]
    intro e
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with ((rfl | rfl) | rfl) | rfl <;> exact absurd h (by decide)

/-- A bit's address says its area, byte and bit. -/
theorem addressParts_bit (range : String) (byte : Int) (bit : Option Int) :
    addressParts (addressText range "Bit" byte bit) =
      some (rangeLetter range, none, byte, some (bit.getD 0)) := by
  obtain ⟨c, rest, hc, hd⟩ := toString_int_cons byte
  have hsplit : ((toString byte).toList ++ '.' :: (toString (bit.getD 0)).toList).splitOn '.' =
      [(toString byte).toList, (toString (bit.getD 0)).toList] := by
    have := List.splitOn_intercalate (ls := [(toString byte).toList, (toString (bit.getD 0)).toList]) '.'
      (by intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact not_mem_toString_int (by decide) (by decide)) (by simp)
    simpa using this
  rw [hc] at hsplit
  simp only [addressText, beq_self_eq_true, ↓reduceIte, addressParts, String.toList_ofList,
    List.cons_append, List.nil_append, List.append_assoc, hc, not_width hd, Bool.false_eq_true]
  rw [List.cons_append] at hsplit
  simp only [hsplit, ← hc, parseIntChars_toString]
  rfl

/-- The address of a byte, word, double word or long word says its area, width and byte. -/
theorem addressParts_wide (range width : String) (byte : Int) (bit : Option Int)
    (h : width ∈ ["Byte", "Word", "DWord", "LWord"]) :
    addressParts (addressText range width byte bit) =
      some (rangeLetter range, (widthSuffix width).head?, byte, none) := by
  have hsplit : (toString byte).toList.splitOn '.' = [(toString byte).toList] := by
    have := List.splitOn_intercalate (ls := [(toString byte).toList]) '.'
      (by intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl; exact not_mem_toString_int (by decide) (by decide)) (by simp)
    simpa using this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rw [Int.toString_eq_repr] at hsplit
  have hp := parseIntChars_toString byte
  rw [Int.toString_eq_repr] at hp
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [addressText, addressParts, widthSuffix, String.toList_ofList, hsplit, hp]

/-! ## Properties: what is listed -/

/-- Every tag listed is an `<Ident>` with a direct address, and each such one is listed, in order. -/
theorem identTags_spec {text : String} {tags : List AreaTag} (h : identTags text = .ok tags) :
    ∃ root, Xml.document text = .ok root ∧
      (addressed root).map (fun source => areaTag source.1 source.2) = tags.map Except.ok := by
  unfold identTags at h
  cases hr : Xml.document text with
  | error e => simp [hr, bind, Except.bind] at h
  | ok root =>
    refine ⟨root, rfl, ?_⟩
    simp only [hr, bind, Except.bind] at h
    generalize addressed root = sources at h
    induction sources generalizing tags with
    | nil => simp [pure, Except.pure] at h; subst h; rfl
    | cons s rest ih =>
      simp only [List.mapM_cons, bind, Except.bind] at h
      cases ht : areaTag s.1 s.2 with
      | error e => simp [ht] at h
      | ok tag =>
        simp only [ht] at h
        cases hrest : rest.mapM (fun (x : Xml.Element × Xml.Element) => areaTag x.1 x.2) with
        | error e => simp [hrest] at h
        | ok more =>
          simp only [hrest, pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp only [List.map_cons, ht, ih hrest]

/-- The address, byte and bit of a listed tag are those its `<SimpleAccess>` gives. -/
theorem areaTag_address {ident access : Xml.Element} {tag : AreaTag} (h : areaTag ident access = .ok tag) :
    tag.address = addressText ((access.attr "Range").getD "") ((access.attr "Width").getD "")
      tag.byteOffset tag.bitOffset := by
  unfold areaTag at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; rfl)

/-- Every data block listed is a block entity of the document with a `DB` header. -/
theorem listedBlock_db {entity : Xml.Element} {block : ListedBlock}
    (h : listedBlock entity = .ok (some block)) :
    ∃ header ∈ entity.children, header.tag = "Header" ∧ header.attr "Type" = some "DB" ∧
      block.name = (header.attr "Name").getD "" := by
  unfold listedBlock at h
  split at h
  · simp at h
  · rename_i header hf
    split at h
    · simp at h
    · rename_i ht
      refine ⟨header, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, by simpa using ht, ?_⟩
      simp only [bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; rfl)
        | simp at h

theorem contentBlocks_mem {text : String} {blocks : List ListedBlock} (h : contentBlocks text = .ok blocks) :
    ∃ root, Xml.document text = .ok root ∧
      ∀ block, block ∈ blocks ↔ ∃ entity ∈ blockEntities root, listedBlock entity = .ok (some block) := by
  unfold contentBlocks at h
  cases hr : Xml.document text with
  | error e => simp [hr, bind, Except.bind] at h
  | ok root =>
    refine ⟨root, rfl, ?_⟩
    simp only [hr, bind, Except.bind] at h
    generalize blockEntities root = entities at h
    induction entities generalizing blocks with
    | nil => simp [pure, Except.pure] at h; subst h; simp
    | cons e rest ih =>
      simp only [List.mapM_cons, bind, Except.bind] at h
      cases he : listedBlock e with
      | error m => simp [he] at h
      | ok listed =>
        cases hrest : rest.mapM listedBlock with
        | error m => simp [he, hrest] at h
        | ok more =>
          simp only [he, hrest, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have := ih (blocks := more.filterMap id) (by simp [hrest, pure, Except.pure])
          intro block
          cases listed with
          | none => simp [he, this]
          | some b => simp [he, this, eq_comm]

/-- A reply without a stream of the kind has no tags, and without a zlib header no blocks. -/
theorem areaTags_none (dictionaries : List ByteArray) (data : ByteArray)
    (h : firstStream data ["IntfDescTag"] = none) : areaTags dictionaries data = .ok [] := by
  simp [areaTags, h]

theorem dataBlocks_none (data : ByteArray) (h : standardStream data = none) : dataBlocks data = .ok [] := by
  simp [dataBlocks, h]

end LeanS7CommPlus.ExploreTags
