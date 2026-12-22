import LeanS7CommPlus.Client

/-!
# Tag names to LID paths

A symbolic read addresses a variable by its access area and a path of LIDs
(`ItemAddress.symbolic`). The type information (`Client.typeInformation`) gives, for each
type object, its members' LIDs, names and offset-info selectors; a data block's LID 1
holds the relation id of the type object that describes it (`Client.typeInfoId`). This
module turns a tag name such as `Motor.Speeds[3]` into the LIDs below the data block, the
way s7commplus `typeinfo.build_tree` and `build_flat_list` do:

- a member contributes its LID;
- a struct member (offset-info selectors 5, 12, 15 and 0) continues in the type object
  its offset info names;
- an array element (selectors 3, 10, 4, 11 and, for arrays of structs, 6, 13, 7, 14)
  contributes its access id: the element's position, counted from 0 with the first
  dimension fastest; rows of a multi-dimensional BOOL array start on a multiple of 8;
- an element of an array of structs contributes its access id and `1`, then continues
  in the struct's type object.

The offset-info fields read here follow s7commplus `parse_offset_info`.
-/

namespace LeanS7CommPlus

open LeanS7

/-- A little-endian signed 32-bit field of an offset info. -/
def littleEndianInt32 (data : ByteArray) (index : Nat) : Int :=
  let value := (littleEndian32 data index).toNat
  if value < 2 ^ 31 then value else value - 2 ^ 32

/-- What a member is, as its offset-info selector says. -/
inductive Shape where
  | scalar
  | struct (typeId : UInt32)
  /-- An array: each dimension's lower bound and element count, first dimension first,
      the total element count, and the element type object for an array of structs. -/
  | array (dimensions : List (Int × Nat)) (total : Nat) (elementType : Option UInt32)
  | unsupported (selector : Nat)

/-- The dimensions of a multi-dimensional array: six lower bounds from byte 20 and six
    counts from byte 44, of which the nonzero counts are in use. -/
def multiDimensions (offsetInfo : ByteArray) : List (Int × Nat) :=
  let all := (List.range 6).map fun axis =>
    (littleEndianInt32 offsetInfo (20 + 4 * axis), (littleEndian32 offsetInfo (44 + 4 * axis)).toNat)
  all.take (all.filter (·.2 > 0)).length

def VartypeElement.shape (element : VartypeElement) : Shape :=
  let info := element.offsetInfo
  let oneDimension := [(littleEndianInt32 info 12, (littleEndian32 info 16).toNat)]
  let total := (littleEndian32 info 16).toNat
  match element.kind with
  | 1 | 8 | 2 | 9 => .scalar
  | 3 | 10 => .array oneDimension total none
  | 4 | 11 => .array (multiDimensions info) total none
  | 5 | 12 | 15 | 0 => .struct (littleEndian32 info 12)
  | 6 | 13 => .array oneDimension total (some (littleEndian32 info 28))
  | 7 | 14 => .array (multiDimensions info) total (some (littleEndian32 info 76))
  | selector => .unsupported selector

/-- Software datatypes BOOL and BBOOL, whose multi-dimensional rows are padded to 8. -/
def isBoolType (softdatatype : UInt8) : Bool := softdatatype == 1 || softdatatype == 40

/-- The width of a row of the first dimension, in access ids. -/
def rowWidth (padded : Bool) (dimensions : List (Int × Nat)) : Nat :=
  match dimensions with
  | (_, count) :: _ :: _ => if padded && count % 8 != 0 then (count + 7) / 8 * 8 else count
  | (_, count) :: [] => count
  | [] => 0

/-- The access id of the element at `positions` (each counted from 0, first dimension
    first): the first dimension fastest, rows `rowWidth` apart. -/
def accessId (padded : Bool) (dimensions : List (Int × Nat)) (positions : List Nat) : Nat :=
  match dimensions, positions with
  | (_, _) :: higher, first :: rest =>
    let rec place : List (Int × Nat) → List Nat → Nat × Nat
      | (_, count) :: more, position :: others =>
        let (value, stride) := place more others
        (position + count * value, count * stride)
      | _, _ => (0, 1)
    first + rowWidth padded dimensions * (place higher rest).1
  | _, _ => 0

def findType (types : List TypeObject) (typeId : UInt32) : Option TypeObject :=
  types.find? (·.relationId == typeId)

/-- The members of a type object: element and name. -/
def TypeObject.members (type : TypeObject) : List (VartypeElement × String) :=
  type.vartypes.zip ((type.varnames.map nameText) ++
    List.replicate (type.vartypes.length - type.varnames.length) "")

/-! ## Names -/

/-- One step of a tag name: a member name and the indices that follow it, as written. -/
structure NameStep where
  name : String
  indices : List Int

/-- Whether `chars` is a decimal number as `String.isNat` reads it: digits, with single
    underscores between them. `afterDigit` says whether the previous character was a digit. -/
def decimalChars : Bool → List Char → Bool
  | afterDigit, [] => afterDigit
  | afterDigit, c :: rest =>
    if c = '_' then afterDigit && decimalChars false rest
    else if c.isDigit then decimalChars true rest
    else false

/-- A natural number written in decimal, as `String.toNat?` reads it (underscores between
    digits are skipped). -/
def parseNatChars (chars : List Char) : Option Nat :=
  if decimalChars false chars then
    some (chars.foldl (fun n c => if c = '_' then n else 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- An integer written in decimal with an optional `-`, as `String.toInt?` reads it. -/
def parseIntChars : List Char → Option Int
  | '-' :: rest => (parseNatChars rest).map Int.negOfNat
  | chars => (parseNatChars chars).map Int.ofNat

/-- `chars` without ASCII whitespace at either end, as `String.trimAscii` leaves it. -/
def trimAsciiChars (chars : List Char) : List Char :=
  ((chars.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- One step of a tag name from its characters: the name, then optionally indices in
    brackets, separated by commas, each with optional ASCII whitespace around it. -/
def parseStepChars (part : List Char) : Option NameStep :=
  match part.splitOn '[' with
  | [name] => some { name := String.ofList name, indices := [] }
  | [name, rest] =>
    if rest.getLast? != some ']' then none
    else
      (rest.dropLast.splitOn ',').mapM (fun index => parseIntChars (trimAsciiChars index)) |>.map
        fun indices => { name := String.ofList name, indices }
  | _ => none

/-- Split `A.B[1].C[2,3]` into steps. A step may be empty: s7commplus names a member
    without a name `""`, so its tags read `Alarm..Id`. Works on the characters of the text,
    so that `SymbolsAssurance.parseName_stepsText` can prove it inverts the printed name. -/
def parseName (text : String) : Option (List NameStep) :=
  (text.toList.splitOn '.').mapM parseStepChars

/-- The positions of `indices` (written last dimension first, as s7commplus labels them)
    in `dimensions`, or `none` when one is out of range. -/
def positions (dimensions : List (Int × Nat)) (indices : List Int) : Option (List Nat) :=
  if indices.length != dimensions.length then none
  else (dimensions.zip indices.reverse).mapM fun ((lower, count), index) =>
    let position := index - lower
    if 0 ≤ position ∧ position < count then some position.toNat else none

/-- The LIDs below a type object for a tag name and the software datatype of the tag;
    `fuel` bounds the nesting. -/
def resolveSteps (types : List TypeObject) : Nat → UInt32 → List NameStep →
    Except String (List UInt32 × UInt8)
  | 0, _, _ => throw "tag name nests too deep"
  | _, _, [] => throw "empty tag name"
  | fuel + 1, typeId, step :: rest => do
    let some type := findType types typeId
      | throw s!"no type object {typeId}"
    let some (element, _) := type.members.find? (·.2 == step.name)
      | throw s!"no member {step.name}"
    let continueIn (head : List UInt32) (next : UInt32) : Except String (List UInt32 × UInt8) :=
      if rest.isEmpty then
        if (findType types next).isSome then throw s!"{step.name} is a struct"
        else pure (head, element.softdatatype)
      else (fun (lids, softdatatype) => (head ++ lids, softdatatype)) <$> resolveSteps types fuel next rest
    match element.shape, step.indices with
    | .scalar, [] =>
      if rest.isEmpty then pure ([element.lid], element.softdatatype) else throw s!"{step.name} has no members"
    | .struct next, [] => continueIn [element.lid] next
    | .array dimensions _ elementType, indices@(_ :: _) =>
      let some places := positions dimensions indices
        | throw s!"index out of range for {step.name}"
      let padded := dimensions.length > 1 && isBoolType element.softdatatype
      let id := UInt32.ofNat (accessId padded dimensions places)
      match elementType with
      | none => if rest.isEmpty then pure ([element.lid, id], element.softdatatype) else throw s!"{step.name} has no members"
      | some next => continueIn [element.lid, id, 1] next
    | .array .., [] => throw s!"{step.name} is an array: give an index"
    | .unsupported selector, _ => throw s!"{step.name} has offset-info selector {selector}"
    | _, _ :: _ => throw s!"{step.name} is not an array"

/-- The LIDs and the software datatype of a tag inside the data block (or other area)
    whose type object is `typeId`. -/
def resolveLeaf (types : List TypeObject) (typeId : UInt32) (name : String) :
    Except String (List UInt32 × UInt8) := do
  let some steps := parseName name | throw s!"cannot parse tag name {name}"
  resolveSteps types (steps.length + 1) typeId steps

/-- The LIDs of a tag inside the data block (or other area) whose type object is `typeId`. -/
def resolveName (types : List TypeObject) (typeId : UInt32) (name : String) :
    Except String (List UInt32) :=
  Prod.fst <$> resolveLeaf types typeId name

/-! ## Every leaf -/

/-- A leaf of a data block's symbol tree: its name below the block, its LIDs and its
    software datatype. -/
structure Leaf where
  name : String
  lids : List UInt32
  softdatatype : UInt8

/-- The label of an array element: the indices, last dimension first. -/
def elementLabel (dimensions : List (Int × Nat)) (places : List Nat) : String :=
  let indices := (dimensions.zip places).map fun ((lower, _), place) => toString (lower + place)
  "[" ++ ",".intercalate indices.reverse ++ "]"

/-- Every element position of an array, first dimension fastest. -/
def allPositions : List (Int × Nat) → List (List Nat)
  | [] => [[]]
  | (_, count) :: higher =>
    (allPositions higher).flatMap fun rest => (List.range count).map (· :: rest)

/-- Every leaf below a type object, in s7commplus's order; `fuel` bounds the nesting. A
    struct whose type object is missing is a leaf, as in s7commplus. -/
def leavesOf (types : List TypeObject) : Nat → UInt32 → String → List UInt32 → List Leaf
  | 0, _, _, _ => []
  | fuel + 1, typeId, namePrefix, lidPrefix =>
    match findType types typeId with
    | none => []
    | some type => type.members.flatMap fun (element, name) =>
      let path := namePrefix ++ "." ++ name
      let lids := lidPrefix ++ [element.lid]
      let leaf := [{ name := path, lids, softdatatype := element.softdatatype : Leaf }]
      let into (next : UInt32) (name : String) (lids : List UInt32) : List Leaf :=
        if (findType types next).isSome then leavesOf types fuel next name lids
        else [{ name, lids, softdatatype := element.softdatatype }]
      match element.shape with
      | .scalar | .unsupported _ => leaf
      | .struct next => into next path lids
      | .array dimensions total elementType =>
        let places := (allPositions dimensions).take total
        if places.isEmpty then leaf
        else
          let padded := dimensions.length > 1 && isBoolType element.softdatatype
          places.flatMap fun place =>
            let label := path ++ elementLabel dimensions place
            let id := UInt32.ofNat (accessId padded dimensions place)
            match elementType with
            | none => [{ name := label, lids := lids ++ [id], softdatatype := element.softdatatype }]
            | some next => into next label (lids ++ [id, 1])

/-- Every leaf of a data block whose type object is `typeId`. -/
def leaves (types : List TypeObject) (typeId : UInt32) : List Leaf :=
  leavesOf types (types.length + 1) typeId "" []

/-! ## The client -/

/-- A number in upper-case hexadecimal, as s7commplus writes access sequences. -/
def upperHex (value : Nat) : String :=
  String.ofList ((Nat.toDigits 16 value).map Char.toUpper)

/-- An access sequence as s7commplus `browse()` writes it: area and LIDs in hex, dotted. -/
def accessSequence (area : UInt32) (lids : List UInt32) : String :=
  ".".intercalate ((area :: lids).map fun value => upperHex value.toNat)

/-- A tag name split at its first dot: the block, and the name below it. -/
def splitTag (tag : String) : String × String :=
  match tag.splitOn "." with
  | block :: rest => (block, ".".intercalate rest)
  | [] => ("", "")

/-- The roots `allLeaves` lists leaves of, from the type-info id read for each block:
    a block whose read failed or gave id 0 is left out. -/
def leafRoot (roots : List (String × UInt32 × UInt32)) (name : String) (area : UInt32)
    (result : Except String UInt32) : List (String × UInt32 × UInt32) :=
  match result with
  | .ok typeId => if typeId != 0 then roots ++ [(name, area, typeId)] else roots
  | .error _ => roots

/-- Whether s7commplus `browse()` lists a leaf of this software datatype as a readable tag
    (`typeinfo.SUPPORTED_SOFTDATATYPES`). Containers and markers, such as the MultiFB (21)
    member of a technology object's DB (the SpeedAxis of a CPU 1512SP F-1 PN FW V4.1.6), and
    leaves such as TIMER, COUNTER or a BLOCK_* type are left out. -/
def isBrowsedType (c : UInt8) : Bool :=
  (1 ≤ c && c ≤ 14 && c != 13) || [19, 20, 22, 40, 61, 62, 134, 192, 193, 200, 201].contains c ||
    (48 ≤ c && c ≤ 55) || (64 ≤ c && c ≤ 66) || (128 ≤ c && c ≤ 130) || (144 ≤ c && c ≤ 156) ||
    (160 ≤ c && c ≤ 164) || (168 ≤ c && c ≤ 171) || (173 ≤ c && c ≤ 175) || (195 ≤ c && c ≤ 197) ||
    (208 ≤ c && c ≤ 210)

/-- The process areas s7commplus `browse()` lists after the data blocks: name, access area
    and synthetic type-info id (`typeinfo.PROCESS_AREAS`). -/
def processAreaRoots : List (String × UInt32 × UInt32) :=
  [("IArea", 80, 0x90010000), ("QArea", 81, 0x90020000), ("MArea", 82, 0x90030000),
    ("S7Timers", 84, 0x90050000), ("S7Counters", 83, 0x90060000)]

/-- Every leaf below `roots` of a type `browse()` lists, each name prefixed with its root's. -/
def rootLeaves (types : List TypeObject) (roots : List (String × UInt32 × UInt32)) :
    List (String × UInt32 × Leaf) :=
  roots.flatMap fun (name, area, typeId) =>
    ((leaves types typeId).filter (isBrowsedType ·.softdatatype)).map fun leaf =>
      (name, area, { leaf with name := name ++ leaf.name })

namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- The access area, type-info id and type objects for a data block's name. -/
def symbolTable (session : σ) (block : String) : m (σ × UInt32 × UInt32 × List TypeObject) := do
  let (session, blocks) ← ops.listDataBlocks session
  let some (area, _, _) := blocks.find? (·.2.1 == block)
    | failW s!"no data block {block}"
  let (session, typeId) ← ops.typeInfoId session area
  let (session, types) ← ops.typeInformation session
  pure (session, area, typeId, types)

/-- The type-info id of each block in `blocks` with a number and an area, in order,
    added to `roots` (`leafRoot`). -/
def leafRoots : σ → List (String × UInt32 × UInt32) → List (UInt32 × String × UInt32) →
    m (σ × List (String × UInt32 × UInt32))
  | session, roots, [] => pure (session, roots)
  | session, roots, (area, name, number) :: rest =>
    if number == 0 || area == 0 then leafRoots session roots rest
    else do
      let (session, result) ← ops.typeInfoIdResult session area
      leafRoots session (leafRoot roots name area result) rest

/-- Every leaf of every data block, then of the process areas (`processAreaRoots`), as
    s7commplus `browse()` lists them: root name and leaf, access area, LIDs, software
    datatype. A block whose LID 1 the controller does not give is left out, as s7commplus
    does. -/
def allLeaves (session : σ) : m (σ × List (String × UInt32 × Leaf)) := do
  let (session, blocks) ← ops.listDataBlocks session
  let (session, roots) ← leafRoots ops session [] blocks
  let (session, types) ← ops.typeInformation session
  pure (session, rootLeaves types (roots ++ processAreaRoots))

/-- Read a tag by name, `Block.Member[index]...`: the block's type information gives the
    LID path (`resolveName`), then a symbolic read. -/
def readTag (session : σ) (tag : String) : m (σ × Value) := do
  let (block, name) := splitTag tag
  let (session, area, typeId, types) ← ops.symbolTable session block
  match resolveName types typeId name with
  | .ok lids => ops.readSymbolic session area lids
  | .error message => failW message

end SessionOps

namespace PlcSession

variable {σ : Type} [PlcSession σ]

/-- The access area, type-info id and type objects for a data block's name
    (`SessionOps.symbolTable`). -/
def symbolTable (session : σ) (block : String) : IO (σ × UInt32 × UInt32 × List TypeObject) :=
  (ops σ).symbolTable session block

/-- Every leaf of every data block and process area (`SessionOps.allLeaves`). -/
def allLeaves (session : σ) : IO (σ × List (String × UInt32 × Leaf)) :=
  (ops σ).allLeaves session

/-- Read a tag by name (`SessionOps.readTag`). -/
def readTag (session : σ) (tag : String) : IO (σ × Value) :=
  (ops σ).readTag session tag

end PlcSession

def Client.symbolTable (client : Client) (block : String) :
    IO (Client × UInt32 × UInt32 × List TypeObject) :=
  PlcSession.symbolTable client block

def Client.allLeaves (client : Client) : IO (Client × List (String × UInt32 × Leaf)) :=
  PlcSession.allLeaves client

def Client.readTag (client : Client) (tag : String) : IO (Client × Value) :=
  PlcSession.readTag client tag

end LeanS7CommPlus
