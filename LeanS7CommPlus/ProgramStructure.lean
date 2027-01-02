import LeanS7CommPlus.AlarmClasses
import LeanS7CommPlus.Inflate

/-!
# The blocks of a program in the folders of the TIA project

What s7commplus's `program_structure` module reads: an EXPLORE of RID `0x8A11FFFF` for its
attribute 4275 returns a BLOB with an XML document, compressed with zlib and no preset
dictionary, whose stream ends without zlib's final block and checksum
(`Inflate.completedBlocks`). In the document

- `Entity Id="Target"` has in `GroupStructureV2` one `Unit` whose sections hold the folders,
  each a `Group` with more groups and `OnlineId` elements: the RID of a block or the name of a
  tag table, its first character escaped as `_x0032_`. `TagTable` elements list the tag tables.
- an `Entity Id="Block"` with a `Rid` has a `Header` with the block's name, number, type,
  language and time of change.

The layout is controller evidence: a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU
1512SP F-1 PN FW V4.1.6. That the RID holds the folders is known from
dotnetprojects/S7CommPlusDriver.
-/

namespace LeanS7CommPlus
namespace ProgramStructure

def structureId : UInt32 := 0x8A11FFFF
def structureAttribute : UInt32 := 4275

structure Block where
  relationId : Int
  name : String
  number : Int
  blockType : String
  subtype : String
  language : String
  modified : String
  /-- The names of its folders, the outermost first. -/
  folder : List String
  deriving BEq, DecidableEq, Repr

structure TagTable where
  name : String
  modified : String
  folder : List String
  deriving BEq, DecidableEq, Repr

structure Program where
  blocks : List Block
  tagTables : List TagTable
  deriving BEq, DecidableEq, Repr

def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- A text with its characters escaped as XML names are (`_x0032_`) put back. -/
def unescape : List Char → List Char
  | '_' :: 'x' :: a :: b :: d :: e :: '_' :: after =>
    match hexValue? a, hexValue? b, hexValue? d, hexValue? e with
    | some a, some b, some d, some e => Char.ofNat (4096 * a + 256 * b + 16 * d + e) :: unescape after
    | _, _, _, _ => '_' :: unescape ('x' :: a :: b :: d :: e :: '_' :: after)
  | c :: rest => c :: unescape rest
  | [] => []
termination_by text => text.length

def attrOf (element : Xml.Element) (key : String) : String := (element.attr key).getD ""

mutual
/-- The online ids in a folder and the folders in it, each with the names of its path. -/
def folderIds (path : List String) : Xml.Element → List (String × List String)
  | ⟨_, attrs, _, children, _⟩ =>
    let path := path ++ [((attrs.find? (·.1 == "Name")).map (·.2)).getD ""]
    let ids := (children.filter (·.tag == "OnlineId")).map fun e => (String.ofList (unescape (e.text.getD "").toList), path)
    ids ++ foldersIn path children
/-- The same of the `Group` elements of a list; the last one first, as s7commplus walks them. -/
def foldersIn (path : List String) : List Xml.Element → List (String × List String)
  | [] => []
  | e :: rest => foldersIn path rest ++ (if e.tag == "Group" then folderIds path e else [])
end

def childrenOf (element : Xml.Element) (tag : String) : List Xml.Element := element.children.filter (·.tag == tag)

/-- The folder of every online id of the target. -/
def folders (target : Option Xml.Element) : List (String × List String) :=
  ((target.map (childrenOf · "GroupStructureV2")).getD []).flatMap fun structure_ =>
    (childrenOf structure_ "Unit").flatMap fun unit =>
      let name := attrOf unit "Name"
      foldersIn (if name.isEmpty then [] else [name]) (unit.children.flatMap (childrenOf · "Group"))

/-- The last folder listed for an online id; none for one that is in no folder. -/
def folderOf (folders : List (String × List String)) (id : String) : List String :=
  ((folders.reverse.find? (·.1 == id)).map (·.2)).getD []

/-- The blocks and tag tables in the document. -/
def ofDocument (root : Xml.Element) : Except String Program := do
  let entities := childrenOf root "Entity"
  let target := entities.find? (·.attr "Id" == some "Target")
  let folders := folders target
  let blocks ← (entities.filter (·.attr "Id" == some "Block")).filterMapM fun entity =>
    match (childrenOf entity "Header").head? with
    | none => .ok none
    | some header => do
      let id := attrOf entity "Rid"
      let relationId ← AlarmClasses.integer "block id" id
      let number ← AlarmClasses.integer "block number" (attrOf header "Number")
      .ok (some { relationId, name := attrOf header "Name", number, blockType := attrOf header "Type"
                  subtype := attrOf header "SubType", language := attrOf header "ProgrammingLanguage"
                  modified := attrOf header "LastModified", folder := folderOf folders id })
  let tables := ((target.map (·.descendants)).getD []).filter (·.tag == "TagTable")
  .ok { blocks, tagTables := tables.map fun table =>
    { name := attrOf table "Name", modified := attrOf table "LoadRelevantModifiedTime"
      folder := folderOf folders (attrOf table "Name") } }

/-- The program structure, from an EXPLORE reply of `structureId` for `structureAttribute`
    (s7commplus `parse_program_structure`). -/
def programStructure (items : List Item) : Except String Program :=
  match objectAttributes structureId items with
  | none => .error s!"EXPLORE reply holds no object {structureId.toNat}"
  | some (_, attributes) =>
    match TextLibrary.blobOf (TextLibrary.lastAttribute attributes structureAttribute) with
    | none => .error "the reply does not carry the program structure"
    | some data => do
      let document ← Inflate.zlibStream data
      match String.fromUTF8? document with
      | some text => ofDocument (← Xml.document text)
      | none => .error "the program structure is not UTF-8"

/-- A text without `_` is not escaped. -/
theorem unescape_plain (text : List Char) (h : '_' ∉ text) : unescape text = text := by
  fun_induction unescape text <;> simp_all

/-- A RID of decimal digits is written with its first digit escaped, and reads back. -/
theorem unescape_first (a b : Char) (x y : Nat) (rest : List Char) (ha : hexValue? a = some x)
    (hb : hexValue? b = some y) (h : '_' ∉ rest) :
    unescape ('_' :: 'x' :: '0' :: '0' :: a :: b :: '_' :: rest) = Char.ofNat (16 * x + y) :: rest := by
  have h0 : hexValue? '0' = some 0 := by decide
  rw [unescape]
  simp [h0, ha, hb, unescape_plain rest h]

/-- A block that no folder lists is in none. -/
theorem folderOf_none (folders : List (String × List String)) (id : String) (h : ∀ f ∈ folders, f.1 ≠ id) :
    folderOf folders id = [] := by
  have : folders.reverse.find? (·.1 == id) = none := by
    simp only [List.find?_eq_none, List.mem_reverse, beq_iff_eq]
    exact h
  simp [folderOf, this]

end ProgramStructure
end LeanS7CommPlus
