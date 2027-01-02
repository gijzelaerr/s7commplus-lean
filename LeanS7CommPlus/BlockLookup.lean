import LeanS7CommPlus.Browse
import LeanS7CommPlus.ProgramObjects

/-!
# A block by its name or number

s7commplus's `block_properties(block, block_type)` takes a block as a user names it and looks up
its relation id (`_check_block`, `_block_rid`): a data block's is made from its number, any other
is found in the data-block list or among the program's objects. `BlockLookup.readProperties_ok` proves
what is sent: at most one EXPLORE for the lookup, then one of the block found.
-/

namespace LeanS7CommPlus

/-- The block types `block_properties` takes (`BLOCK_TYPE_CLASSES`). -/
inductive BlockType where
  | db
  | fb
  | fc
  | ob
  | sfb
  | sfc
  deriving DecidableEq, Repr

def BlockType.name : BlockType → String
  | .db => "DB"
  | .fb => "FB"
  | .fc => "FC"
  | .ob => "OB"
  | .sfb => "SFB"
  | .sfc => "SFC"

/-- The type of the system blocks that TIA Portal may show under this type: some system FBs, such as
    Program_Alarm, are shown as FBs. -/
def BlockType.system : BlockType → Option BlockType
  | .fb => some .sfb
  | .fc => some .sfc
  | _ => none

/-- Whether an object is a block of this type with this name or number. -/
def ProgramObject.isNamed (object : ProgramObject) (type : BlockType) (block : BlockName) : Bool :=
  blockTypeOf object.classId object.relationId == some type.name &&
    match block with
    | .name name => object.name == name
    | .number number => object.number == some number

/-- The first program object of a type with a name or number (`_block_rid`); an FB or FC that no
    object is may be a system block. A code block's relation id does not follow from its number: FBs
    were seen in more than one area. -/
def findObject (type : BlockType) (block : BlockName) (objects : List ProgramObject) : Except String UInt32 :=
  match (objects.find? (·.isNamed type block)).or (type.system.bind fun system => objects.find? (·.isNamed system block)) with
  | some object => .ok object.relationId
  | none => match block with
    | .name name => .error s!"No {type.name} named {name}"
    | .number number => .error s!"No {type.name} numbered {number}"

/-- The first listed data block with a name. -/
def findDataBlock (name : String) (blocks : List BlockEntry) : Except String UInt32 :=
  match blocks.find? (·.2.1 == name) with
  | some (relationId, _, _) => .ok relationId
  | none => .error s!"No data block named {name}"

namespace SessionOps
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- The relation id of a block; a data block given by number needs no request. -/
def findBlock (session : σ) (type : BlockType) (block : BlockName) : m (σ × UInt32) := do
  orFailTextW (checkBlockName block)
  match type, block with
  | .db, .number number => pure (session, 0x8A0E0000 ||| UInt32.ofNat number)
  | .db, .name name => do
    let (session, blocks) ← ops.listDataBlocks session
    let relationId ← orFailTextW (findDataBlock name blocks)
    pure (session, relationId)
  | type, block => do
    let (session, items) ← ops.explore session ObjectId.thePlcProgram programObjectAttributes
    let relationId ← orFailTextW (findObject type block (programObjects items))
    pure (session, relationId)

/-- A block's properties, the block given by name or number (s7commplus `block_properties`). -/
def readProperties (session : σ) (type : BlockType) (block : BlockName) : m (σ × BlockProperties) := do
  let (session, relationId) ← ops.findBlock session type block
  ops.readBlockProperties session relationId

end SessionOps

/-- A block's properties, the block given by name or number (`SessionOps.readProperties`). -/
def PlcSession.readProperties {σ : Type} [PlcSession σ] (session : σ) (type : BlockType) (block : BlockName) :
    IO (σ × BlockProperties) :=
  (ops σ).readProperties session type block

def Client.readProperties (client : Client) (type : BlockType) (block : BlockName) : IO (Client × BlockProperties) :=
  PlcSession.readProperties client type block

end LeanS7CommPlus
