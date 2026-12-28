import LeanS7CommPlus.Batch
import LeanS7CommPlus.Symbols
import LeanS7CommPlus.TypedWrite

/-!
# Reading and writing several items at once

The client's multi-item operations, as s7commplus's `db_read_multi`, `db_write_multi`,
`read_symbolic_multi`, `read_tags` and `write_tags`: the batch is planned first
(`planRequests`), so an item too large for any request is refused before anything is
sent; the requests go out in order; the replies merge into one result per item, in
order (`batchReadResults`, `batchWriteErrors`).

A read item's result is its value or its PLC error. A write item's result is `none`
when the PLC accepted it, or its PLC error. A batch over several requests is not atomic.
If a request fails (connection, timeout, a reply that cannot be read) after the first
one was answered, the write stops with an error that names the items that may or may
not have been written and the ones never sent, as s7commplus's `S7WriteError` does.

`readBatchWith` and `writeBatchWith` take the exchange as a function. The operations
below run on any `PlcSession`, so the TLS client shares them.
-/

namespace LeanS7CommPlus

open LeanS7

/-- The value of `result`, or `label` and the error thrown in `m`. -/
def orThrow {m : Type → Type} [Monad m] [MonadExcept IO.Error m] {ε α : Type} [Repr ε]
    (label : String) (result : Except ε α) : m α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| IO.userError s!"{label}: {reprStr error}"

/-- The requests of a batch read of `addresses`. -/
def planReads (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (addresses : List ItemAddress) : Except String (List ReadRequest) :=
  let build (chunk : List ItemAddress) : ReadRequest := { addresses := chunk, form, keyQualifier := 0 }
  (planRequests limits overhead (fun chunk => ((build chunk).encode none).size) addresses).map
    (·.map build)

/-- The requests of a batch write of `items`. -/
def planWrites (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (items : List (ItemAddress × Value)) : Except String (List WriteRequest) :=
  let build (chunk : List (ItemAddress × Value)) : WriteRequest :=
    { addresses := chunk.map (·.1), values := chunk.map (·.2), form, keyQualifier := 0 }
  (planRequests limits overhead (fun chunk => ((build chunk).encode none).size) items).map
    (·.map build)

/-- The planned requests, or the planner's message thrown in `m`. -/
def planOrThrow {m : Type → Type} [Monad m] [MonadExcept IO.Error m] {ρ : Type}
    (plan : Except String (List ρ)) : m (List ρ) :=
  match plan with
  | .ok requests => pure requests
  | .error message => throw <| IO.userError message

/-- Send `requests` one after the other, each once and in order, and collect each reply
    with the number of items its request held. -/
def readEach {m : Type → Type} [Monad m] {σ : Type} (exchange : σ → ReadRequest → m (σ × ReadReply)) :
    σ → List ReadRequest → m (σ × List (Nat × ReadReply))
  | state, [] => pure (state, [])
  | state, request :: rest => do
    let (state, reply) ← exchange state request
    let (state, replies) ← readEach exchange state rest
    pure (state, (request.addresses.length, reply) :: replies)

/-- Read `addresses` in as few requests as `limits` allow, with `exchange` sending one
    GetMultiVariables request and decoding its reply. It runs in any monad that can
    throw an `IO.Error`: `IO` for the clients, a pure trace for the theorems below. -/
def readBatchWith {m : Type → Type} [Monad m] [MonadExcept IO.Error m] {σ : Type} (state : σ)
    (exchange : σ → ReadRequest → m (σ × ReadReply))
    (limits : BatchLimits) (overhead : Nat) (form : QualifierForm) (addresses : List ItemAddress) :
    m (σ × List ItemResult) := do
  let requests ← planOrThrow (planReads limits overhead form addresses)
  let (state, replies) ← readEach exchange state requests
  pure (state, ← orThrow "read results" (batchReadResults replies))

/-- The message for a batch write that `error` stopped after `answered` of `total` items,
    with `count` items in the request in flight (s7commplus `_write_interrupted`). -/
def writeInterrupted (answered count total : Nat) (error : IO.Error) : String :=
  let notSent := if answered + count < total then
      s!" and items {answered + count + 1}-{total} were not sent"
    else ""
  s!"Write interrupted after {answered} of {total} items were answered: items " ++
    s!"{answered + 1}-{answered + count} may or may not have been written{notSent} ({error})"

/-- Send `requests` one after the other, each once and in order, checking each reply's
    item errors before the next request. A failure before any item was answered is
    rethrown; a later one becomes `writeInterrupted`'s message. -/
def writeEach {m : Type → Type} [Monad m] [MonadExcept IO.Error m] {σ : Type}
    (exchange : σ → WriteRequest → m (σ × WriteReply)) (total : Nat) :
    σ → Nat → List WriteRequest → m (σ × List (Nat × WriteReply))
  | state, _, [] => pure (state, [])
  | state, answered, request :: rest => do
    let count := request.addresses.length
    let (state, reply) ← tryCatch
      (do
        let (next, reply) ← exchange state request
        let _ ← orThrow (m := m) "write results" (reply.itemErrors count)
        pure (next, reply))
      (fun error =>
        if answered == 0 then throw error
        else throw <| IO.userError (writeInterrupted answered count total error))
    let (state, replies) ← writeEach exchange total state (answered + count) rest
    pure (state, (count, reply) :: replies)

/-- Write `items` in as few requests as `limits` allow, with `exchange` sending one
    SetMultiVariables request and decoding its reply, in any monad that can throw an
    `IO.Error`. -/
def writeBatchWith {m : Type → Type} [Monad m] [MonadExcept IO.Error m] {σ : Type} (state : σ)
    (exchange : σ → WriteRequest → m (σ × WriteReply))
    (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (items : List (ItemAddress × Value)) : m (σ × List (Option UInt64)) := do
  let requests ← planOrThrow (planWrites limits overhead form items)
  let (state, replies) ← writeEach exchange items.length state 0 requests
  pure (state, ← orThrow "write results" (batchWriteErrors replies))

/-- The bytes of a read result, as s7commplus returns them (`decode_pvalue_to_bytes`). -/
def ItemResult.bytes (result : ItemResult) : Except UInt64 ByteArray :=
  result.map Value.rawBytes

/-- Refuses a batch in which a value is not the size its range asked for (`sizedBytes`). -/
def checkSizes : List UInt32 → List (Except UInt64 ByteArray) → Except String Unit
  | size :: sizes, .ok data :: results => do
    let _ ← sizedBytes size data
    checkSizes sizes results
  | _ :: sizes, .error _ :: results => checkSizes sizes results
  | _, _ => .ok ()

/-- The roots of each tag's block, as `resolveTagLeaves` reads them. -/
def tagRootOf (roots : List (String × UInt32 × UInt32)) (block : String) : Option (UInt32 × UInt32) :=
  (roots.find? (·.1 == block)).map (·.2)

/-- The access area, LID path and software datatype of each tag, from the roots of their
    blocks and the type information; the first tag that does not resolve is the error. -/
def resolveTagsIn (types : List TypeObject) (roots : List (String × UInt32 × UInt32)) (tags : List String) :
    Except String (List (UInt32 × List UInt32 × UInt8)) :=
  tags.mapM fun tag =>
    let (block, name) := splitTag tag
    match tagRootOf roots block with
    | none => .error s!"no data block {block}"
    | some (area, typeId) => (resolveLeaf types typeId name).map fun (lids, softdatatype) => (area, lids, softdatatype)

/-- The values s7commplus `write_tags` sends for resolved tags and their raw bytes: each
    in the write form of its software datatype (`writeForm`, `typedValue`). The first tag
    without a form, or whose bytes do not fit it, is the error, and nothing is sent. -/
def tagWriteValues (leaves : List (UInt32 × List UInt32 × UInt8)) (names : List String)
    (data : List ByteArray) : Except String (List (UInt32 × List UInt32 × Value)) :=
  ((leaves.zip names).zip data).mapM fun (((area, lids, softdatatype), name), bytes) =>
    match writeForm softdatatype with
    | none => .error s!"No S7CommPlus wire datatype mapping for: {name}"
    | some form => match typedValue form bytes with
      | .ok value => .ok (area, lids, value)
      | .error error => .error s!"{name}: {repr error}"

/-- The variables `writeTagsTyped` writes: each resolved tag with its given value. -/
def typedTagVariables (variables : List (UInt32 × List UInt32)) (values : List (String × Value)) :
    List (UInt32 × List UInt32 × Value) :=
  (variables.zip values).map fun ((area, lids), (_, value)) => (area, lids, value)

namespace SessionOps

variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] (ops : SessionOps σ m)

/-- Read the items at `addresses`: one result per address, in order. -/
def readItems (session : σ) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    m (σ × List ItemResult) :=
  readBatchWith session ops.readExchange limits (ops.frameOverhead session) (ops.qualifierForm session) addresses

/-- Write values to items: for each, in order, `none` if the PLC accepted it, else its
    PLC error. -/
def writeItems (session : σ) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    m (σ × List (Option UInt64)) :=
  writeBatchWith session ops.writeExchange limits (ops.frameOverhead session) (ops.qualifierForm session) items

/-- Read several data-block ranges `(db, start, size)`: per range, its bytes or its PLC
    error (s7commplus `db_read_multi`). A value of another size than its range fails the read. -/
def readDbMulti (session : σ) (ranges : List (UInt16 × UInt32 × UInt32)) (limits : BatchLimits := {}) :
    m (σ × List (Except UInt64 ByteArray)) := do
  let (session, results) ← ops.readItems session
    (ranges.map fun (db, start, size) => ItemAddress.db db start size) limits
  let results := results.map ItemResult.bytes
  orFailTextW (checkSizes (ranges.map fun (_, _, size) => size) results)
  pure (session, results)

/-- Write bytes at several data-block offsets `(db, start, data)`, each as a BLOB
    (s7commplus `db_write_multi`): per item, `none` or its PLC error. -/
def writeDbMulti (session : σ) (items : List (UInt16 × UInt32 × ByteArray)) (limits : BatchLimits := {}) :
    m (σ × List (Option UInt64)) :=
  ops.writeItems session (items.map fun (db, start, data) =>
    (ItemAddress.db db start (UInt32.ofNat data.size), .scalar (.blob 0 data))) limits

/-- Read several variables by access area and LID path (s7commplus
    `read_symbolic_multi`): per variable, its value or its PLC error. -/
def readSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : m (σ × List ItemResult) :=
  ops.readItems session (variables.map fun (area, lids) => ItemAddress.symbolic area lids) limits

/-- Write typed values to several variables by access area and LID path, as s7commplus
    `write_tags` sends them once it has the PValue type: per variable, `none` or its PLC
    error. -/
def writeSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : m (σ × List (Option UInt64)) :=
  ops.writeItems session (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value))
    limits

/-- The type-info id of the block of each tag in `tags` whose block is not in `roots`
    yet, in order of first mention, added to `roots`. An unknown block throws. -/
def tagRoots (blocks : List (UInt32 × String × UInt32)) :
    σ → List (String × UInt32 × UInt32) → List String → m (σ × List (String × UInt32 × UInt32))
  | session, roots, [] => pure (session, roots)
  | session, roots, tag :: rest =>
    let block := (splitTag tag).1
    if roots.any (·.1 == block) then tagRoots blocks session roots rest
    else match blocks.find? (·.2.1 == block) with
      | none => failW s!"no data block {block}"
      | some (area, _, _) => do
        let (session, typeId) ← ops.typeInfoId session area
        tagRoots blocks session (roots ++ [(block, area, typeId)]) rest

/-- The access area, LID path and software datatype of each tag name,
    `Block.Member[index]...`, in order. The data-block list and the type information are
    read once, and each block's type-info id once. An unknown block throws before its
    type-info id would be read; a name that does not resolve throws after the type
    information is read, before anything else. -/
def resolveTagLeaves (session : σ) (tags : List String) :
    m (σ × List (UInt32 × List UInt32 × UInt8)) := do
  let (session, blocks) ← ops.listDataBlocks session
  let (session, roots) ← tagRoots ops blocks session [] tags
  let (session, types) ← ops.typeInformation session
  let resolved ← orFailTextW (resolveTagsIn types roots tags)
  pure (session, resolved)

/-- The access area and LID path of each tag name; see `resolveTagLeaves`. -/
def resolveTags (session : σ) (tags : List String) : m (σ × List (UInt32 × List UInt32)) := do
  let (session, leaves) ← ops.resolveTagLeaves session tags
  pure (session, leaves.map fun (area, lids, _) => (area, lids))

/-- Read several tags by name in as few requests as `limits` allow (s7commplus
    `read_tags`): per tag, its value or its PLC error. -/
def readTags (session : σ) (tags : List String) (limits : BatchLimits := {}) :
    m (σ × List ItemResult) := do
  let (session, variables) ← ops.resolveTags session tags
  ops.readSymbolicMulti session variables limits

/-- Write several tags by name from their raw big-endian bytes, in the layout `readTags`
    returns (s7commplus `write_tags`): each in the PValue form of its software datatype.
    Per tag, `none` or its PLC error. A tag without a form, or bytes that do not fit it,
    throws before anything is written. -/
def writeTags (session : σ) (values : List (String × ByteArray)) (limits : BatchLimits := {}) :
    m (σ × List (Option UInt64)) := do
  let names := values.map (·.1)
  let (session, leaves) ← ops.resolveTagLeaves session names
  let variables ← orFailTextW (tagWriteValues leaves names (values.map (·.2)))
  ops.writeSymbolicMulti session variables limits

/-- Write typed values to several tags by name, with the PValue type given rather than
    taken from the tag's software datatype: per tag, `none` or its PLC error. -/
def writeTagsTyped (session : σ) (values : List (String × Value)) (limits : BatchLimits := {}) :
    m (σ × List (Option UInt64)) := do
  let (session, variables) ← ops.resolveTags session (values.map (·.1))
  ops.writeSymbolicMulti session (typedTagVariables variables values) limits

end SessionOps

namespace PlcSession

variable {σ : Type} [PlcSession σ]

/-- Read the items at `addresses` (`SessionOps.readItems`). -/
def readItems (session : σ) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    IO (σ × List ItemResult) :=
  (ops σ).readItems session addresses limits

/-- Write values to items (`SessionOps.writeItems`). -/
def writeItems (session : σ) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  (ops σ).writeItems session items limits

/-- Read several data-block ranges (`SessionOps.readDbMulti`). -/
def readDbMulti (session : σ) (ranges : List (UInt16 × UInt32 × UInt32)) (limits : BatchLimits := {}) :
    IO (σ × List (Except UInt64 ByteArray)) :=
  (ops σ).readDbMulti session ranges limits

/-- Write bytes at several data-block offsets (`SessionOps.writeDbMulti`). -/
def writeDbMulti (session : σ) (items : List (UInt16 × UInt32 × ByteArray)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  (ops σ).writeDbMulti session items limits

/-- Read several variables by access area and LID path (`SessionOps.readSymbolicMulti`). -/
def readSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : IO (σ × List ItemResult) :=
  (ops σ).readSymbolicMulti session variables limits

/-- Write typed values to several variables (`SessionOps.writeSymbolicMulti`). -/
def writeSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : IO (σ × List (Option UInt64)) :=
  (ops σ).writeSymbolicMulti session variables limits

/-- The access area, LID path and software datatype of each tag name
    (`SessionOps.resolveTagLeaves`). -/
def resolveTagLeaves (session : σ) (tags : List String) :
    IO (σ × List (UInt32 × List UInt32 × UInt8)) :=
  (ops σ).resolveTagLeaves session tags

/-- The access area and LID path of each tag name (`SessionOps.resolveTags`). -/
def resolveTags (session : σ) (tags : List String) : IO (σ × List (UInt32 × List UInt32)) :=
  (ops σ).resolveTags session tags

/-- Read several tags by name (`SessionOps.readTags`). -/
def readTags (session : σ) (tags : List String) (limits : BatchLimits := {}) :
    IO (σ × List ItemResult) :=
  (ops σ).readTags session tags limits

/-- Write several tags by name from their raw bytes (`SessionOps.writeTags`). -/
def writeTags (session : σ) (values : List (String × ByteArray)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  (ops σ).writeTags session values limits

/-- Write typed values to several tags by name (`SessionOps.writeTagsTyped`). -/
def writeTagsTyped (session : σ) (values : List (String × Value)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  (ops σ).writeTagsTyped session values limits

end PlcSession

def Client.readItems (client : Client) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) :=
  PlcSession.readItems client addresses limits

def Client.writeItems (client : Client) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  PlcSession.writeItems client items limits

def Client.readDbMulti (client : Client) (ranges : List (UInt16 × UInt32 × UInt32))
    (limits : BatchLimits := {}) : IO (Client × List (Except UInt64 ByteArray)) :=
  PlcSession.readDbMulti client ranges limits

def Client.writeDbMulti (client : Client) (items : List (UInt16 × UInt32 × ByteArray))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  PlcSession.writeDbMulti client items limits

def Client.readSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : IO (Client × List ItemResult) :=
  PlcSession.readSymbolicMulti client variables limits

def Client.writeSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  PlcSession.writeSymbolicMulti client variables limits

def Client.resolveTags (client : Client) (tags : List String) :
    IO (Client × List (UInt32 × List UInt32)) :=
  PlcSession.resolveTags client tags

def Client.readTags (client : Client) (tags : List String) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) :=
  PlcSession.readTags client tags limits

def Client.writeTagsTyped (client : Client) (values : List (String × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  PlcSession.writeTagsTyped client values limits

def Client.writeTags (client : Client) (values : List (String × ByteArray)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  PlcSession.writeTags client values limits

end LeanS7CommPlus
