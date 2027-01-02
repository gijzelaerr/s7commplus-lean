import LeanS7CommPlus.Lifecycle
import LeanS7CommPlus.Multi
import LeanS7CommPlus.ProgramComments
import LeanS7CommPlus.IdentEs
import LeanS7CommPlus.ProgramIO
import LeanS7CommPlus.Traces
import LeanS7CommPlus.ProgramObjects
import LeanS7CommPlus.ExploreXml
import LeanS7CommPlus.Browse
import LeanS7CommPlus.BlockLookup
import LeanS7CommPlus.NamedValues

/-!
# The commands both command-line clients run

`s7commplus-lean-cli` (plain and SessionKey sessions) and `s7commplus-lean-tls-cli` (TLS
sessions) differ only in how they open the session. Both parse the same commands
(`parseCommand`) and the same batch limits (`parseLimits`), and run them on any
`PlcSession` (`runCommand`), so each command prints the same thing over either
transport:

    read DB START SIZE                 the bytes as hex
    write DB START HEX
    browse                             "number name" per data block
    cpu-state                          RUN, STOP or UNKNOWN
    station-name                       the station name, or an empty line without one
    network-parameters                 the interface X1's address, mask, router and device name
    block-properties RID               one "field value" line per property sent
    properties DB|FB|FC|OB BLOCK       the same of a block given by its name or number
    explore-xml RID ZLIB_DICTS_DIR     the first zlib document of the object's EXPLORE reply
    identify                           one "field value" line per identification field read
    clock                              the PLC clock in nanoseconds since 1970 UTC
    read-lids AREA LID...              the datatype and the value's bytes
    type-of AREA                       the type-info id of an access area
    type-info                          every type object and its members
    symbols [BLOCK...]                 every tag of every data block and process area, or of the
                                       data blocks with these names or numbers
    read-tag BLOCK.TAG                 a tag's datatype and bytes
    read-multi DB:START:SIZE...        one line per range
    write-multi DB:START:HEX...        one line per item
    read-lids-multi AREA:LID:LID...    one line per variable
    write-lids-multi AREA:LID:LID=HEX...  one line per variable
    read-tags BLOCK.TAG...             one line per tag
    write-tags BLOCK.TAG=HEX...        one line per tag
    set-clock NS --allow-control       set the clock (nanoseconds since 1970 UTC)
    set-operating-state STOP|RUN --allow-control   change the operating state and wait for it
    subscribe COUNT AREA:LID:LID...    COUNT notifications, "REF=HEX" or "REF=error STATUS"
                                       per item, then unsubscribe
    alarms                             the active alarms: a count, then one line per alarm
    subscribe-alarms COUNT             COUNT alarm notifications, then unsubscribe
    alarm-messages                     the active alarms with their texts filled in, also from text lists
    tag-details [BLOCK...]             retain, accessible, writable and visible of each tag
    cycle-time | memory-usage | limits what the CPU says of itself, one "field value" line each
    languages                          the LCIDs of the project languages
    text-lists [LCID...]               the text lists
    alarm-texts [LCID...]              the texts of every alarm the program can raise
    alarm-classes                      the alarm classes of the program
    program-structure                  the blocks and tag tables with their folders
    snapshot DB                        every value of a data block at once
    traces | stored-traces             the trace jobs, and the measurements on the memory card
    load-snapshot DB TYPEINFO STAMP CLASSIC RETAIN VOLATILE --allow-control   write a snapshot back
    reset-to-start-values DB --allow-control
    create-trace NAME REQUEST TRIGGER INTERPRETATION SIZE --allow-control
    enable-trace ID on|off --allow-control
    delete-trace ID --allow-control    delete-stored-trace ID --allow-control
    watch-block COUNT NAME REQUEST TRIGGER --allow-control   COUNT reports of a block watch, then end it

`set-clock`, `set-operating-state` and the commands above with `--allow-control` change the
controller and run only with `--allow-control` after them.

The multi-item commands read or write every item in as few requests as the limits allow
and print, per item in order, the bytes as hex (`read-multi`), the datatype and bytes
(`read-lids-multi`, `read-tags`), `ok` (`write-multi`, `write-lids-multi`, which writes
each value as a BLOB, `write-tags`, which writes each tag's bytes in the PValue form of its
software datatype, as s7commplus `write_tags`), or `error 0xCODE` with the PLC's error for that item. They exit 0
when some items fail. `--max-items N` and `--max-request-bytes N` set the limits
(defaults 50 and 900, as in s7commplus; 0 turns a limit off).

Areas and LIDs are decimal or `0x` hex, as s7commplus's `browse()` gives them in
`access_sequence`: a data block's area is `0x8A0E0000` plus its number; I, Q and M are
80, 81 and 82. Return values and PLC error codes print as `0x` and upper-case hex.
-/

namespace LeanS7CommPlus.Cli

open LeanS7 LeanS7CommPlus

def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

def parseHex (text : String) : Option ByteArray := do
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | high :: low :: rest => do
      let h ← hexValue high
      let l ← hexValue low
      pure (UInt8.ofNat (h * 16 + l) :: (← go rest))
    | _ => none
  pure (← go text.toList).toByteArray

def toHex (data : ByteArray) : String :=
  String.join (data.toList.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length == 1 then '0' :: digits else digits))

/-- An alarm record as the CLI and the decoder oracle print it:
    `ID|ALLSTATES|DOMAIN|TYPE|SEQUENCE|NAME|STATE|TIMESTAMP|ACK|HMI|VALUES|TEXTS`. -/
def alarmRecordText (r : AlarmRecord) : String :=
  let opt (v : Option Int) : String := v.elim "-" toString
  let texts := ",".intercalate (r.texts.map fun t =>
    s!"{t.languageId}=" ++ "/".intercalate ((t.infoText :: t.alarmText :: t.additionalTexts).map toHex))
  "|".intercalate [toString r.cpuAlarmId, toString r.allStatesInfo, toString r.domain,
    toString r.messageType, toString r.sequenceCounter, r.name.elim "?" toHex, r.state,
    opt r.timestamp, opt r.acknowledgeTimestamp, toHex r.hmiInfo,
    ",".intercalate (r.associatedValues.map toHex), texts]

/-- A decimal or `0x`-prefixed hexadecimal number. -/
def parseNumber (text : String) : Option Nat :=
  if text.startsWith "0x" || text.startsWith "0X" then
    match text.toList.drop 2 with
    | [] => none
    | digits => digits.foldlM (fun acc c => (acc * 16 + ·) <$> hexValue c) 0
  else text.toNat?

/-- The value of `--flag N` and the arguments without it. -/
def takeOption (flag : String) : List String → Option (Option Nat) × List String
  | [] => (none, [])
  | first :: rest =>
    if first == flag then
      match rest with
      | value :: more => (some value.toNat?, more)
      | [] => (some none, [])
    else
      let (found, others) := takeOption flag rest
      (found, first :: others)

/-- `--max-items N` and `--max-request-bytes N`, anywhere in the arguments: the limits
    (defaults 50 and 900) and the other arguments, or `none` for a value that is not a
    number. -/
def parseLimits (args : List String) : Option (BatchLimits × List String) :=
  let (maxItems, args) := takeOption "--max-items" args
  let (maxRequestBytes, args) := takeOption "--max-request-bytes" args
  match maxItems.getD (some 50), maxRequestBytes.getD (some 900) with
  | some maxItems, some maxRequestBytes => some ({ maxItems, maxRequestBytes }, args)
  | _, _ => none

/-- `--session-role N`, anywhere in the arguments: the ServerSession.Role to ask for (none
    without it, as s7commplus `session_role`) and the other arguments, or `none` for a value
    that is not a UInt32. -/
def parseSessionRole (args : List String) : Option (Option UInt32 × List String) :=
  match takeOption "--session-role" args with
  | (none, args) => some (none, args)
  | (some (some role), args) => if role < 2 ^ 32 then some (some (UInt32.ofNat role), args) else none
  | (some none, _) => none

/-- The limit options and the commands, for the usage lines. -/
def commandUsage : String :=
  "[--session-role N] [--max-items N] [--max-request-bytes N] HOST PORT (read DB START SIZE | write DB START HEX | " ++
    "browse | program-objects | cpu-state | station-name | network-parameters | block-properties RID [ZLIB_DICTS_DIR] | explore-xml RID ZLIB_DICTS_DIR | comments ZLIB_DICTS_DIR | identify | clock | read-lids AREA LID... | type-of AREA | type-info | symbols [BLOCK...] | read-tag BLOCK.TAG | " ++
    "read-multi DB:START:SIZE... | write-multi DB:START:HEX... | read-lids-multi AREA:LID:LID... | " ++
    "write-lids-multi AREA:LID:LID=HEX... | read-tags BLOCK.TAG... | write-tags BLOCK.TAG=HEX... | " ++
    "set-clock NS --allow-control | set-operating-state STOP|RUN --allow-control | subscribe COUNT AREA:LID:LID... | " ++
    "reconnect | subscribe-reconnect COUNT AREA:LID:LID... | alarms | subscribe-alarms COUNT | alarm-messages | " ++
    "tag-details [BLOCK...] | cycle-time | memory-usage | limits | languages | text-lists [LCID...] | alarm-texts [LCID...] | " ++
    "alarm-classes | program-structure | snapshot DB | traces | stored-traces | " ++
    "load-snapshot DB TYPEINFO STAMP CLASSIC RETAIN VOLATILE --allow-control | reset-to-start-values DB --allow-control | " ++
    "create-trace NAME REQUEST TRIGGER INTERPRETATION SIZE --allow-control | enable-trace ID on|off --allow-control | " ++
    "delete-trace ID --allow-control | delete-stored-trace ID --allow-control | " ++
    "watch-block COUNT NAME REQUEST TRIGGER --allow-control)"

/-- The commands on the program, its texts, the CPU and its jobs (`ProgramIO`). -/
inductive ProgramCommand where
  | alarmMessages
  | tagDetails (blocks : Option (List BlockName))
  | cycleTime
  | memoryUsage
  | limits
  | languages
  | textLists (languages : Option (List Nat))
  | alarmTexts (languages : Option (List Nat))
  | alarmClasses
  | structure
  | snapshot (db : UInt16)
  | traces
  | storedTraces
  deriving Repr

/-- Those that change the controller. -/
inductive JobCommand where
  | loadSnapshot (block : Snapshot.DataBlock)
  | resetToStartValues (db : UInt16)
  | createTrace (job : Traces.TraceJob)
  | enableTrace (trace : UInt32) (enabled : Bool)
  | deleteTrace (trace : UInt32)
  | deleteStoredTrace (trace : UInt32)
  | watchBlock (count : Nat) (job : Traces.WatchJob)

inductive Command where
  | read (db : UInt16) (start size : UInt32)
  | write (db : UInt16) (start : UInt32) (data : ByteArray)
  | browse
  | programObjects
  | cpuState
  | stationName
  | networkParameters
  | blockProperties (relationId : UInt32) (dictionaries : Option String)
  | comments (dictionaries : String)
  | exploreXml (relationId : UInt32) (dictionaries : String)
  | identify
  | clock
  | readLids (area : UInt32) (lids : List UInt32)
  | typeOf (area : UInt32)
  | typeInfo
  | symbols
  | symbolsOf (blocks : List BlockName)
  | readTag (tag : String)
  | readMulti (ranges : List (UInt16 × UInt32 × UInt32))
  | writeMulti (items : List (UInt16 × UInt32 × ByteArray))
  | readLidsMulti (variables : List (UInt32 × List UInt32))
  | writeLidsMulti (variables : List (UInt32 × List UInt32 × Value))
  | readTags (tags : List String)
  | writeTags (values : List (String × ByteArray))
  | readValues (names : List String)
  | copyValue (source target : String)
  | propertiesOf (type : BlockType) (block : BlockName)
  | setClock (nanoseconds : UInt64)
  | setOperatingState (request : OperatingStateRequest)
  | subscribe (count : Nat) (variables : List (UInt32 × List UInt32))
  | reconnect
  | subscribeReconnect (count : Nat) (variables : List (UInt32 × List UInt32))
  | alarms
  | subscribeAlarms (count : Nat)
  | program (command : ProgramCommand)
  | job (command : JobCommand)

/-- A number below `bound`. -/
def parseBelow (bound : Nat) (parse : String → Option Nat) (text : String) : Option Nat :=
  (parse text).bind fun value => if value < bound then some value else none

def parseDb (text : String) : Option UInt16 := (parseBelow (2 ^ 16) String.toNat? text).map UInt16.ofNat
def parseOffset (text : String) : Option UInt32 := (parseBelow (2 ^ 32) String.toNat? text).map UInt32.ofNat
def parseId (text : String) : Option UInt32 := (parseBelow (2 ^ 32) parseNumber text).map UInt32.ofNat

/-- `DB:START:REST` with REST parsed by `rest`. -/
def parseItem (rest : String → Option α) (text : String) : Option (UInt16 × UInt32 × α) :=
  match text.splitOn ":" with
  | [db, start, tail] => do pure (← parseDb db, ← parseOffset start, ← rest tail)
  | _ => none

/-- A data block as `symbols` takes it: by number when it is written in digits, else by name. -/
def parseBlockName (text : String) : BlockName :=
  match text.toNat? with
  | some number => .number number
  | none => .name text

/-- `AREA:LID:LID...`. -/
def parsePath (text : String) : Option (UInt32 × List UInt32) :=
  match text.splitOn ":" with
  | area :: lids@(_ :: _) => do pure (← parseId area, ← lids.mapM parseId)
  | _ => none

/-- LCIDs, or those of the project when none are given. -/
def parseLanguages : List String → Option (Option (List Nat))
  | [] => some none
  | languages => (languages.mapM (parseBelow (2 ^ 16) String.toNat?)).map some

def parseProgramCommand : List String → Option ProgramCommand
  | ["alarm-messages"] => some .alarmMessages
  | ["tag-details"] => some (.tagDetails none)
  | "tag-details" :: blocks => some (.tagDetails (some (blocks.map parseBlockName)))
  | ["cycle-time"] => some .cycleTime
  | ["memory-usage"] => some .memoryUsage
  | ["limits"] => some .limits
  | ["languages"] => some .languages
  | "text-lists" :: languages => (parseLanguages languages).map .textLists
  | "alarm-texts" :: languages => (parseLanguages languages).map .alarmTexts
  | ["alarm-classes"] => some .alarmClasses
  | ["program-structure"] => some .structure
  | ["snapshot", db] => (parseDb db).map .snapshot
  | ["traces"] => some .traces
  | ["stored-traces"] => some .storedTraces
  | _ => none

/-- Bytes as hex, with `-` for none. -/
def parseBytes (text : String) : Option ByteArray := if text == "-" then some .empty else parseHex text

def parseJobCommand : List String → Option JobCommand
  | ["load-snapshot", number, typeInfoRid, layoutStamp, classic, retain, volatile] => do
    let layoutStamp ← parseBelow (2 ^ 64) parseNumber layoutStamp
    pure (.loadSnapshot
      { number := ← parseDb number, typeInfoRid := ← parseId typeInfoRid, layoutStamp := UInt64.ofNat layoutStamp
        classic := ← parseBytes classic, retain := ← parseBytes retain, volatile := ← parseBytes volatile })
  | ["reset-to-start-values", db] => (parseDb db).map .resetToStartValues
  | ["create-trace", name, request, trigger, interpretation, size] => do
    pure (.createTrace { name, request := ← parseHex request, trigger := ← parseHex trigger
                         interpretation := ← parseHex interpretation, bufferSize := ← parseId size })
  | ["enable-trace", trace, "on"] => (parseId trace).map (.enableTrace · true)
  | ["enable-trace", trace, "off"] => (parseId trace).map (.enableTrace · false)
  | ["delete-trace", trace] => (parseId trace).map .deleteTrace
  | ["delete-stored-trace", trace] => (parseId trace).map .deleteStoredTrace
  | ["watch-block", count, name, request, trigger] => do
    let count ← count.toNat?
    if count = 0 then none
    pure (.watchBlock count { name, request := ← parseHex request, trigger := ← parseHex trigger })
  | _ => none

def parseOtherCommand : List String → Option Command
  | ["read", db, start, size] => do pure (.read (← parseDb db) (← parseOffset start) (← parseOffset size))
  | ["write", db, start, hex] => do pure (.write (← parseDb db) (← parseOffset start) (← parseHex hex))
  | ["browse"] => some .browse
  | ["program-objects"] => some .programObjects
  | ["cpu-state"] => some .cpuState
  | ["station-name"] => some .stationName
  | ["network-parameters"] => some .networkParameters
  | ["block-properties", rid] => do pure (.blockProperties (← parseId rid) none)
  | ["block-properties", rid, dictionaries] => do pure (.blockProperties (← parseId rid) (some dictionaries))
  | ["comments", dictionaries] => some (.comments dictionaries)
  | ["explore-xml", rid, dictionaries] => do pure (.exploreXml (← parseId rid) dictionaries)
  | ["identify"] => some .identify
  | ["clock"] => some .clock
  | "read-lids" :: area :: lids@(_ :: _) => do pure (.readLids (← parseId area) (← lids.mapM parseId))
  | ["type-of", area] => do pure (.typeOf (← parseId area))
  | ["type-info"] => some .typeInfo
  | ["symbols"] => some .symbols
  | "symbols" :: blocks => some (.symbolsOf (blocks.map parseBlockName))
  | ["read-tag", tag] => some (.readTag tag)
  | "read-multi" :: ranges@(_ :: _) => (ranges.mapM (parseItem parseOffset)).map .readMulti
  | "write-multi" :: items@(_ :: _) => (items.mapM (parseItem parseHex)).map .writeMulti
  | "read-lids-multi" :: variables@(_ :: _) => (variables.mapM parsePath).map .readLidsMulti
  | "write-lids-multi" :: variables@(_ :: _) =>
    (variables.mapM fun (entry : String) =>
      match entry.splitOn "=" with
      | [path, hex] => do
        let (area, lids) ← parsePath path
        pure (area, lids, Value.scalar (.blob 0 (← parseHex hex)))
      | _ => none).map .writeLidsMulti
  | "read-tags" :: tags@(_ :: _) => some (.readTags tags)
  | "read-values" :: names@(_ :: _) => some (.readValues names)
  | ["copy-value", source, target] => some (.copyValue source target)
  | ["properties", type, block] => do
    let type ← match type with
      | "DB" => some BlockType.db
      | "FB" => some .fb
      | "FC" => some .fc
      | "OB" => some .ob
      | "SFB" => some .sfb
      | "SFC" => some .sfc
      | _ => none
    pure (.propertiesOf type (parseBlockName block))
  | ["alarms"] => some .alarms
  | ["subscribe-alarms", count] => do
    let count ← count.toNat?
    if count = 0 then none
    pure (.subscribeAlarms count)
  | "subscribe" :: count :: variables@(_ :: _) => do
    let count ← count.toNat?
    if count = 0 then none
    pure (.subscribe count (← variables.mapM parsePath))
  | ["reconnect"] => some .reconnect
  | "subscribe-reconnect" :: count :: variables@(_ :: _) => do
    let count ← count.toNat?
    if count = 0 then none
    pure (.subscribeReconnect count (← variables.mapM parsePath))
  | "write-tags" :: values@(_ :: _) =>
    (values.mapM fun (entry : String) =>
      match entry.splitOn "=" with
      | [tag, hex] => do pure (tag, ← parseHex hex)
      | _ => none).map .writeTags
  | args => (parseProgramCommand args).map .program

/-- The commands that change the controller's clock, operating state, start values or jobs, without the
    `--allow-control` that must follow them. -/
def parseControlCommand : List String → Option Command
  | ["set-clock", nanoseconds] => do
    let value ← nanoseconds.toNat?
    if value < 2 ^ 64 then some (.setClock (UInt64.ofNat value)) else none
  | ["set-operating-state", "STOP"] => some (.setOperatingState .stop)
  | ["set-operating-state", "RUN"] => some (.setOperatingState .run)
  | args => (parseJobCommand args).map .job

/-- Whether a command changes the controller's clock or operating state, loads a data block or works on jobs. -/
def Command.needsAllowControl : Command → Bool
  | .setClock .. | .setOperatingState .. | .job .. => true
  | _ => false

/-- A command line: `set-clock`, `set-operating-state` and a `JobCommand` only with `--allow-control`
    after them, every other command without it. -/
def parseCommand (args : List String) : Option Command :=
  match args.getLast? with
  | some "--allow-control" => parseControlCommand args.dropLast
  | _ => (parseOtherCommand args).filter (!·.needsAllowControl)

/-- Text as UTF-8, or its bytes as hex when they are not UTF-8. -/
def textOf (utf8 : ByteArray) : String := (String.fromUTF8? utf8).getD (toHex utf8)

/-- One `field value` line per property the block sent, then its type and, for a data
    block without an IdentES document, its kind. Texts are keyed by their LCID. -/
def blockPropertiesLines (p : BlockProperties) : List String :=
  let number (field : String) (value : Option Nat) := value.toList.map fun v => s!"{field} {v}"
  let time (field : String) (value : Option UInt64) := value.toList.map fun v => s!"{field} {v.toNat}"
  let texts (field : String) (entries : List (UInt32 × ByteArray)) :=
    entries.map fun (lcid, text) => s!"{field} {lcid.toNat} {textOf text}"
  [s!"type {p.blockType.getD s!"class {p.classId.toNat}"}"] ++ (if p.isFailsafe then ["failsafe yes"] else []) ++
    p.name.toList.map (fun name => s!"name {decodeName name}") ++
    number "number" p.number ++ number "language" p.language ++
    number "load-memory" p.loadMemory ++ number "work-memory" p.workMemory ++
    time "code-modified" p.codeModified ++ time "interface-modified" p.interfaceModified ++
    time "data-modified" p.dataModified ++ time "last-loaded" p.lastLoaded ++
    texts "title" p.title ++ texts "comment" p.comment ++
    p.typeInfoRid.toList.map (fun rid => s!"type-info {showCode rid.toUInt64}") ++
    p.dataBlockKind.toList.map (fun kind => s!"db-kind {kind.name}")

/-- A comment field on one line: backslash, tab, line feed and carriage return escaped. -/
def escapeField (text : String) : String :=
  String.join (text.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '\t' then "\\t" else if c == '\n' then "\\n"
    else if c == '\r' then "\\r" else c.toString)

/-- The preset dictionaries: every `.xml` file in `directory` (s7commplus/zlib_dicts/, which
    is LGPL-3.0 and not part of this package), without the line feeds that end the file, as
    s7commplus loads them. -/
def readDictionaries (directory : System.FilePath) : IO (List ByteArray) := do
  let entries ← directory.readDir
  let files := (entries.toList.map (·.path)).filter (·.extension == some "xml")
  files.mapM fun file => do
    let data ← IO.FS.readBinFile file
    pure ⟨(data.toList.reverse.dropWhile (· == 0x0a)).reverse.toArray⟩

/-- `blockPropertiesLines` without the kind, then what the IdentES document adds: the
    header fields, and for a data block its `DatablockType`, its kind and the FB or UDT it
    copies. -/
def blockDetailsLines (p : BlockProperties) (d : BlockDetails) : List String :=
  let field (name : String) (value : Option String) := value.toList.map fun v => s!"{name} {escapeField v}"
  (blockPropertiesLines p).filter (!·.startsWith "db-kind ") ++
    field "author" d.author ++ field "family" d.family ++ field "user-defined-id" d.userDefinedId ++
    field "version" d.version ++ field "datablock-type" d.dataBlockType ++
    field "db-kind" (d.dataBlockKind.map (·.name)) ++ field "db-type-name" d.typeName ++
    field "db-type-number" (d.typeNumber.map toString)

/-- An I&M text field as s7commplus reads it: ASCII, other bytes as `?`, without the
    spaces and zero bytes around it. -/
def imText (field : ByteArray) : String :=
  let chars := field.toList.map fun b => if b.toNat < 128 then Char.ofNat b.toNat else '?'
  let pad (c : Char) := c == ' ' || c == '\x00'
  String.ofList ((chars.dropWhile pad).reverse.dropWhile pad).reverse

/-- One `field value` line per identification field the controller gave. -/
def identificationLines (i : Identification) : List String :=
  let texts (names : List String) (fields : Option (List ByteArray)) :=
    (names.zip (fields.getD [])).map fun (name, field) => s!"{name} {imText field}"
  (i.im0.toList.flatMap fun im0 =>
    let (major, minor, patch) := im0.firmware
    [s!"order-number {imText im0.orderNumber}", s!"serial-number {imText im0.serialNumber}",
     s!"hardware-revision {im0.hardwareRevision.toNat}",
     s!"firmware {Char.ofNat im0.firmwarePrefix.toNat}{major.toNat}.{minor.toNat}.{patch.toNat}"]) ++
    texts ["plant-designation", "location"] i.im1 ++ texts ["installation-date"] i.im2 ++
    texts ["additional-information"] i.im3 ++
    i.moduleName.toList.map (fun name => s!"module-name {name}")

/-- A value as its datatype and bytes. -/
def valueLine (value : Value) : String :=
  s!"0x{toHex (bytes #[value.datatype])} {toHex value.rawBytes}"

/-- One line per read result: the datatype and bytes, or the item's PLC error. -/
def resultLine (result : ItemResult) : String :=
  match result with
  | .ok value => valueLine value
  | .error code => s!"error {showCode code}"

/-- A value read by name as text: a struct as `{.member=VALUE;}` with an array index as
    `[I]=VALUE;`, an array as `[VALUE;]`, a date and time as its fields behind `@`, a string's
    bytes or UTF-16 units in hex behind `x` or `u`, and bytes without a value of their type
    behind `?`. -/
def valueText (value : TagStructures.Tree TagStructures.LeafValue) : String :=
  match value with
  | .leaf (.value (.chars bytes)) => "x" ++ toHex bytes.toByteArray
  | .leaf (.value (.wchars units)) =>
    "u" ++ toHex (units.flatMap fun unit => [UInt8.ofNat (unit / 256), UInt8.ofNat (unit % 256)]).toByteArray
  | .leaf (.value value) => value.text
  | .leaf (.raw bytes) => "?" ++ toHex bytes.toByteArray
  | .moment m => "@" ++ ":".intercalate (m.fields.map toString)
  | .dict members =>
    "{" ++ String.join (members.attach.map fun ⟨(step, child), _⟩ => step.render ++ "=" ++ valueText child ++ ";") ++ "}"
  | .list elements => "[" ++ String.join (elements.attach.map fun ⟨child, _⟩ => valueText child ++ ";") ++ "]"
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    simp only [Prod.mk.sizeOf_spec] at this
    simp only [TagStructures.Tree.dict.sizeOf_spec]
    omega
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    simp only [TagStructures.Tree.list.sizeOf_spec]
    omega

/-- One line per written item: `ok`, or its PLC error. -/
def writtenLine (error : Option UInt64) : String :=
  match error with
  | none => "ok"
  | some code => s!"error {showCode code}"

/-- Arguments split at `;` arguments. -/
def splitCommands : List String → List String → List (List String)
  | [], current => [current.reverse]
  | ";" :: rest, current => current.reverse :: splitCommands rest []
  | arg :: rest, current => splitCommands rest (arg :: current)

/-- Commands separated by `;` arguments, each parsed by `parseCommand`. -/
def parseCommands (args : List String) : Option (List Command) :=
  (splitCommands args []).mapM parseCommand

/-- The commands s7commplus runs once more after reconnecting when `auto_reconnect` is on
    and the connection dropped: the reads it decorates with `_retry_on_dropped_connection`
    (`db_read`, `db_read_multi`, `read_symbolic`, `read_symbolic_multi`, `read_tag`,
    `read_tags`, `read_values`, `get_cpu_state`, `read_identification`, `get_plc_time`, `browse` and those
    of a `ProgramCommand`). No write
    is ever run again. -/
def Command.retriedOnDrop : Command → Bool
  | .read .. | .readMulti .. | .readLids .. | .readLidsMulti .. | .readTag .. | .readTags .. | .readValues ..
  | .cpuState | .identify | .clock | .browse | .program .. => true
  | _ => false

def notificationLine (notification : Notification) : String :=
  " ".intercalate (notification.items.map fun
    | .value reference value | .valueVlq reference value => s!"{reference}={toHex value.rawBytes}"
    | .error status reference => s!"{reference}=error {status}")

/-- What the commands need: a session's operations (`SessionOps`) and the session-level
    ones beyond them, a clock for waiting on an operating state, and output, in any monad.
    `PlcSession.cliOps` gives a session's own in `IO`. -/
structure CliOps (σ : Type) (m : Type → Type) extends SessionOps σ m where
  exploreRaw : σ → UInt32 → List UInt32 → m (σ × ByteArray)
  reconnect : σ → m σ
  resubscribe : σ → m (σ × List (Nat × UInt32) × List (Nat × String))
  subscribe : σ → List Subscription.RefItem → SubscriptionOptions → m (σ × UInt32)
  receiveNotification : σ → Option UInt32 → m (σ × Notification)
  unsubscribe : σ → UInt32 → m σ
  readAlarms : σ → m (σ × List AlarmRecord)
  subscribeAlarms : σ → AlarmOptions → m (σ × UInt32)
  receiveAlarmNotification : σ → m (σ × AlarmEvent)
  unsubscribeAlarms : σ → UInt32 → m σ
  createWatch : σ → Traces.WatchJob → m (σ × Traces.Watch)
  receiveWatchResult : σ → Traces.Watch → m (σ × Traces.WatchResult)
  deleteWatch : σ → Traces.Watch → m σ
  clock : Clock m
  /-- Print a line of output. -/
  println : String → m Unit
  /-- Flush the output. -/
  flush : m Unit
  /-- The preset dictionaries in a directory (`readDictionaries`). -/
  dictionariesIn : System.FilePath → m (List ByteArray)

/-- A session's commands in `IO`: its own operations, the system clock and standard output. -/
def PlcSession.cliOps (σ : Type) [PlcSession σ] : CliOps σ IO :=
  { PlcSession.ops σ with
    exploreRaw := PlcSession.exploreRaw
    reconnect := PlcSession.reconnect
    resubscribe := PlcSession.resubscribe
    subscribe := PlcSession.subscribe
    receiveNotification := PlcSession.receiveNotification
    unsubscribe := PlcSession.unsubscribe
    readAlarms := PlcSession.readAlarms
    subscribeAlarms := PlcSession.subscribeAlarms
    receiveAlarmNotification := PlcSession.receiveAlarmNotification
    unsubscribeAlarms := PlcSession.unsubscribeAlarms
    createWatch := PlcSession.createWatch
    receiveWatchResult := PlcSession.receiveWatchResult
    deleteWatch := PlcSession.deleteWatch
    clock := ioClock
    println := IO.println
    flush := do (← IO.getStdout).flush
    dictionariesIn := readDictionaries }

/-! ## The lines of the program commands -/

/-- Fields behind each other on a line, each escaped. -/
def row (fields : List String) : String := "\t".intercalate (fields.map escapeField)

def yesNo (value : Bool) : String := if value then "yes" else "no"
def orDash (value : Option String) : String := value.getD "-"
def utf8 (raw : ByteArray) : String := String.ofList (AlarmText.utf8Text raw)
def bytesText (raw : ByteArray) : String := if raw.size = 0 then "-" else toHex raw

def fieldLines (fields : List (String × Option Int)) : List String :=
  fields.filterMap fun (name, value) => value.map fun v => s!"{name} {v}"

def cycleTimeLines (t : CpuUsage.CycleTime) : List String :=
  fieldLines [("current", t.current), ("shortest", t.shortest), ("longest", t.longest), ("minimum", t.minimum),
    ("monitoring", t.monitoring)]

def memoryLines (m : CpuUsage.MemoryUsage) : List String :=
  [("load", m.load), ("work", m.work), ("code", m.code), ("data", m.data), ("retain", m.retain)].filterMap fun (name, area) =>
    area.map fun a => s!"{name} {a.total} {a.used}"

def limitsLines (l : CpuUsage.Limits) : List String :=
  fieldLines [("tags-per-read", l.tagsPerRead), ("tags-per-write", l.tagsPerWrite), ("subscriptions", l.subscriptions),
    ("subscriptions-free", l.subscriptionsFree), ("subscribed-tags", l.subscribedTags),
    ("subscribed-tags-free", l.subscribedTagsFree), ("subscription-memory", l.subscriptionMemory),
    ("subscription-memory-free", l.subscriptionMemoryFree)]

def textListLines (t : TextLibrary.TextLists) : List String :=
  (t.names.map fun (name, number) => row ["name", name, toString number]) ++
    t.lists.flatMap fun list => list.texts.map fun (value, text) =>
      row [toString list.number, toString list.languageId, toString value, utf8 text]

/-- The texts of an alarm that are not empty: `info`, `alarm` and `additional1` to `additional9`. -/
def alarmTextFields (texts : AlarmTexts) : List (String × ByteArray) :=
  (("info", texts.infoText) :: ("alarm", texts.alarmText) ::
    texts.additionalTexts.mapIdx fun i text => (s!"additional{i + 1}", text)).filter (·.2.size ≠ 0)

def alarmTextLines (found : List (Nat × List (Nat × AlarmTexts))) : List String :=
  found.flatMap fun (language, alarms) => alarms.flatMap fun (id, texts) =>
    (alarmTextFields texts).map fun (kind, text) => row [toString id, toString language, kind, utf8 text]

def alarmClassLines (c : AlarmClasses.AlarmClass) : List String :=
  let names (kind : String) (texts : List (Int × String)) := texts.map fun (lcid, text) => row [kind, toString c.id, toString lcid, text]
  row ["class", toString c.id, c.name, orDash (c.priority.map toString), orDash (c.acknowledge.map yesNo)] ::
    names "display-name" c.displayNames ++ names "short-name" c.shortNames

def programLines (p : ProgramStructure.Program) : List String :=
  let folder (names : List String) := "/".intercalate names
  (p.blocks.map fun b => row ["block", toString b.relationId, b.blockType, toString b.number, b.name, b.subtype, b.language,
    b.modified, folder b.folder]) ++
    p.tagTables.map fun t => row ["tag-table", t.name, t.modified, folder t.folder]

def snapshotLines (b : Snapshot.DataBlock) : List String :=
  [s!"type-info {showCode b.typeInfoRid.toUInt64}", s!"layout-stamp {showCode b.layoutStamp}", s!"classic {bytesText b.classic}",
   s!"retain {bytesText b.retain}", s!"volatile {bytesText b.volatile}"]

def traceLine (t : Traces.Trace) : String :=
  row [showCode t.objectId.toUInt64, t.name, orDash (t.enabled.map yesNo), orDash (t.permanent.map yesNo),
    orDash (t.created.map (toString ·.toNat)), orDash (t.bufferSize.map toString), yesNo (Traces.completed t.result),
    bytesText t.request, bytesText t.trigger, bytesText t.interpretation, bytesText t.samples]

def measurementLine (t : Traces.Measurement) : String :=
  row [showCode t.objectId.toUInt64, t.name, orDash (t.activated.map (toString ·.toNat)),
    orDash (t.saved.map (toString ·.toNat)), orDash (t.sequenceNumber.map toString), orDash (t.bufferSize.map toString),
    bytesText t.request, bytesText t.trigger, bytesText t.interpretation, bytesText t.samples]

/-- An active alarm: its id, state and class, then each text with its values and text lists filled in. -/
def alarmMessageLines (lists : TextLibrary.TextLists) (r : AlarmRecord) : List String :=
  let info := AlarmClasses.hmiInfo r.hmiInfo.toList
  let number (field : AlarmClasses.HmiDetails → Nat) := orDash ((info.bind (·.details)).map fun d => toString (field d))
  row ["alarm", toString r.cpuAlarmId, r.state, number (·.alarmClass.toNat), number (·.producer.toNat),
      orDash (info.map (toString ·.priority.toNat))] ::
    (AlarmText.shownTexts r none (some lists.forAlarms)).flatMap fun texts =>
      [("info", texts.infoText), ("alarm", texts.alarmText)].filterMap fun (kind, text) =>
        if text.isEmpty then none else some (row [kind, toString r.cpuAlarmId, toString texts.languageId, text])

def tagDetailsLine (tag : Tag) : String :=
  row [tag.name, yesNo tag.retain, yesNo tag.accessible, yesNo tag.writable, yesNo tag.visible]

section Run
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- `count` notifications of a data subscription, each printed as it arrives. -/
def receiveNotificationsW (ops : CliOps σ m) (id : Option UInt32) (flush : Bool) : Nat → σ → m σ
  | 0, session => pure session
  | count + 1, session => do
    let (session, notification) ← ops.receiveNotification session id
    ops.println (notificationLine notification)
    if flush then ops.flush
    receiveNotificationsW ops id flush count session

/-- `count` alarm notifications, each printed as it arrives. -/
def receiveAlarmsW (ops : CliOps σ m) : Nat → σ → m σ
  | 0, session => pure session
  | count + 1, session => do
    let (session, event) ← ops.receiveAlarmNotification session
    ops.println (s!"{event.subscriptionId}:{event.sequenceNumber}:" ++
      ";".intercalate (event.alarms.map alarmRecordText))
    ops.flush
    receiveAlarmsW ops count session

/-- The preset dictionaries in `directory`, which must hold some. -/
def someDictionariesW (ops : CliOps σ m) (directory : String) : m (List ByteArray) := do
  let dictionaries ← ops.dictionariesIn directory
  if dictionaries.isEmpty then failW s!"no preset dictionaries in {directory}" else pure dictionaries

def printLines (ops : CliOps σ m) (lines : List String) : m Unit := do
  for line in lines do ops.println line

/-- Run a command on the program, its texts, the CPU or its jobs. -/
def runProgramW (ops : CliOps σ m) (session : σ) : ProgramCommand → m σ
  | .alarmMessages => do
    let (session, lists) ← ops.readTextLists session
    let (session, alarms) ← ops.readAlarms session
    printLines ops (alarms.flatMap (alarmMessageLines lists))
    pure session
  | .tagDetails none => do
    let (session, tags) ← ops.allTags session
    printLines ops (tags.map tagDetailsLine)
    pure session
  | .tagDetails (some blocks) => do
    let (session, tags) ← ops.tagsOf session blocks
    printLines ops (tags.map tagDetailsLine)
    pure session
  | .cycleTime => do
    let (session, found) ← ops.readCycleTime session
    printLines ops (cycleTimeLines found)
    pure session
  | .memoryUsage => do
    let (session, found) ← ops.readMemoryUsage session
    printLines ops (memoryLines found)
    pure session
  | .limits => do
    let (session, found) ← ops.readLimits session
    printLines ops (limitsLines found)
    pure session
  | .languages => do
    let (session, found) ← ops.readLanguages session
    printLines ops (found.map toString)
    pure session
  | .textLists languages => do
    let (session, found) ← ops.readTextLists session languages
    printLines ops (textListLines found)
    pure session
  | .alarmTexts languages => do
    let (session, found) ← ops.readAlarmTexts session languages
    printLines ops (alarmTextLines found)
    pure session
  | .alarmClasses => do
    let (session, found) ← ops.readAlarmClasses session
    printLines ops (found.flatMap alarmClassLines)
    pure session
  | .structure => do
    let (session, found) ← ops.readProgramStructure session
    printLines ops (programLines found)
    pure session
  | .snapshot db => do
    let (session, found) ← ops.takeSnapshot session db
    printLines ops (snapshotLines found)
    pure session
  | .traces => do
    let (session, found) ← ops.readTraces session true
    printLines ops (found.map traceLine)
    pure session
  | .storedTraces => do
    let (session, found) ← ops.readMeasurements session true
    printLines ops (found.map measurementLine)
    pure session

/-- `count` reports of a block watch, each printed as it arrives. -/
def receiveWatchW (ops : CliOps σ m) (watch : Traces.Watch) : Nat → σ → m σ
  | 0, session => pure session
  | count + 1, session => do
    let (session, result) ← ops.receiveWatchResult session watch
    ops.println s!"{result.sequenceNumber} {orDash (result.enabled.map yesNo)} {bytesText result.data}"
    ops.flush
    receiveWatchW ops watch count session

/-- Run a command that loads a data block or works on jobs. -/
def runJobW (ops : CliOps σ m) (limits : BatchLimits) (session : σ) : JobCommand → m σ
  | .loadSnapshot block => do
    let session ← ops.loadSnapshot session block limits.maxRequestBytes
    ops.println "ok"
    pure session
  | .resetToStartValues db => do
    let session ← ops.resetToStartValues session db limits.maxRequestBytes
    ops.println "ok"
    pure session
  | .createTrace job => do
    let (session, trace) ← ops.createTrace session job
    ops.println (showCode trace.toUInt64)
    pure session
  | .enableTrace trace enabled => do
    let session ← ops.setTraceEnabled session trace enabled
    ops.println "ok"
    pure session
  | .deleteTrace trace => do
    let session ← ops.deleteTrace session trace
    ops.println "ok"
    pure session
  | .deleteStoredTrace trace => do
    let session ← ops.deleteMeasurement session trace
    ops.println "ok"
    pure session
  | .watchBlock count job => do
    let (session, watch) ← ops.createWatch session job
    let session ← receiveWatchW ops watch count session
    ops.deleteWatch session watch

/-- Run a command on an open session and print its output, in any monad. -/
def runCommandW (ops : CliOps σ m) (limits : BatchLimits) (session : σ) : Command → m σ
  | .read db start size => do
    let (session, data) ← ops.readDb session db start size
    ops.println (toHex data)
    pure session
  | .write db start data => ops.writeDb session db start data
  | .browse => do
    let (session, blocks) ← ops.listDataBlocks session
    for (_, name, number) in blocks do
      ops.println s!"{number} {name}"
    pure session
  | .programObjects => do
    let (session, items) ← ops.explore session 3 programObjectAttributes
    for o in programObjects items do
      let opt (v : Option Nat) := (v.map toString).getD "-"
      let bit (b : Bool) := if b then "1" else "0"
      ops.println s!"{showCode o.relationId.toUInt64} {o.classId.toNat} {opt o.number} {opt o.language} {bit o.knowhowProtected} {bit o.unlinked} {escapeField o.name}"
    pure session
  | .cpuState => do
    let (session, state) ← ops.readCpuState session
    ops.println state.name
    pure session
  | .stationName => do
    let (session, name) ← ops.readStationName session
    ops.println (escapeField (name.getD ""))
    pure session
  | .networkParameters => do
    let (session, p) ← ops.readNetworkParameters session
    ops.println s!"address {p.address.text}"
    ops.println s!"mask {p.mask.text}"
    ops.println s!"router {p.router.text}"
    match p.deviceName with
    | some name => ops.println s!"device-name {String.ofList (name.map fun b => Char.ofNat b.toNat)}"
    | none => pure ()
    pure session
  | .blockProperties relationId none => do
    let (session, properties) ← ops.readBlockProperties session relationId
    for line in blockPropertiesLines properties do
      ops.println line
    pure session
  | .blockProperties relationId (some directory) => do
    let dictionaries ← someDictionariesW ops directory
    let (session, items) ← ops.explore session relationId blockPropertyAttributes
    match blockDetails dictionaries relationId items with
    | .error message => failW message
    | .ok (properties, d) => do
      for line in blockDetailsLines properties d do
        ops.println line
      pure session
  | .comments directory => do
    let dictionaries ← someDictionariesW ops directory
    let (session, items) ← ops.explore session 3 Comments.attributes
    match Comments.collect dictionaries items with
    | .error message => failW s!"comments: {message}"
    | .ok resolved => do
      for (name, texts) in resolved.entries do
        for (language, text) in texts do
          ops.println s!"{escapeField name}\t{escapeField language}\t{escapeField text}"
      pure session
  | .exploreXml relationId directory => do
    let dictionaries ← someDictionariesW ops directory
    let (session, payload) ← ops.exploreRaw session relationId []
    match ExploreXml.findAndDecompress dictionaries payload with
    | .error message => failW s!"explore-xml: {message}"
    | .ok none => do ops.println "none"; pure session
    | .ok (some text) => do ops.println (escapeField text); pure session
  | .identify => do
    let (session, identification) ← ops.readIdentification session
    for line in identificationLines identification do
      ops.println line
    pure session
  | .clock => do
    let (session, nanoseconds) ← ops.readClock session
    ops.println s!"{nanoseconds.toNat}"
    pure session
  | .readLids area lids => do
    let (session, value) ← ops.readSymbolic session area lids
    ops.println (valueLine value)
    pure session
  | .typeOf area => do
    let (session, id) ← ops.typeInfoId session area
    ops.println s!"{id}"
    pure session
  | .typeInfo => do
    let (session, objects) ← ops.typeInformation session
    for object in objects do
      ops.println s!"type {object.relationId}"
      for (element, name) in object.vartypes.zip (object.varnames ++
          List.replicate (object.vartypes.length - object.varnames.length) ByteArray.empty) do
        ops.println s!"  {element.lid} {element.softdatatype} {element.kind} {nameText name}"
    pure session
  | .symbols => do
    let (session, all) ← ops.allTags session
    for tag in all do
      ops.println s!"{tag.name} {accessSequence tag.area tag.lids} {tag.softdatatype}"
    pure session
  | .symbolsOf blocks => do
    let (session, tags) ← ops.tagsOf session blocks
    for tag in tags do
      ops.println s!"{tag.name} {accessSequence tag.area tag.lids} {tag.softdatatype}"
    pure session
  | .readTag tag => do
    let (session, value) ← ops.readTag session tag
    ops.println (valueLine value)
    pure session
  | .readMulti ranges => do
    let (session, results) ← ops.readDbMulti session ranges limits
    for result in results do
      ops.println (match result with
        | .ok data => toHex data
        | .error code => s!"error {showCode code}")
    pure session
  | .writeMulti items => do
    let (session, errors) ← ops.writeDbMulti session items limits
    for error in errors do ops.println (writtenLine error)
    pure session
  | .readLidsMulti variables => do
    let (session, results) ← ops.readSymbolicMulti session variables limits
    for result in results do ops.println (resultLine result)
    pure session
  | .writeLidsMulti variables => do
    let (session, errors) ← ops.writeSymbolicMulti session variables limits
    for error in errors do ops.println (writtenLine error)
    pure session
  | .readTags tags => do
    let (session, results) ← ops.readTags session tags limits
    for result in results do ops.println (resultLine result)
    pure session
  | .writeTags values => do
    let (session, errors) ← ops.writeTags session values limits
    for error in errors do ops.println (writtenLine error)
    pure session
  | .readValues names => do
    let (session, values) ← ops.readValues session names limits
    for value in values do ops.println (valueText value)
    pure session
  | .copyValue source target => do
    let (session, values) ← ops.readValues session [source] limits
    match values with
    | [value] => do
      let session ← ops.writeValues session [(target, value)] limits
      ops.println "ok"
      pure session
    | _ => failW s!"no value {source}"
  | .propertiesOf type block => do
    let (session, properties) ← ops.readProperties session type block
    for line in blockPropertiesLines properties do
      ops.println line
    pure session
  | .setClock nanoseconds => do
    let session ← ops.setClock session nanoseconds
    ops.println "ok"
    pure session
  | .setOperatingState request => do
    let session ← ops.setOperatingState ops.clock session request
    ops.println "ok"
    pure session
  | .subscribe count variables => do
    -- A 20 ms cycle, as the port CLIs subscribe, so changes show up quickly.
    let (session, id) ← ops.subscribe session (variables.map subscriptionItem) { cycleMs := 20 }
    let session ← receiveNotificationsW ops (some id) true count session
    ops.unsubscribe session id
  | .reconnect => ops.reconnect session
  | .subscribeReconnect count variables => do
    let (session, id) ← ops.subscribe session (variables.map subscriptionItem) { cycleMs := 20 }
    let session ← receiveNotificationsW ops (some id) false count session
    let session ← ops.reconnect session
    let (session, restored, failed) ← ops.resubscribe session
    for (old, new) in restored do ops.println s!"restored {old} {new.toNat}"
    for (old, message) in failed do ops.println s!"failed {old} {message}"
    match restored.find? (·.1 == id.toNat) with
    | none => failW "the subscription was not restored"
    | some (_, newId) => do
      let session ← receiveNotificationsW ops (some newId) false count session
      ops.flush
      ops.unsubscribe session newId
  | .alarms => do
    let (session, alarms) ← ops.readAlarms session
    ops.println s!"{alarms.length} alarms"
    for alarm in alarms do ops.println (alarmRecordText alarm)
    pure session
  | .subscribeAlarms count => do
    let (session, id) ← ops.subscribeAlarms session {}
    let session ← receiveAlarmsW ops count session
    ops.unsubscribeAlarms session id
  | .program command => runProgramW ops session command
  | .job command => runJobW ops limits session command

end Run

/-- Run a command on an open session and print its output. -/
def runCommand {σ : Type} [PlcSession σ] (session : σ) (limits : BatchLimits) (command : Command) : IO σ :=
  runCommandW (PlcSession.cliOps σ) limits session command

/-- A lost connection, as s7commplus's `S7ConnectionError`: a disconnect or a socket
    failure, not a timeout. Windows reports a send on a reset socket as an invalid
    argument carrying an OS code (libuv's ENOTCONN, 4053); the client's own input errors
    carry code 0. -/
def connectionLost (error : IO.Error) : Bool :=
  match error with
  | .invalidArgument _ code _ => code != 0
  -- On macOS a reset seen by a receive with a deadline (Std's `Selectable.one`) came back
  -- as a user error holding the socket error's text (CI run of 2026-12-15).
  | .userError message => message.startsWith "resource vanished (error code: "
  | _ =>
    match classifyClientError error with
    | .disconnected | .transport => true
    | _ => false

/-- Run a command; with auto-reconnect a read that finds the connection dropped
    reconnects and runs once more (`Lifecycle.withAutoReconnect`). `state` is the client a
    session holds, and `change` changes it: the session itself for the plain client, the one
    inside TLS for the TLS client. -/
def runWithAutoReconnect {σ : Type} [PlcSession σ] (state : σ → Client) (change : σ → (Client → Client) → σ)
    (session : σ) (limits : BatchLimits) (command : Command) : IO σ := do
  let op : StateT σ IO (Lifecycle.Outcome Unit) := fun session => do
    try
      let session ← runCommand session limits command
      pure (.ok (), session)
    catch error =>
      if (state session).autoReconnect then
        IO.eprintln s!"auto-reconnect: command failed (connection lost: {connectionLost error}): {error}"
      pure (if connectionLost error then .dropped (toString error) else .failed (toString error), session)
  let onDrop (message : String) : StateT σ IO Lifecycle.Recovery := fun session => do
    let now ← IO.monoMsNow
    let client := state session
    let context : Lifecycle.DropContext :=
      { sameSession := true, hasParameters := client.parameters.isSome || client.tls.isSome,
        dependents := !client.registry.states.isEmpty || !client.registry.restorable.isEmpty ||
          !client.alarmIds.isEmpty,
        sinceLastAttemptMs := client.lastAutoReconnectMs.map (now - ·) }
    let decision := Lifecycle.recover context
    IO.eprintln s!"auto-reconnect: {reprStr decision} after: {message}"
    let attempted (client : Client) : Client := { client with lastAutoReconnectMs := some now }
    match decision with
    | .rebuild =>
      let session ← try PlcSession.reconnect (change session attempted)
        catch error => throw <| IO.userError s!"auto-reconnect failed: {error}"
      pure (.rebuild, change session attempted)
    | decision => pure (decision, session)
  let before := (state session).lastAutoReconnectMs
  let (outcome, session) ←
    (Lifecycle.withAutoReconnect (state session).autoReconnect command.retriedOnDrop op onDrop).run session
  -- A failure of the read run again on the new session says so.
  let again := if (state session).lastAutoReconnectMs != before then "after auto-reconnect: " else ""
  match outcome with
  | .ok () => pure session
  | .dropped message | .failed message => throw <| IO.userError (again ++ message)

/-- Run commands one after another on the same session, then close it. -/
def runCommands {σ : Type} [PlcSession σ] (state : σ → Client) (change : σ → (Client → Client) → σ)
    (close : σ → IO Unit) (session : σ) (limits : BatchLimits) (commands : List Command) : IO Unit := do
  let mut session := session
  for command in commands do
    session ← runWithAutoReconnect state change session limits command
    (← IO.getStdout).flush
  -- A PLC that resets the connection after a read leaves nothing to close.
  try close session catch _ => pure ()

end LeanS7CommPlus.Cli
