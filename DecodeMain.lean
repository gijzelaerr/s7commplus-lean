import LeanS7CommPlus

/-!
Decoder oracle for the differential fuzzer (integration/fuzz.py). Each input line is
`KIND HEX`; each output line is `ok RESULT CONSUMED` or `err`. RESULT is the value
in the Python reference's representation:

- `u32`, `u64`, `i32`, `i64`: a VLQ, as a decimal number;
- `pvalue`: a scalar PValue, as the hex of the bytes `decode_pvalue_to_bytes` returns
  (VLQ integers re-packed to their fixed width, BLOB and WSTRING as their bytes).
- `challenge`: a GetVarSubstreamed reply payload, as the hex of the challenge
  `_parse_get_var_substreamed_response` returns; CONSUMED is always 0.
- `level`: a GetVarSubstreamed reply payload, as the protection level
  `_parse_protection_level_response` returns; CONSUMED is always 0.
- `mode`: a ServerSessionVersion, as the legitimation exchange `extract_session_version_string`
  and `decide_legitimation_mode` pick (`legacy`, `new` or `none`); never `err`.
- `vartypes`: a vartype list (after its `0xAB` tag), as `LID:CRC:SDT:FLAGS:BITFLAGS` per
  element (decimal, the fields s7commplus `parse_vartype_list` reads), joined by `;`;
- `varnames`: a varname list (after its `0xAC` tag), as the hex of each name, joined by `,`.
- `notification`: a subscription notification from its opcode, as
  `ID:TICK:SEQUENCE:TIMESTAMP:COUNTER:VALUES:ERRORS` (decimal; TIMESTAMP is `-` when absent),
  VALUES as `REF=HEX` and ERRORS as `REF=STATUS`, each sorted by reference and joined by `,`,
  keeping the last of two items with the same reference, as the dictionaries of
  `parse_subscription_notification` do.
- `alarm`: an alarm notification from its opcode, which must take the whole input, as
  `ID:TICK:SEQUENCE:TIMESTAMP:COUNTER:ALARMS`, ALARMS being, for each object of the alarm
  class, `CPUALARMID/ALLSTATESINFO/DOMAIN/MESSAGETYPE/SEQUENCECOUNTER` joined by `,`
  (`alarmText`).
- `cpustate`: the reply to an EXPLORE of the CPU execution unit (return value, ExploreId,
  IntegrityId, object trees), as `RUN`, `STOP` or `UNKNOWN` (`readCpuState`).
- `blockprops`: the relation id of a block (four bytes) and the reply to an EXPLORE of it
  (return value, ExploreId, IntegrityId, object trees), as
  `TYPE/NAME/NUMBER/LANGUAGE/LOAD/WORK/CODE/INTERFACE/DATA/LOADED/TITLES/COMMENTS/TYPEINFO/KIND`
  (`blockProperties`): decimal numbers, `-` for an absent field, NAME as the hex of the
  WString's bytes, TITLES and COMMENTS as `LCID=HEX` joined by `,`, and KIND `?` for a data
  block whose IdentES document decides it, which is not modelled.
- `varreply`: a GetVarSubstreamed reply payload, as `DATATYPE/HEX` (decimal datatype, the
  value's bytes) (`decodeVariableReply`); CONSUMED is always 0.
- `clock`: the reply to a read of the PLC clock, as microseconds since 1970 (`decodeClockReply`).
- `im0`: an I&M0 record, as `ORDER/SERIAL/HARDWARE/FIRMWARE` (ORDER and SERIAL as hex, FIRMWARE
  as `V1.8.4`) (`decodeIm0`); `im1`, `im2`, `im3`: an I&M1, I&M2 or I&M3 record, as the hex of
  its text fields joined by `/` (`decodeImText`).
- `reflist`: a subscription's reference list attribute value (flags, datatype, count and
  VLQs), which must take the whole input, as `COUNTER|REF/AREA/LID.LID,...` (decimal)
  (`Subscription.decodeReferenceList`).
- `subreq`: not a decoder but the encoder check: a request spec (container, relation and cycle
  as UInt32, the credit limit bits as UInt16, the change counter, route mode and item count
  as bytes, then per item the reference id, access area, symbol CRC and sub-area as UInt32,
  the LID count as a byte and the LIDs as UInt32, all big-endian), as the hex of
  `Subscription.encodeSubscriptionRequest`; `subdel`: an object id (UInt32) and a form byte
  (0 fixed, 1 VLQ), as the hex of `Subscription.encodeDeleteSubscription`.
- `subgroups`: a request byte limit (UInt32), the frame overhead (a byte), the container and
  cycle (UInt32 each), the credit limit's bits (UInt16) and a byte-counted item list, reference
  id 0 for none; the reference ids of each group `Subscription.subscriptionGroups` plans;
- `dbread`, `dbwrite`, `arearead`, `areawrite`: not decoders but encoder checks, like `subreq`:
  a form byte (0 fixed, 1 VLQ) and the request's items, as the hex of the GetMultiVariables or
  SetMultiVariables payload with no IntegrityId (`ReadRequest.encode`, `WriteRequest.encode`).
  `dbread`: an item count (a byte), then per item the data block (UInt16), start and size
  (UInt32); `dbwrite`: an item count, then per item the data block, start, a UInt16 length and
  the bytes; `arearead`: the area's object id, start and size (UInt32); `areawrite`: the area's
  object id and start (UInt32), a UInt16 length and the bytes. All big-endian.
- `subregistry`: not a decoder but a script of subscription registry operations (op 1
  register: id UInt32, change counter, credit limit Int16, credit step, queue size UInt16; 2
  unregister, 4 pop, 5 diagnostics, 8 mark restored: an id; 3 route: id, change counter,
  sequence UInt32, credit tick; 6 clear; 7 pending), as the results of
  `SubscriptionRegistry.runScript` joined by `;`.
- `incoming`: a sequence number (UInt16) and a frame that arrives while waiting for the reply
  with that sequence number, as `reply`, `stale`, `skip` (a skippable SystemEvent) or
  `note:HEX` (a notification's message) (`sortIncoming`, s7commplus `_sort_incoming`).
- `sessioninfo`: a ServerSessionVersion, as `SYSTEM/PROJECT` (s7commplus
  `extract_session_oms_version`, `-` for none) and `|` and the device information
  (`parse_device_string` of the device string: order number, firmware and module name as
  hex, and the family, joined by `/`, or `-`); never `err`.
- `createobj`: a CreateObject reply payload from its return value on, as the
  ServerSessionVersion, the fingerprint and the challenge in hex and the Role and Roles
  attributes, joined by `/` (`-` for one not sent); `err` without an object id or a
  ServerSessionVersion.
- `opstate`, `clockset`: not decoders but encoder checks: a request value (a signed 32-bit
  code, or nanoseconds since 1970 as UInt64, big-endian), as the hex of the SetVariable payload
  of an operating-state request (`operatingStatePayload`) or a clock write (`clockWritePayload`).
- `tagwrite`: not a decoder but the encoder check of typed tag writes: a software datatype
  (a byte) and a tag's raw bytes, as the hex of the value s7commplus `write_tags` sends
  (`writeForm`, `typedValue`, `Value.encode`), or a rejection when the datatype has no
  write form or the bytes do not fit it.
- `tagvalue`: a software datatype (a byte) and a tag's raw bytes, as the value s7commplus's
  `read_value` gives (`TagValues.decodeTagValue`, `Scalar.text`: `1` or `0` for a BOOL, a count
  in the type's own unit, the bits of a REAL or LREAL, the text's bytes or code units in hex, the
  fields of a DATE_AND_TIME joined by `:`), or a rejection where it gives the raw bytes back.
- `tagvaluewrite`: a software datatype, the declared length of a STRING or WSTRING (UInt16) and
  a tag's raw bytes, as the hex of the bytes `write_value` sends for the value they hold.
- `tagvalueint`: a software datatype and a signed 17-byte number, as the hex of the bytes
  `write_value` sends for that count.
- `assemble`: a struct's name (a length byte and UTF-8) and its leaves (a name and a value: `00`
  and an Int32, or `01` and a byte that is no number), as the value `values.assemble` gives.
- `split`: a struct's name, a value (as above, or `02` and a date and time, `03` and a `dict`,
  `04` and a `list`) and the leaf names, as the parts `values.split` gives.
- `tags`: type objects (a count; relation id, size in standard access, vartype list, varname
  list), roots (a count; name, access area, type-info id) and names (a count), as the text of
  every tag, their number, `one` or `many` paths per name, and what each name finds.
- `tagpaths`: the program of `tags`; per name the tags inside it, one level below it, how many
  tags it has and which, and what `readValues` reads for it (`tagsInside`, `symbolChildren`,
  `symbolCount`, `symbolLeaves`, `planValue`);
- `findblock`: program objects and a block's type and name or number, as its relation id
  (`findObject`, `findDataBlock`);
- `wantedblocks`: a data-block list and block names or numbers, as the blocks `wantedBlocks`
  chooses; `typewalk`: a limit, type objects (as for `tags`) and root ids, as the ids
  `exploreTypes` asks for and gives, or `whole` when a type is missing; `typeobject`: a type id
  and an EXPLORE reply, as the type's member types, counts and modification time;
- `readreply`: an item count (a byte, at least 1) and a GetMultiVariables reply payload (return
  value, value list, error list), as `refused` for a request refused as a whole
  (`ReadReply.refused`), otherwise each item's result (`ReadReply.results`) joined by `,`: `v`
  and the hex of the bytes `decode_pvalue_to_bytes` returns, or `-` for an item with an error;
  CONSUMED is always 0.
- `writereply`: an item count (a byte, at least 1) and a SetMultiVariables reply payload (return
  value, error list), as `refused` for a request refused as a whole (`WriteReply.perItem`),
  otherwise each item's error (`WriteReply.itemErrors`) joined by `,`: decimal, or `-` for an
  item the PLC accepted; CONSUMED is always 0.
- `xml`: a UTF-8 document, as the root element `(TAG,NAME=VALUE,...,TEXT,CHILD,...,TAIL)`
  with every string in hex of its UTF-8, `TEXT` and `TAIL` `-` when absent or `t` and the hex
  (`Xml.document`, Python's `ElementTree.fromstring`); CONSUMED is always 0.
- `resolve`: the comment limit (UInt32), the depth limit (UInt8), a record count (UInt8) and
  records, each a kind (UInt8: 0 a data block, 1 another block, 2 a process area) then for a
  block its name, interface and `LineComm` documents, for an area its index into
  `Comments.areaNames` and its `IntfDescTag` and `TagLineComm` documents (each a UInt16 length
  and UTF-8, empty when absent); then a query count (UInt8) and queries (a name and a
  language, empty for none). The comments as `NAME=LANG:TEXT,...` joined by `;`, `|`, the
  languages, `|`, for each query the text `find` gives (or `-`) `/` the texts by language,
  joined by `,`, all strings in hex (`Comments.resolve`, s7commplus `CommentCollector`);
  CONSUMED is always 0.
- `blockdetails`: a dictionary count (UInt8), each dictionary as a UInt16 length and its
  bytes, a block's relation id (UInt32) and a controller's EXPLORE reply, as the IdentES fields
  `identes` prints (`blockDetails`); used by `integration/fuzz.py` on captured replies with
  s7commplus's dictionaries, which are LGPL-3.0 and kept out of the corpus. CONSUMED is always 0.
- `programobjects`: an EXPLORE reply as the emulator sends it (a VLQ return value, the
  objects, then nothing or zero bytes), as its objects in the order they close,
  `RID:CLASS:NAME:LANGUAGE:KNOWHOW:UNLINKED:NUMBER` joined by `;` (ids and numbers in decimal,
  the name in hex, absent ones `-`), or `none` (`programObjects`, s7commplus
  `_parse_program_objects`). A reply with a relation or a vartype or varname list is refused,
  as s7commplus scans over those bytes for tags; CONSUMED is always 0.
- `identes`: flags (UInt8: 1 a data block, 2 with a type info, 4 with a number), the type
  info (UInt32), the number (UInt32) and the UTF-8 text of the IdentES document (empty for
  none), as `AUTHOR/FAMILY/NAME/VERSION/TYPE/KIND/OFNAME/OFNUMBER`, strings in hex, the kind's
  name, the number in decimal, absent ones `-` (`details`, s7commplus `parse_block_properties`);
  CONSUMED is always 0.
- `commentobjects`: an EXPLORE reply as the emulator sends it (a VLQ return value, then the
  objects), as the objects `add` takes, in its order, `RID:CLASS:NAME:AREA:ROOT:NAMEATTR:INTERFACE:COMMENTS`
  joined by `;` (ids in decimal, `AREA` and `ROOT` 0 or 1, the name and the bytes of the three
  attributes in hex), or `none` (`Comments.candidates`, s7commplus `CommentCollector.add`). A
  reply whose objects do not start right after the return value is refused (s7commplus scans
  for them); the return value itself is not checked, as `add` does not check it; CONSUMED is always 0.
- `interface`: the member limit (UInt16), the depth limit (UInt8) and a UTF-8
  `<BlockInterface>` document, as `[MEMBER...];SOURCE;KIND;REFERENCES` with each member
  `(NAME:TYPE:LID:OFFSET:RID:SECTION:ID:REFERENCED,FIELD,...)`, strings in hex, absent ones
  `-`, the references sorted and joined by `,` (`BlockInterface.fromXml`, s7commplus
  `BlockInterface.from_xml`); CONSUMED is always 0.
- `tagxml`: a UTF-8 `IntfDescTag` document, as `interface` prints it (`BlockInterface.fromTagXml`,
  `BlockInterface.from_tag_xml`).
- `idpath`: a path length (UInt8), a `LineComm` id path, a document length (UInt16), a
  `<BlockInterface>` document and optionally a second one whose members are the types every
  reference of the first names; the resolved name in hex or `none` (`BlockInterface.resolveIdPath`,
  s7commplus `resolve_id_path`); CONSUMED is always 0.
- `linecomments`: a key length (UInt8), the key and a UTF-8 document, as its comments
  `VALUE=LANG:TEXT,...` joined by `;` in hex, or `none` (`Comments.lineComments`, s7commplus
  `_parse_comments`); CONSUMED is always 0.
- `presets`: bytes, as the preset-dictionary headers in them `OFFSET:KIND:VERSION` joined by
  `;` (spaces in KIND as `_`, VERSION in hex), or `none` (`Comments.presetHeaders`, s7commplus
  `iter_preset_headers`); CONSUMED is always 0.
- `inflate`: a dictionary length (UInt16), the dictionary and a raw DEFLATE stream, as the
  hex of the output when its final block ends, or `truncated` when the input ends first;
  CONSUMED is always 0 (zlib may read a byte past the end of the stream) (`Inflate.inflate`, Python's
  `zlib.decompressobj(wbits=-15, zdict=...)`).
- `explorexml`: a dictionary length (UInt16), the dictionary (none when the length is 0) and
  an EXPLORE reply, as `t` and the hex of the first document s7commplus `find_and_decompress`
  returns, or `none`; a reply whose preset-dictionary stream is cut short is refused
  (`ExploreXml.findAndDecompress`); CONSUMED is always 0.
- `identtags`: a UTF-8 `<IdentContainer>` document, as `[NAME:TYPE:ADDRESS:LID:BYTE:BIT,...]`, strings
  in hex, BIT `-` when absent (`ExploreTags.identTags`, s7commplus `parse_ident_container`).
- `areatags`: a dictionary length (UInt16), the dictionary (none when the length is 0) and the EXPLORE
  reply of a process area, as `identtags` prints it (`ExploreTags.areaTags`, s7commplus `tags_from_explore`).
- `blockreply`: the same with a block's EXPLORE reply, as `interface` prints it
  (`ExploreTags.interfaceFromExplore`, s7commplus `BlockInterface.from_explore`).
- `listedblocks`: the program's EXPLORE reply, as `[NAME:NUMBER:RID,...]` with names in hex
  (`ExploreTags.dataBlocks`, s7commplus `datablocks_from_explore`); CONSUMED is always 0 for all four.
- `gcm24`: not a decoder but the encryption check of `Plcsim.Gcm24.encrypt`: a 16-byte key, a
  16-byte IV and the plaintext, as `CIPHER/TAG` in hex (s7commplus `AesGcm24`); CONSUMED is always 0.
- `legacyoms`: a ServerSessionVersion struct value, as the hex of what a SessionKey session with
  a password echoes (`-` when empty): a SystemOMS (element 315) above 704 lowered to 704
  (`legacySystemOmsEcho`, s7commplus `_downgrade_system_oms_in_session_version`); CONSUMED is always 0.
- `plcsimecho`: a ServerSessionVersion struct value, as the hex of what a PLCSIM session
  echoes (`-` when empty): elements 315 to 318 set to the S7-1500's values (`Plcsim.patchServerSessionVersion`,
  s7commplus `_patch_plcsim_server_session_version`); CONSUMED is always 0.
- `plcsimblob`: the challenge (20 bytes), key1 and key2 (24 each), the IV (16), the seed's
  scalar (32, big-endian) and the public key (64), as `BLOB/SESSIONKEY` in hex
  (`Plcsim.plcsimBlob`, s7commplus `plcsim.authenticator.authenticate`); refused for a key
  off the curve or a scalar out of range; CONSUMED is always 0.
- `plcsimlegit`: the challenge (20 bytes), the session key (24), the IV (16), the scalar (32),
  the public key (64) and the password (UTF-8), as the 284-byte answer in hex
  (`Plcsim.plcsimLegitimation`, s7commplus `solve_legitimate_challenge_plcsim`); CONSUMED is always 0.
- `alarmsub`: not a decoder but the encoder check of alarm subscriptions: the container id
  (UInt32), the credit limit bits (UInt16), a byte that is 1 for the domain filter and text
  attributes, a domain count (a byte) and the domains (UInt16), a language count (a byte) and
  the languages (UInt32), as the hex of `encodeAlarmSubscription`; `alarmexplore`: an empty
  input, as the hex of `alarmExplorePayload`.
- `alarmrecords`: consecutive objects (from `A1`), as the alarm records among them
  (`alarmRecords`, s7commplus `_alarm_from_object`) joined by `;`, each as
  `ID|ALLSTATES|DOMAIN|TYPE|SEQUENCE|NAME|STATE|TIMESTAMP|ACK|HMI|VALUES|TEXTS`: the integers
  in decimal, NAME as hex (`?` for a value that is not a string), the timestamps `-` when
  absent, VALUES the associated values' hex joined by `,`, and TEXTS per language
  `LCID=INFO/ALARM/A3/../A11` in hex joined by `,`. What follows the objects is ignored, as
  `_decode_objects` ignores it; CONSUMED is the offset after them.
- `textlists`, `alarmtexts`: a language (UInt16) and an EXPLORE reply of its text library: the
  text lists, each `NUMBER/LANGUAGE/VALUE=TEXT,...`, or the configured alarm texts, each
  `ID/INFO/ALARM/A3/../A11`, sorted by value or id and joined by `;`, texts in hex
  (`TextLibrary.textLists`, `TextLibrary.configuredAlarmTexts`, s7commplus `parse_text_lists`,
  `parse_alarm_texts`).
- `languages`, `listnames`: an EXPLORE reply of the text container or of the system diagnostics:
  the LCIDs joined by `,`, or `NAME=NUMBER` joined by `,`, names in hex.
- `alarmclasses`: an EXPLORE reply of the program: its alarm classes
  `ID/NAME/PRIORITY/ACKNOWLEDGE/DISPLAYNAMES/SHORTNAMES` joined by `;`, the names `LCID=NAME`
  joined by `,`, names in hex, `-` for an absent priority or flag.
- `hmiinfo`: the HMI information of an alarm, as
  `SYNTAX/VERSION/CLIENTID/PRIORITY/CLASS/PRODUCER/GROUP/FLAGS`, the last four `-` when absent.
- `listtext`: a language, named lists, their texts, associated values and an alarm text (laid out
  in `listTextText`), as the hex of the text with its values and list texts filled in.
- `program`: an EXPLORE reply of the program structure: the blocks
  `RID/NUMBER/NAME/TYPE/SUBTYPE/LANGUAGE/MODIFIED/FOLDER` joined by `;`, `|` and the tag tables
  `NAME/MODIFIED/FOLDER` joined by `;`, strings in hex, the folders joined by `>`.
- `cpuvars`: a byte and a reply to a read of CPU variables (`cpuVariablesText`): the cycle times
  in nanoseconds (0), the communication limits (1) or the memories as `TOTAL:USED` (2), joined
  by `/`, `-` for one not sent.
- `snapvalue`: a byte and a reply of a data block's snapshot: its type info (0), its layout stamp
  (1), the values of a part in hex (2) or their size (3).
- `traces`, `measurements`: an EXPLORE reply of the trace jobs or of the saved measurements, each
  as its fields joined by `/` (`traceText`, `measurementText`), joined by `;`; names and bytes in
  hex, times in microseconds.
- `watch`: an offset (UInt16) and a notification of a block watch:
  `SEQUENCE/ENABLED/DATA/RLO/EXECUTIONS`, the last two of the watch point at the offset (`end`
  when the data ends before it, RLO `-` for a point that was not reached).
- `jobrequest`: not a decoder: the payload of one of the requests these reads, snapshots, traces
  and watches send, by its number and fields (`jobRequest`), in hex.
- `tagflags`: a small program, laid out as for `tags`: per tag `NAME/FLAGS`, the name in hex and
  the flags retain, accessible, writable and visible as digits, joined by `;`.
- `blocktype`: a class id, a relation id and class flags (UInt32 each), as `TYPE/FAILSAFE`, TYPE
  `DB`, `FB`, `FC`, `OB`, `SFB`, `SFC` or `-`.
  CONSUMED is 0 for all of these.
-/

open LeanS7 LeanS7CommPlus

/-! Inputs and text of the `assemble` and `split` kinds. -/

def readShortText (c : Cursor) : Except DecodeError (String × Cursor) := do
  let (length, c) ← c.readUInt8
  let (raw, c) ← c.readBytes length.toNat
  let some text := String.fromUTF8? raw | throw (.invalidField 0 "not UTF-8")
  pure (text, c)

def readTexts : Nat → Cursor → Except DecodeError (List String)
  | 0, _ => pure []
  | fuel + 1, c => do
    if c.offset ≥ c.data.size then return []
    let (text, c) ← readShortText c
    pure (text :: (← readTexts fuel c))

def readLeaf (kind : UInt8) (c : Cursor) : Except DecodeError (LeanS7.TagValue.Scalar × Cursor) := do
  if kind == 0 then
    let (n, c) ← c.readUInt32BE
    pure (.int n.toInt32.toInt, c)
  else
    let (b, c) ← c.readUInt8
    pure (.chars [b], c)

def readLeaves : Nat → Cursor → Except DecodeError (List (String × LeanS7.TagValue.Scalar))
  | 0, _ => pure []
  | fuel + 1, c => do
    if c.offset ≥ c.data.size then return []
    let (name, c) ← readShortText c
    let (kind, c) ← c.readUInt8
    let (leaf, c) ← readLeaf kind c
    pure ((name, leaf) :: (← readLeaves fuel c))

def readMany {α : Type} (read : Cursor → Except DecodeError (α × Cursor)) :
    Nat → Cursor → Except DecodeError (List α × Cursor)
  | 0, c => pure ([], c)
  | count + 1, c => do
    let (first, c) ← read c
    let (rest, c) ← readMany read count c
    pure (first :: rest, c)

def readTree : Nat → Cursor → Except DecodeError (TagStructures.Tree LeanS7.TagValue.Scalar × Cursor)
  | 0, _ => throw (.invalidField 0 "too deep")
  | fuel + 1, c => do
    let (kind, c) ← c.readUInt8
    match kind with
    | 2 =>
      let (fields, c) ← readMany (·.readUInt32BE) 7 c
      match fields.map (·.toNat) with
      | [year, month, day, hour, minute, second, micro] =>
        pure (.moment { year, month, day, hour, minute, second, micro }, c)
      | _ => throw (.invalidField 0 "date and time")
    | 3 =>
      let (count, c) ← c.readUInt8
      let (members, c) ← readMany (fun c => do
        let (indexed, c) ← c.readUInt8
        let (step, c) ← if indexed == 0 then do
            let (name, c) ← readShortText c
            pure (TagStructures.Step.member name, c)
          else do
            let (indices, c) ← readMany (·.readUInt32BE) indexed.toNat c
            pure (.index (indices.map (·.toInt32.toInt)), c)
        let (child, c) ← readTree fuel c
        pure ((step, child), c)) count.toNat c
      pure (.dict members, c)
    | 4 =>
      let (count, c) ← c.readUInt8
      let (elements, c) ← readMany (readTree fuel) count.toNat c
      pure (.list elements, c)
    | _ =>
      let (leaf, c) ← readLeaf kind c
      pure (.leaf leaf, c)

def toHex (data : ByteArray) : String :=
  String.join (data.toList.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length == 1 then '0' :: digits else digits))

def strHex (s : String) : String := toHex s.toUTF8

/-- A text behind its 16-bit length. -/
def readLongText (c : Cursor) : Except DecodeError (String × Cursor) := do
  let (size, c) ← c.readUInt16BE
  let (raw, c) ← c.readBytes size.toNat
  match String.fromUTF8? raw with
  | some text => pure (text, c)
  | none => throw (.invalidField c.offset "text")

def tagText (tag : Tag) : String :=
  s!"{strHex tag.name}/{accessSequence tag.area tag.lids}/{tag.softdatatype}/{tag.optimized}.{tag.optimizedBit}/" ++
    s!"{tag.standard}.{tag.standardBit}/{tag.symbolCrc}/" ++
    ",".intercalate (tag.dimensions.map fun (lower, count) => s!"{lower}+{count}") ++ s!"/{tag.stringLength}"

/-- A type object: its id, size, vartype list and varname list. -/
def readType (c : Cursor) : Except DecodeError (TypeObject × Cursor) := do
  let (relationId, c) ← c.readUInt32BE
  let (size, c) ← c.readUInt32BE
  let (vartypes, c) ← decodeVartypeList c
  let (varnames, c) ← decodeVarnameList c
  pure ({ relationId, vartypes := vartypes.elements, varnames := varnames.names, tcomSize := size.toNat }, c)

/-- The types, roots and asked names of a small program. -/
def readProgram (cursor : Cursor) : Except DecodeError (List TypeObject × List Root × List String) := do
  let (count, c) ← cursor.readUInt8
  let (types, c) ← readMany readType count.toNat c
  let (count, c) ← c.readUInt8
  let (roots, c) ← readMany (fun c => do
    let (name, c) ← readLongText c
    let (area, c) ← c.readUInt32BE
    let (typeId, c) ← c.readUInt32BE
    pure ((name, area, typeId), c)) count.toNat c
  let (count, c) ← c.readUInt8
  let (names, _) ← readMany readLongText count.toNat c
  pure (types, roots, names)

def hexChars (text : List Char) : String := strHex (String.ofList text)

/-- A raw text as s7commplus decodes it, as hex. -/
def hexText (raw : ByteArray) : String := hexChars (AlarmText.utf8Text raw)

def orDash {α : Type} [ToString α] (value : Option α) : String := (value.map toString).getD "-"

def bitText (value : Option Bool) : String := (value.map fun b => if b then "1" else "0").getD "-"

/-- Bytes behind their 16-bit length. -/
def readLongBytes (c : Cursor) : Except DecodeError (ByteArray × Cursor) := do
  let (size, c) ← c.readUInt16BE
  c.readBytes size.toNat

def refused {α : Type} (result : Except String α) : Except DecodeError α :=
  result.mapError fun _ => .invalidField 0 "refused"

/-- The items of an EXPLORE reply from an offset on. -/
def replyItems (data : ByteArray) (offset : Nat := 0) : Except DecodeError (List Item) :=
  refused (exploreItems (data.extract offset data.size) true true)

def languageItems (data : ByteArray) : Except DecodeError (Nat × List Item) := do
  let (language, c) ← ({ data } : Cursor).readUInt16BE
  pure (language.toNat, ← replyItems data c.offset)

def alarmTextsText (texts : AlarmTexts) : String :=
  "/".intercalate ((texts.infoText :: texts.alarmText :: texts.additionalTexts).map hexText)

def sortedByKey {α : Type} (entries : List (Nat × α)) : List (Nat × α) :=
  entries.mergeSort fun a b => a.1 ≤ b.1

def textListText (list : TextLibrary.TextList) : String :=
  s!"{list.number}/{list.languageId}/" ++
    ",".intercalate ((sortedByKey (dictOf list.texts)).map fun (value, text) => s!"{value}={hexText text}")

def alarmClassText (c : AlarmClasses.AlarmClass) : String :=
  let names (entries : List (Int × String)) := ",".intercalate (entries.map fun (lcid, name) => s!"{lcid}={strHex name}")
  "/".intercalate [toString c.id, strHex c.name, orDash c.priority, bitText c.acknowledge, names c.displayNames,
    names c.shortNames]

def hmiInfoText (info : AlarmClasses.HmiInfo) : String :=
  let details := match info.details with
    | some d => s!"{d.alarmClass.toNat}/{d.producer.toNat}/{d.groupId.toNat}/{d.flags.toNat}"
    | none => "-/-/-/-"
  s!"{info.syntaxId.toNat}/{info.version.toNat}/{info.clientAlarmId.toNat}/{info.priority.toNat}/{details}"

def programText (program : ProgramStructure.Program) : String :=
  let folder (names : List String) := ">".intercalate (names.map strHex)
  ";".intercalate (program.blocks.map fun b =>
      s!"{b.relationId}/{b.number}/" ++ "/".intercalate ([b.name, b.blockType, b.subtype, b.language, b.modified].map strHex) ++
        "/" ++ folder b.folder) ++ "|" ++
    ";".intercalate (program.tagTables.map fun t => s!"{strHex t.name}/{strHex t.modified}/{folder t.folder}")

/-- Replies to reads of CPU variables: 0 cycle time, 1 communication limits, 2 memory usage
    (the reply of the CPU behind its length, then that of the card reader). -/
def cpuVariablesText (data : ByteArray) : Except DecodeError String := do
  let (what, c) ← ({ data } : Cursor).readUInt8
  let rest := data.extract c.offset data.size
  let area (a : Option CpuUsage.MemoryArea) := (a.map fun a => s!"{a.total}:{a.used}").getD "-"
  match what with
  | 0 =>
    let t ← refused (CpuUsage.cycleTime rest)
    pure ("/".intercalate ([t.current, t.shortest, t.longest, t.minimum, t.monitoring].map orDash))
  | 1 =>
    let l ← refused (CpuUsage.limits rest)
    pure ("/".intercalate ([l.tagsPerRead, l.tagsPerWrite, l.subscriptions, l.subscriptionsFree, l.subscribedTags,
      l.subscribedTagsFree, l.subscriptionMemory, l.subscriptionMemoryFree].map orDash))
  | 2 =>
    let (values, c) ← readLongBytes c
    let m ← refused (CpuUsage.memoryUsage values (data.extract c.offset data.size))
    pure ("/".intercalate ([m.load, m.work, m.code, m.data, m.retain].map area))
  | _ => throw (.invalidField 0 "what")

/-- A GetVarSubstreamed reply of a snapshot: 0 type info, 1 layout stamp, 2 values, 3 their size. -/
def snapshotValueText (data : ByteArray) : Except DecodeError String := do
  let (what, c) ← ({ data } : Cursor).readUInt8
  let rest := data.extract c.offset data.size
  match what with
  | 0 => (refused (Snapshot.typeInfoOf rest)).map (toString ·.toNat)
  | 1 => (refused (Snapshot.layoutStampOf rest)).map (toString ·.toNat)
  | 2 => (refused (Snapshot.partOf rest)).map toHex
  | 3 => (refused (Snapshot.partSizeOf rest)).map toString
  | _ => throw (.invalidField 0 "what")

/-- Microseconds, as far as s7commplus's times go. -/
def microseconds (time : Option UInt64) : String := orDash (time.map (·.toNat / 1000))

def traceText (t : Traces.Trace) : String :=
  "/".intercalate [toString t.objectId.toNat, strHex t.name, bitText t.enabled, bitText t.permanent, microseconds t.created,
    orDash t.bufferSize, toHex t.request, toHex t.trigger, toHex t.interpretation, toHex t.clientData, toHex t.result,
    toHex t.samples, if Traces.completed t.result then "1" else "0"]

def measurementText (t : Traces.Measurement) : String :=
  "/".intercalate [toString t.objectId.toNat, strHex t.name, microseconds t.activated, microseconds t.saved,
    orDash t.sequenceNumber, orDash t.bufferSize, toHex t.request, toHex t.trigger, toHex t.interpretation, toHex t.result,
    toHex t.samples]

/-- A notification of a block watch, and what its report holds at each offset asked for. -/
def watchText (data : ByteArray) : Except DecodeError String := do
  let (offset, c) ← ({ data } : Cursor).readUInt16BE
  let body := data.extract c.offset data.size
  let (notification, _) ← decodeNotification { data := body }
  let result := Traces.watchResult notification
  let rlo := match result.rlo offset.toNat with
    | none => "end"
    | some none => "-"
    | some (some b) => bitText (some b)
  pure ("/".intercalate [toString result.sequenceNumber.toNat, bitText result.enabled, toHex result.data, rlo,
    (result.executions offset.toNat).elim "end" toString])

/-- The payload of a request, by its number:
    0 `variablesPayload` (qualifier form, object, variables), 1 `pathPayload` (object, path),
    2 `pathWritePayload` (object, path, value), 3 the read of the communication limits (form),
    4 a trace job (name, request, trigger, interpretation, buffer size, flags 1 client data
    follows and 2 permanent), 5 a block watch job (session, name, request, trigger) and
    6 its subscription (container, session, job, name). -/
def jobRequest (data : ByteArray) : Except DecodeError ByteArray := do
  let readForm (c : Cursor) : Except DecodeError (QualifierForm × Cursor) := do
    let (form, c) ← c.readUInt8
    if form > 1 then throw (.invalidField c.offset "form")
    pure (if form = 0 then .fixed else .vlq, c)
  let (what, c) ← ({ data } : Cursor).readUInt8
  match what with
  | 0 =>
    let (form, c) ← readForm c
    let (object, c) ← c.readUInt32BE
    let (count, c) ← c.readUInt8
    let (variables, c) ← readMany (·.readUInt32BE) count.toNat c
    c.finish
    pure (variablesPayload object variables form)
  | 1 =>
    let (object, c) ← c.readUInt32BE
    let (count, c) ← c.readUInt8
    let (path, c) ← readMany (·.readUInt32BE) count.toNat c
    c.finish
    pure (pathPayload object path)
  | 2 =>
    let (object, c) ← c.readUInt32BE
    let (count, c) ← c.readUInt8
    let (path, c) ← readMany (·.readUInt32BE) count.toNat c
    pure (pathWritePayload object path (data.extract c.offset data.size))
  | 3 =>
    let (form, c) ← readForm c
    c.finish
    pure ((CpuUsage.limitsRequest form).encode none)
  | 4 =>
    let (name, c) ← readLongText c
    let (request, c) ← readLongBytes c
    let (trigger, c) ← readLongBytes c
    let (interpretation, c) ← readLongBytes c
    let (bufferSize, c) ← c.readUInt32BE
    let (flags, c) ← c.readUInt8
    if flags > 3 then throw (.invalidField c.offset "flags")
    let (clientData, c) ← if flags &&& 1 = 0 then pure (none, c)
      else (readLongBytes c).map fun (raw, c) => (some raw, c)
    c.finish
    refused (Traces.checkBytes [("request", request), ("trigger", trigger), ("interpretation", interpretation)])
    pure (alarmRequestSet Traces.jobContainerId ++ Traces.traceObject
      { name, request, trigger, interpretation, bufferSize, clientData, permanent := flags &&& 2 ≠ 0 })
  | 5 =>
    let (session, c) ← c.readUInt32BE
    let (name, c) ← readLongText c
    let (request, c) ← readLongBytes c
    let (trigger, c) ← readLongBytes c
    c.finish
    refused (Traces.checkBytes [("request", request), ("trigger", trigger)])
    pure (alarmRequestSet session ++ Traces.watchObject { name, request, trigger })
  | 6 =>
    let (container, c) ← c.readUInt32BE
    let (session, c) ← c.readUInt32BE
    let (job, c) ← c.readUInt32BE
    let (name, c) ← readLongText c
    c.finish
    pure (alarmRequestSet container ++ Traces.watchSubscription name session job)
  | _ => throw (.invalidField 0 "what")

/-- The language, the named lists, the texts of each list (number, language, value, text), the
    associated values (root id and bytes) and an alarm text, each group behind its count; the text
    as `AlarmText.fill` shows it. -/
def listTextText (data : ByteArray) : Except DecodeError String := do
  let (language, c) ← ({ data } : Cursor).readUInt16BE
  let (count, c) ← c.readUInt8
  let (names, c) ← readMany (fun c => do
    let (name, c) ← readLongText c
    let (number, c) ← c.readUInt16BE
    pure ((name, number.toNat), c)) count.toNat c
  let (count, c) ← c.readUInt8
  let (lists, c) ← readMany (fun c => do
    let (number, c) ← c.readUInt16BE
    let (language, c) ← c.readUInt16BE
    let (value, c) ← c.readUInt16BE
    let (text, c) ← readLongBytes c
    pure (({ number := number.toNat, languageId := language.toNat, texts := [(value.toNat, text)] } : TextLibrary.TextList), c))
    count.toNat c
  let (count, c) ← c.readUInt8
  let (values, c) ← readMany (fun c => do
    let (root, c) ← c.readUInt32BE
    let (value, c) ← readLongBytes c
    pure ((root, value.toList), c)) count.toNat c
  let text := AlarmText.utf8Text (data.extract c.offset data.size)
  let all : TextLibrary.TextLists := { languages := [], lists, names := TextLibrary.prodiagLists ++ names }
  pure (hexChars (AlarmText.fill values text (all.forAlarms.lookup language.toNat)))

/-- What the block editor says of each tag of a small program: retain, accessible, writable, visible. -/
def tagFlagsText (cursor : Cursor) : Except DecodeError String := do
  let (types, roots, _) ← readProgram cursor
  let large := types.any (·.vartypes.any (·.offsets.extent.count > 1000))
  if large || countTags types roots > 1000 then throw (.invalidField 0 "too many tags to list")
  pure (";".intercalate ((programTags types roots).map fun tag =>
    strHex tag.name ++ "/" ++ String.join ([tag.retain, tag.accessible, tag.writable, tag.visible].map (bitText ∘ some))))

/-- Per asked name what `SymbolTree` gives for it as a path: the tags inside it (`tagsInside`),
    one level below (`symbolChildren`), how many tags (`symbolCount`) and which (`symbolLeaves`). -/
def tagPathsText (cursor : Cursor) : Except DecodeError String := do
  let (types, roots, names) ← readProgram cursor
  let large := types.any (·.vartypes.any (·.offsets.extent.count > 1000))
  if large || countTags types roots > 1000 then throw (.invalidField 0 "too many tags to list")
  let hexNames (names : List String) := ",".intercalate (names.map (toHex ·.toUTF8))
  let orErr (text : Except String String) := match text with | .ok text => text | .error _ => "err"
  pure (";".intercalate (names.map fun name =>
    let children := orErr ((symbolChildren types roots name).map fun nodes => ",".intercalate (nodes.map fun node =>
      let dimensions := "+".intercalate (node.dimensions.map fun (lower, count) => s!"{lower}:{count}")
      s!"{toHex node.name.toUTF8}/{node.softdatatype}/{dimensions}/{if node.hasChildren then 1 else 0}"))
    let count := orErr ((symbolCount types roots name).map toString)
    let leaves := orErr ((symbolLeaves types roots name).map fun tags => hexNames (tags.map (·.name)))
    let plan := match planValue types roots name with
      | .ok plan => s!"{if plan.leaf then 1 else 0}:{hexNames (plan.tags.map (·.name))}"
      | .error _ => "err"
    "|".intercalate [hexNames ((tagsInside types roots name).map (·.name)), children, count, leaves, plan]))

/-- The relation id of a block by name or number among program objects (`findObject`), or of a
    data block by name among those listed (`findDataBlock`). -/
def findBlockText (cursor : Cursor) : Except DecodeError String := do
  let (count, c) ← cursor.readUInt8
  let (objects, c) ← readMany (fun c => do
    let (relationId, c) ← c.readUInt32BE
    let (classId, c) ← c.readUInt32BE
    let (name, c) ← readLongText c
    let (number, c) ← c.readUInt32BE
    pure (({ relationId, classId, name, language := none, knowhowProtected := false, unlinked := false,
             number := if number == 0 then none else some number.toNat } : ProgramObject), c)) count.toNat c
  let (type, c) ← c.readUInt8
  let (flag, c) ← c.readUInt8
  let (block, c) ← if flag = 0 then (readLongText c).map fun (name, c) => (BlockName.name name, c)
    else c.readUInt32BE.map fun (number, c) => (BlockName.number number.toNat, c)
  c.finish
  let found : Except String UInt32 := do
    checkBlockName block
    match type, block with
    | 0, .number number => pure (0x8A0E0000 ||| UInt32.ofNat number)
    | 0, .name name => findDataBlock name ((objects.filter ProgramObject.isDataBlock).map fun (o : ProgramObject) => (o.relationId, o.name, 0))
    | 1, block => findObject .fb block objects
    | 2, block => findObject .fc block objects
    | 4, block => findObject .sfb block objects
    | 5, block => findObject .sfc block objects
    | _, block => findObject .ob block objects
  match found with
  | .ok relationId => pure (toString relationId)
  | .error _ => throw (.invalidField 0 "refused")

/-- The data blocks `wantedBlocks` chooses: the listed blocks (access area, name, number) and
    the wanted ones, each a name (flag 0) or a number (flag 1), both behind a byte count. -/
def wantedBlocksText (cursor : Cursor) : Except DecodeError String := do
  let (count, c) ← cursor.readUInt8
  let (blocks, c) ← readMany (fun c => do
    let (area, c) ← c.readUInt32BE
    let (name, c) ← readLongText c
    let (number, c) ← c.readUInt32BE
    pure ((area, name, number), c)) count.toNat c
  let (count, c) ← c.readUInt8
  let (wanted, c) ← readMany (fun c => do
    let (flag, c) ← c.readUInt8
    if flag = 0 then (readLongText c).map fun (name, c) => (BlockName.name name, c)
    else c.readUInt32BE.map fun (number, c) => (BlockName.number number.toNat, c)) count.toNat c
  c.finish
  match wantedBlocks blocks wanted with
  | .ok chosen => pure (",".intercalate (chosen.map fun (area, _, number) => s!"{area}:{number}"))
  | .error _ => throw (.invalidField 0 "refused")

/-- The types `exploreTypes` asks for, in order, and what it gives: at most `limit` of them, a
    type that is not among those listed standing for one the controller does not give. -/
def typeWalkText (cursor : Cursor) : Except DecodeError String := do
  let (limit, c) ← cursor.readUInt8
  let (count, c) ← c.readUInt8
  let (types, c) ← readMany readType count.toNat c
  let (count, c) ← c.readUInt8
  let (roots, c) ← readMany (fun c => c.readUInt32BE) count.toNat c
  c.finish
  let fetch (asked : List UInt32) (typeId : UInt32) : Except IO.Error (List UInt32 × Option TypeObject) :=
    pure (asked ++ [typeId], findType types typeId)
  let ids (list : List UInt32) := ",".intercalate (list.map toString)
  match exploreTypes fetch limit.toNat [] roots.reverse [] with
  | .ok (asked, some found) => pure s!"{ids asked};{ids (found.map (·.relationId))}"
  | .ok (asked, none) => pure s!"{ids asked};whole"
  | .error _ => throw (.invalidField 0 "refused")

/-- The type `typeId` in an EXPLORE reply (`typeObjectIn`): its member types, how many members
    and names, and its modification time (`modifiedIn`). -/
def typeObjectText (cursor : Cursor) : Except DecodeError String := do
  let (typeId, c) ← cursor.readUInt32BE
  match exploreItems (c.data.extract c.offset c.data.size) true true with
  | .error _ => throw (.invalidField 4 "EXPLORE reply")
  | .ok items => match typeObjectIn items typeId with
    | none => throw (.invalidField 4 "no such type")
    | some type =>
      pure (",".intercalate (type.memberTypeIds.map toString) ++
        s!";{type.vartypes.length};{type.varnames.length};" ++ ((modifiedIn items typeId).map toHex).getD "none")

/-- The tags of a small program (`programTags`), how many there are (`countTags`), whether each
    name has one path (`onePathPerName`), and the tag each asked name finds (`findTag`). -/
def programTagsText (cursor : Cursor) : Except DecodeError String := do
  let (types, roots, names) ← readProgram cursor
  let large := types.any (·.vartypes.any (·.offsets.extent.count > 1000))
  if large || countTags types roots > 5000 then throw (.invalidField 0 "too many tags to list")
  let found := names.map fun name => ((findTag types roots name).map tagText).getD "none"
  pure (";".intercalate ((programTags types roots).map tagText ++
    [toString (countTags types roots), if onePathPerName types roots then "one" else "many"] ++ found))

partial def treeText : TagStructures.Tree LeanS7.TagValue.Scalar → String
  | .leaf (.chars bytes) => "x" ++ String.join (bytes.map toString)
  | .leaf value => value.text
  | .moment m => "@" ++ ":".intercalate (m.fields.map toString)
  | .dict members => "{" ++ String.join (members.map fun (step, child) => step.render ++ "=" ++ treeText child ++ ";") ++ "}"
  | .list elements => "[" ++ String.join (elements.map fun child => treeText child ++ ";") ++ "]"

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

/-- The bytes `decode_pvalue_to_bytes` returns for a value. -/
def pythonRaw : PValue → ByteArray
  | .null => ByteArray.empty
  | .udint value | .aid value => uint32BE value
  | .ulint value => uint64BE value
  | .dint value => uint32BE value.toUInt32
  | .lint value | .timespan value => uint64BE value.toUInt64
  | .blob _ data => data
  | .typedBlob _ _ _ data => data
  | .typedBlobMembers _ _ members => members
  | .wstring utf8 => utf8
  | value => value.encodeBody

/-- The bytes `decode_pvalue_to_bytes` returns for a value of a read reply or notification. -/
def pythonValueRaw : Value → ByteArray
  | .scalar value => pythonRaw value
  | .array _ elements => elements
  | .blobArray values => values.foldl (fun acc value => acc ++ pythonRaw value) ByteArray.empty
  | .sparse _ entries => entries.foldl (fun acc entry => acc ++ pythonRaw entry.2) ByteArray.empty

/-- `entries` with `key` set to `value`, as a Python dictionary assignment. -/
def assign {α : Type} (entries : List (UInt32 × α)) (key : UInt32) (value : α) : List (UInt32 × α) :=
  entries.filter (·.1 != key) ++ [(key, value)]

def notificationText (n : Notification) : String :=
  let (values, errors) := n.items.foldl (init := (([] : List (UInt32 × String)), ([] : List (UInt32 × String))))
    fun (values, errors) item =>
      match item with
      | .value reference v | .valueVlq reference v =>
        (assign values reference (toHex (pythonValueRaw v)), errors)
      | .error status reference => (values, assign errors reference (toString status.toNat))
  let render (entries : List (UInt32 × String)) : String :=
    ",".intercalate ((entries.mergeSort (fun a b => a.1 ≤ b.1)).map fun (r, v) => s!"{r.toNat}={v}")
  let timestamp := n.timestamp.elim "-" (fun t => toString t.toNat)
  s!"{n.subscriptionId.toNat}:{n.creditTick.toNat}:{n.sequenceNumber.toNat}:{timestamp}:" ++
    s!"{n.changeCounter.toNat}:{render values}:{render errors}"

/-- The attributes of an object tree's outermost object, in order (`none` for a struct). -/
def topAttributes (items : List Item) : List (UInt32 × Option Value) :=
  go [] items
where
  go : List Frame → List Item → List (UInt32 × Option Value)
    | _, [] => []
    | stack, item :: rest =>
      let here : List (UInt32 × Option Value) :=
        match stack, item with
        | [.object], .attribute id v => [(id, some v)]
        | [.object], .attributeStruct id _ => [(id, none)]
        | _, _ => []
      here ++ go ((step stack item).getD []) rest

/-- s7commplus's alarm view of an alarm object: CpuAlarmId, AllStatesInfo, Domain,
    MessageType and SequenceCounter as `int()` reads them (0 when absent), or `none` when
    one of them is not an integer and `int()` would fail. -/
def alarmView (items : List Item) : Option String := do
  let attributes := topAttributes items
  let field (id : UInt32) : Option String :=
    match (attributes.reverse.find? (·.1 == id)) with
    | none => some "0"
    | some (_, some v) => (pythonInt v).map toString
    | some (_, none) => none
  let fields ← [2670, 2671, 2672, 4079, 7917].mapM field
  pure ("/".intercalate fields)

def isAlarmObject : List Item → Bool
  | .objectStart _ classId .. :: _ => classId == alarmClassId
  | _ => false

/-- The fields s7commplus's `parse_alarm_notification` reports. -/
def alarmText (n : AlarmNotification) : Option String := do
  let objects := (n.alarms.map (·.objects)).getD []
  let views ← (objects.filter isAlarmObject).mapM alarmView
  let subscriptionId := match n.alarms with
    | some s => if n.head.subscriptionId = 0 then s.subscriptionId else n.head.subscriptionId
    | none => n.head.subscriptionId
  let timestamp := n.head.timestamp.elim "-" (fun t => toString t.toNat)
  pure (s!"{subscriptionId.toNat}:{n.head.creditTick.toNat}:{n.head.sequenceNumber.toNat}:" ++
    s!"{timestamp}:{n.head.changeCounter.toNat}:{",".intercalate views}")

def blockPropsText (p : BlockProperties) : String :=
  let opt {α : Type} (f : α → String) : Option α → String := fun o => o.elim "-" f
  let texts (entries : List (UInt32 × ByteArray)) :=
    ",".intercalate (entries.map fun (lcid, text) => s!"{lcid.toNat}={toHex text}")
  let kind := match p.dataBlockKind with
    | some kind => kind.name
    | none => if p.blockType = some "DB" then "?" else "-"
  "/".intercalate [p.blockType.getD "-", opt toHex p.name, opt toString p.number, opt toString p.language,
    opt toString p.loadMemory, opt toString p.workMemory,
    opt (fun (v : UInt64) => toString v.toNat) p.codeModified,
    opt (fun (v : UInt64) => toString v.toNat) p.interfaceModified,
    opt (fun (v : UInt64) => toString v.toNat) p.dataModified,
    opt (fun (v : UInt64) => toString v.toNat) p.lastLoaded,
    texts p.title, texts p.comment, opt (fun (v : UInt32) => toString v.toNat) p.typeInfoRid, kind]

def refListText (changeCounter : UInt8) (items : List Subscription.RefItem) : String :=
  s!"{changeCounter.toNat}|" ++ ",".intercalate (items.map fun item =>
    s!"{item.referenceId.toNat}/{item.accessArea.toNat}/" ++
      ".".intercalate (item.lids.map fun lid => toString lid.toNat))

def readUInt32List : Nat → Cursor → Except DecodeError (List UInt32 × Cursor)
  | 0, cursor => pure ([], cursor)
  | count + 1, cursor => do
    let (value, cursor) ← cursor.readUInt32BE
    let (rest, cursor) ← readUInt32List count cursor
    pure (value :: rest, cursor)

def readRefItems : Nat → Cursor → Except DecodeError (List Subscription.RefItem × Cursor)
  | 0, cursor => pure ([], cursor)
  | count + 1, cursor => do
    let (referenceId, cursor) ← cursor.readUInt32BE
    let (accessArea, cursor) ← cursor.readUInt32BE
    let (symbolCrc, cursor) ← cursor.readUInt32BE
    let (accessSubArea, cursor) ← cursor.readUInt32BE
    let (lidCount, cursor) ← cursor.readUInt8
    let (lids, cursor) ← readUInt32List lidCount.toNat cursor
    let (rest, cursor) ← readRefItems count cursor
    pure ({ referenceId, accessArea, symbolCrc, accessSubArea, lids } :: rest, cursor)

def readSubscriptionSpec (cursor : Cursor) : Except DecodeError Subscription.Request := do
  let (containerId, cursor) ← cursor.readUInt32BE
  let (relationId, cursor) ← cursor.readUInt32BE
  let (cycleMs, cursor) ← cursor.readUInt32BE
  let (creditLimit, cursor) ← cursor.readUInt16BE
  let (changeCounter, cursor) ← cursor.readUInt8
  let (routeMode, cursor) ← cursor.readUInt8
  let (count, cursor) ← cursor.readUInt8
  let (items, cursor) ← readRefItems count.toNat cursor
  cursor.finish
  pure { containerId, relationId, items, cycleMs, creditLimit, changeCounter, routeMode }

/-- An alarm subscription spec (`alarmsub`). -/
def readAlarmSpec (cursor : Cursor) : Except DecodeError AlarmSubscription := do
  let (containerId, cursor) ← cursor.readUInt32BE
  let (creditLimit, cursor) ← cursor.readUInt16BE
  let (flag, cursor) ← cursor.readUInt8
  if flag > 1 then throw (.invalidField 6 "filter flag")
  let (domainCount, cursor) ← cursor.readUInt8
  let (domains, cursor) ← (List.range domainCount.toNat).foldlM
    (fun (acc, c) _ => do let (d, c) ← c.readUInt16BE; pure (acc ++ [d], c)) ([], cursor)
  let (languageCount, cursor) ← cursor.readUInt8
  let (languages, cursor) ← (List.range languageCount.toNat).foldlM
    (fun (acc, c) _ => do let (l, c) ← c.readUInt32BE; pure (acc ++ [l], c)) ([], cursor)
  cursor.finish
  pure { containerId, creditLimit, domains, languages, textsAndDomainFilter := flag == 1 }

/-- A script of registry operations (`subregistry`): until the input ends, an operation
    byte and its fields, big-endian. `fuel` bounds the recursion; each operation takes a byte. -/
def readRegistryOps : Nat → Cursor → Except DecodeError (List SubscriptionRegistry.Op)
  | 0, _ => pure []
  | fuel + 1, cursor => do
    if cursor.offset ≥ cursor.data.size then return []
    let (op, cursor) ← cursor.readUInt8
    let (op, cursor) ← match op with
      | 1 => do
        let (id, cursor) ← cursor.readUInt32BE
        let (counter, cursor) ← cursor.readUInt8
        let (limit, cursor) ← cursor.readUInt16BE
        let (step, cursor) ← cursor.readUInt8
        let (size, cursor) ← cursor.readUInt16BE
        pure (.register id.toNat counter.toNat limit.toInt16.toInt step.toNat size.toNat, cursor)
      | 2 => do let (id, cursor) ← cursor.readUInt32BE; pure (.unregister id.toNat, cursor)
      | 3 => do
        let (id, cursor) ← cursor.readUInt32BE
        let (counter, cursor) ← cursor.readUInt8
        let (sequence, cursor) ← cursor.readUInt32BE
        let (tick, cursor) ← cursor.readUInt8
        let note : SubscriptionRegistry.Note :=
          { subscriptionId := id.toNat, changeCounter := counter.toNat, sequence := sequence.toNat,
            creditTick := tick.toNat }
        pure (.route note, cursor)
      | 4 => do let (id, cursor) ← cursor.readUInt32BE; pure (.pop id.toNat, cursor)
      | 5 => do let (id, cursor) ← cursor.readUInt32BE; pure (.diagnostics id.toNat, cursor)
      | 6 => pure (.clear, cursor)
      | 7 => pure (.pending, cursor)
      | 8 => do let (id, cursor) ← cursor.readUInt32BE; pure (.markRestored id.toNat, cursor)
      | _ => throw (.invalidField cursor.offset "registry operation")
    pure (op :: (← readRegistryOps fuel cursor))

def readForm (cursor : Cursor) : Except DecodeError (QualifierForm × Cursor) := do
  let (form, cursor) ← cursor.readUInt8
  match form with
  | 0 => pure (.fixed, cursor)
  | 1 => pure (.vlq, cursor)
  | _ => throw (.invalidField 0 "form")

def readDbRanges : Nat → Cursor → Except DecodeError (List ItemAddress × Cursor)
  | 0, cursor => pure ([], cursor)
  | count + 1, cursor => do
    let (db, cursor) ← cursor.readUInt16BE
    let (start, cursor) ← cursor.readUInt32BE
    let (size, cursor) ← cursor.readUInt32BE
    let (rest, cursor) ← readDbRanges count cursor
    pure (ItemAddress.db db start size :: rest, cursor)

def readDbWrites : Nat → Cursor → Except DecodeError (List (ItemAddress × Value) × Cursor)
  | 0, cursor => pure ([], cursor)
  | count + 1, cursor => do
    let (db, cursor) ← cursor.readUInt16BE
    let (start, cursor) ← cursor.readUInt32BE
    let (length, cursor) ← cursor.readUInt16BE
    let (data, cursor) ← cursor.readBytes length.toNat
    let (rest, cursor) ← readDbWrites count cursor
    pure ((ItemAddress.db db start (UInt32.ofNat data.size), .scalar (.blob 0 data)) :: rest, cursor)


mutual
/-- An XML element as `(TAG,NAME=VALUE,...,TEXT,CHILDREN,...,TAIL)`, every string as the hex of
    its UTF-8, a text or tail `-` when absent and `t` followed by the hex otherwise. -/
def xmlText : Xml.Element → String
  | ⟨tag, attrs, text, children, tail⟩ =>
    let opt := fun (o : Option String) => match o with | some t => "t" ++ strHex t | none => "-"
    "(" ++ strHex tag ++ String.join (attrs.map fun (n, v) => "," ++ strHex n ++ "=" ++ strHex v) ++
      "," ++ opt text ++ xmlListText children ++ "," ++ opt tail ++ ")"
def xmlListText : List Xml.Element → String
  | [] => ""
  | e :: es => "," ++ xmlText e ++ xmlListText es
end

def readDocument (data : ByteArray) : Except DecodeError Xml.Element :=
  match String.fromUTF8? data with
  | none => throw (.invalidField 0 "not UTF-8")
  | some text => match Xml.document text with
    | .ok e => pure e
    | .error _ => throw (.invalidField 0 "not well-formed XML")

mutual
/-- A member as `(NAME:TYPE:LID:OFFSET:RID:SECTION:ID:REFERENCED,FIELD,...)`, strings in hex,
    REFERENCED `-` when absent. -/
def memberText : BlockInterface.Member → String
  | ⟨name, dataType, lid, offset, rid, sect, fields, id, referenced⟩ =>
    "(" ++ ":".intercalate [strHex name, strHex dataType, toString lid, toString offset, toString rid,
      strHex sect, toString id, (referenced.map strHex).getD "-"] ++ memberListText fields ++ ")"
def memberListText : List BlockInterface.Member → String
  | [] => ""
  | m :: ms => "," ++ memberText m ++ memberListText ms
end

def interfaceText (i : BlockInterface.Interface) : String :=
  "[" ++ String.join (i.members.map memberText) ++ "];" ++ ((i.source.map strHex).getD "-") ++ ";" ++
    ((i.kind.map strHex).getD "-") ++ ";" ++ ",".intercalate (i.references.map strHex)

def areaTagsText (tags : List ExploreTags.AreaTag) : String :=
  "[" ++ ",".intercalate (tags.map fun t => ":".intercalate [strHex t.name, strHex t.dataType, strHex t.address,
    toString t.lid, toString t.byteOffset, (t.bitOffset.map toString).getD "-"]) ++ "]"

/-- A dictionary length, the dictionary (none when the length is 0) and a reply. -/
def readDictionary (data : ByteArray) : Except DecodeError (List ByteArray × ByteArray) := do
  let (n, _) ← ({ data } : Cursor).readUInt16BE
  if 2 + n.toNat > data.size then throw (.invalidField 0 "dictionary length")
  pure (if n == 0 then [] else [data.extract 2 (2 + n.toNat)], data.extract (2 + n.toNat) data.size)

def orInvalid {α : Type} : Except String α → Except DecodeError α
  | .ok a => .ok a
  | .error message => .error (.invalidField 0 message)

def readUtf8 (data : ByteArray) : Except DecodeError String :=
  match String.fromUTF8? data with
  | some t => pure t
  | none => throw (.invalidField 0 "not UTF-8")

/-- A UInt16 length and that many bytes of UTF-8. -/
def readStr16 (data : ByteArray) (pos : Nat) : Except DecodeError (String × Nat) := do
  if pos + 2 > data.size then throw (.invalidField pos "string length")
  let n := (data.get! pos).toNat * 256 + (data.get! (pos + 1)).toNat
  if pos + 2 + n > data.size then throw (.invalidField pos "string")
  let text ← readUtf8 (data.extract (pos + 2) (pos + 2 + n))
  pure (text, pos + 2 + n)

def textsText (texts : Comments.Texts) : String :=
  ",".intercalate (texts.map fun (l, t) => strHex l ++ ":" ++ strHex t)

/-- The `resolve` input: limits, blocks and areas as `add` would collect them, and queries. -/
def resolveLine (data : ByteArray) : Except DecodeError String := do
  if data.size < 6 then throw (.invalidField 0 "limits")
  let maxComments := (data.get! 0).toNat * 0x1000000 + (data.get! 1).toNat * 0x10000 +
    (data.get! 2).toNat * 0x100 + (data.get! 3).toNat
  let maxDepth := (data.get! 4).toNat
  let count := (data.get! 5).toNat
  let mut pos := 6
  let mut roots : List (String × Unit) := []
  let mut blocks : List (String × Comments.BlockComments) := []
  let mut areas : List (String × Comments.BlockComments) := []
  let opt := fun (t : String) => if t.isEmpty then none else some t
  for _ in [0:count] do
    if pos ≥ data.size then throw (.invalidField pos "record")
    let kind := (data.get! pos).toNat
    pos := pos + 1
    if kind ≤ 1 then
      let (name, p) ← readStr16 data pos
      let (iface, p) ← readStr16 data p
      let (lc, p) ← readStr16 data p
      pos := p
      if name.isEmpty then continue
      if kind == 0 then roots := Comments.dictSet roots name ()
      if iface.isEmpty && lc.isEmpty then continue
      match Comments.forBlock (opt iface) (opt lc) with
      | .ok b => blocks := Comments.dictSet blocks name b
      | .error _ => pure ()
    else if kind == 2 then
      if pos ≥ data.size then throw (.invalidField pos "area")
      let idx := (data.get! pos).toNat
      let (tags, p) ← readStr16 data (pos + 1)
      let (tlc, p) ← readStr16 data p
      pos := p
      let some areaName := Comments.areaNames[idx]? | throw (.invalidField pos "area index")
      if tags.isEmpty && tlc.isEmpty then continue
      match Comments.forArea (opt tags) (opt tlc) with
      | .ok a => areas := Comments.dictSet areas areaName a
      | .error _ => pure ()
    else throw (.invalidField pos "record kind")
  if pos ≥ data.size then throw (.invalidField pos "queries")
  let queryCount := (data.get! pos).toNat
  pos := pos + 1
  let mut queries : List (String × Option String) := []
  for _ in [0:queryCount] do
    let (name, p) ← readStr16 data pos
    let (language, p) ← readStr16 data p
    pos := p
    queries := queries ++ [(name, opt language)]
  match Comments.resolve { maxComments, maxDepth } blocks (roots.map (·.1)) areas with
  | .error _ => throw (.invalidField 0 "comments do not resolve")
  | .ok r =>
    let entries := ";".intercalate (r.entries.map fun (n, t) => strHex n ++ "=" ++ textsText t)
    let answers := ",".intercalate (queries.map fun (n, l) =>
      ((r.find n l).map strHex).getD "-" ++ "/" ++ textsText (r.textsOf n))
    pure (entries ++ "|" ++ ",".intercalate (r.languages.map strHex) ++ "|" ++ answers)

def decodeLine (kind : String) (data : ByteArray) : String :=
  let cursor : Cursor := { data }
  let result : Except DecodeError (String × Nat) :=
    match kind with
    | "u32" => (Vlq.decodeUInt32 cursor).map fun (v, c) => (toString v.toNat, c.offset)
    | "u64" => (Vlq.decodeUInt64 cursor).map fun (v, c) => (toString v.toNat, c.offset)
    | "i32" => (Vlq.decodeInt32 cursor).map fun (v, c) => (toString v.toInt, c.offset)
    | "i64" => (Vlq.decodeInt64 cursor).map fun (v, c) => (toString v.toInt, c.offset)
    | "pvalue" => (decodePValue cursor).map fun (v, c) => (toHex (pythonRaw v), c.offset)
    | "challenge" => (decodeLegitimationChallenge data).map fun challenge => (toHex challenge, 0)
    | "level" => (decodeProtectionLevel data).map fun level => (toString level.toNat, 0)
    | "mode" =>
      .ok (((sessionVersionString data).bind decideLegitimationMode).elim "none" LegitimationMode.name, 0)
    | "sessioninfo" =>
      let oms := match sessionOmsVersion data with
        | none => "-"
        | some (system, project) => s!"{system.toNat}/{project.elim "-" (toString ·.toNat)}"
      let device := match deviceInfo data with
        | none => "-"
        | some info =>
          s!"{toHex info.orderNumber.toUTF8}/{toHex info.firmware.toUTF8}/" ++
            s!"{info.name.elim "-" (toHex ·.toUTF8)}/{info.family.getD "-"}"
      .ok (s!"{oms}|{device}", 0)
    | "createobj" => (decodeCreateObjectReply data).map fun reply =>
      let number (value : Option UInt32) := value.elim "-" (toString ·.toNat)
      (s!"{toHex reply.serverSessionVersion}/{reply.fingerprint.elim "-" (toHex ·.toUTF8)}/" ++
        s!"{reply.challenge.elim "-" toHex}/{number reply.role}/{number reply.roles}", 0)
    | "vartypes" => (decodeVartypeList cursor).map fun (list, c) =>
      (";".intercalate (list.elements.map fun e =>
        s!"{e.lid.toNat}:{e.symbolCrc.toNat}:{e.softdatatype.toNat}:{e.attributeFlags.toNat}:{e.bitOffsetFlags.toNat}"),
        c.offset)
    | "varnames" => (decodeVarnameList cursor).map fun (list, c) =>
      (",".intercalate (list.names.map toHex), c.offset)
    | "notification" => (decodeNotification cursor).map fun (n, c) => (notificationText n, c.offset)
    | "cpustate" =>
      match exploreItems data true true with
      | .ok items => match LeanS7CommPlus.readCpuState items with
        | .ok state => .ok (state.name, 0)
        | .error _ => .error (.invalidField 0 "no CPU execution unit")
      | .error _ => .error (.invalidField 0 "EXPLORE reply")
    | "blockprops" => do
      let (rid, _) ← cursor.readUInt32BE
      let items ← (exploreItems (data.extract 4 data.size) true true).mapError
        fun _ => DecodeError.invalidField 4 "EXPLORE reply"
      match blockProperties rid items with
      | .ok p => pure (blockPropsText p, 0)
      | .error _ => throw (.invalidField 4 "no such object")
    | "station" =>
      match exploreItems data true true with
      | .ok items => match Network.stationName items with
        | .ok name => .ok (name.elim "-" (toHex ·.toUTF8), 0)
        | .error _ => .error (.invalidField 0 "station name")
      | .error _ => .error (.invalidField 0 "EXPLORE reply")
    | "network" =>
      match exploreItems data true true with
      | .ok items => match Network.networkParameters items with
        | .ok p => .ok (s!"{p.address.text}/{p.mask.text}/{p.router.text}/{p.deviceName.elim "-" fun n => toHex ⟨n.toArray⟩}", 0)
        | .error _ => .error (.invalidField 0 "network parameters")
      | .error _ => .error (.invalidField 0 "EXPLORE reply")
    | "varreply" => (decodeVariableReply data).map fun (datatype, value) =>
      (s!"{datatype.toNat}/{toHex value}", 0)
    | "clock" => (decodeClockReply data).map fun ns => (toString (ns.toNat / 1000), 0)
    | "im0" => (decodeIm0 data).map fun v =>
      (s!"{toHex v.orderNumber}/{toHex v.serialNumber}/{v.hardwareRevision.toNat}/" ++
        s!"{Char.ofNat v.firmwarePrefix.toNat}{v.firmware.1.toNat}.{v.firmware.2.1.toNat}.{v.firmware.2.2.toNat}", 0)
    | "im1" => (decodeImText im1BlockType im1Widths data).map fun fields => ("/".intercalate (fields.map toHex), 0)
    | "im2" => (decodeImText im2BlockType im2Widths data).map fun fields => ("/".intercalate (fields.map toHex), 0)
    | "im3" => (decodeImText im3BlockType im3Widths data).map fun fields => ("/".intercalate (fields.map toHex), 0)
    | "alarm" => do
      let (n, c) ← decodeAlarmNotification cursor
      if c.offset ≠ data.size then throw (.invalidField c.offset "trailing bytes")
      match alarmText n with
      | some text => pure (text, c.offset)
      | none => throw (.invalidField 0 "an alarm field is not an integer")
    | "reflist" => do
      let ((changeCounter, items), c) ← Subscription.decodeReferenceList cursor
      if c.offset ≠ data.size then throw (.invalidField c.offset "trailing bytes")
      pure (refListText changeCounter items, c.offset)
    | "subreq" => (readSubscriptionSpec cursor).map fun request =>
      (toHex (Subscription.encodeSubscriptionRequest request), 0)
    | "xml" => do
      let e ← readDocument data
      pure (xmlText e, 0)
    | "blockdetails" => do
      if data.size < 1 then throw (.invalidField 0 "dictionary count")
      let mut pos := 1
      let mut dictionaries : List ByteArray := []
      for _ in [0:(data.get! 0).toNat] do
        if pos + 2 > data.size then throw (.invalidField pos "dictionary length")
        let n := (data.get! pos).toNat * 256 + (data.get! (pos + 1)).toNat
        if pos + 2 + n > data.size then throw (.invalidField pos "dictionary")
        dictionaries := dictionaries ++ [data.extract (pos + 2) (pos + 2 + n)]
        pos := pos + 2 + n
      if pos + 4 > data.size then throw (.invalidField pos "relation id")
      let rid := (data.get! pos).toUInt32 <<< 24 ||| (data.get! (pos + 1)).toUInt32 <<< 16 |||
        (data.get! (pos + 2)).toUInt32 <<< 8 ||| (data.get! (pos + 3)).toUInt32
      let items ← (exploreItems (data.extract (pos + 4) data.size) true true).mapError
        fun _ => DecodeError.invalidField pos "EXPLORE reply"
      match blockDetails dictionaries rid items with
      | .ok (_, d) =>
        let str (o : Option String) := (o.map (toHex ·.toUTF8)).getD "-"
        pure ("/".intercalate [str d.author, str d.family, str d.userDefinedId, str d.version,
          str d.dataBlockType, (d.dataBlockKind.map (·.name)).getD "-", str d.typeName,
          (d.typeNumber.map toString).getD "-"], 0)
      | .error _ => throw (.invalidField pos "no such object")
    | "programobjects" => do
      let (_, c) ← Vlq.decodeUInt64 cursor
      let (items, after) ← decodeTrees c.remaining c
      unless (data.extract after.offset data.size).toList.all (· == 0) do
        throw (.invalidField after.offset "bytes after the objects")
      unless items.all Item.programScanned do
        throw (.invalidField 0 "a relation or vartype/varname list (s7commplus scans over it)")
      let opt (v : Option Nat) := (v.map toString).getD "-"
      let bit (b : Bool) := if b then "1" else "0"
      let text := ";".intercalate ((programObjects items).map fun o =>
        s!"{o.relationId.toNat}:{o.classId.toNat}:{toHex o.name.toUTF8}:{opt o.language}:{bit o.knowhowProtected}:{bit o.unlinked}:{opt o.number}")
      pure (if text.isEmpty then "none" else text, 0)
    | "identes" => do
      if data.size < 9 then throw (.invalidField 0 "flags, type info and number")
      let flags := data.get! 0
      let word (i : Nat) : UInt32 := (data.get! i).toUInt32 <<< 24 ||| (data.get! (i + 1)).toUInt32 <<< 16 |||
        (data.get! (i + 2)).toUInt32 <<< 8 ||| (data.get! (i + 3)).toUInt32
      let text ← readUtf8 (data.extract 9 data.size)
      let document := if text.isEmpty then none else (Xml.document text).toOption
      let p : BlockProperties := {
        relationId := 0x8A120001, classFlags := 0,
        classId := if flags &&& 1 != 0 then 2574 else 2578, name := none,
        number := if flags &&& 4 != 0 then some (word 5).toNat else none,
        language := none, loadMemory := none, workMemory := none, codeModified := none,
        interfaceModified := none, dataModified := none, lastLoaded := none, title := [], comment := [],
        typeInfoRid := if flags &&& 2 != 0 then some (word 1) else none, hasIdentEs := true }
      let d := details p document
      let str (o : Option String) := (o.map (toHex ·.toUTF8)).getD "-"
      pure ("/".intercalate [str d.author, str d.family, str d.userDefinedId, str d.version,
        str d.dataBlockType, (d.dataBlockKind.map (·.name)).getD "-", str d.typeName,
        (d.typeNumber.map toString).getD "-"], 0)
    | "commentobjects" => do
      let (_, c) ← Vlq.decodeUInt64 cursor
      if c.offset < data.size && data.get! c.offset != 0xa1 &&
          (data.extract c.offset data.size).toList.contains 0xa1 then
        throw (.invalidField c.offset "objects do not start after the return value")
      let (items, _) ← decodeTrees c.remaining c
      let bit (b : Bool) := if b then "1" else "0"
      let text := ";".intercalate ((Comments.candidates items).map fun o =>
        ":".intercalate ([toString o.relationId.toNat, toString o.classId.toNat,
          toHex o.name.toUTF8, bit o.area, bit o.root] ++ o.documents.map toHex))
      pure (if text.isEmpty then "none" else text, 0)
    | "resolve" => do
      let text ← resolveLine data
      pure (if text.isEmpty then "none" else text, 0)
    | "interface" => do
      let (maxMembers, c) ← cursor.readUInt16BE
      let (maxDepth, _) ← c.readUInt8
      let text ← readUtf8 (data.extract 3 data.size)
      match BlockInterface.fromXml text { maxMembers := maxMembers.toNat, maxDepth := maxDepth.toNat } with
      | .ok i => pure (interfaceText i, 0)
      | .error _ => throw (.invalidField 0 "invalid interface")
    | "tagxml" => do
      let text ← readUtf8 data
      match BlockInterface.fromTagXml [text] with
      | .ok i => pure (interfaceText i, 0)
      | .error _ => throw (.invalidField 0 "invalid tag interface")
    | "idpath" => do
      let (n, c) ← cursor.readUInt8
      let path ← readUtf8 (data.extract 1 (1 + n.toNat))
      let (m, _) ← ({ c with offset := 1 + n.toNat } : Cursor).readUInt16BE
      let start := 3 + n.toNat
      if start + m.toNat > data.size then throw (.invalidField start "document length")
      let main ← readUtf8 (data.extract start (start + m.toNat))
      let typesText ← readUtf8 (data.extract (start + m.toNat) data.size)
      match BlockInterface.fromXml main with
      | .error _ => throw (.invalidField 0 "invalid interface")
      | .ok i =>
        let types ← if typesText.isEmpty then pure [] else
          match BlockInterface.fromXml typesText with
          | .ok t => pure (i.references.map fun r => (r, t.members))
          | .error _ => throw (.invalidField 0 "invalid types interface")
        pure (((BlockInterface.resolveIdPath i.members path types).map strHex).getD "none", 0)
    | "linecomments" => do
      let (n, c) ← cursor.readUInt8
      if 1 + n.toNat > data.size then throw (.invalidField 0 "key length")
      let key ← match String.fromUTF8? (data.extract 1 (1 + n.toNat)) with
        | some k => pure k
        | none => throw (.invalidField 1 "key is not UTF-8")
      let _ := c
      let e ← readDocument (data.extract (1 + n.toNat) data.size)
      let comments := Comments.lineComments [e] key
      let text := ";".intercalate (comments.map fun (v, texts) =>
        strHex v ++ "=" ++ ",".intercalate (texts.map fun (l, t) => strHex l ++ ":" ++ strHex t))
      pure (if text.isEmpty then "none" else text, 0)
    | "presets" =>
      let headers := Comments.presetHeaders data
      let text := ";".intercalate (headers.map fun (o, p) =>
        s!"{o}:{p.kind.replace " " "_"}:{(toHex (ByteArray.mk #[(p.version >>> 24).toUInt8, (p.version >>> 16).toUInt8, (p.version >>> 8).toUInt8, p.version.toUInt8]))}")
      pure (if text.isEmpty then "none" else text, 0)
    | "inflate" => do
      let (n, c) ← cursor.readUInt16BE
      if 2 + n.toNat > data.size then throw (.invalidField 0 "dictionary length")
      let dictionary := data.extract 2 (2 + n.toNat)
      match Inflate.inflate dictionary (data.extract (2 + n.toNat) data.size) with
      | .done output _ => pure (toHex output, 0)
      | .truncated => pure ("truncated", 0)
      | .invalid _ => throw (.invalidField c.offset "invalid deflate stream")
    | "explorexml" => do
      let (n, _) ← cursor.readUInt16BE
      if 2 + n.toNat > data.size then throw (.invalidField 0 "dictionary length")
      let dictionaries := if n == 0 then [] else [data.extract 2 (2 + n.toNat)]
      match ExploreXml.findAndDecompress dictionaries (data.extract (2 + n.toNat) data.size) with
      | .ok none => pure ("none", 0)
      | .ok (some text) => pure ("t" ++ toHex text.toUTF8, 0)
      | .error message => throw (.invalidField 0 message)
    | "identtags" => do
      pure (areaTagsText (← orInvalid (ExploreTags.identTags (← readUtf8 data))), 0)
    | "areatags" => do
      let (dictionaries, reply) ← readDictionary data
      pure (areaTagsText (← orInvalid (ExploreTags.areaTags dictionaries reply)), 0)
    | "blockreply" => do
      let (dictionaries, reply) ← readDictionary data
      pure (interfaceText (← orInvalid (ExploreTags.interfaceFromExplore dictionaries reply)), 0)
    | "listedblocks" => do
      let blocks ← orInvalid (ExploreTags.dataBlocks data)
      pure ("[" ++ ",".intercalate (blocks.map fun b => s!"{strHex b.name}:{b.number}:{b.rid}") ++ "]", 0)
    | "gcm24" => do
      if data.size < 32 then throw (.invalidField 0 "key and IV")
      let (cipher, tag) := Plcsim.Gcm24.encrypt (data.extract 0 16) (data.extract 16 32) (data.extract 32 data.size)
      pure (toHex cipher ++ "/" ++ toHex tag, 0)
    | "plcsimecho" =>
      let patched := Plcsim.patchServerSessionVersion data
      pure (if patched.isEmpty then "-" else toHex patched, 0)
    | "legacyoms" =>
      let echo := legacySystemOmsEcho data
      pure (if echo.isEmpty then "-" else toHex echo, 0)
    | "plcsimblob" => do
      if data.size ≠ 20 + 24 + 24 + 16 + 32 + 64 then throw (.invalidField 0 "sizes")
      let some (blob, sessionKey) := Plcsim.plcsimBlob (data.extract 116 180) (data.extract 0 20)
          (data.extract 20 44) (data.extract 44 68) (data.extract 68 84) (Plcsim.beNat (data.extract 84 116))
        | throw (.invalidField 0 "public key or scalar")
      pure (toHex blob ++ "/" ++ toHex sessionKey, 0)
    | "plcsimlegit" => do
      if data.size < 20 + 24 + 16 + 32 + 64 then throw (.invalidField 0 "sizes")
      let some password := String.fromUTF8? (data.extract 156 data.size) | throw (.invalidField 156 "password")
      let some blob := Plcsim.plcsimLegitimation (data.extract 92 156) (data.extract 20 44) password
          (data.extract 0 20) (data.extract 44 60) (Plcsim.beNat (data.extract 60 92))
        | throw (.invalidField 0 "public key or scalar")
      pure (toHex blob, 0)
    | "alarmsub" => (readAlarmSpec cursor).map fun spec => (toHex (encodeAlarmSubscription spec), 0)
    | "alarmexplore" => do
      cursor.finish
      pure (toHex alarmExplorePayload, 0)
    | "alarmrecords" => do
      let (items, c) ← decodeTrees data.size cursor
      match alarmRecords items with
      | some records => pure (";".intercalate (records.map Cli.alarmRecordText), c.offset)
      | none => throw (.invalidField 0 "an alarm field is not an integer")
    | "alarmtext" => do
      -- COUNT, COUNT times a root id, a length and that many bytes, then the text
      let (count, c) ← cursor.readUInt8
      let mut c := c
      let mut values : List (UInt32 × List UInt8) := []
      for _ in [0:count.toNat] do
        let (root, c₁) ← c.readUInt32BE
        let (size, c₂) ← c₁.readUInt8
        let (value, c₃) ← c₂.readBytes size.toNat
        values := values ++ [(root, value.toList)]
        c := c₃
      let text := AlarmText.utf8Text (data.extract c.offset data.size)
      pure (toHex (String.ofList (AlarmText.fill values text)).toUTF8, 0)
    | "subdel" => do
      let (id, c) ← cursor.readUInt32BE
      let (form, c) ← c.readUInt8
      c.finish
      if form > 1 then throw (.invalidField 4 "form")
      pure (toHex (Subscription.encodeDeleteSubscription id (if form = 0 then .fixed else .vlq)), 0)
    | "readreply" => do
      let (count, c) ← cursor.readUInt8
      if count = 0 then throw (.invalidField 0 "no items")
      let (reply, _) ← decodeReadReply c
      if reply.refused then pure ("refused", 0)
      else
        let results ← reply.results count.toNat
        pure (",".intercalate (results.map fun
          | .ok value => "v" ++ toHex (pythonValueRaw value)
          | .error _ => "-"), 0)
    | "writereply" => do
      let (count, c) ← cursor.readUInt8
      if count = 0 then throw (.invalidField 0 "no items")
      let (reply, _) ← decodeWriteReply c
      if !reply.perItem then pure ("refused", 0)
      else
        let errors ← reply.itemErrors count.toNat
        pure (",".intercalate (errors.map fun error => error.elim "-" fun e => toString e.toNat), 0)
    | "dbread" => do
      let (form, c) ← readForm cursor
      let (count, c) ← c.readUInt8
      let (addresses, c) ← readDbRanges count.toNat c
      c.finish
      pure (toHex (ReadRequest.encode { addresses, form, keyQualifier := 0 } none), 0)
    | "dbwrite" => do
      let (form, c) ← readForm cursor
      let (count, c) ← c.readUInt8
      let (items, c) ← readDbWrites count.toNat c
      c.finish
      pure (toHex (WriteRequest.encode
        { addresses := items.map Prod.fst, values := items.map Prod.snd, form, keyQualifier := 0 } none), 0)
    | "arearead" => do
      let (form, c) ← readForm cursor
      let (rid, c) ← c.readUInt32BE
      let (start, c) ← c.readUInt32BE
      let (size, c) ← c.readUInt32BE
      c.finish
      pure (toHex (ReadRequest.encode { addresses := [ItemAddress.area rid start size], form, keyQualifier := 0 } none), 0)
    | "areawrite" => do
      let (form, c) ← readForm cursor
      let (rid, c) ← c.readUInt32BE
      let (start, c) ← c.readUInt32BE
      let (length, c) ← c.readUInt16BE
      let (payload, c) ← c.readBytes length.toNat
      c.finish
      pure (toHex (WriteRequest.encode
        { addresses := [ItemAddress.area rid start (UInt32.ofNat payload.size)],
          values := [.scalar (.blob 0 payload)], form, keyQualifier := 0 } none), 0)
    | "subregistry" => do
      let ops ← readRegistryOps data.size cursor
      pure (SubscriptionRegistry.runScript ops, 0)
    | "opstate" => do
      let (code, c) ← cursor.readUInt32BE
      c.finish
      pure (toHex (operatingStatePayload code.toInt32), 0)
    | "clockset" => do
      let (nanoseconds, c) ← cursor.readUInt64BE
      c.finish
      pure (toHex (clockWritePayload nanoseconds), 0)
    | "tagwrite" => do
      let (softdatatype, c) ← cursor.readUInt8
      let some form := writeForm softdatatype | throw (.invalidField 0 "no write form")
      let value ← typedValue form (data.extract c.offset data.size)
      pure (toHex value.encode, 0)
    | "tagvalue" => do
      let (softdatatype, c) ← cursor.readUInt8
      let some value := TagValues.decodeTagValue softdatatype (data.extract c.offset data.size).data.toList
        | throw (.invalidField 0 "no value")
      pure (value.text, 0)
    | "tagvaluewrite" => do
      let (softdatatype, c) ← cursor.readUInt8
      let (declared, c) ← c.readUInt16BE
      let some value := TagValues.decodeTagValue softdatatype (data.extract c.offset data.size).data.toList
        | throw (.invalidField 0 "no value")
      let some raw := TagValues.encodeTagValue softdatatype declared.toNat value
        | throw (.invalidField 0 "not written")
      pure (toHex (bytes raw.toArray), 0)
    | "tagvalueint" => do
      let (softdatatype, c) ← cursor.readUInt8
      let some number := LeanS7.DateTime.decodeSigned 17 (data.extract c.offset data.size).data.toList
        | throw (.invalidField 0 "not 17 bytes")
      let write := TagValues.encodeTagValue softdatatype 0
      let some raw := (if number < 0 then none else write (.nat number.toNat)) <|> write (.int number)
        | throw (.invalidField 0 "not written")
      pure (toHex (bytes raw.toArray), 0)
    | "subgroups" => do
      let (maxRequestBytes, c) ← cursor.readUInt32BE
      let (overhead, c) ← c.readUInt8
      let (containerId, c) ← c.readUInt32BE
      let (cycleMs, c) ← c.readUInt32BE
      let (creditLimit, c) ← c.readUInt16BE
      let (count, c) ← c.readUInt8
      let (items, c) ← readRefItems count.toNat c
      c.finish
      match Subscription.subscriptionGroups containerId cycleMs creditLimit maxRequestBytes.toNat overhead.toNat items with
      | .ok groups => pure (";".intercalate (groups.map fun group => ",".intercalate (group.map (toString ·.referenceId))), 0)
      | .error _ => throw (.invalidField 0 "refused")
    | "assemble" => do
      let (pre, c) ← readShortText cursor
      let leaves ← readLeaves data.size c
      match TagStructures.assemble pre leaves with
      | some tree => pure (treeText tree, 0)
      | none => throw (.invalidField 0 "refused")
    | "split" => do
      let (pre, c) ← readShortText cursor
      let (tree, c) ← readTree data.size c
      let names ← readTexts data.size c
      match TagStructures.split pre tree names with
      | some parts => pure (String.join (parts.map fun (name, part) => name ++ "=" ++ treeText part ++ ";") ++ "end", 0)
      | none => throw (.invalidField 0 "refused")
    | "tags" => do pure (← programTagsText cursor, 0)
    | "tagpaths" => do pure (← tagPathsText cursor, 0)
    | "findblock" => do pure (← findBlockText cursor, 0)
    | "wantedblocks" => do pure (← wantedBlocksText cursor, 0)
    | "typewalk" => do pure (← typeWalkText cursor, 0)
    | "typeobject" => do pure (← typeObjectText cursor, 0)
    | "incoming" => do
      let (expected, c) ← cursor.readUInt16BE
      let frame := data.extract c.offset data.size
      match systemEventPayload? frame with
      | some payload =>
        if systemEventSkippable payload then pure ("skip", 0) else throw (.invalidField 2 "SystemEvent")
      | none =>
        match sortIncoming none expected frame with
        | .ok .reply => pure ("reply", 0)
        | .ok .stale => pure ("stale", 0)
        | .ok (.notification message) => pure (s!"note:{toHex message}", 0)
        | .error _ => throw (.invalidField 2 "frame")
    | "reassemble" => (dropSystemEvents data >>= reassemble).map fun (version, payload) =>
      (s!"{version.toByte.toNat}:{toHex payload}", 0)
    | "textlists" => do
      let (language, items) ← languageItems data
      pure (";".intercalate ((← refused (TextLibrary.textLists language items)).map textListText), 0)
    | "alarmtexts" => do
      let (language, items) ← languageItems data
      let alarms ← refused (TextLibrary.configuredAlarmTexts language items)
      pure (";".intercalate ((sortedByKey (dictOf alarms)).map fun (id, texts) => s!"{id}/{alarmTextsText texts}"), 0)
    | "languages" => do
      pure (",".intercalate ((← refused (TextLibrary.languages (← replyItems data))).map toString), 0)
    | "listnames" => do
      let names := dictOf (← refused (TextLibrary.listNames (← replyItems data)))
      pure (",".intercalate (names.map fun (name, number) => s!"{strHex name}={number}"), 0)
    | "alarmclasses" => do
      pure (";".intercalate ((← refused (AlarmClasses.alarmClasses (← replyItems data))).map alarmClassText), 0)
    | "hmiinfo" => match AlarmClasses.hmiInfo data.toList with
      | some info => .ok (hmiInfoText info, 0)
      | none => .error (.invalidField 0 "HMI information")
    | "listtext" => do pure (← listTextText data, 0)
    | "program" => do pure (programText (← refused (ProgramStructure.programStructure (← replyItems data))), 0)
    | "cpuvars" => do pure (← cpuVariablesText data, 0)
    | "snapvalue" => do pure (← snapshotValueText data, 0)
    | "traces" => do pure (";".intercalate ((← refused (Traces.traces (← replyItems data))).map traceText), 0)
    | "measurements" => do
      pure (";".intercalate ((← refused (Traces.measurements (← replyItems data))).map measurementText), 0)
    | "watch" => do pure (← watchText data, 0)
    | "jobrequest" => do pure (toHex (← jobRequest data), 0)
    | "tagflags" => do pure (← tagFlagsText cursor, 0)
    | "blocktype" => do
      let (classId, c) ← cursor.readUInt32BE
      let (relationId, c) ← c.readUInt32BE
      let (classFlags, c) ← c.readUInt32BE
      c.finish
      pure (s!"{(blockTypeOf classId relationId).getD "-"}/{bitText (some (failsafeOf classFlags))}", 0)
    | _ => .error (.invalidField 0 "unknown kind")
  match result with
  | .ok (value, consumed) => s!"ok {value} {consumed}"
  | .error _ => "err"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let parts := line.trimAsciiEnd.toString.splitOn " "
  let output := match parts with
    | [kind, hex] => match parseHex hex with
      | some data => decodeLine kind data
      | none => "err"
    | [kind] => decodeLine kind ByteArray.empty
    | _ => "err"
  stdout.putStrLn output
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
