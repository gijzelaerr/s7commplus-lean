# Conformance corpus v1

Decoder cases for S7CommPlus implementations in other languages, with the answers of
the Lean decoders. An implementation passes when its decoder oracle gives the same
answer as the Lean oracle on every case.

## Consumer contract

Pin to a corpus release (`corpus_version` in [MANIFEST.json](MANIFEST.json)) and
check each file's SHA-256 against the manifest, computed over the file's bytes with
line endings normalized to LF. The versioning rules are those of s7-lean's corpus
([VERSIONING.md](https://github.com/gijzelaerr/s7-lean/blob/main/conformance/v1/VERSIONING.md)):
adding cases, kinds or files is a minor release, and removing or renaming a case id,
a field or a kind, or changing a field's meaning, starts `conformance/v2/`. Ignore
unknown fields.

`decode.json` is one JSON object with `schema_version` (`1`), `protocol` and `cases`.
Each case has:

- `id`: stable and unique, `KIND-NNN` for a seed and `KIND-NNN-truncated-N`,
  `-extended-00`, `-extended-ff` or `-mutated-NN` for the inputs derived from it;
- `kind`: which decoder to run (below);
- `input_hex`: the input bytes, lower-case hex;
- `expected`: `{"status": "accept", "result": R, "consumed": N}` or
  `{"status": "reject"}`.

A `reject` case must be reported through the decoder's normal error path: no crash,
no read past the input and no partial value. Implementations may use any error type.

## The decoder oracle

Each implementation provides an executable that reads lines `KIND HEX` (or `KIND`
alone for empty input) on standard input and writes one line per input line:
`ok RESULT CONSUMED`, or `err` for a rejection. CONSUMED is the number of input bytes
the decoder read. This is the protocol of the Lean oracle,
[DecodeMain.lean](../../DecodeMain.lean), whose header defines RESULT for each kind:

| Kind | Decoder | RESULT |
| --- | --- | --- |
| `u32`, `u64`, `i32`, `i64` | unsigned and signed VLQ, 32 and 64 bits | the value, decimal |
| `pvalue` | a scalar PValue (flags, datatype, value) | hex of the value's bytes: VLQ integers re-packed to their fixed big-endian width, BLOB and WSTRING as their bytes |
| `challenge` | a GetVarSubstreamed reply carrying a legitimation challenge | hex of the challenge; CONSUMED is 0 |
| `level` | a GetVarSubstreamed reply carrying the protection level | the level, decimal; CONSUMED is 0 |
| `mode` | a ServerSessionVersion | `legacy`, `new` or `none`; never `err` |
| `vartypes` | a vartype list after its `0xAB` tag | `LID:CRC:SDT:FLAGS:BITFLAGS` per element, decimal, joined by `;` |
| `varnames` | a varname list after its `0xAC` tag | hex of each name's bytes, joined by `,` |
| `notification` | a subscription notification from its opcode | `ID:TICK:SEQUENCE:TIMESTAMP:COUNTER:VALUES:ERRORS`, as DecodeMain.lean describes |
| `alarm` | an alarm notification from its opcode, which must take the whole input | `ID:TICK:SEQUENCE:TIMESTAMP:COUNTER:ALARMS`, as DecodeMain.lean describes |
| `readreply` | an item count (a byte, at least 1) and a GetMultiVariables reply | `refused`, or per item `v` and the hex of its value's bytes or `-` for an item error, joined by `,`; CONSUMED is 0 |
| `writereply` | an item count (a byte, at least 1) and a SetMultiVariables reply | `refused`, or per item its error, decimal, or `-`, joined by `,`; CONSUMED is 0 |
| `sessioninfo` | a ServerSessionVersion | `SYSTEM/PROJECT` (decimal, `-` for none) or `-`, then `|`, then the device's order number, firmware and module name (hex, `-` for an unknown name) and family joined by `/`, or `-`; never `err` |
| `createobj` | a CreateObject reply payload from its return value on | hex of the ServerSessionVersion, the fingerprint (hex of its text) and the challenge, then the Role and Roles attributes (decimal), joined by `/`, `-` for one not sent; CONSUMED is 0 |
| `incoming` | a sequence number (UInt16) and a frame that arrives while waiting for the reply with it | `reply`, `stale`, `skip` (a skippable SystemEvent) or `note:` and the hex of a notification's message; `err` for an unexpected opcode or a SystemEvent that may carry an error; CONSUMED is 0 |
| `alarmrecords` | consecutive objects (from `A1`), as an alarm EXPLORE reply or notification carries them | the alarm records (class 2681) joined by `;`, each `ID\|ALLSTATES\|DOMAIN\|TYPE\|SEQUENCE\|NAME\|STATE\|TIMESTAMP\|ACK\|HMI\|VALUES\|TEXTS` (integers decimal, NAME hex or `?` when not a string, timestamps `-` when absent, VALUES hex joined by `,`, TEXTS `LCID=INFO/ALARM/A3/../A11` in hex joined by `,`, raw UTF-8 and not interpolated); `err` when an integer field is not an integer; CONSUMED is the offset after the objects |
| `inflate` | a dictionary length (UInt16), the dictionary and a raw DEFLATE stream (made-up dictionaries only; the Siemens ones are LGPL and not in the corpus) | the output in hex when the final block ends, `truncated` when the input ends first, `err` for an invalid stream; CONSUMED is always 0 |
| `xml` | a UTF-8 document | the root element `(TAG,NAME=VALUE,...,TEXT,CHILD,...,TAIL)`, every string the hex of its UTF-8, TEXT and TAIL `-` when absent or `t` and the hex, as Python's `ElementTree.fromstring` reads it; `err` when it is not well-formed; CONSUMED is always 0 |
| `linecomments` | a key length (UInt8), the key and a UTF-8 document | its comments `VALUE=LANG:TEXT,...` (hex) joined by `;`, or `none`, as s7commplus `_parse_comments()` reads them; CONSUMED is always 0 |
| `presets` | bytes | the preset-dictionary headers `OFFSET:KIND:VERSION` joined by `;` (spaces in KIND as `_`, VERSION hex), or `none`; CONSUMED is always 0 |
| `explorexml` | a dictionary length (UInt16), the dictionary (none for length 0) and an EXPLORE reply | `t` and the hex of the first document s7commplus `find_and_decompress()` returns, or `none`; `err` for a preset-dictionary stream cut short; CONSUMED is always 0 |
| `identtags` | a UTF-8 `<IdentContainer>` document | `[NAME:TYPE:ADDRESS:LID:BYTE:BIT,...]`, strings in hex, BIT `-` when absent, as s7commplus `parse_ident_container()` reads it; CONSUMED is always 0 |
| `listedblocks` | the program's EXPLORE reply | `[NAME:NUMBER:RID,...]`, names in hex, as s7commplus `datablocks_from_explore()` reads it; `err` for a stream cut short; CONSUMED is always 0 |
| `gcm24` | a 16-byte key, a 16-byte IV and a plaintext | the ciphertext and the tag in hex joined by `/`, as s7commplus `AesGcm24` gives them; CONSUMED is always 0 |
| `plcsimecho` | a ServerSessionVersion value | the hex of the value with elements 315 to 318 rewritten, as s7commplus `_patch_plcsim_server_session_version()` gives it (`-` when empty); CONSUMED is always 0 |
| `legacyoms` | a ServerSessionVersion value | the hex of what a SessionKey session with a password echoes: a SystemOMS (element 315) above 704 lowered to 704, as s7commplus `_downgrade_system_oms_in_session_version()` gives it (`-` when empty); CONSUMED is always 0 |
| `plcsimblob` | 180 bytes: challenge (20), key1 (24), key2 (24), IV (16), the seed's scalar (32, big-endian) and a public key (64) | the blob and the session key in hex joined by `/`; `err` for a key off the curve or a scalar out of range; CONSUMED is always 0 |
| `plcsimlegit` | a challenge (20), a session key (24), an IV (16), a scalar (32), a public key (64) and a UTF-8 password | the 284-byte answer in hex; `err` as for `plcsimblob`; CONSUMED is always 0 |
| `interface` | a member limit (UInt16), a depth limit (UInt8) and a UTF-8 `<BlockInterface>` document | `[MEMBER...];SOURCE;KIND;REFERENCES`, each member `(NAME:TYPE:LID:OFFSET:RID:SECTION:ID:REFERENCED,FIELD,...)`, strings in hex, absent ones `-`, references sorted and joined by `,`, as s7commplus `BlockInterface.from_xml()` reads it; `err` when it refuses; CONSUMED is always 0 |
| `tagxml` | a UTF-8 `IntfDescTag` document | as `interface`, from `BlockInterface.from_tag_xml()` |
| `idpath` | a path length (UInt8), a `LineComm` id path, a document length (UInt16), a `<BlockInterface>` document and optionally a second one whose members are the type of every reference of the first | the resolved name in hex, or `none`, as s7commplus `resolve_id_path()` gives it; CONSUMED is always 0 |
| `identes` | flags (UInt8: 1 a data block, 2 with a type info, 4 with a number), a type info (UInt32), a number (UInt32) and the UTF-8 IdentES document, empty for none | `AUTHOR/FAMILY/NAME/VERSION/TYPE/KIND/OFNAME/OFNUMBER`: strings in hex, the data block kind, the FB or UDT number in decimal, absent ones `-`, as s7commplus `parse_block_properties()` reads them; CONSUMED is always 0 |
| `commentobjects` | an EXPLORE reply as the emulator sends it: a VLQ return value, then the objects | the objects `CommentCollector.add()` takes, breadth first, `RID:CLASS:NAME:AREA:ROOT:NAMEATTR:INTERFACE:COMMENTS` joined by `;` (ids decimal, flags 0/1, name and attribute bytes in hex) or `none`; `err` for objects that do not start right after the return value; CONSUMED is always 0 |
| `programobjects` | an EXPLORE reply as the emulator sends it: a VLQ return value, the objects, then nothing or zero bytes | the objects `program_objects()` lists, each when it closes, `RID:CLASS:NAME:LANGUAGE:KNOWHOW:UNLINKED:NUMBER` joined by `;` (ids and numbers decimal, the name in hex, flags 0/1, absent ones `-`) or `none`; `err` for a reply with a relation or a vartype or varname list; CONSUMED is always 0 |
| `findblock` | program objects and a block's type and name or number (laid out in `DecodeMain.lean`) | its relation id, or `err`, as s7commplus `block_properties()` looks it up; CONSUMED is always 0 |
| `tagpaths` | type objects, roots and names, laid out as for `tags` in `DecodeMain.lean` | per name the tags inside it, one level below it, how many tags it has and which, and what `read_values()` reads for it, as s7commplus's `SymbolTree` gives them; CONSUMED is always 0 |
| `resolve` | a comment limit (UInt32), a depth limit (UInt8), records (a count, then each a kind 0 data block, 1 other block or 2 process area, with a name or area index and two UInt16-length UTF-8 documents) and queries (a count, then each a name and a language) | `ENTRIES\|LANGUAGES\|ANSWERS`: the comments `NAME=LANG:TEXT,...` joined by `;`, the languages joined by `,`, and per query the `find()` text or `-`, `/`, and the texts by language, strings in hex, as s7commplus `CommentCollector.resolve()` gives them; `err` when it raises; CONSUMED is always 0 |
| `textlists`, `alarmtexts` | a language (UInt16) and an EXPLORE reply of its text library | the text lists `NUMBER/LANGUAGE/VALUE=TEXT,...` or the configured alarm texts `ID/INFO/ALARM/A3/../A11` joined by `;`, texts in hex |
| `languages`, `listnames` | an EXPLORE reply of the text container, or of the system diagnostics | the LCIDs, or `NAME=NUMBER` with names in hex, joined by `,` |
| `alarmclasses` | an EXPLORE reply of the program | the alarm classes `ID/NAME/PRIORITY/ACKNOWLEDGE/DISPLAYNAMES/SHORTNAMES` joined by `;`, as DecodeMain.lean describes |
| `hmiinfo` | the HMI information of an alarm | `SYNTAX/VERSION/CLIENTID/PRIORITY/CLASS/PRODUCER/GROUP/FLAGS`, the last four `-` when absent |
| `listtext` | a language, text lists, associated values and an alarm text (laid out in `DecodeMain.lean`) | the hex of the text with its values and list texts filled in |
| `program` | an EXPLORE reply of the program structure | the blocks and tag tables with their folders, as DecodeMain.lean describes |
| `cpuvars` | a byte (0 cycle time, 1 communication limits, 2 memory usage) and the reply | the values joined by `/`, `-` for one not sent; cycle times in nanoseconds, memories as `TOTAL:USED` |
| `snapvalue` | a byte (0 type info, 1 layout stamp, 2 values, 3 their size) and a reply of a data block's snapshot | the value, decimal, or the values in hex |
| `traces`, `measurements` | an EXPLORE reply of the trace jobs or of the saved measurements | each as its fields joined by `/`, joined by `;`, as DecodeMain.lean describes |
| `watch` | an offset (UInt16) and a notification of a block watch | `SEQUENCE/ENABLED/DATA/RLO/EXECUTIONS`, the last two of the watch point at the offset |
| `jobrequest` | the number and fields of a request (laid out in `DecodeMain.lean`) | the request payload in hex |
| `tagflags` | a small program, laid out as for `tags` in `DecodeMain.lean` | per tag `NAME/FLAGS`, the name in hex and the flags retain, accessible, writable and visible as digits, joined by `;` |
| `blocktype` | a class id, a relation id and class flags (UInt32 each) | `TYPE/FAILSAFE`, TYPE `-` for no block |
| `reassemble` | a whole S7CommPlus response: fragments `72 VV LLLL DATA` and the trailer `72 VV 0000` | the version byte, decimal, `:` and the hex of the joined fragment data; CONSUMED is 0 |

Run an oracle against the corpus with:

```console
python integration/conformance.py check-oracle path/to/oracle [ARG...]
```

An implementation that has only some decoders so far passes `--kinds u32,u64,i32,i64`
(any comma-separated list) before the command; it is checked on those kinds only.

## How the corpus is made

`python integration/conformance.py generate` writes `decode.json` and the manifest. It
needs `lake build s7commplus-lean-decode` and the s7commplus version CI pins, because
the inputs are the seeds of the differential fuzzer ([fuzz.py](../../integration/fuzz.py)),
some of them encoded by s7commplus. From each seed it derives every truncation (at most
24 evenly spaced lengths for long seeds), two one-byte extensions and 24 mutations
drawn from a 64-bit linear congruential generator seeded with the SHA-256 of the case
id, so the list does not depend on Python's `random`. Every expected answer is the Lean
oracle's. CI regenerates the corpus and fails if it differs from the checked-in files.

`python integration/conformance.py check-python` compares s7commplus's decoders with
the corpus the way the fuzzer does: a case where both accept with different results
fails, and the cases the Lean decoders reject on purpose (fuzz.py lists why) are counted.

A passing run says that a decoder agrees with the Lean decoders on these inputs. It
says nothing about inputs outside the corpus, about encoders, sessions or socket I/O,
or about any controller.

## Corrections within a generation

- **1.1.0 — block names in UTF-8.** s7commplus decoded an object name without a zero byte
  as Latin-1, so a name an S7-1214C sends in UTF-8 (`ß` as `C3 9F`) was garbled
  (gijzelaerr/s7commplus-python#325). Such names are now read as UTF-8, and as Latin-1
  only when they are not valid UTF-8. The `result` of 53 `commentobjects` cases changed
  with it, in the names of the objects only; their inputs, every other case and every
  case `id` are unchanged. By the rules above a changed result is a breaking change; it is
  released as a minor version because the old names were wrong rather than a contract a
  consumer could correctly depend on. A consumer that compares `commentobjects` names
  must update to 1.1.0.
- **1.2.0 — S7-1200 G2, SIPLUS RAIL and SINUMERIK ONE device strings.** s7commplus took any
  device string holding `50-0XB0` with an S7-1200 model for a G2, and now takes an S7-1200
  order number (`6ES7 21x-…`, `6AGn 21x-…`) whose second group has a `5` in its fourth
  place, which also finds the 1216C/1217C G2 (`51-0XB0`) and the SIPLUS G2 CPUs; it reads
  the series of a SIPLUS RAIL number (`6AG2 …`) after `6AG2` and counts a SINUMERIK ONE
  (`6FC5 5xx`, `6FC5 317`) as an S7-1500 (gijzelaerr/s7commplus-python#266, #327). Four
  `mode` seeds and the cases derived from them were added, and the `result` of
  `mode-003-mutated-00` and `mode-003-mutated-10` changed from `new` to `none`: their inputs
  (`60S7 212-1AE50-0XB0`, `6EQ7 212-1AE50-0XB0`) are not G2 order numbers. Every other case
  and every case `id` is unchanged. Released as a minor version on the same grounds as 1.1.0.
- **1.6.0 — address arrays.** An S7-1500 sends the project languages as an array with flags
  `0x20`, which the Lean tree decoder refused; it now reads it as it does flags `0x10`. No
  earlier case changed. CONSUMED is 0 for the kinds this version adds. `findblock` also takes the
  types 4 (SFB) and 5 (SFC), and finds a system block by FB or FC when no other block matches.
- **1.7.0 — the legacy SystemOMS echo.** Adds the kind `legacyoms`. No earlier case changed.
