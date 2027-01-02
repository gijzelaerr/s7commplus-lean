# S7CommPlus completeness contract

This is the finite list of what has to hold before the s7commplus-lean client and
codecs are called complete. It separates what is implemented, what is proved, what is
tested against the Python reference and what has been seen on a real controller. It is
not a percentage estimate, and it is not a claim that every S7CommPlus service is
specified. It follows s7-lean's [contract](https://github.com/gijzelaerr/s7-lean/blob/main/docs/COMPLETENESS.md).

Baseline: 2026-12-06, `main` at `d8179e0`. Version 0.1.0 was released on 2026-11-30; see
[the 0.1.0 notes](releases/0.1.0.md). Version 0.2.0 was released on 2026-12-09; see
[its notes](releases/0.2.0.md) and
[the readiness record](../reports/release-readiness-0.2.0-2026-12-09.md). Version 0.3.0 was
released on 2026-12-23; see [its notes](releases/0.3.0.md) and
[the readiness record](../reports/release-readiness-0.3.0-2026-12-23.md). Version 0.4.0 was
released on 2027-01-02; see [its notes](releases/0.4.0.md) and
[the readiness record](../reports/release-readiness-0.4.0-2027-01-02.md). Version 0.4.1 is
prepared; see [its notes](releases/0.4.1.md) and
[the readiness record](../reports/release-readiness-0.4.1-2027-01-02.md). The phases, their results and the owner's decisions
are in [the implementation plan](plans/implementation.md).

## Scope and meaning of completion

The target is the public operations of [Client.lean](../LeanS7CommPlus/Client.lean) and
the optional TLS client ([tls/LeanS7CommPlusTls/Client.lean](../tls/LeanS7CommPlusTls/Client.lean)),
the pure codecs and state machines they use, and the conformance checks against the
Python [s7commplus](https://github.com/gijzelaerr/s7commplus-python) package:

- connect in a plain V1 session, a V1 SessionKey session (key families 00 and 01) or a
  TLS 1.3 session;
- legitimate with a password (SessionKey) or a password and an optional user name (TLS);
- read and write data blocks at absolute byte offsets;
- read one variable by its access area and LID path (`Client.readSymbolic`), which
  reaches the members of an optimized data block;
- read and write several items in as few requests as s7commplus's limits allow, with one
  result per item (`Client.readDbMulti`, `writeDbMulti`, `readSymbolicMulti`,
  `writeSymbolicMulti`, `readTags`, `writeTags`, `writeTagsTyped`; `TlsClient.readDbMulti`,
  `writeDbMulti`); `writeTags` writes each tag's bytes in the PValue form of its software
  datatype, as s7commplus `write_tags()` (`typedValue_spec`, fuzzed byte for byte);
- list the data blocks (EXPLORE);
- report the session's roles, OMS versions and device (order number, firmware, module name and
  family) from the handshake, as s7commplus does (`Client.serverSessionRoles`,
  `Client.sessionOmsVersion`, `Client.deviceInfo`);
- read the CPU's operating state, RUN, STOP or UNKNOWN (EXPLORE of the CPU execution unit,
  `PlcSession.readCpuState`);
- read the station name and the PROFINET interface X1's IP address, subnet mask, router and device
  name (EXPLOREs of relation ids 0x30 and 0x4D, `PlcSession.readStationName`,
  `PlcSession.readNetworkParameters`);
- subscribe to variables, receive their notifications and unsubscribe in plain and SessionKey
  sessions (`Client.subscribe`, `Client.receiveNotification`, `Client.unsubscribe`; queued while
  waiting for replies by `sortIncoming`, fuzzed against s7commplus);
- read the active alarms, subscribe to alarms, receive and decode alarm notifications and
  unsubscribe in plain and SessionKey sessions (`Client.readAlarms`, `Client.subscribeAlarms`,
  `Client.receiveAlarmNotification`, `Client.unsubscribeAlarms`; payloads and alarm records
  fuzzed against s7commplus, `encodeAlarmSubscription_split`), with the associated values filled
  into their texts as s7commplus fills them (`AlarmText.shownTexts`), not run against a controller;
- read the project languages, text lists, configured alarm texts, alarm classes and the folders
  of blocks and tag tables (`SessionOps.readLanguages`, `readTextLists`, `readAlarmTexts`,
  `readAlarmClasses`, `readProgramStructure`);
- read the cycle time, the memory usage and the communication limits (`SessionOps.readCycleTime`,
  `readMemoryUsage`, `readLimits`);
- say of each tag whether it is retentive, accessible, writable and visible (`Tag.retain` and its
  siblings);
- take a snapshot of a data block, load one and reset a block to its start values
  (`SessionOps.takeSnapshot`, `loadSnapshot`, `resetToStartValues`), and list, install, enable
  and delete trace jobs and watch a running block (`SessionOps.readTraces`, `createTrace`,
  `PlcSession.createWatch`); what changes the controller is behind `--allow-control` and ran
  against the emulator only;
- route data notifications to subscriptions as s7commplus does: orphans, change counters,
  bounded queues, missed sequence numbers and credit updates (`SubscriptionRegistry`,
  `SubscriptionRegistry.apply_wellFormed`, `SubscriptionRegistry.creditUpdate_range`; fuzzed against s7commplus's registry);
- set the clock and switch the CPU to STOP or RUN, behind `--allow-control` (`clockWritePayload`,
  `operatingStatePayload`, `PlcSession.setOperatingState`; payloads fuzzed byte for byte, not
  run against a controller);
- read a block's properties (EXPLORE of the block, `PlcSession.readBlockProperties`), and with
  the preset dictionaries passed in at run time what its IdentES document holds: author, family,
  user-defined ID, version and a data block's kind and the FB or UDT it copies (`blockDetails`;
  the CLI's `block-properties RID ZLIB_DICTS_DIR`);
- read the CPU's identification (the I&M0 to I&M3 records and the module name, a refused
  read or an empty I&M1 to I&M3 record left out) and its clock (GetVarSubstreamed of objects 49 and 50,
  `PlcSession.readIdentification`, `PlcSession.readClock`);
- read the comments typed in TIA Portal on data block members and process-area tags, as
  s7commplus `get_comments()` resolves them, with the LGPL preset dictionaries passed in at run
  time (one EXPLORE of the program, `Comments.collect`; the CLI's `comments`); also in
  SessionKey sessions, which s7commplus does not explore for comments;
- read the first zlib document of an object's EXPLORE reply as s7commplus `explore_xml()`
  does, with the preset dictionaries passed in at run time (`ExploreXml.findAndDecompress`; the
  CLI's `explore-xml`);
- list the program's blocks with their numbers, languages, know-how protection and unlinked
  flags (one EXPLORE of the program, `programObjects`; the CLI's `program-objects`);
- reconnect with the parameters of the session (`Client.reconnect`), recreate the data
  subscriptions of the lost session (`Client.resubscribe`), and with auto-reconnect run a read
  that found the connection dropped once more, never a write (`Lifecycle.withAutoReconnect`,
  `Lifecycle.withAutoReconnect_once`; tested against an emulator that resets the connection
  after every read);
- renew the SessionKey;
- close.

Completion does **not** require parity with the Python client. These are separate scope
decisions for the owner, not unfinished work:

- symbolic access by name: the owner chose it on 2026-12-06; reads by LID path, the type
  information and tag names are in the list above. Process areas (inputs, outputs, flags,
  timers, counters) by name are not;
- changing a subscription and acknowledging an alarm, which s7commplus does not do either;
- the I&M records;
- the classic V1 SessionKey layout that s7commplus uses only with `legacy_s7_1500=False`
  (no port ships it). Its default V1 SessionKey profile, which s7commplus calls the legacy
  S7-1500 profile (the V2 object qualifier, the reply IntegrityIds after the body,
  HMAC-checked fragments), is the one this client implements, and it runs on a CPU 1512SP
  F-1 PN FW V1.8.4;
- a server or emulator in Lean.

Proofs are about bytes and state machines. What a controller does is evidence, recorded
as a named parameter with the capture or run that fixes it, as the plan's
"Evidence and hardware boundaries" requires.

Two milestones keep emulator success from standing in for controller success:

- **Local-profile candidate:** gates L1 and L2 below pass. Every decoder the client uses
  has its theorem, and the client runs against the Python emulator.
- **Controller-qualified profile:** gates H1 to H4 below also pass on named CPUs and
  firmware. This is never a safety certification or a claim about controllers that were
  not tested.

## Feature and assurance matrix

"Proved" names the theorems; each is checked by `lake exe s7commplus-lean-axioms`.
"Hardware" lists only runs of the Lean client itself, not of s7commplus.

| Feature | Proved | Tested | Hardware | Remaining boundary |
| --- | --- | --- | --- | --- |
| VLQ, unsigned and signed, 32 and 64 bits ([Vlq](../LeanS7CommPlus/Vlq.lean), [VlqSigned](../LeanS7CommPlus/VlqSigned.lean), [VlqAssurance](../LeanS7CommPlus/VlqAssurance.lean)) | Round trips (`Vlq.decodeUInt32_encodeUInt32`, `Vlq.decodeInt64_encodeInt64`), exact lengths, minimality (`Vlq.decodeUInt32_minimal`, `Vlq.decodeInt64_minimal`) and the exact accepted sets (`Vlq.decodeUInt32_eq_ok_iff`, `Vlq.decodeInt64_eq_ok_iff`) | 231 encode and 39 decode vectors from `vlq.py`; the differential fuzzer | Every session below | None. The decoders accept over-long forms, as Python does (open decision 4). |
| Frames and fragments ([Frame](../LeanS7CommPlus/Frame.lean), [Fragments](../LeanS7CommPlus/Fragments.lean), [SystemEvents](../LeanS7CommPlus/SystemEvents.lean)) | `decodeFrame_canonical`, `decodeFragments_canonical`, `reassemble_bound`, `reassemble_dropSystemEvents` | Emulator runs with whole and fragmented replies | Multi-fragment EXPLORE replies on a CPU 1211C, a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9; their fragment sizes are recorded in the plan | No controller has sent a SystemEvent between fragments; the dropping of them is checked against s7commplus by the fuzzer only. |
| PValues and object trees ([PValue](../LeanS7CommPlus/PValue.lean), [Tree](../LeanS7CommPlus/Tree.lean)) | `decodePValue_encode`, `decodePValue_canonical`, `decodeTree_encode`, `decodeTree_canonical` | The CPU 1214C fixture session byte for byte; a whole type object (GT_Scratch_Opt, with both type-information lists and an AttributeIdFlags) byte for byte; the fuzzer | Browse on four CPUs; on 2026-12-07 the whole type-information container of three CPUs (the type-information row below) decodes to its last object, with the objects, relation ids and member counts s7commplus reads | VLQ-element arrays, packed structs and the EXPLORE elements `A5`–`AA` have no capture (H3). An object start whose AttributeId is not 0 is followed by one more VLQ (AttributeIdFlags); with that layout every object of the three containers decodes. s7commplus skips that byte as an unknown tag, which works only while its value is not a tag value. The flags bit `0x80` is accepted and dropped on scalars and fixed-size arrays (`Value.Form`), as s7commplus ignores it; its meaning is not known. |
| Headers and the V3 envelope ([Message](../LeanS7CommPlus/Message.lean)) | `decodeRequestHeader_canonical`, `decodeResponseHeader_canonical`, `decodeIntegrityEnvelope_canonical` | Fixture frames | Every keyed session | None. |
| Data-block reads and writes ([Access](../LeanS7CommPlus/Access.lean), [Write](../LeanS7CommPlus/Write.lean), `Client.readDb`, `Client.writeDb`) | `decodeReadRequest_canonical`, `decodeReadReply_canonical`, `decodeWriteRequest_canonical`, `decodeWriteReply_canonical`, `ReadReply.results_spec` | `integration/run.py` against the emulator; over TLS, `tls/integration.py` against the V2 emulator, whose replies end like a PLC's (IntegrityId, four zero bytes; s7commplus#284); S7-1500 partial-failure replies | Reads and writes (read back and restored) on a CPU 1512SP F-1 PN FW V2.6.1, a CPU 1211C FW V4.5.2 and a CPU 1511-1 PN FW V2.9.9; over TLS on a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V3.0.3 | Absolute offsets only, so standard-access DBs only. Inputs, outputs, markers, counters and timers through `PlcSession.readArea`/`writeArea` (`ItemAddress.area`, `ItemAddress.area_eq_symbolic`); `integration/fuzz.py` checks the DB and area request payloads against s7commplus byte for byte, but the emulator serves no controller areas, so area access is not run end to end. Several items per request: see the row below. |
| Reads by LID path (`ItemAddress.symbolic`, `Client.readSymbolic`) | The address and reply codecs above (`decodeReadRequest_canonical`, `decodeReadReply_canonical`) | Item addresses equal s7commplus's encode_item_address; value bytes follow s7commplus's decode_pvalue_to_bytes; `integration/run.py`: the emulator serves the `[3, start, size]` path and refuses a member path | On 2026-12-06 (the CPU 1512SP F-1 PN again on 2026-12-07), every member of `GT_Scratch_Opt` (optimized) and `GT_Scratch_Std` (24 leaves: BOOL, INT, DINT, REAL, LREAL, CHAR, STRING, WSTRING, TIME), with the LIDs s7commplus browsed, read the same bytes as s7commplus on a CPU 1511-1 PN FW V2.9.9, a CPU 1211C FW V4.5.2 and a CPU 1512SP F-1 PN FW V1.8.4 (which sends STRING and WSTRING as arrays with flags `0x90`) | Symbol CRC 0 only. |
| Type-information lists ([TypeInfo](../LeanS7CommPlus/TypeInfo.lean)): the vartype list (`0xAB`) and varname list (`0xAC`) | `decodeVartypeList_encode`, `decodeVartypeList_canonical`, `decodeVarnameList_encode`, `decodeVarnameList_canonical`: strict, the consumed bytes are the value's encoding | Two s7-ground-truth types' lists, one spanning two blocks, decode and re-encode byte for byte; offset-info sizes equal s7commplus's; the fuzzer compares both with s7commplus's parse_vartype_list and parse_varname_list | On 2026-12-07, every list in the type-information container of a CPU 1211C FW V4.5.2, a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9 (550 lists, 4478 vartype elements, up to 22 blocks) gave the elements, names and lengths s7commplus reads | Read as tree items (`Item.vartypes`, `Item.varnames`). The client's EXPLORE of the container (`Client.typeInformation`, `typeObjects`) and its read of a data block's type-info id (`Client.typeInfoId`) gave, on 2026-12-07 on the same three CPUs, the type objects, members (LID, software datatype, offset-info selector, name) and order that s7commplus reads, and the type-info id of every data block (30, 37 and 37) that s7commplus reads. The offset-info layouts (selectors 0, 4, 7 and 14 not seen) are kept as bytes. |
| Tags, their addresses and names ([TagTree](../LeanS7CommPlus/TagTree.lean), [Symbols](../LeanS7CommPlus/Symbols.lean), `Client.allTags`, `Client.readTag`) | `findTag_eq`: finding a tag by name gives exactly the first tag of the program's list with that name. `resolveTag_only`: a resolved tag is the only one with its name; `resolveTag_self`: every tag resolves by its own name when names have one path (`onePathPerName`, `programTags_nodup`). `countTags_eq`: counting without expanding arrays is the length of the list. Structs, arrays and one level at a time (`tagsInside`, `symbolChildren`, `symbolLeaves`, `symbolCount`): `tagsInside_eq`, `findPlace_name`, `symbolCount_eq`. Condition: regular multi-dimensional arrays (`TypesRegular`) | Fuzz kinds `tagpaths` and `tags`: lists with optimized and standard addresses, counts and single names equal s7commplus's `typeinfo.py` (build_flat_list, SymbolTree) on random programs, with names that hold `.` or `[`; the GT_Scratch_Opt type object of a CPU 1511-1 PN FW V2.9.9 | With the version of this module before it gave addresses, on 2026-12-07: the name and access sequence of every tag of every data block equal s7commplus's browse(): 4267, 5419 and 5429 tags on a CPU 1211C FW V4.5.2, a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9. Reads by name of 56, 77 and 77 sample tags gave the bytes s7commplus reads by LID path | Offset-info selectors 0 and 15 (function-block instances) are followed as structs, as s7commplus does. The type information is read on each call; `Client.readTags` reads it once per batch |
| Tags of some data blocks, and noticing a changed program ([Browse](../LeanS7CommPlus/Browse.lean), CLI `symbols BLOCK...`) | `BrowseAssurance.programTags_selected`: the tags of the chosen blocks are those the whole program gives for them; `BrowseAssurance.exploreTypes_ok`, `BrowseAssurance.wantedBlocks_ok`; `BrowseAssurance.refreshCatalog_unchanged`: "nothing changed" is said only after every recorded type gave its recorded modification time | Fuzz kinds `wantedblocks`, `typewalk` and `typeobject` against s7commplus; the TLS job in CI compares `symbols 41` with the full list on the emulator | Not recorded for the Lean client | Condition: no type holds itself. A change the controller does not record as a new modification time or block list is not noticed, as in s7commplus |
| Several items per request ([Batch](../LeanS7CommPlus/Batch.lean), [Multi](../LeanS7CommPlus/Multi.lean)): reads and writes by DB range, LID path and tag name, split over several requests as s7commplus `_request_chunks` splits a batch | `planRequests_spec` (the requests hold the items in order, none empty, each within the item cap and the frame-byte limit), `readBatch_one_per_item`, `writeBatch_one_per_item` (one result per item, in request order), `ReadReply.itemResults_spec`, `WriteReply.itemErrors_spec`. No new decoder: the replies go through `decodeReadReply` and `decodeWriteReply` | Multi-item payloads, the frame overheads (plain, SessionKey, TLS) and eight splits (item cap, byte limit, both, neither, a trimmed estimate, an item too large) equal s7commplus 565329e's byte for byte (`testMultiItem`); also equal to the pinned 0.3.0's; `integration/run.py` reads and writes by DB range and LID path over several requests in the plain, fragmented and SessionKey passes and agrees with s7commplus's db_read_multi; `tls/integration.py` reads and writes two items in one request against the V2 emulator, whose replies end like a PLC's (s7commplus#284). `tls/integration.py` also reads by LID path and tag name (`read-lids-multi`, `write-lids-multi`, `read-tags`) over several requests against a symbolic DB the emulator serves from an S7-1500 capture. `writeTags` has not run | None | The limits are s7commplus's defaults: 50 items (a CPU 1215C FW V4.2 refuses a read of 51) and 900 frame bytes (PLCSIM Advanced V8), neither measured with this client nor on an S7-1500. A read reply with a non-zero return value and no failed item is a request refused as a whole, as s7commplus reads it: every item gets the return value as its error, where s7commplus's read_symbolic_multi raises. What a controller sends for a refused batch (a 51-item read) is not captured. A batch over several requests is not atomic: a failed request after the first ends a write with the items that may or may not have been written. |
| Data-block list (`Client.listDataBlocks`) | `decodeTrees_canonical` | Emulator browse; a block's name and number are its own attributes, not those of objects nested in it (an instance data block) | As for reads; on 2026-12-07 every data-block name on three CPUs equals s7commplus's | None beyond the EXPLORE elements above. |
| Plain V1 session ([Session](../LeanS7CommPlus/Session.lean)) | `Session.send_spec`, `Session.receive_spec`, `Session.initSsl_only_before_createObject`, `Session.ready_only_after_setup` | Every request frame equals the Python client's on the emulator | None: every tested CPU needs a SessionKey or TLS | No controller that accepts plain V1 has been tried. |
| V1 SessionKey, families 00 and 01 ([SessionKey](../LeanS7CommPlus/SessionKey.lean), [KeyedSession](../LeanS7CommPlus/KeyedSession.lean), [Blob](../LeanS7CommPlus/Blob.lean), [KeyDerivation](../LeanS7CommPlus/KeyDerivation.lean)) | `Session.sendKeyed_spec`, `Session.sendKeyed_counter`, `Keyed.openReply_sound`, `decodeSecurityKey_canonical` | Three whole blobs equal s7commplus's; key derivation on known answers for all 25 public keys | Family 00: CPU 1512SP F-1 PN FW V2.6.1, CPU 1511-1 PN FW V2.9.9. Family 01: CPU 1211C FW V4.5.2, CPU 1215C FW V4.0 (reads and browse) | None. |
| PLCSIM key family 03 ([Plcsim](../LeanS7CommPlus/Plcsim.lean)) | `Plcsim.plcsimBlob_spec`, `Plcsim.plcsimLegitimation_spec`, `Plcsim.metadata_size`, `Plcsim.legitimationHeader_size`, `Plcsim.echoRewrite_keys`, `Plcsim.patchServerSessionVersion_noElements`, `Plcsim.generator_onCurve` | The fuzz kinds `gcm24`, `plcsimblob`, `plcsimlegit` and `plcsimecho` equal s7commplus byte for byte; known answers in `testPlcsim`; `integration/run.py` reads, writes, browses and legitimates against an emulator with a family-03 key, whole and split replies | None: not run against PLCSIM Advanced | Structural proofs only: GCM and P-256 are not proved equal to their standards. The emulator holds a fixed session key and cannot open the blob, so the run checks the session after setup, not the blob. |
| V3 integrity and IntegrityIds ([Integrity](../LeanS7CommPlus/Integrity.lean), [IntegrityId](../LeanS7CommPlus/IntegrityId.lean), [Sha256](../LeanS7CommPlus/Sha256.lean)) | `openV3_sealV3`, `openFragments_sound`, `IntegrityCounters.ids_nodup`, `decodeLeadingIntegrityId_canonical`, `decodeTrailingIntegrityId_canonical`, `checkReplyIntegrityId_ends`, `checkReplyIntegrityId_explore`, `Keyed.openReplyTo_spec`, `checkEmulatorReplyIntegrityId_ends`, `checkEmulatorReplyIntegrityId_leading` | HMAC-SHA256 against `hashlib`, `hmac` and RFC 4231; the reply id's value on the CPU 1214C fixture, on captured replies and along the request sequences of Lean's captured sessions, a wrong id refused, the emulator's reply layout refused in the controller profile, and the emulator's ids checked in every keyed and TLS integration run. The value rule was found on about 1,500 captured keyed replies (Lean, s7commplus and TIA Portal sessions on a CPU 1211C FW V4.5.2, a CPU 1512SP F-1 PN FW V2.6.1 and V1.8.4 and a CPU 1511-1 PN FW V2.9.9, 2026-11-28 to 2026-12-07) | As for SessionKey; the value check itself has not run against a controller | The reply id's value is checked from a controller in a SessionKey session (families 00 and 01) and, over TLS, in read replies only (`replyIntegrityId`, `tlsReplyIntegrityId`). The emulator's values are checked where it puts them (`emulatorReplyIdFill`). Not checked: PLCSIM, the legitimation reply of an S7-1500, TLS replies other than reads, and generic error replies. The sum is taken modulo 2³² by choice; no capture shows the controller's value after the 16-bit sequence number wraps. SHA-256 is proved equal to FIPS 180-4 (`Fips180.sha256_eq`) and HMAC to RFC 2104 (`Hmac.sha256_eq`); neither is constant-time. |
| Key renewal (`Client.renewSessionKey`) | `Keyed.finishRenewal_spec`, `Keyed.finishRenewal_unopened` | A recorded s7commplus renewal re-encodes byte for byte | CPU 1512SP F-1 PN FW V2.6.1, CPU 1211C FW V4.5.2 | None. |
| Legitimation in a SessionKey session ([Legitimation](../LeanS7CommPlus/Legitimation.lean)) | `decodeLegitimationChallenge_canonical`, `legitimationRefused_iff`, `legacySystemOmsEcho_spec`, `legacySystemOmsEcho_udint` | The setup, challenge read and answer frames equal Python's in a recorded session | CPU 1211C FW V4.5.2 (access-level password): the right password accepted, a wrong one refused (2026-12-06, with #47) | The client does not read the protection level back to confirm the drop, as the TLS exchange does. The SystemOMS 704 echo for newer firmware (gijzelaerr/s7commplus-python#353) ran only against the emulator. |
| TLS 1.3 sessions and legitimation over TLS ([tls/](../tls/README.md), [TlsLegitimation](../LeanS7CommPlus/TlsLegitimation.lean)) | `decodeProtectionLevel_canonical`, `legitimationOutcome_ok_iff`, `Aes.pkcs7Pad_size` | The legacy and new exchanges equal s7commplus's recorded requests; `tls/integration.py`: session, browse, read and write against the V2 emulator with TLS, and both exchanges against a subclass that adds the device string, the level read and a legitimation check (the emulator itself accepts any answer and reports no level) | Browse, read and write on CPU 1511-1 PN FW V2.9.9 and CPU 1512SP F-1 PN FW V3.0.3; a wrong certificate pin refused. Legacy legitimation on a CPU 1512SP F-1 PN FW V4.1.6 configured as V3.0 (user management): the right password accepted, protection level 3 to 0, a wrong one refused (2026-12-06). The new exchange with a user name on a CPU 1211C FW V4.7 (protection level 4 to 1) and a CPU 1512SP F-1 PN FW V4.1 (4 to 0) on 2026-12-17 and 2026-12-28; on both, and on a CPU 1511-1 PN FW V2.9, the data blocks and tag names equal s7commplus's (2026-12-28, tls13-lean a477594) | Every operation is the plain client's, run over TLS (`Client.tls`, `ClientIO.step_tls_ok`); subscriptions, alarms and reconnecting inside TLS have run against the emulator only. A wrong password in the new exchange has not been tried on a controller (H2). |
| The client's own parsing (phase 9) | `splitResponse_canonical`, `decodeReturnValue_canonical`, `setVariableAccepted_spec`, `decodeWithIntegrity_spec` | Emulator and fixtures | As above | None. |
| Session information and the device table ([SessionInfo](../LeanS7CommPlus/SessionInfo.lean), [Devices](../LeanS7CommPlus/Devices.lean)) | `decodeCreateObjectReply_canonical`, `sessionOmsVersion_omsVersionStruct`, `parseDeviceString_spec`, `parseDeviceString_name` | Fuzz kinds `sessioninfo` and `createobj`; the device table is generated from s7commplus's | Not recorded for the Lean client | The TLS client keeps no CreateObject reply. The emulator sends its session id as Roles (305), so roles are compared only on fixtures. |
| Station name and network parameters ([Network](../LeanS7CommPlus/Network.lean)) | `Network.parameters_records`, `Network.parametersOf_ok`, `Network.networkParameters_object`, `Network.stationName_object` | Fuzz kinds `station` and `network`; the emulator's name and parameters | Replies of a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1211C FW V4.7 decode; the Lean client has not run it against a controller | The record layout, and which of attributes 3586 to 3588 is the active setting, are controller facts. |
| CPU state, control, clock and identification ([CpuState](../LeanS7CommPlus/CpuState.lean), [Control](../LeanS7CommPlus/Control.lean), [Identification](../LeanS7CommPlus/Identification.lean)) | `cpuState_run_iff`, `cpuState_stop_iff`, `setVariablePayload_layout`, `operatingStatePayload_value`, `clockWritePayload_value`, `decodeImRecord_canonical`, `decodeImText_canonical`, `decodeClockReply_canonical` | Fuzz kinds `opstate` and `clockset` byte for byte; the emulator's state, clock and identification | Not recorded for the Lean client; RUN/STOP and the clock write are never run against a controller | Which operating-state codes a CPU reports is a controller fact (`cpuState`). |
| Data subscriptions ([Subscription](../LeanS7CommPlus/Subscription.lean), [Notification](../LeanS7CommPlus/Notification.lean), [SubscriptionRegistry](../LeanS7CommPlus/SubscriptionRegistry.lean), [Dispatch](../LeanS7CommPlus/Dispatch.lean)) | `Subscription.decodeReferenceList_canonical`, `decodeNotification_canonical`, `SubscriptionRegistry.apply_wellFormed`, `SubscriptionRegistry.creditUpdate_range`, `sortIncoming_notification`; splitting large ones ([SubscriptionGroups](../LeanS7CommPlus/SubscriptionGroups.lean)): `Subscription.subscriptionGroups_spec`, `Subscription.subscriptionGroups_fit`; TLA+ `Resubscribe` with trace validation | Fuzz kinds `incoming`, `subgroups` and `subregistry` (every registry operation against s7commplus's); `integration/run.py` subscribes, receives and resubscribes against the emulator | Not recorded for the Lean client | The emulator notifies only on change. Over TLS the same code runs, checked against the emulator by `tls/integration.py`. |
| Alarms ([Alarm](../LeanS7CommPlus/Alarm.lean), [Alarms](../LeanS7CommPlus/Alarms.lean), [AlarmText](../LeanS7CommPlus/AlarmText.lean)) | `decodeAlarmNotification_canonical`, `AlarmText.fill_token`, `AlarmText.scaled_close`, `AlarmText.shortest_readsBack`, `encodeAlarmSubscription_split`, `alarmRequestSet_size`, `systemEventSkippable_spec` | Fuzz and corpus kinds `alarmsub`, `alarmexplore` and `alarmrecords` against s7commplus; whole texts with their values (`alarmtext`) | None: the emulator refuses alarm subscriptions and has no alarms | Acknowledging is out of scope (s7commplus has none); `%r` of a character above U+00FF takes it for printable. |
| Comments, XML and inflate ([Inflate](../LeanS7CommPlus/Inflate.lean), [Xml](../LeanS7CommPlus/Xml.lean), [Comments](../LeanS7CommPlus/Comments.lean), [BlockInterface](../LeanS7CommPlus/BlockInterface.lean), [CommentResolution](../LeanS7CommPlus/CommentResolution.lean), [ProgramComments](../LeanS7CommPlus/ProgramComments.lean), [ExploreXml](../LeanS7CommPlus/ExploreXml.lean)) | `Inflate.inflate_done`, `Inflate.Huffman.decode_advances`, `ExploreXml.findAndDecompress_preset`, `Xml.attributes_nodup`, `Comments.presetIdentities_adler_unique`, `Comments.update_keys_nodup`, `BlockInterface.fromTagXml_id`, `Comments.breadthFirst_prefix`, `Comments.find_language` | Fuzz kinds `xml`, `linecomments`, `presets` and `explorexml`; captured preset streams of a CPU 1512SP F-1 PN inflate equal to zlib; `integration/run.py` reads the emulator's comments | Captured streams only | The preset dictionaries are LGPL and loaded at run time. The XML reader is an ElementTree-compatible subset: namespaces, processing instructions and DOCTYPE internals are refused. Inflate is not proved equal to RFC 1951; it is checked against zlib. |
| Tags and data blocks from one EXPLORE reply ([ExploreTags](../LeanS7CommPlus/ExploreTags.lean)) | `ExploreTags.identTags_spec`, `ExploreTags.contentBlocks_mem`, `ExploreTags.addressParts_bit`, `ExploreTags.addressParts_wide`, `ExploreTags.firstStream_header`, `ExploreTags.standardStream_first` | Fuzz kinds `identtags`, `areatags`, `blockreply` and `listedblocks` against the functions in s7commplus's tag browser | The captured M area of an S7-1200 G2 FW V4.1 reads as s7commplus reads it | Not called by the Lean client, which reads the type information instead. A stream cut short is refused |
| Block properties and program objects ([BlockProperties](../LeanS7CommPlus/BlockProperties.lean), [IdentEs](../LeanS7CommPlus/IdentEs.lean), [ProgramObjects](../LeanS7CommPlus/ProgramObjects.lean), by name or number: [BlockLookup](../LeanS7CommPlus/BlockLookup.lean), CLI `properties`) | `kindOfDatablockType_instance_iff`, `kindOfTypeInfo_udt_iff`, `details_typeInfo`, `programObjects_child_first`, `apply_knowhow`, `BlockLookup.findObject_ok`, `BlockLookup.findBlock_ok`, `BlockLookup.readProperties_ok` | Fuzz kinds `identes`, `programobjects` and `findblock`; captured block replies | Captured replies only | Replies holding relations or vartypes are left to the fixtures (s7commplus scans their bytes). |
| Texts, alarm classes and folders ([TextLibrary](../LeanS7CommPlus/TextLibrary.lean), [AlarmClasses](../LeanS7CommPlus/AlarmClasses.lean), [ProgramStructure](../LeanS7CommPlus/ProgramStructure.lean)) | `TextLibrary.index_canonical`, `TextLibrary.textAt_canonical`, `TextLibrary.find_fallback`, `AlarmClasses.hmiInfo_encode`, `OperationsIO.exploreWith_ok` | Fuzz kinds `textlists`, `alarmtexts`, `languages`, `listnames`, `alarmclasses`, `hmiinfo`, `listtext` and `program`; `integration/run.py` compares the commands with s7commplus | Replies of a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6, read by s7commplus, decode to what it reads; not recorded for the Lean client | The layouts are controller facts |
| CPU usage, limits and snapshots ([CpuUsage](../LeanS7CommPlus/CpuUsage.lean), [Snapshot](../LeanS7CommPlus/Snapshot.lean), [ObjectRequests](../LeanS7CommPlus/ObjectRequests.lean)) | `CpuUsage.valuesOf_sound`, `Snapshot.mayLoad_ok`, `Snapshot.decodeValueReply_encode`, `decodeVariables_encode`, `decodePath_encode`, `OperationsIO.loadSnapshot_tooLarge` | Fuzz kinds `cpuvars`, `snapvalue` and `jobrequest`; `integration/run.py` takes, loads and resets a data block | Captured replies only; loading has not run from the Lean client on a controller | A part must fit in one request |
| Trace jobs and block watches ([Traces](../LeanS7CommPlus/Traces.lean)) | `Traces.traceJob_decode`, `Traces.watchJob_decode`, `Traces.traces_sound`, `OperationsIO.createTrace_malformed`, `OperationsIO.deleteListed_unlisted` | Fuzz kinds `traces`, `measurements`, `watch` and `jobrequest`; `integration/run.py` installs, enables and deletes a trace and watches a block | The reply of a CPU 1511-1 PN FW V2.9.9 without traces | The byte strings of a job are passed on as they are; no job has run on a controller |
| Typed tag writes ([TypedWrite](../LeanS7CommPlus/TypedWrite.lean)) | `typedValue_spec`, `typedScalar_spec`, `writeForm_supported` | Fuzz kind `tagwrite` byte for byte | Not recorded for the Lean client | The values themselves are in the next row. |
| Tag values ([TagValues](../LeanS7CommPlus/TagValues.lean)) | `TagValues.encode_decode`, `TagValues.encode_injective`, `TagValues.decode_strict`, `TagValues.decode_reencode`, `TagValues.encode_accepted` | Fuzz kinds `tagvalue`, `tagvaluewrite` and `tagvalueint` against s7commplus `decode()` and `encode()` for every software datatype | Not run by the Lean client | Called by `Client.readValues` and `Client.writeValues` (next row but one). The nanosecond types keep the count s7commplus cuts to microseconds. |
| Structs and arrays ([TagStructures](../LeanS7CommPlus/TagStructures.lean)) | `TagStructures.split_assemble`, `TagStructures.writeStructure_readStructure`, `TagStructures.split_sublist`, `TagStructures.dtlOf_dtlMembers`, `TagStructures.parsePath_renderPath` | Fuzz kinds `assemble` and `split` against s7commplus's, malformed names and values included | Not run by the Lean client | Indices are ASCII digits; the round trip needs DTLs of whole microseconds with their own weekday (`TagStructures.DtlsExact`). |
| Values by name ([NamedValues](../LeanS7CommPlus/NamedValues.lean), `Client.readValues`, `Client.writeValues`, CLI `read-values` and `copy-value`) | `NamedValuesIO.planValue_tags`, `NamedValuesIO.encodeValues_ok`, `NamedValuesIO.encode_assemble`, `NamedValuesIO.readValues_ok`, `NamedValuesIO.writeValues_ok`, `NamedValuesIO.writeValues_refused` | `tls/integration.py` reads structs and arrays of the emulator and copies one onto another | Not run by the Lean client | Only an ambiguous name is refused; s7commplus refuses a program with two tags of one name |
| Reconnect and auto-reconnect ([Lifecycle](../LeanS7CommPlus/Lifecycle.lean)) | `Lifecycle.recover_moved`, `Lifecycle.withAutoReconnect_once`, `Lifecycle.withAutoReconnect_calls`; TLA+ `Lifecycle` and `AsyncClient` | `integration/run.py` against an emulator that resets the connection after every read | Not recorded for the Lean client | The auto-reconnect check is flaky on Windows and macOS CI runners (a reset can surface as an unrecognised socket error). |
| The client's IO on the wire ([ClientIO](../LeanS7CommPlus/ClientIO.lean), [OperationsIO](../LeanS7CommPlus/OperationsIO.lean), [SessionKeyIO](../LeanS7CommPlus/SessionKeyIO.lean), [MultiIO](../LeanS7CommPlus/MultiIO.lean), [ProbeIO](../LeanS7CommPlus/ProbeIO.lean), [SubscriptionIO](../LeanS7CommPlus/SubscriptionIO.lean), [CliAssurance](../LeanS7CommPlus/CliAssurance.lean), [TlsSessionIO](../LeanS7CommPlus/TlsSessionIO.lean), [MultiAssurance](../LeanS7CommPlus/MultiAssurance.lean)) | `ClientIO.exchange_sends`, `ClientIO.exchange_ok`, `ClientIO.step_ok`, `ClientIO.renewal_ok`, `ClientIO.openPlain_ok`, `OperationsIO.readBlob_ok`, `OperationsIO.writeBlob_ok`, `OperationsIO.readCpuState_ok`, `OperationsIO.setClock_ok`, `SessionKeyIO.setupSessionKey_ok`, `SessionKeyIO.openSessionKey_ok`, `MultiIO.readItems_ok`, `MultiIO.writeItems_ok`, `MultiIO.resolveTagLeaves_ok`, `MultiIO.readTags_ok`, `MultiIO.writeTags_ok`, `MultiIO.allTags_ok`, `MultiIO.readIdentification_ok`, `ProbeIO.probe_log`, `ProbeIO.probe_ok`, `ProbeIO.probe_refused`, `SubscriptionIO.trySubscribe_ok`, `SubscriptionIO.receiveNotification_sends`, `SubscriptionIO.receiveAlarmNotification_sends`, `SubscriptionIO.resubscribe_sends`, `SubscriptionIO.setOperatingState_ok`, `CliAssurance.runCommand_withoutControl`, `CliAssurance.parseCommand_allowControl`, `TlsSessionIO.openTls_ok`, `TlsSessionIO.stepReply_ok`, `readBatchWith_one_per_item`, `writeBatchWith_one_per_item` | Every integration run | Every hardware run above | Proved on a trace of the wire, not of sockets, and for any random draws. The TLS records, handshake and certificate pin are tls13-lean's (trusted). |

## Gates

**L1, decoders.** Every decoder the client reaches has a round trip and a canonical-form
theorem, a proved leniency, or a stated lossy characterisation. *Met* (plan phases 8 and
9); kept by the rule in [CLAUDE.md](../CLAUDE.md) that a new decoder brings its theorem in
the same PR.

**L2, the local profile.** `lake exe s7commplus-lean-tests`, `lake exe
s7commplus-lean-axioms`, `integration/run.py` and `integration/fuzz.py` (accept-different
0) pass, and for `tls/` its `integration.py`. *Met* on `main`; CI runs them on Linux,
macOS and Windows.

**H1, legitimation in a SessionKey session.** A Lean-built legitimation answer is
accepted by a password-protected controller and a wrong password is refused. *Met* on
2026-12-06 on a CPU 1211C FW V4.5.2 (key family 01), with #47: before it, the client took
that CPU's refusal, the positive return value `0x2605990006990016`, for success. Not yet
checked: family 00, and reading the protection level back to confirm it dropped.

**H2, legitimation over TLS.** The same over TLS, in both exchanges. *Mostly met*. On
2026-12-06: the legacy exchange on a CPU 1512SP F-1 PN FW V4.1.6, whose device string
says V3.0 (its configured version), so both this client and s7commplus pick legacy and
send no user name; the right password of its local user dropped the protection level
from 3 to 0, and a wrong one was refused (`0x2605990007CD0016`). The new exchange,
with a user name, was accepted on 2026-12-17 and again on 2026-12-28 by a CPU 1211C FW V4.7
(protection level 4 to 1) and a CPU 1512SP F-1 PN FW V4.1 (4 to 0). *Open*: a wrong password
in the new exchange, not tried so as not to lock the account.

**H3, captured controller facts.** Captures fix the values the model takes as named
parameters today. *Mostly met* on 2026-12-06: the reply IntegrityId position for
GetMultiVariables, SetMultiVariables, SetVariable and GetVarSubstreamed on both key
families, and the fragment sizes of three CPUs (see the plan's "What remains"). Each
capture qualifies only the conversation it shows. The type-information container of three
CPUs (2026-12-07) uses the elements `A1`–`A3`, `AB` and `AC` only, and the object tree decoder reads all of it. *Open*: the EXPLORE
elements `A5`–`AA`, VLQ-element arrays and packed structs, which need a program that holds
such data.

**H4, an S7-1200 on FW V4.0.** Either the session works, or the reason it does not is
recorded as a controller fact. *Met* on 2026-12-22. The reason was found from a capture of TIA Portal on a CPU 1215C (6ES7 215-1HG40-0XB0) and runs of
s7commplus against it: that CPU advertises no public key and verifies V3 frames with the key
inside the SecurityKey blob, not with the session key derived from it
(`blobKeySigns`, gijzelaerr/s7commplus-python#335). Both clients now connect,
browse and read there: this one lists the same 3881 tags as s7commplus, and the 20 tag values
compared are equal. Writes and key renewal have not been run on that CPU.

## Concurrency and time (TLA+)

Behaviour with several tasks, frames in flight or sessions that come back is modelled in
TLA+ ([tla/](../tla/README.md)) and checked by TLC in CI: the asyncio client's request
lock and auto-reconnect, key renewal with notifications in flight, resubscribe across
reconnects, the sequence-number wrap and the session lifecycle. These are models of the
design, not of the code, except `Resubscribe`: CI checks random traces of s7commplus's
subscription registry against it (trace validation, `tla/trace/resubscribe.py`). The models
found four s7commplus bugs: a queued notification refused after a renewal and a pending
subscription forgotten (gijzelaerr/s7commplus-python#317), and, by trace validation, two
mix-ups of subscriptions that share an id across sessions (gijzelaerr/s7commplus-python#318).

## What is outside this contract

Python parity other than symbolic access (see the scope list above) waits for an owner
decision. A Lean server, production use and safety certification are non-goals of the
plan. Writes to anything but a data block, CPU mode changes and block downloads are not
client operations and are not tested.
