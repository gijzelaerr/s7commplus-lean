# What is proved, module by module

The theorem catalogue of s7commplus-lean: for each module, what its decoders, encoders
and state machines are proved to do, and what is only tested. Every theorem named here
in backticks is checked by `lake exe s7commplus-lean-axioms`, which fails if a cited
theorem does not exist or depends on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. The [completeness contract](COMPLETENESS.md) says which of these the
client's operations rely on, what was tested against the Python reference and what has
run on a real controller.

Decoders are classified as **strict** (the accepted bytes are exactly the encoding of the
value), **lenient** (more than one encoding is accepted, and the theorem says exactly
which) or **lossy** (the decoder keeps a few fields; the theorem describes the payloads it
accepts). A *round trip* theorem says decoding the encoding of any value, inside arbitrary
surrounding bytes, returns it and consumes exactly its encoding; a *canonical-form*
theorem says what an accepted input looks like.

## Wire encoding

### Unsigned VLQ

Module: `LeanS7CommPlus.Vlq`.

`Vlq.decodeUInt32_encodeUInt32` and
`Vlq.decodeUInt64_encodeUInt64`: decoding the encoding of any value, inside
arbitrary surrounding bytes, returns it and consumes exactly its encoding.
`Vlq.encodeUInt32_size` and `Vlq.encodeUInt64_size`: one to five and one to nine
bytes. `Vlq.decodeUInt32_canonical`: the only non-minimal input the decoder
accepts is the minimal encoding preceded by `0x80` bytes (leading zero groups).
`Vlq.decodeUInt64_canonical`: a 64-bit VLQ is either that short form or the
nine-byte form `encodeUInt64Long`, eight continuation groups and a ninth byte
carrying eight bits. The encoder uses the long form from 2⁵⁶ up, but the decoder,
like the Python reference, accepts it for every value: `80 80 80 80 80 80 80 80 05`
is 5. `Vlq.decodeUInt32_encodeNatPadded`, `Vlq.decodeUInt64_encodeNatPadded` and
`Vlq.decodeUInt64_encodeUInt64Long`: all of these forms are accepted, so the
canonical theorems describe what the decoders accept (the exact group bounds are
below).

### Signed VLQ

Module: `LeanS7CommPlus.VlqSigned`.

`Vlq.decodeInt32_encodeInt32` and
`Vlq.decodeInt64_encodeInt64`: round trips inside arbitrary surrounding bytes.
`Vlq.decodeInt32_canonical`: the accepted bytes are exactly the two's-complement
pattern of the value over the number of groups read; the group count is the only
freedom. `Vlq.decodeInt64_canonical`: the same over one to eight groups, or the
nine-byte form `encodeInt64Long` of the 64-bit pattern, accepted for every value
Module: `Vlq.decodeInt64_encodeInt64Long`.

`Vlq.decodeInt32_encodeSignedGroups` and
`Vlq.decodeInt64_encodeSignedGroups`: any group count that leaves room for the sign
is accepted, not only the encoder's.

### VLQ lengths and exact acceptance

Module: `LeanS7CommPlus.VlqAssurance`.

`Vlq.encodeUInt32_size_eq`, `Vlq.encodeUInt64_size_eq`, `Vlq.encodeInt32_size_eq` and
`Vlq.encodeInt64_size_eq`: the exact encoded length as a closed form of the value;
`Vlq.encodeInt32_size` and `Vlq.encodeInt64_size`: one to five and one to nine bytes.
`Vlq.uint32Length_minimal`, `Vlq.uint64Length_minimal`, `Vlq.decodeUInt32_minimal` and
`Vlq.decodeUInt64_minimal`: the unsigned encoders are shortest, and no accepted input
is shorter. `Vlq.int32Length_minimal`, `Vlq.int64Length_minimal`,
`Vlq.decodeInt32_minimal` and `Vlq.decodeInt64_minimal`: the same for the signed
encoders, which write the shortest form as a PLC does (`Vlq.encodeInt32_neg64`: -64
is `40`; `Vlq.encodeInt64_neg2pow55_size`: -2⁵⁵ takes eight groups). The longer forms
s7commplus sent before gijzelaerr/s7commplus-python#272 still decode
(`Vlq.decodeInt32_neg64_long`: `ff 40` is -64; `Vlq.decodeInt64_neg2pow55_long`). `Vlq.decodeUInt32_eq_ok_iff`, `Vlq.decodeUInt64_eq_ok_iff`,
`Vlq.decodeInt32_eq_ok_iff` and `Vlq.decodeInt64_eq_ok_iff`: the exact accepted sets,
every group form whose groups hold the value (up to five or eight groups, including
over-long forms such as `80 00` for 0, `Vlq.decodeUInt32_overlong_zero`) and, for 64
bits, the nine-byte form. The signed sets include -64·128ⁿ⁻¹ in n groups, which
`Vlq.decodeInt32_encodeSignedGroups_fits` and `Vlq.decodeInt64_encodeSignedGroups_fits`
accept. `Vlq.decodeUInt32_canonical_of_size`, `Vlq.decodeUInt64_canonical_of_size`,
`Vlq.decodeInt32_canonical_of_size` and `Vlq.decodeInt64_canonical_of_size`: an
accepted input as long as the encoder's output is that output.
`Vlq.decodeUInt64_of_readGroupsThenByte` and `Vlq.decodeInt64_of_readGroupsThenByte`:
the 64-bit range checks never reject. `Vlq.decodeUInt64_le_size`,
`Vlq.decodeInt32_le_size` and `Vlq.decodeInt64_le_size`: a read never ends past the
data. The tests run the codecs against 231 encode and
39 decode vectors produced by s7commplus's `vlq.py`.

### Scalar PValues

Module: `LeanS7CommPlus.PValue`.

All 22 scalar datatypes, BLOB (plain,
root id 0 or 1, and type-safe, root id 2 or more with its eight-byte header and flags
`0x02`, `0x03` or `0x83`, as s7commplus's codec reads it, or flags 0 with members up to
the key 0, each a plain BLOB, as attribute 7921 of a CPU object sends them) and
WSTRING. `decodePValue_encode`: decoding the encoding of any value, inside
arbitrary surrounding bytes, returns it and consumes exactly its encoding.
`decodePValue_canonical`: an accepted PValue is a zero flags byte, the datatype of
the decoded value and its value bytes in `PValue.BodyForm`: the encoder's bytes,
except that each VLQ field (the VLQ integers, the BLOB root, the BLOB and WSTRING
lengths, and the member keys, roots and lengths of a flags-0 BLOB in `MembersForm`) may take
any form the VLQ theorems allow. Fixed-width fields, REAL and
LREAL included, are kept as raw bits. `PValue.bodyForm_encodeBody`: the encoder's
own bytes are one of those forms.

### Object trees

Module: `LeanS7CommPlus.Tree`.

Objects, attributes, relations, fixed-size
arrays, arrays of BLOBs (flags `0x10`), sparse BLOB and WSTRING arrays (flags `0x40`, a
nonzero key per entry, no key twice, and a closing key 0) and nested structs, read as a flat item sequence with a stack.
A struct whose id s7commplus reads as packed (`0x90000000` to `0x9FFFFFFF` or `0x02000000` to
`0x02FFFFFF`, exclusive, `packedStructId`) is refused: s7commplus reads its members as one
packed value, not as items.
`decodeValue_encode` and `decodeTree_encode`: any well-nested tree, inside arbitrary
surrounding bytes, decodes to exactly its items. `decodeTree_canonical`: an accepted
tree is a well-nested item sequence that closes the outermost object (`Closes [] items`),
and its bytes are the items' accepted forms back to back (`ItemsForm`). Tags, struct
headers, big-endian ids and array flags are exact; the only freedom is the VLQ fields
and the PValues inside. `itemsForm_encodeItems`: the encoder's bytes are one of those
forms. The CreateObject request and reply
trees of the CPU 1214C session decode and re-encode byte for byte.

### Frames

Module: `LeanS7CommPlus.Frame`.

`decodeFrame_encodeFrame`: round trip.
`decodeFrame_canonical`: every accepted frame is exactly the encoding of the
decoded version and data.

### Fragment reassembly

Module: `LeanS7CommPlus.Fragments`.

Replies split over several
fragments, with the trailer after the last only. `decodeFragments_encode` and
`reassemble_encodeFragments`: round trip, and the reassembled data is the fragments'
data in order. `decodeFragments_canonical`: every accepted message is exactly the
encoding of its fragments. `reassemble_bound`: at most `maxFragments` (4096)
fragments and 65535 bytes per fragment. `reassemble_splitData`: reassembly undoes the
emulator's split.

Module: `LeanS7CommPlus.SystemEvents`.

The client drops skippable SystemEvents (`systemEventSkippable`) between the fragments
of a reply, each with or without its own trailer, before it reassembles the reply, and
fails on any other SystemEvent there. `reassemble_dropSystemEvents`: for a reply with up
to `maxSystemEventsPerResponse` (16) such events after its fragments, dropping and
reassembling gives the reply's data. `dropSystemEvents_encodeFragments`: a reply without
SystemEvents passes unchanged.

### Message headers and the integrity envelope

Module: `LeanS7CommPlus.Message`.

The
14-byte request header, the 10-byte response header, and the V3 envelope (`0x20`,
32-byte digest, message). Round trips (`decodeRequestHeader_encode`,
`decodeResponseHeader_encode`, `decodeIntegrityEnvelope_encode`) and canonical
forms: `decodeRequestHeader_canonical` and `decodeResponseHeader_canonical` (only
the two reserved words are ignored) and `decodeIntegrityEnvelope_canonical`
(strict). Every frame of the CPU 1214C session decodes to its header.

## Requests and replies

### GetMultiVariables

Module: `LeanS7CommPlus.Access`.

Item addresses, the object qualifier
(fixed and VLQ forms), the request payload with an optional IntegrityId before the
fill, and the reply's value and error lists. `decodeReadRequest_encode` and
`decodeReadReply_encode`: round trips. The read of the CPU 1214C session and the
four S7-1500 partial-failure replies decode and re-encode byte for byte.
`decodeReadRequest_canonical`: an accepted request payload is exactly an accepted body,
the IntegrityId when one is expected, and four zero fill bytes; the body's zero word,
field count and qualifier prefix are exact, and only VLQ fields have freedom.
`decodeReadReply_canonical`: a return value, then value and error lists, each ended
by item number 0 in any VLQ form.

### SetMultiVariables and per-item read results

Module: `LeanS7CommPlus.Write`.

The write
request (addresses, values numbered from 1, qualifier, fill) and reply, with round
trips `decodeWriteRequest_encode` and `decodeWriteReply_encode`.
`decodeWriteRequest_canonical`: an accepted request payload is exactly an accepted
body (values numbered from 1, each number in any VLQ form, then a single `00` byte),
the IntegrityId when one is expected, and four zero fill bytes.
`decodeWriteReply_canonical`: a return value and an error list. `ReadReply.results`
turns a read reply into one value or error per requested item, and
`ReadReply.results_spec` proves it sound: one result per item, a value only from the
value list with no error for that item, an error only from the error list.

### Several items per request

Modules: `LeanS7CommPlus.Batch`, `LeanS7CommPlus.Multi`.

A
batch of reads or writes goes out in as few requests as s7commplus's limits allow (50
items and 900 frame bytes by default, `BatchLimits`), split as s7commplus
`_request_chunks` splits it, and an item too large for any request is refused before
anything is sent. `planRequests_spec`: the requests hold the items in order, none is
empty, and each stays within both limits. `readBatch_one_per_item` and
`writeBatch_one_per_item`: the merged replies give one result per requested item, in
request order, each the reply's own result for that item (`ReadReply.itemResults_spec`,
`WriteReply.itemErrors_spec`). A write reply is read as s7commplus reads it: per item
for a zero return value or an S7-1500 partial error, otherwise the request is refused
as a whole. `Client.readDbMulti`, `writeDbMulti`, `readSymbolicMulti`,
`writeSymbolicMulti`, `readTags`, `writeTags` and `writeTagsTyped` (with the PValue type
given), and `TlsClient.readDbMulti` and `writeDbMulti`, use them. The payloads and splits
equal s7commplus's byte for byte.

### Tags and their addresses

Modules: `LeanS7CommPlus.TagTree`, `LeanS7CommPlus.TagTreeAssurance`, `LeanS7CommPlus.Symbols`,
`LeanS7CommPlus.IntText`.

`programTags` lists every tag of a program as s7commplus's browse() does: name, LIDs, software
datatype, byte and bit address in optimized and in standard access, array dimensions and the
declared length of a STRING. `findTag` finds one tag by its name without listing the others: it
walks from the data block to the member and element the name leads to. Member names may hold `.`
or `[`. `LeanS7CommPlus.findTag_eq`: for every name, `findTag` gives exactly the first tag of that
list with the name, or none when the list has none.

`onePathPerName` checks, without expanding arrays, that no two siblings share a name and none's
name goes on from another's. `LeanS7CommPlus.programTags_nodup`: then no two tags share a name.
`resolveTag` is what reads and writes by name use. `LeanS7CommPlus.resolveTag_only`: the tag it
gives is in the list, has the name asked for, and **is the only tag with that name**, so a write
by name cannot reach another variable; `LeanS7CommPlus.resolveTag_self`: when names have one path,
every tag is resolved by its own name. `LeanS7CommPlus.programTags_tagBlocks`: a data block whose
name the tag does not start with holds no such tag, so the client reads the type-info ids of the
others only. `LeanS7CommPlus.countTags_eq`: `countTags` is the length of the list.

The one condition, `TypesRegular`, is on multi-dimensional arrays: the axes in use come first and
hold every element. `LeanS7CommPlus.positionOf_labelText` is the arithmetic behind it (an
element's label gives its position back), and `LeanS7CommPlus.parseIntChars_toString` reads back
any printed integer. The differential fuzzer compares the whole list, addresses included, the
count, `onePathPerName` and what single names find with s7commplus's `typeinfo.py` (build_flat_list,
SymbolTree), on random programs with nested types, arrays of every form and names that hold
`.` or `[`.

### Structs, arrays and blocks below a name

s7commplus's `SymbolTree` walks the same tags level by level. `LeanS7CommPlus.tagsInside_eq`: the
tags inside a struct, array or block are exactly the ones of the program's list whose name goes on
from its name, in the same order. `LeanS7CommPlus.findPlace_name`: the place found for a path has that
name. `LeanS7CommPlus.symbolChildren_names` and `LeanS7CommPlus.symbolLeaves_names` say what one level and
the leaves below a path are called, and `LeanS7CommPlus.symbolCount_eq` that the count is that of the
leaves. Fuzz kind `tagpaths` compares all four with s7commplus on random programs.

### Some data blocks, and a changed program

Modules: `LeanS7CommPlus.Browse`, `LeanS7CommPlus.BrowseAssurance`.

The tags of some data blocks, from an EXPLORE of each of their types, as s7commplus's
browse(datablocks=...) reads them. `BrowseAssurance.wantedBlocks_ok`: the chosen blocks are listed
blocks that a name or number asked for names, and every one asked for is among them.
`BrowseAssurance.exploreTypes_ok`: the fetched types hold every root's type and the type of every
member of every fetched type, each once. `BrowseAssurance.programTags_selected`: **the tags from
those types are the tags the whole program's type information gives for the blocks**, addresses
included, when the types agree with the program's and no type holds itself (`Layered`), as TIA
Portal enforces. `BrowseAssurance.tagsOf_ok` states it for the client's operation.

A tag list kept between reads (`ProgramCatalog`) records the block list and the modification time of
each type it was built from. `BrowseAssurance.refreshCatalog_unchanged`: "nothing changed" is said
only when the block list is the recorded one and every recorded type gave its recorded time in an
EXPLORE of its own sent after the list, and nothing else was sent. The fuzzer compares the choice
of blocks, the walk over the types and the reading of a type object with s7commplus's (kinds
`wantedblocks`, `typewalk`, `typeobject`).

### Session information

Modules: `LeanS7CommPlus.SessionInfo`, `LeanS7CommPlus.Devices`, `LeanS7CommPlus.Session`.

What s7commplus reports about a session without an extra request. `Client.serverSessionRoles`
and `Client.serverSessionRole` are attributes 305 and 299 of the CreateObject reply, the last
scalar UDInt of each as s7commplus keeps them (`decodeCreateObjectReply_canonical` states
them). `Client.sessionOmsVersion` walks the ServerSessionVersion struct at its element
boundaries (`structElements`): `sessionOmsVersion_omsVersionStruct` reads back the SystemOMS
and ProjectOMS of a struct built with them, `structElementsFrom_udint` and
`structElementsFrom_terminator` are its steps. `Client.deviceInfo` splits the device string:
`parseDeviceString_spec` (the order number is the second field, stripped as Python strips,
and nonempty) and `parseDeviceString_name` (name and family come only from the table). The
table is generated from s7commplus's (`integration/devices_table.py`, checked in CI).

`decodeCreateObjectReply` now refuses a reply whose ServerSessionVersion is not in canonical
form: the session echoes the value it re-encodes, and s7commplus echoes the bytes as sent,
so the two would differ on the wire. EXPLORE replies of a controller must end their objects
with zero bytes, or an IntegrityId and zero bytes (`exploreItems`, `zeroTrailer`); s7commplus scans whatever follows, so a byte that closes
an object early no longer makes the two read different CPU states. The fuzzer kinds
`sessioninfo` and `createobj` compare both with s7commplus.

### CPU control and the clock

Module: `LeanS7CommPlus.Control`.

The two writes that change the controller. `operatingStatePayload` is the SetVariable of a
DINT request code to CPUexecUnit.OperatingStateREQ, `clockWritePayload` the SetVariable of a
Timestamp to the clock attribute of object 50. `setVariablePayload_layout` gives the frame
around the value, and `operatingStatePayload_value` and `clockWritePayload_value` read the
value back from inside the payload. `PlcSession.setOperatingState` refuses the two untested
requests as s7commplus does (`OperatingStateRequest.target_some`) and polls the CPU state
until it reaches the target. The CLI sends either write only with `--allow-control`. The
fuzzer kinds `opstate` and `clockset` compare the payloads with s7commplus byte for byte; the
emulator does not model the CPU, so no CI run reaches a controller with them.

### Routing subscription notifications

Module: `LeanS7CommPlus.SubscriptionRegistry`.

What a client does with the notifications of its data subscriptions, as s7commplus's
`SubscriptionRegistry` does it for both of its clients: orphans that wait for their
subscription, change counters, bounded queues, missed sequence numbers and credit updates.
`SubscriptionRegistry.creditUpdate_range` proves every credit update is a limit the credit frame accepts (1 to
255); `SubscriptionRegistry.apply_wellFormed` that no operation lets a queue grow beyond its size or the orphans
beyond 100; `SubscriptionRegistry.route_retired` that a deleted subscription's late notifications are never
queued; `SubscriptionRegistry.route_accept` and `SubscriptionRegistry.State.accept_missed` that a notification is taken by its
subscription and the missed count grows by exactly the jump in sequence numbers. The fuzzer
kind `subregistry` runs random scripts of every operation through both and compares each
result.

### Data subscriptions in the client

Modules: `LeanS7CommPlus.Dispatch`, `LeanS7CommPlus.Client`.

While it waits for a reply the client queues notifications and passes over stale replies,
as s7commplus `_sort_incoming` does (`sortIncoming`; `sortIncoming_notification`,
`staleSequence_self`); in a SessionKey session a frame is opened under the session key
before it is queued. `Client.subscribe` creates a subscription in the session's
subscription container (the CreateObject payload is `Subscription.encodeSubscriptionRequest`,
fuzzed byte for byte as `subreq`), `Client.receiveNotification` routes notifications through
`SubscriptionRegistry` and sends a credit update when the registry asks for one
(`SubscriptionRegistry.creditUpdate_range` keeps it a valid limit), and `Client.unsubscribe`
deletes the subscription object. The fuzzer kind `incoming` compares the frame sorting with
s7commplus, and `integration/run.py` subscribes with the CLI to the emulator in plain and
SessionKey sessions for more notifications than the credit limit.

### Alarms

Module: `LeanS7CommPlus.Alarms`.

`encodeAlarmSubscription` builds s7commplus `build_alarm_subscription_request()`, with and
without the domain filter and text attributes an S7-1200 refuses, and `alarmExplorePayload`
`build_alarm_explore_request()`; both are fuzzed byte for byte (`alarmsub`, `alarmexplore`). The
11-byte request set comes first, so a V3 session's IntegrityId goes after it
(`alarmRequestSet_size`, `encodeAlarmSubscription_split`). `alarmRecords` reads the alarm
objects of an EXPLORE reply or a notification as `_alarm_from_object` does: the integer
fields as `int()` reads them, the name, the state and the timestamps and associated values of
the state struct, the HMI info and the texts grouped by language with Python `dict` semantics
(`alarmRecord_empty`; fuzz and corpus kind `alarmrecords`). Names and texts stay raw UTF-8 and
`LeanS7CommPlus.AlarmText` fills in the `@N%fmt@` tokens. `Client.subscribeAlarms`, `receiveAlarmNotification`,
`unsubscribeAlarms` and `readAlarms` are the client operations; `integration/run.py` reads the
emulator's (empty) alarm list and sees it refuse an alarm subscription, as it refuses the
Python client's.

SystemEvents of 16 to 19 bytes are now skipped as s7commplus skips them
(`systemEventSkippable_spec`); before, only 16-byte ones were.

### Values in alarm texts

Module: `LeanS7CommPlus.AlarmText`.

What s7commplus makes of a text's tokens, `@`, an index, a format such as `%5.2f` and `@`: the
associated value with that index in Python's `%` formatting, or the token itself when there
is no such value or the format cannot show it. All of it is integer arithmetic on the exact value
of a REAL or LREAL. `AlarmText.fill_plain`: a text without `@` stays as it is.
`AlarmText.fill_token`: a token is replaced on its own, and the texts around it are filled on
theirs; `AlarmText.replacement_missing` and `AlarmText.replacement_shown` say by what.
`AlarmText.scaled_close` and `AlarmText.roundDiv_tie`: the digits `%.pf`, `%.pe` and `%.pg`
show are the nearest ones, a tie going to the even digit. `AlarmText.shortest_readsBack`: the
digits `%s` shows are read back as the same LREAL. `AlarmText.layout_length`: a value fills at
least its width. A token `%t#NAME` or `%t#N` takes the text of the value from a text list
(`TextLibrary.TextLists.forAlarms`), whose own tokens are filled in too; lists that use each
other end at a fixed depth and a fixed number of replacements. `AlarmText.formatValue_d` and `AlarmText.formatValue_s` give the two commonest formats
in full. Two limits: `%r` takes every character above U+00FF for printable, and `%c` of a
surrogate code point leaves the token. The differential fuzzer compares whole texts with
s7commplus, with values of every datatype and every flag, width, precision and conversion.

### Texts, alarm classes and folders of the program

Modules: `LeanS7CommPlus.TextLibrary`, `LeanS7CommPlus.AlarmClasses`,
`LeanS7CommPlus.ProgramStructure`.

A text library holds index tables of little-endian records and length-prefixed texts.
`TextLibrary.index_encode`, `TextLibrary.index_canonical`, `TextLibrary.textAt_encode` and
`TextLibrary.textAt_canonical`: an index and a text read back from their encoding, and what is
read is encoded at the offset it was read from. Every index takes its bytes from a budget of the
table's size, so that records that share one large index cannot make a small reply build a large
result. `TextLibrary.textLists` and `TextLibrary.configuredAlarmTexts` read the two libraries,
and `TextLibrary.find_fallback`: a list without a text in a language answers with the text of no
language. `AlarmClasses.hmiInfo_encode`: the class, producer and priority of an alarm read back
from its HMI information. `ProgramStructure.programStructure` reads the document with every
block and tag table and its folder (`ProgramStructure.folderOf_none`,
`ProgramStructure.unescape_plain`). The fuzz kinds `textlists`, `alarmtexts`, `languages`,
`listnames`, `alarmclasses`, `hmiinfo`, `listtext` and `program` compare them with s7commplus.
Whole replies of a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN
FW V4.1.6 (2027-01-02, up to 395 kB, not in the repository) gave the texts, classes and folders
s7commplus reads.

### CPU usage, limits and snapshots

Modules: `LeanS7CommPlus.ObjectRequests`, `LeanS7CommPlus.CpuUsage`,
`LeanS7CommPlus.Snapshot`.

`decodeVariables_encode` and `decodePath_encode`: the requests for several variables of an
object and for a path into it carry exactly these. `CpuUsage.valuesOf_sound`: each number is
that of a variable asked for. `Snapshot.decodeValueReply_encode` reads a part of a data block.
`Snapshot.mayLoad_ok`: a snapshot is loaded only into a block with its type info, its layout
stamp and the size of each part. `OperationsIO.loadSnapshot_tooLarge`: one with a part too large
for a request is refused with nothing sent.

### Trace jobs and block watches

Module: `LeanS7CommPlus.Traces`.

`Traces.traceJob_decode` and `Traces.watchJob_decode`: the object sent for a job reads back as
the job. `Traces.traces_sound`: each trace read is an object of the job container. The byte
strings that say what to record are taken as they are, as in s7commplus.
`OperationsIO.createTrace_malformed` and `OperationsIO.deleteListed_unlisted`: a job without a
request, a trigger or an interpretation, and the deletion of an object the PLC does not list,
send nothing. No job has been installed on a controller.

### Inflate

Module: `LeanS7CommPlus.Inflate`. A DEFLATE (RFC 1951) decoder for the zlib streams with a
preset dictionary in which controllers send comments, IdentES documents and block XML. It
follows zlib's rules for Huffman tables (an over-subscribed table is refused, an incomplete
one only when it has a single one-bit code), stored, fixed and dynamic blocks and back
references into the dictionary. `zlibPreset` checks the zlib header and the dictionary's
Adler-32 and picks the dictionary by that checksum. The Siemens dictionaries are LGPL; they
are passed in at run time and are not part of this repository or the corpus.

`Inflate.inflate_done`: a finished stream's history is the dictionary followed by the output, so no
back reference rewrites the dictionary (`Inflate.blocks_extends`, `Inflate.block_extends`, `Inflate.codes_extends`,
`Inflate.Window.copy_extends`). `Inflate.Huffman.decode_advances`: decoding a symbol moves the bit cursor
forward. `Inflate.adler32_empty` and `Inflate.adler32_wikipedia` fix the checksum. The fuzz and corpus kind
`inflate` compares the decoder with Python's `zlib.decompressobj()` on streams from every
zlib level and strategy, with and without a made-up dictionary; `integration/fuzz.py` also
inflates the five block-property streams of a CPU 1512SP F-1 PN with the dictionaries
s7commplus ships and compares them with Python's output. The bytes a finished stream took
include its end-of-block code, so a zlib trailer is read from the byte after it
(`ExploreXml.findAndDecompress_fixed`).

### The XML document of an EXPLORE reply

Module: `LeanS7CommPlus.ExploreXml`. `ExploreXml.findAndDecompress` is s7commplus
`find_and_decompress()`, which `explore_xml()` applies to an EXPLORE reply: the first
occurrence of each of five magics, the preset-dictionary `78 7D` first, then the standard
`78 01`, `78 5E`, `78 9C` and `78 DA`, and the first stream there that inflates (with the
dictionary its header names, or checked against its Adler-32) to UTF-8. Where s7commplus
returns the part of a preset-dictionary stream it inflated before the reply ended, the Lean
reader refuses the reply. `ExploreXml.findAndDecompress_noMagic`: no magic, no document;
`ExploreXml.attempt_unknownDictionary`: a header naming no dictionary passed in gives no
document there; `ExploreXml.findAndDecompress_preset`: a document at the preset magic is the
answer; `ExploreXml.findAndDecompress_stored` and `ExploreXml.findAndDecompress_fixed` read a
stored and a fixed-Huffman standard stream. The fuzz and corpus kind `explorexml` puts
streams of both kinds, cut short, changed or named for another dictionary, between random
bytes and compares the result with s7commplus; `integration/run.py` compares the CLI's
`explore-xml RID ZLIB_DICTS_DIR` with `explore_xml()` against the emulator for data blocks,
an FB, a UDT and the program.

### XML documents and comments

Modules: `LeanS7CommPlus.Xml`, `LeanS7CommPlus.Comments`. `Xml.document` reads the
documents controllers send (comments, interfaces, IdentES) into the tree Python's
`ElementTree.fromstring` gives: tags, attributes in order, `text` and `tail`. It follows
expat's line-end, attribute-value and reference rules and refuses what the controller
documents do not use (namespaces, processing instructions, a document type declaration with more than a name,
names outside ASCII). `Xml.references_escape`: escaping a string and reading its
references back gives the string. `Xml.attributes_nodup`: the attributes of an element
have distinct names. `Xml.normalizeNewlines_noCR`: no carriage return survives line-end
handling.

`Comments.presetHeaders` finds the preset-dictionary zlib headers of an EXPLORE attribute
as s7commplus `iter_preset_headers()` does (`Comments.presetHeaders_header`), against the
19 dictionary identities s7commplus lists (`Comments.presetIdentities_adler_unique`);
`Comments.presetStreams` inflates them with dictionaries loaded at run time. A stream that
ends before its final block is skipped, where Python keeps the part it decoded.
`Comments.lineComments` reads `LineComm` and `TagLineComm` documents as s7commplus
`_parse_comments()` does, with Python `dict.update` semantics (`Comments.update_keys_nodup`).

The fuzz kinds `xml`, `linecomments` and `presets` compare them with ElementTree and
s7commplus on generated and mutated documents: no accepted document differs. The Lean
reader refuses some documents expat accepts (the classes above); it accepts none that
expat refuses.

### Block interfaces

Module: `LeanS7CommPlus.BlockInterface`. `fromXml` reads a `<BlockInterface>` document into
the member tree s7commplus `BlockInterface.from_xml()` builds: sections, inline Structs, UDTs
and FBs embedded through `SubPartIndex`, the source of an instance DB or a DB of a UDT, the
referenced types, and the same member and depth limits. `fromTagXml` reads a process area's
`IntfDescTag` tags; each tag's id is its LID (`BlockInterface.fromTagXml_id`).
`resolveIdPath` turns a `LineComm` path such as `60[0]:51` into member names, one index per
array dimension, continuing in the members of a type the interface does not embed; nothing
resolves in an empty member list (`BlockInterface.resolveIdPath_nil`). Numbers are read as
Python's `int()` reads ASCII text (`BlockInterface.pyInt_examples`), types as s7commplus's
regular expressions match them (`BlockInterface.typeBlock_array`,
`BlockInterface.typeBlock_bound_constant`, `BlockInterface.elementType_array`).

The fuzz kinds `interface`, `tagxml` and `idpath` compare them with s7commplus on generated
and mutated documents, and `integration/fuzz.py` reads the 14 captured interfaces of an
S7-1200 G2 (FW V4.1) and an S7-1500 (FW V2.9) (`fixtures/s7-1200-1500-block-interfaces.json`,
inflated with s7commplus's dictionaries at run time) and resolves the 56 `LineComm` paths of
those blocks: all equal. Where Python accepts digits or white space outside ASCII, the Lean
reader refuses the number or the path segment.

### Comments on variable names

Module: `LeanS7CommPlus.CommentResolution`. `Comments.resolve` resolves the `LineComm` and
`TagLineComm` comments of the collected blocks and process areas onto `browse()` names, as
s7commplus `CommentCollector.resolve()` and `_Resolver` do: a member typed with a UDT or FB
takes that block's comments, a DB those of the FB or UDT it copies, a block's own comments
win language by language, blocks are resolved once, a block on the way down is not entered
again, and the comment and depth limits raise where Python raises. `Resolved.find` is
`Comments.find()`: `Comments.find_language` proves that each language's text comes from the first
candidate name that has one, and a name falls back to the array it is an element of and to its field in
every element, dropping the fewest and innermost indexes first
(`Comments.splitIndexes_example`). Comment maps keep Python's dict order and unique keys
(`Comments.dictSet_keys_nodup`).

The fuzz kind `resolve` builds small programs (UDTs typed with each other, arrays of UDTs,
inline Structs, an instance DB of an FB, a process area with a UDT-typed tag, mutated
documents and small limits), collects them as `CommentCollector.add()` would and compares the
resolved comments, the languages and `find()` and `languages()` answers with s7commplus. The
generator mutates only with ASCII tokens: a block whose interface the Lean XML reader refuses
(a name outside ASCII) is left out, which changes the result.

### Tags and blocks from one EXPLORE reply

Module: `LeanS7CommPlus.ExploreTags`. An S7-1200 describes an input, output or memory area and its
program as XML documents of their own, which s7commplus reads with `tags_from_explore()`,
`datablocks_from_explore()` and `BlockInterface.from_explore()`. `ExploreTags.firstStream_header`,
`ExploreTags.firstStream_preferred` and `ExploreTags.standardStream_first` say which stream of the
reply is read. `ExploreTags.addressParts_bit` and `ExploreTags.addressParts_wide`: an address as TIA
Portal writes it (`%I0.0`, `%MW102`) gives its area, width, byte and bit back, so two input,
output or memory tags in different places never share one. `ExploreTags.identTags_spec`: every tag with a direct address is listed, in
order, and nothing else; `ExploreTags.contentBlocks_mem` says the same of the data blocks. The fuzz
kinds `identtags`, `areatags`, `blockreply` and `listedblocks` compare them with s7commplus, and
`integration/fuzz.py` reads the captured M area of an S7-1200 G2 FW V4.1.

### Comments of the program

Module: `LeanS7CommPlus.ProgramComments`. `Comments.collect` is s7commplus
`collect_comments()`: it reads the objects of the program's EXPLORE reply breadth first, as
`CommentCollector.add()` takes them from its queue (`Comments.breadthFirst_prefix`), keeps
every process area and every named data block, FB and UDT (`Comments.candidate_unnamed`), the
data blocks in the DB area as the names to resolve from (`Comments.candidate_root`), inflates
the documents of their name, interface and comment attributes with the preset dictionaries
passed in at run time, and resolves them with `Comments.resolve`. Names are read as `add()`
reads them, UTF-16BE with Python's replacement characters when they hold a zero byte
(`Comments.utf16be_pair`, `Comments.utf16be_odd`), else UTF-8, or one character per byte when
they are not valid UTF-8, and attributes keep the last of two with
the same id (`Comments.setAttribute_keys_nodup`). The CLI's `comments ZLIB_DICTS_DIR` explores
the program and prints every comment.

The fuzz kind `commentobjects` builds EXPLORE replies of nested blocks, areas and other
objects with names in WSTRINGs and in UTF-16, Latin-1 or random-byte BLOBs and documents in BLOBs and
sparse BLOB arrays, mutates them, and compares the objects `add()` takes with s7commplus.
Where s7commplus is lenient the Lean reader refuses: an unknown object element, an object
cut short, objects that do not start right after the return value. `integration/run.py`
compares the CLI's `comments` with `get_comments()` against the emulator with documents for a
DB with a UDT member and an inline Struct, an instance DB, an FB, a UDT and the I area, in
whole and split replies, and in SessionKey sessions (which s7commplus does not explore for
comments) with the same result.

### Program objects

Module: `LeanS7CommPlus.ProgramObjects`. `programObjects` is s7commplus
`program_objects()`: every object of the program's EXPLORE reply, listed when it closes, so a
child before its parent (`programObjects_child_first`), with its name, number, language,
know-how protection and unlinked flag. The number is read from a scalar UInt or UDInt
(`apply_number_uint`), the language from a scalar USInt's byte or a UInt's or
Word's two bytes. A scalar integer know-how attribute marks the block when it is not zero
(`apply_knowhow_word`), and any other know-how value marks it whatever it is (`apply_knowhow`). The CLI's `program-objects` prints them.

The fuzz kind `programobjects` builds replies of nested blocks with these attributes (struct
values included), mutates them, and compares the object list with s7commplus. s7commplus
steps over tags it does not know one byte at a time and reads on; the Lean reader decodes the
whole tree and refuses what does not decode, and the oracle refuses a reply with a relation or
a vartype or varname list, which s7commplus scans for tags instead of skipping.
`integration/run.py` compares the CLI's `program-objects` with `program_objects()` against
the emulator in whole and split replies and in SessionKey sessions.

### Reconnecting

Module: `LeanS7CommPlus.Lifecycle`. `Client.reconnect` opens a new session with the
parameters of the last one, clearing the subscription registry and remembering its live
subscriptions with their variables and cycle; `Client.resubscribe` creates them again and
keeps the ones the PLC refuses for another attempt, as s7commplus `reconnect()` and
`resubscribe()` do. `Lifecycle.recover` is s7commplus `_recover_dropped_connection`: run again
on a session rebuilt elsewhere (`Lifecycle.recover_moved`), never rebuild silently while
subscriptions depend on the session (`Lifecycle.recover_dependents`) or within a second of the
last automatic attempt (`Lifecycle.recover_recent`). `Lifecycle.withAutoReconnect` is the
wrapper around a read: `Lifecycle.withAutoReconnect_calls`, the operation runs at most twice,
and `Lifecycle.withAutoReconnect_once`, exactly once without auto-reconnect or for an
operation that is not a read. The CLI runs commands separated by `;` on one session;
`integration/run.py` runs them against an emulator that resets the connection after every
read: a second read fails, succeeds with `--auto-reconnect` (as with s7commplus's
auto-reconnect) or after `reconnect`, a write after a reset is not run again, a third read
within a second is not retried, and `subscribe-reconnect` gets the subscription's first
notification again on the new session.

### Typed tag writes

Module: `LeanS7CommPlus.TypedWrite`.

`writeTags` takes each tag's raw big-endian bytes, as s7commplus `write_tags()` does, and
sends them in the PValue form of the tag's software datatype (`writeForm`, s7commplus
`catalog._write_type`; `resolveTag` gives the datatype with the LIDs). `writeForm_char`,
`writeForm_string`, `writeForm_wstring`, `writeForm_dateAndTime`: the four types s7commplus
sends as a USINT or as USINT and UINT arrays. `writeForm_supported`: every software
datatype with a form has one `typedValue` can build. `typedScalar_spec`, `typedValue_spec`:
a built value has the form's datatype and its raw bytes, as `read_tags()` returns them, are
exactly the bytes written. The table itself is s7commplus's (`_WIRE_TYPES`,
`_WRITE_FORMS`), which records the controllers that accept these forms; that is
controller behaviour, not a theorem. `integration/fuzz.py` (`tagwrite`) checks the encoded
values against s7commplus `encode_pvalue_typed()` and `encode_pvalue_array()` for every
software datatype, refusals included.

### Tag values

Module: `LeanS7CommPlus.TagValues`.

What s7commplus's `read_value()` makes of a tag's raw bytes and `write_value()` sends for a
value (`s7commplus.values`), for each of its software datatypes: `decodeTagValue` and
`encodeTagValue`.
`TagValues.encode_decode`: a written value reads back as itself, whatever the type and the
declared string length, so two values are never written alike
(`TagValues.encode_injective`). `TagValues.decode_strict`: reading and writing back gives the
same bytes, except for the types where that cannot hold: BOOL (any non-zero byte is true),
S5TIME (several time bases), DATE_AND_TIME (its weekday is not read) and the strings (their
unused capacity). `TagValues.decode_reencode`: a value read from the PLC can always be
written back; a string if it fits the declared length. `TagValues.encode_accepted`: the
bytes of every value fit the PValue form of the section above, so a value that is encoded is
never refused before it is sent. The byte layouts and ranges are s7commplus's, from TIA
Portal's documentation and controllers; that is not a theorem. `integration/fuzz.py`
compares both directions with s7commplus for every type, near the limits of its range.

### Structs and arrays

Module: `LeanS7CommPlus.TagStructures`.

s7commplus's `read_value()` reads a struct or array as its scalar leaves and puts them
together (`assemble`), and `write_value()` takes such a value apart (`split`). Both work on
the leaves' names, which `TagStructures.parsePath_renderPath` proves are read back as the
member names and indices they were printed from (names without `.`, `[` or `]`).
`TagStructures.split_assemble`: taking apart what was put together gives each leaf its own
value back, however structs and arrays are nested and whatever the array bounds.
`TagStructures.split_sublist`: whatever value is given, only leaves of the struct are
written, each at most once and in the catalog's order.
`TagStructures.writeStructure_readStructure` joins this to the tag values: writing back a
struct or array that was read sends every leaf, and reading it again gives the same value.
A DTL becomes a date and time of whole microseconds, so the round trips ask that the DTLs in
the struct hold no more than that (`DtlsExact`: range, whole microseconds and the date's own
weekday); `TagStructures.dtlOf_dtlMembers`: a date and time written to a DTL always reads
back as itself.

### Values by name

Modules: `LeanS7CommPlus.NamedValues`, `LeanS7CommPlus.NamedValuesIO`.

`Client.readValues` and `Client.writeValues` read and write tags, structs and arrays by name, as
s7commplus's `read_values()` and `write_values()`. `NamedValuesIO.planValue_tags`: a name stands for the
one tag with it, or for the tags inside it. `NamedValuesIO.encodeValues_ok`: what is written are tags of
the names asked for, and no tag twice. `NamedValuesIO.encode_assemble`: a value put together from raw
bytes is written back tag by tag. On the wire, `NamedValuesIO.readValues_ok` proves that every value is
put together from the answers to its own tags, `NamedValuesIO.writeValues_ok` that only the encoded
writes are sent, and `NamedValuesIO.writeValues_refused` that a value that does not fit its name sends
no write at all, whatever the other values are.

### Blocks by name or number

Modules: `LeanS7CommPlus.BlockLookup`, `LeanS7CommPlus.BlockLookupIO`.

`Client.readProperties` takes a block as s7commplus's `block_properties(block, block_type)` does.
`BlockLookup.findObject_ok` and `BlockLookup.findDataBlock_ok`: the block found has the type and the
name or number asked for. `BlockLookup.findBlock_ok` and `BlockLookup.readProperties_ok`: at most one
EXPLORE is sent to look it up, then one of the block found. Fuzz kind `findblock`.

### The batch loops

Module: `LeanS7CommPlus.MultiAssurance`.

`readBatchWith` and `writeBatchWith`, the loops behind every multi-item operation of both
clients, run in any monad that can throw an `IO.Error`; the clients run them in `IO`, the
theorems in a pure trace that logs each request sent. `readBatchWith_recorded` and
`writeBatchWith_recorded`: the requests sent are exactly the planned ones, each once and
in order, and the result is the merge of their replies. `readBatchWith_plan_error` and
`writeBatchWith_plan_error`: a batch the planner refuses sends nothing. `writeEach_stops`:
a write stops at the first reply that refuses its request as a whole.
`readBatchWith_one_per_item` and `writeBatchWith_one_per_item`: a batch that succeeds
gives one result per item. The exchange itself (framing, sealing, decoding) is not
modelled there.

### Subscription requests

Module: `LeanS7CommPlus.Subscription`.

The CreateObject payload of a
data subscription and its DeleteObject payload, as s7commplus's subscription module builds
them; the fuzzer checks both byte for byte
on random subscriptions. `Subscription.encodeDeleteSubscription_size` and
`Subscription.decodeObjectQualifier_encodeDeleteSubscription`: the delete payload is nine
bytes around an object qualifier that reads back as KeyQualifier 0. The reference list (a UDInt array of the change counter and,
per variable, its reference id, access area, symbol CRC, sub-area and LIDs) has a strict
decoder. `Subscription.decodeReferenceList_encode`: round trip inside arbitrary surrounding
bytes, and `Subscription.decodeReferenceList_encodeSubscriptionRequest` reads it back out
of the whole payload. `Subscription.decodeReferenceList_canonical`: an accepted list is
exactly its values in `Subscription.UDIntArrayForm`, each VLQ in any 32-bit form. The
differential fuzzer runs it against s7commplus's emulator, which is more lenient (it
ignores the array flags, the reserved words, the high halves of the headers and values
left over).

Module: `LeanS7CommPlus.SubscriptionGroups`: a subscription too large for one request is split over
several, as subscribe_symbolic does. `Subscription.subscriptionGroups_spec`: the groups put
together are the variables asked for, in order, none lost or twice, and none is empty.
`Subscription.subscriptionGroups_fit`: each group's request fits the size limit, whatever
reference ids it is given (`Subscription.encodeSubscriptionRequest_size_le` bounds the payload).
`Subscription.numberItems_spec` and `Subscription.checkReferences_ok`: the items keep the
ids the caller gave, the others are numbered in order, and a request with an id used twice is refused.
Fuzz kind `subgroups` compares the groups with s7commplus's.

### Subscription notifications

Module: `LeanS7CommPlus.Notification`.

The unsolicited
Notification (opcode `0x33`) of a data subscription: subscription id, reserved words,
credit tick, sequence number, optional timestamp, change counter and the items (a
value with a `UInt32` or VLQ reference, or a failed item), ended by status `0x00`.
`decodeNotification_encode`: round trip inside arbitrary surrounding bytes.
`decodeNotification_canonical`: an accepted notification is exactly its fields in
`Notification.Form`; only the VLQ fields and the values inside have freedom. The
differential fuzzer runs it against s7commplus's subscription parser,
which is more lenient (no terminator needed, last of two items with one reference wins).

### Alarm notifications

Module: `LeanS7CommPlus.Alarm`.

A notification head without values
and, when the next byte is not 0, the alarm subscription id, a reserved word, the return
value `0x81` and the alarm objects as object trees. `decodeAlarmNotification_encode`:
round trip, when what follows the notification cannot be read as more of it
Module: `AlarmNotification.Stops`.

`decodeAlarmNotification_canonical`: an accepted alarm
notification is exactly its parts in `AlarmNotification.Form`. The differential fuzzer
compares the alarm fields s7commplus reports (subscription, sequence, timestamp, and
each alarm's id, state, domain, message type and sequence counter).

### CPU operating state

Module: `LeanS7CommPlus.CpuState`.

RUN, STOP or UNKNOWN from the
object tree of an EXPLORE of the CPU execution unit, by s7commplus's rules: the
operating-state struct decides when present (8 RUN, 4 STOP on PLCSIM Advanced, a named
parameter), otherwise the two cycle-load attributes, only when they agree.
`cpuState_run_iff` and `cpuState_stop_iff` state exactly when each answer is given. The
three PLCSIM captures decode as RUN, RUN and STOP, the CLI's `cpu-state` reads it, and
the differential fuzzer compares it with s7commplus's `get_cpu_state()` reading.

### Station name and network parameters

Module: `LeanS7CommPlus.Network`.

The station name of the CPU object, and the IP address, subnet mask, router and PROFINET
device name of the interface X1 from the records of attribute 3586.
`Network.parameters_records`: the records of any parameters read back as them.
`Network.parametersOf_ok`: whatever is accepted was sent, the addresses in an IP record of
exactly the known layout, the name in a name record of the known layout, and no name is
reported only when no name record was sent. `Network.networkParameters_object` and
`Network.stationName_object` state it for the EXPLORE's object tree. The replies of a CPU
1512SP F-1 PN FW V1.8.4 and a CPU 1211C FW V4.7
(`fixtures/s7-1200-1500-network-parameters.json`) decode and seed the differential fuzzer.

### Block properties

Module: `LeanS7CommPlus.BlockProperties`.

`blockTypeOf` names a block's type, a system block's from the area of its relation id, and
`failsafeOf` tells a failsafe block by a bit of its class flags (`objectClassFlags_block`), both
as s7commplus does (fuzz kind `blocktype`).

The name, number, language,
memory sizes, change and load times, titles and comments by language, type info and
block type that TIA Portal shows for a block, from the object tree of an EXPLORE of the
block, and a data block's kind from its type info when it has no IdentES document.
`LeanS7CommPlus.IdentEs` reads that document with the preset dictionaries passed in at run
time: the `HeaderData` fields and the `DatablockType` that decides a data block's kind
(`kindOfDatablockType_shared`, `kindOfDatablockType_instance_iff`,
`kindOfDatablockType_udt_iff`, `kindOfDatablockType_technologyObject_iff`), with the type info deciding when it has none
(`details_typeInfo`) and no kind for other blocks (`details_not_db`). The fuzz kind `identes`
compares these fields with s7commplus for mutated documents, and the five captured replies
below are read with s7commplus's dictionaries and compared field by field. `objectAttributes_block` and
`directAttributes_nested`: the block's own attributes are read back and the objects
inside it skipped; `kindOfTypeInfo_global_iff`, `kindOfTypeInfo_instance_iff`,
`kindOfTypeInfo_udt_iff` and `kindOfTypeInfo_technologyObject_iff` state when each kind is
given. A technology object's DB (ClassId 4600, type info in `0x0204`, IdentES `IDBofFBT` of an
`FBT`) and an instance DB of a system FB (type info in `0x0205`) were seen on one CPU 1512SP F-1
PN FW V4.1.6; they are named parameters, as s7commplus has them. Five replies of a CPU 1512SP
F-1 PN FW V1.8.4 (`fixtures/s7-1500-v1.8-block-properties.json`) seed the differential
fuzzer against s7commplus's block-properties parser, and the CLI's `block-properties`
reads them from the emulator.

### Device identification

Module: `LeanS7CommPlus.Identification`.

The GetVarSubstreamed
replies TIA Portal reads for a CPU's identity, as the datatype and the value bytes
s7commplus's variable-reply parser returns; the PLC clock as a Timestamp in nanoseconds;
and the PROFINET I&M0 to I&M3 records (block type, length and version, then fixed-width
fields): order and serial number, hardware revision and firmware version from I&M0, the
plant designation, location, installation date and additional information from I&M1 to
I&M3. `decodeImRecord_encode` and `decodeImRecord_canonical`: an I&M record is read back
field by field and is the only input that decodes to it; `decodeIm0_encode`: so is an
I&M0's identification, and `decodeImText_encode` and `decodeImText_canonical` of an
I&M1 to I&M3 record's fields. The variable and clock reply decoders are lossy (they drop
a BLOB's root id and a flags byte `0x80` and ignore what follows the value):
`decodeVariableReply_canonical` and `decodeClockReply_canonical` describe the payloads
they accept, a zero return value, an optional zero marker and an accepted PValue. The
replies of a CPU 1512SP F-1 PN FW V1.8.4 and a refusal of a
CPU 1211C FW V4.5.2 are unit tests and seed the differential fuzzer against s7commplus's
identification parsers. `PlcSession.readIdentification` reads the four records and the
module name as s7commplus's `read_identification()` does, leaving out a field whose read
the controller refused or whose I&M1 to I&M3 record is empty, as on a CPU with no project loaded
(`imRecordOf_empty`; an empty I&M0 is an error, `identificationOf_empty_im0`), and `PlcSession.readClock` reads the clock; the CLI's `identify`
and `clock` print them, checked against the emulator.

## Sessions

### Plain V1 sessions and a client

Modules: `LeanS7CommPlus.Session`, `LeanS7CommPlus.Client`.

The session requests (InitSSL, CreateObject, SetupSession, reads, writes, EXPLORE),
byte for byte those of the Python client, and the state machine that orders them.
`Session.send_spec`, `Session.receive_spec`, `Phase.after_spec`,
`Session.initSsl_only_before_createObject` and `Session.ready_only_after_setup`:
requests go out only in their phase with increasing sequence numbers, a reply is
accepted only if it answers the outstanding request, InitSSL (sent only before TLS)
can only come before CreateObject, and data requests need a completed SetupSession. `s7commplus-lean-cli` connects to the
Python emulator and reads, writes and browses data blocks.

### The client's reply parsing

`encodeS7CommPlusConnectionRequest_parameters`: the COTP connection request is a CR
header and the calling TSAP, called TSAP and TPDU size in s7-lean's canonical TLV form
(`encodeS7CommPlusConnectionRequest_size`: 16 bytes and the called TSAP).
`decodeName_utf8`: a block name sent as UTF-8 without a zero byte, as an S7-1200 and an
S7-1500 do, reads back as itself (s7commplus-python#325); `decodeName_of_valid` and
`decodeName_of_invalid`: a name without a zero byte is read as UTF-8 when it is valid UTF-8,
else one character per byte; `decodeName_of_zero_mem` and `decodeName.pairs_length`:
a name with a zero byte is read as UTF-16BE.

Plan phase 9a. The client's IO code reads controller
bytes only through named pure functions: `splitResponse_canonical` (a response is its
header and exactly the payload returned), `decodeReturnValue_canonical`,
`decodeTrees_canonical` (consecutive EXPLORE trees, each well nested),
`setVariableAccepted_spec` and `legitimationRefused_iff`.

### The request path on the wire

`Client.exchange`, which every request of the client goes through, is `Client.exchangeW`
run on the client's socket; [ClientIO](../LeanS7CommPlus/ClientIO.lean) runs the same code
on a recorded trace whose inbox is any list of data units, so the theorems hold for
whatever a controller sends. `ClientIO.exchange_sends`: an exchange sends exactly the
frame `Client.prepare` makes (`Session.send`, or `Session.sendKeyed` in a SessionKey
session) once, whether it then succeeds or fails, and a request the session's phase does
not allow sends nothing. `ClientIO.exchange_ok`: a successful exchange returns what
`Client.acceptReply` makes of one received frame that `sortIncoming` classified as the
reply to the request's sequence number and that does not start with a SystemEvent, with
the session and keys `Client.prepare` gave. `ClientIO.step_sends` and `ClientIO.step_ok`: a
step (`Client.stepW`, which every operation runs once per request) sends the same, and a
successful one moves the session by `Session.receive`, so only with a reply that answers
the request. `ClientIO.sendOnly_sends`: a credit update sends the prepared frame once, or
nothing. `ClientIO.renewal_sends`, `ClientIO.renewal_ok` and `ClientIO.acceptRenewal_ok`: a
SessionKey renewal sends the RenewSessionKey request sealed under the current keys once, and
the client switches to the new key only when the reply opened under the old key, answered
the request and passed `Keyed.finishRenewal`; otherwise the connection is closed.
`ClientIO.silent_awaitNotification`: waiting for a notification sends nothing. `ClientIO.openPlain_ok`:
opening a plain V1 session sends exactly the CreateObject request, then the SetupSession
request with the ServerSessionVersion of an accepted CreateObject reply
(`acceptCreateObject`), and succeeds only when the SetupSession reply is accepted
(`setupReplyAccepted`).
`ClientIO.receiveMessage_complete`: a
received message is complete. The loops are bounded by fuel (`maxFragments` data units,
`maxSystemEventsPerReply` SystemEvents, notifications and stale replies up to their
limits).

### The operations and the SessionKey setup on the wire

The single-request operations (`SessionOps.readDb`, `writeDb`, `readArea`, `writeArea`,
`readSymbolicResult`, `listDataBlocks`, `readCpuState`, `readBlockProperties`,
`typeInformation`, `readClock`, `setClock`, `requestOperatingState`) are written once for any
monad; `PlcSession.readDb` and the others run them in `IO` on a session's own exchanges, and
for the plain client those exchanges are the wire's on its socket (`OperationsIO.readExchange_io`,
`OperationsIO.readDb_io`, `OperationsIO.writeDb_io`). [OperationsIO](../LeanS7CommPlus/OperationsIO.lean)
runs them on a trace. `OperationsIO.readBlob_sends`, `OperationsIO.writeBlob_sends`,
`OperationsIO.readCpuState_sends`, `OperationsIO.setClock_sends` and the other `_sends`
theorems: each sends exactly the frame `Client.prepare` makes of its one request, or nothing.
`OperationsIO.readBlob_ok`: a read returns only the bytes of the reply's single BLOB result
(`blobOfResults`). `OperationsIO.readDb_ok_size`, `OperationsIO.readArea_ok_size` and
`MultiIO.readDbMulti_ok`: a read of a byte range that succeeds returned exactly the size it
asked for (`sizedBytes`); any other answer fails it. `OperationsIO.writeBlob_ok` with `OperationsIO.writeReplyAccepted_ok`: a
write returns only when the reply's return value is zero and it names no item error.
`OperationsIO.readSymbolicResult_ok`, `OperationsIO.listDataBlocks_ok`,
`OperationsIO.readCpuState_ok`, `OperationsIO.readBlockProperties_ok`,
`OperationsIO.readClock_ok`, `OperationsIO.setClock_ok`: the result is what the operation's
pure reader makes of the reply of its one step.

The operations that take several requests (`SessionOps.readItems`, `writeItems`, the
batch operations on them, `resolveTagLeaves`, `readTags`, `writeTags`, `writeTagsTyped`,
`readTag`, `allTags`, `readIdentification`) are written once for any monad
too; [MultiIO](../LeanS7CommPlus/MultiIO.lean) runs them on a trace and says, for a run that
succeeds, exactly which requests went out, in order, each as the frame `Client.prepare`
makes of it. `MultiIO.readItems_ok`, `MultiIO.writeItems_ok`: a batch sends the planned
requests (`planReads`, `planWrites`) for the session's qualifier form and frame overhead and
nothing else, and no write reply refused its request as a whole. `MultiIO.resolveTagLeaves_ok`:
resolving tag names sends the data-block list, one read of LID 1 per block that can
hold one of the tags (`tagBlocks`), and the type information, and `MultiIO.resolveTagsIn_only`:
each resolved tag is the only one of the program with its name. `MultiIO.readTags_ok`,
`MultiIO.writeTags_ok`, `MultiIO.writeTagsTyped_ok`: the resolution, then the planned batch
of the resolved variables; a write by raw bytes writes only the values `tagWriteValues` gave.
`MultiIO.readTag_ok`, `MultiIO.allTags_ok`: the tag list reads LID 1 of exactly the listed
blocks with a number and an area (`MultiIO.leafRootAreas`). `MultiIO.readIdentification_ok`:
the five GetVarSubstreamed requests of `MultiIO.identificationRequests`, in order. Each run
keeps the session plain or keyed (`MultiIO.SameKind`), so every batch request is planned
with the form and overhead of the session it is sent on.

`Client.openSessionKey` is `Client.openSessionKeyW` with draws from the system's random
source; [SessionKeyIO](../LeanS7CommPlus/SessionKeyIO.lean) runs it on a trace with any draws
that send nothing. `SessionKeyIO.setupSessionKey_ok`: the first frame is the input client's
SessionKey setup of the echo and the drawn blob and session key, and the key installed, only
after an accepted SetupSession reply, is that draw's session key. `SessionKeyIO.legitimate_ok`:
a legitimation answers what the draw made of the controller's 20-byte challenge and succeeds
only on an accepted reply. `SessionKeyIO.openSessionKey_ok`: a successful setup sends exactly
`sessionKeyRequests` (SessionKey setup, the activation for the families that send one, the
two legitimation requests exactly when a password is given, the protection-level read), in
that order, and no other frame. The theorems hold for any draws, so also for a controller
whose blob key signs (`blobKeySigns`), where the session key is key2 and the setup ends with the
V2 object qualifier (`setupQualifierForm`).

With a password, a controller other than PLCSIM gets a SystemOMS above 704 echoed as 704
(`sessionKeyEcho`, `legacySystemOmsEcho` in [LegacyOms](../LeanS7CommPlus/LegacyOms.lean), fuzz kind
`legacyoms`): a CPU 1214C on FW V4.7 refuses the legitimation otherwise, as
gijzelaerr/s7commplus-python#353 reports; this project has not tried it on a controller.
`legacySystemOmsEcho_spec`: the echo is the controller's value, or that value with only the
bytes of its first SystemOMS replaced. `legacySystemOmsEcho_udint`: on a struct that starts with a
SystemOMS, the echo holds the smaller of it and 704 and keeps whatever follows.
`legacySystemOmsEcho_absent`: without one, nothing changes.

### Subscriptions, alarms and operating-state changes

The plain client's subscription and alarm operations are written over any `Wire`
(`Client.trySubscribeW`, `Client.receiveNotificationW` and the others), and the
operating-state change on `SessionOps` with any `Clock`; the IO versions run them on the
client's socket and the system clock. Waiting for a notification takes at most
`maxNotificationRounds` rounds of one frame each, and the operating-state polls at most
`timeoutMs / pollMs + 2`, bounds a session does not reach. [SubscriptionIO](../LeanS7CommPlus/SubscriptionIO.lean)
runs them on a trace. `SubscriptionIO.trySubscribe_ok`: a subscription the client refuses
itself (`Client.subscriptionRequest`) sends nothing; otherwise its CreateObject is the only
request, and `SubscriptionIO.acceptSubscription_ok`: it is registered only under the object id
of an accepted reply. `SubscriptionIO.unsubscribe_ok`, `SubscriptionIO.subscribeAlarms_ok`,
`SubscriptionIO.unsubscribeAlarms_ok`, `SubscriptionIO.readAlarms_ok`: one request each, and a
subscription is forgotten only after a DeleteObject reply with return value 0.
`SubscriptionIO.receiveNotification_sends`, `SubscriptionIO.receiveAlarmNotification_sends`:
waiting for a notification, whatever arrives and however it ends, sends nothing but credit
updates, at most one per round. `SubscriptionIO.subscribeAll_sends`, `SubscriptionIO.subscribeAll_ok`: a split subscription sends one
CreateObject per group at most, in order, and succeeds only when every group was accepted.
`SubscriptionIO.resubscribe_sends`: re-creating the remembered
subscriptions sends nothing but subscription CreateObjects, at most one each.
`SubscriptionIO.setOperatingState_ok`: a change that succeeds sent the state read (when it
waits), the one operating-state request, answered with return value 0, then nothing but reads
of the CPU's state.

### Probing bundled keys

`Client.openWithCandidates` (a CPU that advertises no key, probed with the bundled S7-1500
or S7-1200 keys) is `Client.openWithCandidatesW` on real connections; [ProbeIO](../LeanS7CommPlus/ProbeIO.lean)
runs it on a log of keys tried and connections closed and opened, with every attempt's outcome
an arbitrary function of what happened before. `ProbeIO.probe_log`: every run does a prefix of
`ProbeIO.probeAll`, so the keys go in the given order, each at most once, and each key after
the first only on a fresh connection after the one before was closed. `ProbeIO.probe_ok`: a run
that succeeds stopped at the first accepted key and returns what that key's setup gave.
`ProbeIO.probe_refused`: when every key is refused, every key is tried once and the run fails
with `refusedEveryKey`.

### Session payloads, characterised

Plan phase 8d. `decodeSecurityKey_canonical`: an
accepted SecurityKey is struct 1800's header and exactly the members
`SecurityKey.items` writes, each in an accepted form. The CreateObject reply and the
legitimation challenge decoders are lossy (they keep a few fields and ignore what
follows), so `decodeCreateObjectReply_canonical` and
`decodeLegitimationChallenge_canonical` describe the payloads they accept instead of
re-encoding them. `parseFingerprint_spec`: the fingerprint shape, with the key id
upper-cased.

## Integrity and security

### V3 frames over an abstract MAC

Module: `LeanS7CommPlus.Integrity`.

The HMAC envelope of
SessionKey sessions, for single frames and for fragmented responses whose tags form
a chain (`ChainedMac`, with the independent and PLCSIM feed-forward dialects as
instances). `openV3_sealV3` and `openFragments_sealFragments`: round trips.
`sealV3_of_openV3` and `openFragments_sound`: an accepted frame or response is
exactly the seal of the data it yields.

### IntegrityIds

Module: `LeanS7CommPlus.IntegrityId`.

Separate read and write counters, as
in the Python client. `IntegrityCounters.next_read` and `IntegrityCounters.next_write`: a request uses
and steps only its own counter. `IntegrityCounters.ids_consecutive` and `IntegrityCounters.ids_nodup`:
the requests of one kind get consecutive ids, none repeated within 2³² of them.
`ReadRequest.encode_insert` and `WriteRequest.encode_insert`: the request encoders
place the id before the four fill bytes. The response position is a named parameter
(`ResponseIntegrity`), with round trips for the leading and trailing forms.
`decodeLeadingIntegrityId_canonical` and `decodeTrailingIntegrityId_canonical`: the id
in any 32-bit VLQ form, then the rest of the payload, or exactly `tail` zero bytes.

### Response IntegrityId profiles

Plan phase 9b. Where a keyed reply carries its
IntegrityId is a peer fact: the emulator and a CPU 1214C share key family 01 but
place it differently. `responseIntegrity` gives the position per peer, key family and
function (`--emulator` selects the emulator's), and `decodeWithIntegrity_spec` says
what the reply decoder then accepts.

### Reply IntegrityId values

Added 2026-12-12. On every captured controller reply the id
is the request's id plus the request's sequence number (`replyIntegrityId`, with the
session activation and the S7-1200 challenge read as named exceptions), and the client
refuses a reply that carries another. `checkReplyIntegrityId_ends`: an accepted reply
other than EXPLORE ends with exactly that id, in its shortest form, and four zero
bytes; `checkReplyIntegrityId_explore` places it after an EXPLORE reply's return value
and ExploreId; `Keyed.openReplyTo_spec` ties the check to opening a keyed reply. The
s7commplus emulator sends the same values (gijzelaerr/s7commplus-python#288)
in its own places (`emulatorReplyIdFill`), so
`integration/run.py` and `tls/integration.py` check them too.

### SHA-256, SHA-1 and HMAC-SHA256

Modules: `LeanS7CommPlus.Sha256`, `LeanS7CommPlus.Fips180`, `LeanS7CommPlus.Fips180Assurance`.

Checked against Python's
`hashlib` and `hmac` on 48 known-answer vectors and RFC 4231. `Mac.hmacSha256` is the
V3 tag, and `ChainedMac.stateResume` the chaining of real S7-1200/1500 firmware.
All three chaining dialects seal a fragmented response byte for byte as the Python
emulator and verifier do. `stateResume_first_tag` and
`sealFragments_stateResume_single`: the chain starts with the standard HMAC.

The structure is proved: `Hmac.sha256_eq` is RFC 2104's two nested hashes,
`Hmac.xorPad_get!` the pads byte by byte, `Hmac.blockKey_short` and `Hmac.blockKey_long`
the block key (zero-padded, or hashed first), and `Hmac.sha256_zero_extend` that zero
bytes appended to a short key leave the MAC unchanged. The message padding is FIPS
180-4's: `Sha256.zeroCount_spec` (the fewest zeros that fill the block),
`Sha256.pad_prefix` and `Sha256.pad_length` (the big-endian bit count last).

`Fips180` writes SHA-256 and SHA-1 as FIPS 180-4 does, on bits and 32-bit words:
`Fips180.sha256_eq` and `Fips180.sha1_eq` prove that `Sha256.hash` and `Sha1.hash` compute
them, and `Fips180.hashFrom_eq` that `Sha256.hashFrom` continues the computation from any
hash value, as the state-resume chain needs. `Fips180.k256_roots` and
`Fips180.initial256_roots` check the constants against their definition (fractional parts of
roots of the first primes), `Fips180.zeros_least` that the padding is the shortest. The code
is not constant-time.

### SessionKey sessions, wire layer

Modules: `LeanS7CommPlus.SessionKey`, `LeanS7CommPlus.KeyedSession`.

The SecurityKey struct (`decodeSecurityKey_encode`,
through the proved tree codec), the SessionKey setup, the activation and the
protection-level read, and keyed sessions that seal every request with HMAC-SHA256
and the next IntegrityId of its counter (`Session.sendKeyed_spec`,
`Session.sendKeyed_opens`, `Session.sendKeyed_counter`) and accept a reply only if it
is the sealing of its message under the state-resume or the feed-forward chain, or, from an
S7-1200, with a tag of its own on each fragment (`Keyed.openReply_sound`,
`Keyed.openReply_chained`). The real CPU
1214C SetupSession, activation and protection-level read re-encode byte for byte;
against the emulator, every request frame equals the Python client's, tags included.
The public-key table and key ids derive from HarpoS7 (MIT, `LICENSE-HarpoS7`).

### SessionKey key derivation

Module: `LeanS7CommPlus.KeyDerivation`.

The challenge
fingerprint (a 13-round SPN on AES's inverse S-box), the session key
(`deriveSessionKey`), and the challenge, seed and legitimation keys, ported from
s7commplus and HarpoS7 and checked against s7commplus on known-answer vectors,
including the key ids of all 25 bundled public keys.

### The SessionKey blob

Modules: `LeanS7CommPlus.Aes`, `LeanS7CommPlus.Blob`, `LeanS7CommPlus.BlobAssurance`.

AES-128, the PRESENT-80 variant, the x-only ladder on the 160-bit curve, the GF(2¹²⁸)
checksum, and the 180-byte blob of families 00 and 01 as a pure function of the random
draws (`buildRealPlcBlob`).

Three whole blobs equal s7commplus's byte for byte, and the real
CPU 1214C blob's header matches. `s7commplus-lean-cli --sessionkey` opens a
SessionKey session with all draws random.

The layout is proved for every draw (`buildRealPlcBlob_layout`): when the draws have
their sizes, the blob is 180 bytes, starts with the 48 metadata bytes, carries the
blinding bytes at 88 to 108 and the IV at 108 to 124, and the session key is
`deriveSessionKey key2 challenge`. `buildRealPlcBlob_header` reads the magic
`0xfee1dead`, the length field (equal to the blob's size) and both key ids back from
the bytes, through `leNat_natLe`. The primitives are proved below.

PRESENT's building blocks are proved (`LeanS7CommPlus.PresentAssurance`): the S-box and
the P-layer are permutations (`Present.sbox_perm`, `Present.pLayerBit_perm`), the key
schedule gives 32 round keys (`Present.roundKeys_length`), and the byte reversal around
the block and the key register is an involution (`Present.byteReverse_byteReverse`).

`Present80` writes the cipher as its paper does (CHES 2007), on bits, and
`Present80.paper_vectors` checks that against the paper's four test vectors.
`Present80.rounds_eq` proves that `Present.rounds` with `Present.roundKeys` computes it for
every key and block, but for the three constants of `Present80.blobDeviation` in the key
schedule; `Present80.pLayer_target` is the paper's bit permutation. That the controllers
expect those three constants is evidence (known answers and accepted keys), not a theorem.

### The elliptic curves

Modules: `LeanS7CommPlus.PrimeField`, `LeanS7CommPlus.CurveModuli`, `LeanS7CommPlus.CurveGroup`,
`LeanS7CommPlus.CurveAssurance`, `LeanS7CommPlus.P256Assurance`.

`PrimeField.Certificate.prime` and `PrimeField.Certificate.fermat` turn a primitive root into
primality and Fermat's little theorem; `CurveModuli` has the certificates of 2¹⁶⁰ − 47 and of
the P-256 prime, so the residues are fields and `z ^ (p - 2)` is an inverse.
`CurveGroup` defines the textbook chord and tangent addition on `y² = x³ + ax + b` and proves
it associative for every pair, doubling and the point at infinity included
(`CurveGroup.Curve.add_assoc`); `CurveGroup.Curve.multiple` is repeated addition.

`Curve.xMultiply_eq`: for every scalar and every point of the blob's curve, the x-only
Montgomery ladder gives the x-coordinate of the scalar multiple (0 for the point at
infinity). `Curve.xMultiply_shared` is the Diffie-Hellman exchange: from the controller's
public x-coordinate the ladder reaches the point that the controller computes from the
ephemeral one. `Plcsim.P256.point_mul`: for every 256-bit scalar and point of P-256,
`P256.mul` is the scalar multiple, and `Plcsim.P256.point_add` says that its addition is the
textbook one. An x-coordinate that belongs to no point of the curve is outside these theorems.

### The GF(2¹²⁸) checksums

Modules: `LeanS7CommPlus.Gf2`, `LeanS7CommPlus.Gf2Assurance`.

`Gf2.product` multiplies polynomials over GF(2) (`Gf2.product_testBit` gives its
coefficients), and `Gf2.IsRemainder.unique` says that a value has one remainder modulo a
polynomial. `Checksum.multiply_eq` proves that the blob's checksum multiplication is the
product modulo x¹²⁸ + x³² + x¹⁵ + x² + 1, and `Plcsim.Ghash.mul_eq` that PLCSIM's is the
product modulo GCM's x¹²⁸ + x⁷ + x² + x + 1 in SP 800-38D's bit order.

### AES

Modules: `LeanS7CommPlus.AesInverse`, `LeanS7CommPlus.Fips197`, `LeanS7CommPlus.Fips197Assurance`.

`Fips197` writes AES as FIPS 197 does: arithmetic in GF(2⁸), the state of rows and columns,
the four transformations and the key expansion. `Fips197.aes128_eq` and `Fips197.aes256_eq`
prove that `Aes.encryptBlock` and `Aes.encryptBlock256` compute it for every key and block,
and `Fips197.sbox_eq` that the S-box table is the inverse followed by the affine
transformation.

The inverse cipher undoes the encryption the client does, for every key schedule and
round count: `Aes.decryptRounds_encryptRounds`, hence `Aes.decryptBlock_encryptBlock`
(AES-128) and `Aes.decryptBlock256_encryptBlock256` (AES-256), for any 16-byte block.
Step by step: `Aes.invSub_sub` (the inverse S-box), `Aes.invSubShift_subShift`,
`Aes.invMixColumns_mixColumns` (from `Aes.xtime_xor`, multiplication by x is linear,
and `Aes.invMixRow_mixRow` on one column) and `Aes.addRoundKey_addRoundKey`. PKCS#7:
`Aes.pkcs7Unpad_pkcs7Pad`. CBC: `Aes.cbcEncrypt256_eq` reads the client's loop as a
chain over the data's 16-byte blocks, and `Aes.cbcDecrypt256_cbcEncrypt256` undoes it for
data of whole blocks under any key and IV; `Aes.pkcs7Unpad_cbcDecrypt256` is the
legitimation's padding and encryption undone.

### Key renewal

Functions: `Client.renewSessionKey`, `Keyed.finishRenewal`.

A new SecurityKey
written with SetVariable under the old key. `Keyed.finishRenewal_spec` and
`Keyed.finishRenewal_unopened`: the new key is installed only once the reply opens
under the old key and accepts the write; the counters carry on. The renewal frames of
a recorded s7commplus renewal re-encode byte for byte.

### Legitimation

Modules: `LeanS7CommPlus.Legitimation`, SHA-1 in `LeanS7CommPlus.Sha256`.

The
248-byte answer to the address-303 challenge, a second authenticator round over
`SHA-1(password) ‖ challenge`, and its request messages. In a recorded s7commplus
session with the password `secret`, the Lean setup (with a Lean-built blob),
challenge read and answer frames equal Python's byte for byte. `--password PW`
legitimates a session.

### PLCSIM (key family 03)

Module: `LeanS7CommPlus.Plcsim`.

S7-PLCSIM Advanced's keys use P-256 and AES-GCM in place of the controllers' blob
algorithm, as s7commplus's `v1_session_key.plcsim` does. `Plcsim.Gcm24` is AES-GCM with
s7commplus's 24-bit counter (no carry into byte 12 of the counter block), `Plcsim.P256`
affine point arithmetic, `Plcsim.encryptSeed` the 96-byte seed (an ephemeral point and an
encrypted challenge key), `Plcsim.plcsimBlob` the 216-byte blob and
`Plcsim.plcsimLegitimation` the 284-byte legitimation answer. `Plcsim.plcsimBlob_spec`: the
session key is derived from key1 (the controller families derive it from key2) and the
blob is the metadata, a seed, the IV, a ciphertext and a tag; `Plcsim.metadata_size`,
`Plcsim.legitimationHeader_size`, `Plcsim.plcsimLegitimation_spec`,
`Plcsim.generator_onCurve`. `Plcsim.Ghash.mul_eq` proves the field multiplication of GHASH
and `Plcsim.P256.point_mul` the scalar multiplication. The GCM mode around them and the proved
AES differs from SP 800-38D in its counter and is not proved against it: the fuzz kinds `gcm24`, `plcsimblob` and
`plcsimlegit` check it against s7commplus byte for byte, and the unit tests hold known
answers.

The setup echoes the ServerSessionVersion with the S7-1500's values in elements 315 to 318
(`Plcsim.patchServerSessionVersion`, fuzz kind `plcsimecho`; `Plcsim.echoRewrite_keys`:
nothing else is rewritten; `Plcsim.patchServerSessionVersion_noElements`), sends no
activation (`sendsActivation`) and refuses a key renewal, as s7commplus does.
`integration/run.py` reads, writes, browses and legitimates against an emulator with a
family-03 key, in whole and split replies. No run against PLCSIM Advanced yet.

### Legitimation over TLS

Modules: `LeanS7CommPlus.TlsLegitimation`, AES-256-CBC in `LeanS7CommPlus.Aes`.

The legacy (SHA-1 XOR) and new (AES-256-CBC under the TLS
exporter secret, with an optional user name) exchanges, picked from the firmware, and the
check that the protection level dropped. `legitimate` reproduces s7commplus's recorded
`authenticate()` requests byte for byte. `decodeProtectionLevel_canonical`,
`legitimationVerdict_accepted`, `legitimationOutcome_ok_iff` and `Aes.pkcs7Pad_size`.
`parsePaom_spec`: a device string gives a model and firmware only without a newline, with
an ASCII series digit from its second field (`orderNumberSeries_digit`: SINUMERIK ONE,
SIPLUS RAIL and the other order numbers alike) and the firmware from its last.
`legitimate_omsSecret_after_response`: once a new-mode answer was sent, the OMS secret
rolls whether the PLC accepted or refused it, as the PLC's own key does.

### What the command-line clients change

Module: `LeanS7CommPlus.CliAssurance`.

Both command-line clients run their commands with `Cli.runCommandW`, written once over a
session's operations, a clock and output in any monad (`Cli.CliOps`); `runCommand` runs it
in `IO`. A command that does not change the controller (anything but `write`,
`write-multi`, `write-lids-multi`, `write-tags`, `set-clock` and `set-operating-state`) runs
exactly the same when the session's writes and SetVariable of another object are replaced
by failures that send nothing (`CliAssurance.runCommand_withoutControl`): reading,
browsing, comments, identification, subscriptions, alarms and reconnecting never use them.
`set-clock` and `set-operating-state` are parsed only from arguments that end with
`--allow-control` (`CliAssurance.parseCommand_allowControl`). The `comments` command is one
EXPLORE (`MultiIO.explore_sent`) and the proved comment resolution.

### The session inside TLS

Modules: `LeanS7CommPlus.TlsSession`, `LeanS7CommPlus.TlsSessionIO`.

The `tls/` package opens and runs its session with `openTlsSessionW`, `tlsPlainStepW` and
`tlsStepReplyW`, written over any round trip that sends one plaintext frame through the
TLS engine and returns the next whole message. On a trace, a step sends the frame
`Session.send` or `Session.sendV2` encodes, once, whatever comes back
(`TlsSessionIO.plainStep_sends`, `TlsSessionIO.stepReply_sends`); a successful one returns
what `tlsPlainReply` or `tlsKeyedReply` makes of one message, so only a reply that answers
the request and, for a read, carries the expected IntegrityId (`TlsSessionIO.plainStep_ok`,
`TlsSessionIO.stepReply_ok`). Opening the session sends exactly CreateObject, SetupSession
with the ServerSessionVersion of an accepted CreateObject reply, and the protection-level
read with the first IntegrityId (`TlsSessionIO.openTls_ok`). The legitimation over TLS
sends its requests through the same step (`legitimate`, above). The TLS records and
the handshake are tls13-lean's. The TLS package proves, on tls13-lean's authentication
proofs and under their cryptographic assumptions, that what its engine hands out was sent
by the holder of the pinned certificate's key, and runs this session code through the engine
on a trace: every message the session accepts was read from the engine, and before the
certificate is accepted no request is sent.

Once open, the session is a `Client` that holds IntegrityId counters (`Client.tls`) and no
SessionKey, and the TLS client runs the plain client's own operations over a wire that carries
one frame at a time through the engine, so every theorem about those operations is about a TLS
session too. `ClientIO.step_tls_ok` says what a request of such a session is: the V2 frame with
the id its counter holds, answered by a reply that carries the id the request expects. The TLS
package proves that a request, a subscription, a notification or an alarm that succeeds through
the engine gives what it gives on a plain trace of the frames the pinned controller sent
([tls/README.md](../tls/README.md#what-is-proved)).

## Fixtures

Every frame of a real CPU 1214C V4.2.2 session (`fixtures/`) decodes and re-encodes byte
for byte, and the VLQ encoders match the Python reference on boundary values.

## Not proved

- The cryptographic primitives are proved equal to their definitions
  (`Fips180.sha256_eq`, `Fips180.sha1_eq`, `Hmac.sha256_eq`, `Fips197.aes128_eq`,
  `Fips197.aes256_eq`, `Present80.rounds_eq`, `Checksum.multiply_eq`, `Curve.xMultiply_eq`,
  `Plcsim.P256.point_mul`). That the controllers put them together as the blob code does is
  evidence: known answers from Python and accepted keys. Nothing is claimed about secrecy,
  and none is constant-time.
- The IO code of the clients is proved for the request path every request takes
  (`ClientIO.exchange_sends`, `ClientIO.exchange_ok`), the single-request operations
  (`OperationsIO.readBlob_ok`, `OperationsIO.writeBlob_ok`), the plain session setup
  (`ClientIO.openPlain_ok`), the SessionKey setup (`SessionKeyIO.openSessionKey_ok`) and the
  batch, tag and identification operations (`MultiIO.readTags_ok`, `MultiIO.writeTags_ok`,
  `MultiIO.readIdentification_ok`), and the key probing across connections
  (`ProbeIO.probe_ok`), subscriptions, alarms and the operating-state change
  (`SubscriptionIO.trySubscribe_ok`, `SubscriptionIO.receiveNotification_sends`,
  `SubscriptionIO.setOperatingState_ok`), and what the CLI's commands can change
  (`CliAssurance.runCommand_withoutControl`), and the session inside TLS
  (`TlsSessionIO.openTls_ok`). The TLS engine and the code between it and the session have
  their own proofs in the TLS package, conditional on the cryptography. The sockets and
  the random source are trusted.
