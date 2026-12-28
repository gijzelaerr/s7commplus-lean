# Plan: a proved S7CommPlus implementation in Lean

Status: phases 0–5 done on 2026-10-29. Decision 3 takes option (a) for SHA-256 and
HMAC-SHA256 (pure Lean, checked against `hashlib`). TLS (phase 6) is done since
2026-11-29 as option (b), OpenSSL behind a C shim, in the optional `tls/` package;
since 2026-11-30 the engine is tls13-lean's pure-Lean TLS 1.3 client instead.
Phase 7, the V1 SessionKey handshake for families 00 and 01, is done (7a–7e); 7f,
PLCSIM's family 03, is optional and waits for the owner. Phase 8, canonical decoding
for the decoders that predate that rule, is done (8a–8f, 2026-11-11): every
decoder in its classification table has a canonical-form, proved-leniency or lossy
characterisation theorem, or an explicit out-of-scope line. Phase 9, the controller
bytes the client still parses inline, is done (9a and 9b, 2026-11-11). Decision 1 is
decided (s7-lean pinned to its 0.4.0 release, on Lean v4.37.0-rc1). The other decisions are open.
Phase 10, the first run against a real controller, is done (2026-11-29).

## One command set for both CLIs (2026-12-12)

A read-only run on real PLCs on 2026-12-12 found that the TLS CLI could not read by
name or LID path, nor set the batch limits, so on TLS-only PLCs (most current S7-1500s,
S7-1200 from FW V4.3) those paths went untested. The client operations now run on any
`PlcSession`: one GetMultiVariables and one SetMultiVariables exchange, an EXPLORE, the
qualifier form and the frame overhead. `Client` and `TlsClient` are instances, the
operations are written once (namespace `PlcSession` in `Client`, `Symbols` and `Multi`),
and the commands live in `LeanS7CommPlus.Cli`, which both CLIs run. The TLS CLI's
`--emulator` is back, for EXPLORE only: the emulator sends its EXPLORE replies without
the ExploreId and IntegrityId, over TLS too, so `browse` over TLS printed nothing
against it (the test checked only its exit code). `tls/integration.py` runs the
symbolic commands against a DB the emulator serves with `register_symbolic_db` from a
CPU 1512C-1 PN FW V2.9 capture; none of them has run over TLS on a controller yet.

The same run showed an access-denied return value as 12678902887027113884, and a
TLS-only PLC's refusal of a plain SessionKey session as "CreateObject reply carries no
object id". Return values and PLC error codes now print in hex (`showCode`), and
`createObjectRefusal` names SERVICE_TLS_ONLY (and SERVICE_TOO_MANY_SESSIONS) from the
return value, as s7commplus `_create_object_without_session_message` does. The refusal
value in the tests is s7commplus's (tests/test_s7_v2.py), not a capture.

## The current s7commplus emulator in CI (2026-12-12)

CI ran the integration scripts against s7commplus 0.3.0. `integration/run.py` and
`integration/fuzz.py` now run against 0.9.0 (accept-different still 0). The TLS job runs
against gijzelaerr/s7commplus-python#284 (merged, unreleased), pinned by commit; it moves to the next
release once that is out. Against the newer emulator:

- **Keyed writes.** With a key of family 01 the emulator now ends its SetMultiVariables
  reply with the IntegrityId and no fill (`00 00 02`, s7commplus#136), and reads its
  SetVariable reply return value first (s7commplus#265). With another key both still
  lead with the id. The `.emulator` rows of `responseIntegrity` follow it per key family;
  the keyed write in `run.py` failed (`unexpectedEnd`) before. A CPU 1211C's write reply
  has four zero bytes after the id, which the emulator still omits in V1.
- **SetVariable.** The emulator answers it itself and accepts any value, so it accepts any
  legitimation answer. `tls/integration.py` checks the answer in an override of
  `_handle_set_variable` (addresses 304 and 1846). The emulator still has no device string in
  its ServerSessionVersion and still answers the protection-level read with the challenge,
  so the subclass still adds those two.
- **TLS read and write replies.** The TLS script ran the emulator in its default V1 mode,
  so its replies ended with the legacy zero id. In V2 mode, as over TLS, the emulator
  ended a read reply `… 00 00 05` and a write reply `00 00 06`. A real PLC over TLS sends
  the id and then four zero bytes (`… 00 00 05 00000000`, `00 00 06 00000000`; CPU 1511-1
  PN FW V2.9.9, phase 6), and `TlsClient.readDb` and `writeDb` refuse a reply without
  them. s7commplus#284 adds the four bytes to V2 GetMultiVariables and SetMultiVariables
  replies. `tls/integration.py` now runs the emulator in V2 and checks a read, a write
  and the read back, a two-item read and write (`read-multi`, `write-multi`), and a refused
  read of a missing DB. Against 0.9.0 it fails at the
  first read with "expected 4 fill bytes after the IntegrityId".
- **Not checked by the emulator.** It wrote its own counter as the reply's IntegrityId,
  while a PLC's is the request's id plus the sequence number (captures of 2026-12-06). A
  client that checks the id's value refused the emulator's replies. Since
  gijzelaerr/s7commplus-python#288 it sends the PLC's values; see "The
  emulator's reply IntegrityId values" below.

## Several items per request (2026-12-12)

The client sent one item per GetMultiVariables or SetMultiVariables request, though the
codecs took lists. `LeanS7CommPlus.Batch` and `LeanS7CommPlus.Multi` add the batch
operations of s7commplus (`db_read_multi`, `db_write_multi`, `read_symbolic_multi`,
`read_tags`, `write_tags`); no decoder changed.

- **Planning** (`planRequests`): a literal port of s7commplus `_request_chunks`, with
  its limits as a named parameter (`BatchLimits`: 50 items, from a CPU 1215C FW V4.2
  that refuses a 51-item read, and 900 frame bytes, from PLCSIM Advanced V8) and its
  frame overhead (`requestFrameOverhead`: 22 bytes plain, 60 in a SessionKey session,
  27 over TLS). The estimate from the one-item sizes and the fixed part of the first
  two items, the trim when a growing VLQ count makes the built request too large, and
  the refusal of an item too large on its own before anything is sent are all kept,
  so the requests split where s7commplus's do. `planRequests_spec`: the requests hold
  the items in order, none is empty, and each is within both limits. The loop checks
  both limits on every request, so the theorem does not rest on the estimate.
- **Results**: `ReadReply.itemResults` (`ReadReply.results`, or, for a non-zero return
  value with no failed item, which s7commplus `_parse_read_response` takes for a request
  refused as a whole, every item failed with the return value) and
  `WriteReply.itemErrors` (s7commplus `_write_errors_or_refusal`: per item for a zero
  return value or a partial error, code 19, with a non-empty list, otherwise refused as
  a whole; an item named twice or outside the request is refused). `mergeParts`
  concatenates the parts; `readBatch_one_per_item` and `writeBatch_one_per_item` give
  one result per requested item, in request order.
- **Client**: `Client.readDbMulti`, `writeDbMulti`, `readSymbolicMulti`,
  `writeSymbolicMulti`, `readTags` and `writeTags`, and `TlsClient.readDbMulti` and
  `writeDbMulti`, through `readBatchWith` and `writeBatchWith`. A write over several
  requests that fails after the first was answered names the items that may or may not
  have been written and those never sent, as s7commplus's `S7WriteError` does.
  `writeTags` takes the PValue type from the caller.
- **Checks**: the payloads and eight splits equal s7commplus 565329e's byte for byte
  (`testMultiItem`), and so do the pinned 0.3.0's; `integration/run.py` runs
  `read-multi`, `write-multi`, `read-lids-multi` and `write-lids-multi` over several
  requests in all three passes and compares with s7commplus `db_read_multi`. `readTags`
  and `writeTags` have not run (the emulator has no type information). Over TLS,
  `tls/integration.py` reads and writes two items in one request; their replies decode
  since the emulator ends them like a PLC (the previous section).
- **Open**: no hardware run of a batch yet. A run should confirm that a CPU accepts
  multi-item requests from this client at the default limits, plain, keyed and over
  TLS; what a refused 51-item read on an S7-1200 looks like on the wire and that it
  decodes to per-item errors; an S7-1500 partial-error write inside a batch; what an
  S7-1500's item cap is; and `read-tags` against s7commplus `read_tags`.

## The emulator's reply IntegrityId values (2026-12-12)

The s7commplus emulator now answers with a controller's reply IntegrityId: it reads each
request's id (before the last four bytes, five for EXPLORE; the legitimation write
forwards from its BLOB) and adds the sequence number, with the activation answered with
twice the sequence number (gijzelaerr/s7commplus-python#288). It keeps
its reply layouts, so the value check reads the id where the emulator puts it
(`emulatorReplyIdFill`, `checkPeerReplyIntegrityId`): at the end of GetMultiVariables,
GetVarSubstreamed and EXPLORE replies, before four zero bytes in the legitimation reply
and, with a family-01 key, the SetMultiVariables and SetVariable replies, and leading
every other reply. `Client.expectedReplyId` now gives the rule for both peers;
`--emulator` still selects the emulator's layouts (`responseIntegrity .emulator`,
whose family-01 SetMultiVariables row is now `.trailing 4` after s7commplus#286) and
its EXPLORE replies without an ExploreId. The TLS CLI's `--emulator` is gone: over TLS
the emulator's read replies end with the id and four zero bytes, as a controller's do,
so nothing else told the peers apart. CI pins the emulator by commit, in both jobs.

**Family 00** (gijzelaerr/s7commplus-python#292, which fixes s7commplus#289). With a key of
family 00 the emulator led its SetMultiVariables and SetVariable replies with the id, so
s7commplus's own client, which reads an S7-1500's write reply return value first, took
the id for the return value and `db_write` failed; Lean's `.emulator` rows followed that
layout, and Lean's controller profile refused it. The emulator now ends its family-00
GetMultiVariables, SetMultiVariables, SetVariable and GetVarSubstreamed replies with the
id and four zero bytes, after a body that starts with the return value, as the captures
of 2026-12-06 show for a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9. For
those four functions `responseIntegrity .emulator .s71500` now equals
`.controller .s71500` (`responseIntegrity_emulator_s71500`), and `emulatorReplyIdFill`
gives 4. What still separates the profiles on family 00: the EXPLORE reply has no
ExploreId, and CreateObject and DeleteObject replies still lead with the id (no
family-00 capture of them in a keyed session; Lean sends neither keyed). The
legitimation reply already ended with the id and four zero bytes. `integration/run.py`
now has a family-00 pass: read, write, `read-multi`, `write-multi` and `browse` with
`--emulator`, the same reads and writes with the controller profile, which refuses only
the EXPLORE reply, and the Python client on the same session.

**Subscriptions and GetVarSubstreamed** (gijzelaerr/s7commplus-python#293 and #294, 2026-12-14).
s7commplus's clients now read a keyed GetVarSubstreamed reply return value first on both
key families (#293). The emulator serves data subscriptions (#294): a keyed CreateObject
(a subscription) on families 00 and 01 is answered with the return value, the object
ids, the IntegrityId and four zero bytes (`_keyed_response`, `_create_object_reply`).
The `.emulator` rows follow: CreateObject is after-body on both families, and the
family-01 GetVarSubstreamed row is after-body (the emulator ends that reply with the id
and no fill, as its GetMultiVariables reply), so on family 01 the SetVariable,
GetVarSubstreamed and CreateObject rows are the controller's
(`responseIntegrity_emulator_s71200`) and on family 00 CreateObject joins
`responseIntegrity_emulator_s71500`. `emulatorReplyIdFill` gives 4 for CreateObject on
both families, as s7commplus's own `_place` table does
(tests/test_emulator_reply_integrity_id.py); no capture fixes a keyed CreateObject
reply's id value, so it is still not checked. Lean sends no keyed CreateObject, and the
client decodes only GetMultiVariables, SetMultiVariables and SetVariable replies with
`responseIntegrity` (its keyed GetVarSubstreamed replies go through their own decoders),
so the change is to the table. With a key of family 03 the emulator's GetVarSubstreamed
row still reads as leading. On family 00 only EXPLORE and DeleteObject still separate
the profiles. The earlier phase notes below that say s7commplus strips a leading VLQ
from GetVarSubstreamed replies describe it before #293.

## Reply IntegrityId values (2026-12-12)

The client now checks the value of a controller's reply IntegrityId, not only its
position. **This changes what the client accepts.**

- **The rule** (`replyIntegrityId`): the reply id is the request's id plus the request's
  sequence number. A script over the lab captures (s7-testlab, 2026-11-28 to 2026-12-07:
  Lean, s7commplus and TIA Portal sessions with a CPU 1211C FW V4.5.2, a CPU 1512SP F-1
  PN on FW V2.6.1 and V1.8.4 and a CPU 1511-1 PN FW V2.9.9) and the CPU 1214C fixture
  found it on about 1,500 keyed replies: GetMultiVariables, SetMultiVariables,
  SetVariable, GetVarSubstreamed and EXPLORE on both key families, the legitimation on
  family 01, and TIA Portal's GetLink and DeleteObject (except the DeleteObject that
  closes the session, which carries no id, and two refused ones). The largest pair was id 63 at sequence 66 (reply
  id 129, two bytes). Two Lean requests carry the controller's notion of the id
  elsewhere: the session activation, whose reply id is twice the sequence number (its
  key qualifier is the sequence number), and the S7-1200 challenge read, whose reply id
  is one plus the sequence number. Both are named in `replyIntegrityId`.
- **Where it is read** (`checkReplyIntegrityId`): in an EXPLORE reply after the return
  value and the four-byte ExploreId, also when the return value refuses the EXPLORE (a
  TIA Portal capture); in every other reply, the payload must end with the id in its
  shortest VLQ form and four zero bytes. `checkReplyIntegrityId_ends` and
  `checkReplyIntegrityId_append` state exactly what that accepts;
  `checkReplyIntegrityId_explore` the EXPLORE case. Reading backwards cannot tell a body
  ending in `81` followed by id `01` from id `81 01`; the body decoders read forward, and
  every captured body ends in a byte without the high bit except binary values such as the
  challenge.
- **Where it is checked**: `Keyed.openReplyTo` opens a keyed reply, splits it and checks
  the id (`Keyed.openReplyTo_spec`); `Client.exchange` and `Client.renewSessionKey` use
  it. Over TLS, `TlsClient.stepReply` checks read replies only (`tlsReplyIntegrityId`):
  the one TLS capture, s7commplus's debug log of a CPU 1511-1 PN FW V2.9.9, shows a read
  reply with id 5 for read id 1 at sequence 4, and a write reply whose sequence number it
  does not record. A reply with the generic error function is not checked.
- **The emulator** (s7commplus 0.3.0, measured in a keyed session; master has the same
  code) answers with its own read or write counter, counted from 0 without the client's
  skips and without the sequence number: the S7-1200 challenge read at sequence 2 gets
  id 0 (a CPU 1211C sends 3), and a read with request id 3 at sequence 5 gets id 2 (a
  controller sends 8). The emulator profile (`--emulator` for both CLIs, now applied
  from the session setup on) does not check the value; `tls/integration.py` passes it.
  The emulator is not changed here: to send a controller's value it would have to read
  each request's id (a position that differs per request) and add the sequence number,
  a design change in s7commplus for the owner.
- **Not covered**: PLCSIM, the legitimation of an S7-1500, TLS replies other than reads,
  generic error replies, and the ends of the counters: the sum is taken modulo 2³² as a
  choice of the model, and no capture shows what a controller adds once the 16-bit
  sequence number wraps after 65,536 requests (a mismatch now ends the session). The
  check has not yet run against a controller; the captures it is built from are
  Lean's own sessions of 2026-12-06 and earlier.

## VLQ lengths, minimality and exact acceptance (2026-12-04)

s7-lean briefly had its own S7CommPlus VLQ module (s7-lean PR 93). What it proved beyond
this repository is now stated here about this repository's own encoders and decoders, in
`LeanS7CommPlus.VlqAssurance`; no codec changed.

- **Exact lengths**: `encode*_size_eq` against closed forms (`uint32Length`,
  `uint64Length`, `int32Length`, `int64Length`), and `encodeInt32_size` and
  `encodeInt64_size` (1..5 and 1..9 bytes).
- **Minimality**: the unsigned encoders are shortest (`uint32Length_minimal`,
  `uint64Length_minimal`, `decodeUInt32_minimal`, `decodeUInt64_minimal`), and so are
  the signed ones (`int32Length_minimal`, `int64Length_minimal`, `decodeInt32_minimal`,
  `decodeInt64_minimal`). Until 2026-12-05 the signed encoders were shortest except at
  -64·128ᵏ, because `vlq.py` compared the absolute value with `0x40 << 7k`: -64 was
  `ff 40` and -2⁵⁵ took the nine-byte form. A CPU 1512SP F-1 PN, FW V1.8.4, accepted
  both forms but itself sent `40`, `c0 00` for -8192 and eight groups for -2⁵⁵, so
  gijzelaerr/s7commplus-python#272 made the Python encoders shortest and the model follows
  (`signedMagnitude`, which is `-value - 1` for a negative value, picks the length).
- **Exact accepted sets**: `decode*_eq_ok_iff`. Every group form whose groups hold the
  value is accepted, over-long ones included (`80 00` is 0), and for 64 bits the
  nine-byte form of every value. The 8a signed acceptance theorems asked for
  `|value| < 64·128ⁿ⁻¹` and so missed -64·128ⁿ⁻¹ in n groups;
  `decodeInt32_encodeSignedGroups_fits` and `decodeInt64_encodeSignedGroups_fits` take
  the exact range. `decodeUInt64_canonical_bounded` adds the eight-group bound to the
  short form.
- **Canonical at the encoder's length**: `decode*_canonical_of_size`.
- **The 64-bit range checks never reject**: `decodeUInt64_of_readGroupsThenByte`,
  `decodeInt64_of_readGroupsThenByte`.
- **Reads stay inside the data**: `decodeUInt64_le_size`, `decodeInt32_le_size` and
  `decodeInt64_le_size`, next to the existing `decodeUInt32_le_size`.
- **Vectors**: PR 93's 231 encode and 39 decode vectors from `vlq.py` (s7commplus
  commit `f332eca`) pass against this codec (`VlqPython` in `Tests.lean`). All 231
  encodings also match the pinned s7commplus 0.3.0. Seven decode vectors differ from
  0.3.0: the out-of-range and unterminated 32-bit inputs listed under phase 1, which
  0.3.0 returns and `f332eca` rejects, as the Lean decoders do.

## Phase 11 results (a real S7-1200)

A CPU 1211C (6ES7 211-1AE40-0XB0) on FW V4.5.2, configured as V4.2 in TIA Portal, speaks a V1
SessionKey session of key family 01 without TLS. It accepted the Lean-built blob and frames, and a
keyed read matched s7commplus. Three facts s7commplus already had made the rest work:

- **No session activation for key family 01** (`sendsActivation`). With it, the first write
  carried write id 2 where the CPU expects 1, and was refused with a fatal SystemEvent.
- **A multi-fragment reply may chain its tags differently.** The CPU's EXPLORE reply in two
  fragments did not open under the state-resume chain; `Keyed.openReply` now tries state-resume,
  feed-forward and, for an S7-1200, per-fragment, as s7commplus does, and `Keyed.openReply_sound` states that an
  accepted reply is the sealing of its message under one of them.
- **The renewal reads its challenge with the generic GetVarSubstreamed layout**, not the S7-1200
  legitimation layout, which the CPU answered with a reset.

With these the CLI browses, reads, writes (read back and restored) and renews the key on that CPU.

## Protection level around a SessionKey legitimation

The client reads the protection level (address 1842) before a password legitimation and after
it, and the level must drop, as over TLS. No level is an error; full access (1 or lower) sends
nothing. The password goes only to the session of the accepted key, once.

Runs on 2026-12-23, read-only, on two CPUs at full access, settled the request layout:

- **CPU 1215C FW V4.0 (family 01).** The S7-1200 challenge layout (`getVarSubstreamedV1`) after a
  level read makes the CPU reset the connection. In that layout the CPU reads the constant `01`
  as the IntegrityId and the client's id 0 as fill, so it works only as the first keyed read.
  In the generic layout, level, challenge and level with read ids 1, 2 and 3 at sequence 2, 3
  and 4 were answered with ids 3, 5 and 7. The client now uses the generic layout.
- **The first read id is 1** on family 01 (`Keyed.skipFirstRead`). The skip s7commplus makes
  after the legitimation step is the same fact: its challenge read counts as id 1.
- **CPU 1512SP F-1 PN FW V1.8.4 (family 00).** Level and challenge with ids 0 and 1 at sequence 3
  and 4 were answered with ids 3 and 5.
- **This client on both.** With no password, and with one (not sent, since both CPUs grant full
  access), with and without a renewal: CPU state, clock and browse. The renewal sends the same
  level read, challenge read and next write id as a legitimation, with another write.

**Not run:** the whole sequence with a password, on either family. It needs a SessionKey CPU
with an access-level password: the right one must report `legitimated, protection level N -> M`
and then read and write; a wrong one must end the session.

## Phase 10 results (a real S7-1500)

The CLI ran against a CPU 1512SP F-1 PN (6ES7 512-1SK01-0AB0), FW V2.6.1, key family 00,
V1 SessionKey, no TLS, in a remote lab, with s7commplus as the reference on the same
CPU. The controller accepted the Lean-built SessionKey blob and HMAC-SHA256 frames as
they were: a keyed read of a DB returned the same 37 bytes as s7commplus. Everything
else failed first, and each failure matched a fact s7commplus#248 had found for this
CPU or a byte-for-byte difference with s7commplus's requests:

- **CreateObject** answers `0x4000800000000011`. Only the sign bit of the low 16 bits
  marks a refusal, as for SetVariable; the client no longer rejects any non-zero value.
- **The write IntegrityId** must continue from the session activation: activation 3,
  first write 4 (`Keyed.continueAfterActivation`, family 00 only). With the counter
  from 0 the CPU answered the write with a fatal SystemEvent.
- **Write-class replies** (SetMultiVariables, SetVariable, CreateObject, DeleteObject)
  carry the IntegrityId after the body (`responseIntegrity`), so the renewal reply is
  checked with `setVariableAcceptedAfterBody`.
- **EXPLORE** carries its IntegrityId before five fill bytes, not four, and the reply
  has the ExploreId and the IntegrityId between the return value and the objects. The
  block number is a UINT.
- **A 16-byte SystemEvent** arrives before the renewal reply, in the same data unit. The
  client skips the SystemEvents s7commplus treats as non-fatal (`systemEventSkippable`)
  and keeps the bytes after them (`afterSystemEvent`).

With these, the CLI browses the CPU's eight data blocks, reads, writes a scratch DB and
reads the value back, restores it, and renews the session key. A session without the
SessionKey is reset, as the CPU requires one. Not run: password legitimation (the CPU
has none), an S7-1200 (family 01) or PLCSIM on hardware, and TLS.

## Phase 9b results (response IntegrityId profiles)

The owner chose a default per key family that follows s7commplus's hardware rules, plus
an explicit emulator profile. **This changes what the client accepts**, in this commit
only:

- **`ResponseIntegrity.afterBody`**: the id follows the body in a layout that is not
  checked, which is how s7commplus treats those replies.
- **`PeerProfile`** (`controller`, the default, or `emulator`) and
  **`responseIntegrity`**: where a keyed reply carries its id, per peer, key family and
  function, with the evidence for each rule. A controller's GetMultiVariables reply
  has it after the body: on an S7-1200 before four fill bytes, on the others
  unchecked. EXPLORE replies, every PLCSIM reply, and an S7-1200's CreateObject and
  SetMultiVariables replies also carry it after the body. Every other reply leads
  with it. The emulator puts it after the body with no fill in read replies, at the
  start in write replies, and after the body in EXPLORE replies.
- **`decodeWithIntegrity`** and **`decodeWithIntegrity_spec`**: decode a reply body
  around its id. A leading id is removed first. A trailing id must follow the body
  with exactly `tail` zero bytes after it. The id's value is not checked.
- `Client.readDb` and `Client.writeDb` use them. A keyed write to a key-family-01
  controller no longer strips a leading id, which would have misread a CPU 1214C's
  reply. A keyed read now checks the trailing id's shape where it is known.
- `s7commplus-lean-cli --emulator` selects the emulator profile, and
  `integration/run.py` passes it. A new check there shows that the controller profile
  refuses the emulator's read reply, which has no fill.
- `testResponseIntegrity` covers the table, the emulator's probed replies and a
  1214C-style read and write.

What s7commplus does: it never reads the id. It keeps the after-body replies whole and
strips a leading VLQ otherwise; its write check only looks for a negative first value.

## Phase 9a results (pure decoders for the client's inline parses)

No behaviour changed: each function returns what the inline code computed, and the
emulator run passes unchanged. The IO code in `Client.lean` now calls them:

- **`splitResponse`** and **`splitResponse_canonical`**: a response message is its
  header, in the form `decodeResponseHeader_canonical` allows, followed by exactly the
  payload returned. `Client.exchange` and the renewal use it.
- **`decodeReturnValue`** and **`decodeReturnValue_canonical`**: a 64-bit VLQ in any
  accepted form at the start of the payload. `Client.checkSetupReply` and
  `legitimationRefused` use it, and `legitimationRefused_iff` states when a
  legitimation is refused.
- **`setVariableAccepted_spec`**: an accepted renewal reply is a header with the
  SetVariable function, a leading IntegrityId in any form, and a return value whose
  low 16 bits have no sign bit.
- **`decodeTrees`** and **`decodeTrees_canonical`**: the EXPLORE loop of
  `listDataBlocks`, lifted out unchanged. It returns the items of consecutive
  well-nested trees, each in an accepted form, back to back, and does not read what
  follows them.

Still ignored, as before: the bytes after a read or write reply's error list, the
response IntegrityId's value, and what follows the last EXPLORE tree. 9b decides how
to check the IntegrityId's position.

## Phase 8f results (SetMultiVariables)

No decoder changed. With 8f, phase 8 is done: every decoder in the classification table
has a canonical-form, proved-leniency or lossy characterisation theorem, or an
explicit out-of-scope line.

- **`decodeNumberedValues_canonical`** (`NumberedForm`): the values numbered from
  `first`, each number in any 32-bit VLQ form. The list ends with a single `00` byte,
  which is strict, unlike a read reply's item 0, which may be padded.
- **`decodeWriteRequestBody_canonical`** and **`decodeWriteRequest_canonical`**: as
  for reads, an equation for the whole payload (`body ++ idBytes ++ uint32BE 0`). The
  body's value count equals its address count.
- **`decodeWriteReply_canonical`** (`WriteReply.Form`): a return value and an error
  list.

## Phase 8e results (GetMultiVariables and IntegrityIds)

No decoder changed.

- **`decodeItemAddress_canonical`** and **`decodeAddresses_canonical`**
  (`ItemAddress.Form`, `JoinForm`): five VLQ fields, the third the number of LIDs plus
  one.
- **`decodeObjectQualifier_canonical`** (`ObjectQualifierForm`): the fixed prefix
  exactly, then a big-endian word or a VLQ and a zero byte. `ByteArray`'s `BEq` is not
  registered as lawful, so `ByteArray.eq_of_bne_false` turns the decoder's `!=` check
  into an equation.
- **`decodeReadRequestBody_canonical`** and **`decodeReadRequest_canonical`**: because
  the request decoder ends with `finish`, the theorem is an equation for the whole
  payload: `payload = body ++ idBytes ++ uint32BE 0`, with `idBytes` empty exactly when
  no IntegrityId is expected.
- **`decodeValueList_canonical`**, **`decodeErrorList_canonical`** and
  **`decodeReadReply_canonical`** (`TerminatedForm`): entries with nonzero item
  numbers, ended by item number 0, which may itself be padded (`80 00`).
- **`decodeLeadingIntegrityId_canonical`** (an equation `payload = idBytes ++ rest`) and
  **`decodeTrailingIntegrityId_canonical`**, with `decodeUInt32_le_size`: a VLQ read
  stays within the input.

## Phase 8d results (session payloads)

**One decoder changed, as a separate commit.** `decodeLegitimationChallenge` skipped
any zero byte after the return value as the optional marker, and read it with the
panicking `payload.get!`. But a scalar BLOB's flags byte is itself `00`:
- a BLOB challenge without the marker (`00 | 00 14 00 14 …`) was refused;
- a BLOB whose root id is 2 was misread as a USINT array.

`challengeStart` now follows s7commplus `_response_pvalue_offset`: the value starts at
the cursor when a challenge header (a BLOB, or a USINT array) is there, else after a
zero marker. It reads with the bounded cursor. `testChallengeMarker` covers both forms
with and without the marker; the old decoder fails it. `integration/fuzz.py` gained a
`challenge` kind against `_parse_get_var_substreamed_response`: 305 inputs,
accept-different 0, no Lean-only rejections.

The theorems:

- **`decodeVlqList_canonical`** (`VlqListForm`), moved here from 8e because the
  CreateObject reply needs it.
- **`decodeSecurityKey_canonical`**: struct 1800's header and exactly the members
  `SecurityKey.items` writes for the decoded key, each in an accepted form
  (`SecurityKey.ofItems?_eq`).
- **`decodeCreateObjectReply_canonical`**: the decoder keeps the first object id, the
  ServerSessionVersion, fingerprint and challenge attributes and the return value, and
  ignores the bytes after the tree, so the theorem characterises the payload instead
  of re-encoding the reply. The payload starts with:
  - a return value in any 64-bit form;
  - a nonzero count, then that many ids, the first being the session id;
  - a well-nested tree in an accepted form, which carries what the reply reports.
- **`decodeLegitimationChallenge_canonical`**: the payload starts with:
  - a zero return value in any 64-bit form;
  - an optional zero marker;
  - a flags and a datatype byte;
  - a BLOB root id in any form, or nothing for a USINT array with flag `0x10`;
  - a length in any form and exactly that many challenge bytes.
- **`parseFingerprint_spec`**: 19 characters with `:` third, a hex family byte that
  names a key family, and a hex key id, returned upper-cased.

No encoders were added. The plan expected them for the two whole-payload decoders, but
both turned out to be lossy, so a characterisation says more than a re-encoding could.
Both theorems state what the payload starts with, `payload.extract 0 consumed`,
because the decoders don't read their trailing bytes.

## Phase 8c results (object trees)

No decoder changed. The tree decoders add no freedom of their own; what they accept
beyond the encoder's output comes only from VLQ fields and PValues.

- **`Value.Form`**: a scalar is flags `0x00`, its datatype and a `BodyForm` body; an
  array is flags `0x10`, the element datatype, the element count in any 32-bit VLQ form
  and exactly that many elements of a supported fixed size. **`decodeArray_canonical`**
  and **`decodeValue_canonical`**. `decodeArray` itself does not check its flags byte;
  `decodeValue` only calls it after reading `0x10` there, so the theorem for
  `decodeValue` is exact.
- **`SlotForm`** and **`decodeSlot_canonical`**: a struct header (`00 17` and a
  big-endian id) or a value.
- **`Item.Form`** and **`decodeItem_canonical`**: for each item kind, the tag byte and
  the big-endian fields are exact and each VLQ field takes any 32-bit form. A struct
  member's key may be padded (`80 05` is key 5), but a key that decodes to 0 is
  rejected: the decoder reads the key from the first byte on and checks it.
- **`ItemsForm`**, **`decodeItems_canonical`** and **`decodeTree_canonical`**: an
  accepted tree is a sequence that `Closes []` (every item is allowed where it stands
  and the last one closes the outermost object), and its bytes are the items' forms
  back to back. By induction on the fuel; no loop invariant beyond the stack was
  needed, because `decodeItems` recurses structurally.
- **`Value.form_encode`**, **`Item.form_encode`** and **`itemsForm_encodeItems`**: the
  encoder's bytes are one of those forms.

## Phase 8b results (PValues)

No decoder changed. The VLQ canonical theorems of 8a are restated as predicates on the
consumed bytes (`Vlq.UInt32Form`, `Vlq.UInt64Form`, `Vlq.Int32Form`, `Vlq.Int64Form`),
with `decodeUInt32_form` and its siblings in cursor form, so compound decoders can
join byte ranges. The encoders' own output satisfies them (`uint32Form_encode` and
siblings).

- **`PValue.BodyForm`**: the value bytes the decoder accepts. For every fixed-width
  datatype that is exactly `encodeBody`; for the six VLQ datatypes it is the matching
  form; a BLOB is a root in any 32-bit form, a length in any 32-bit form, and exactly
  that many bytes; a WSTRING is the same without the root.
- **`decodeBytes_canonical`**, **`decodePValueBody_canonical`** and
  **`decodePValue_canonical`**: an accepted PValue is a zero flags byte, the datatype
  byte of the decoded value, and a `BodyForm` body. **`PValue.bodyForm_encodeBody`**:
  the encoder's bytes are one of those forms.
- New module `LeanS7CommPlus.Reads`: what each fixed-width cursor read consumes (8, 16,
  32 and 64 bits, and `readBytes`). `uint32BE_halves` and `readUInt32BE_value` moved
  there from `Message`, unchanged.

Proof note: `split` gives up on the 22-way datatype dispatch (its internal `simp` runs
out of steps), so the proof peels one `if` at a time with `ite_eq_cases`. It also
matches each reader lemma with `with_reducible`: at default transparency, a wrong
reader made Lean unfold both decoders before failing, and the proof timed out.

## Phase 8a results (64-bit VLQ and the group-count encoders)

Every VLQ decoder now has a canonical theorem and the matching acceptance theorems, so
together they describe exactly what each decoder accepts. No decoder changed.

- **`readGroupsThenByte_bytes`**: the bytes the 64-bit reader consumes are either one to
  eight groups, the last without a continuation flag, or eight continuation groups and
  a full ninth byte.
- **`decodeUInt64_canonical`**: an accepted unsigned 64-bit VLQ is
  `encodeNatPadded zeros value` (the minimal encoding after `zeros` leading `0x80`
  bytes) or `encodeUInt64Long value`. **`decodeUInt64_encodeNatPadded`** and
  **`decodeUInt64_encodeUInt64Long`**: both forms are accepted, the second for every
  value, so `80 80 80 80 80 80 80 80 05` decodes to 5. `encodeUInt64_of_le`: the
  encoder's own long form, from 2⁵⁶ up, is `encodeUInt64Long`.
- **`decodeInt64_canonical`**: an accepted signed 64-bit VLQ is
  `encodeSignedGroups count value` for one to eight groups, or `encodeInt64Long value`.
  **`decodeInt64_encodeSignedGroups`** and **`decodeInt64_encodeInt64Long`**: both
  are accepted, the long form for every value. `encodeInt64_of_le`: the encoder's
  long form, for magnitudes from 2⁵⁵ up.
- **`decodeUInt32_encodeNatPadded`** and **`decodeInt32_encodeSignedGroups`**: the
  32-bit acceptance theorems. With the existing `decodeUInt32_canonical` and
  `decodeInt32_canonical` they close the 32-bit characterisation. The padded form in
  `decodeUInt32_canonical` is, by definition, `encodeNatPadded zeros value.toNat`, so
  that theorem is unchanged.
- `foldl_lt` moved from `VlqSigned` to `Vlq`, which both 64-bit proofs need.

**Python agrees.** `s7commplus`'s `decode_uint64_vlq` and `decode_int64_vlq` read the
same nine-byte form: after eight continuation groups, the ninth byte is data. So the
long-form leniency is shared with the reference, not a divergence. `integration/fuzz.py`
now also seeds padded and nine-byte forms. Over 4270 inputs, accept-different is 0.

The statements are in cursor form, so 8b–8f can use them for every VLQ field.

## Phase 7e results (key renewal)

- **Messages.** The renewal is two requests under the old key:
  - the address-303 challenge read, as in the legitimation;
  - a SetVariable of a new SecurityKey to address 1830 (`Request.renewSessionKey`,
    `setVariablePayload`, s7commplus `_build_set_variable_payload`).
  In a recorded s7commplus renewal (key2 given, the other draws recorded), both frames
  re-encode byte for byte, and the counters carry on from the session (read 2, write 2).
- **Installing the key** (`Keyed.finishRenewal`). The new key is installed only when
  the reply opens under the old key, has the SetVariable function, and has no sign bit
  in the low 16 bits of its return value. Otherwise the client closes the connection.
  Theorems:
  - `Keyed.finishRenewal_spec`: an installed key came from a reply that opened under
    the old key and accepted the write, and the counters are unchanged.
  - `Keyed.finishRenewal_unopened`: a reply that does not open never installs a key.
  Tests: an accepting reply installs the key; a refusing reply, an altered reply and
  the generic error frame do not.
- **Client.** `Client.renewSessionKey` runs one renewal; the CLI's `--renew` renews
  once after connecting. There is no timer: s7commplus renews every 25 minutes, and the
  Lean client is one-shot.
- **Live, as a refusal.** The emulator implements no SetVariable: it answers the
  activation and the renewal with the generic error frame. So the live check is that
  the Lean client reads the challenge, writes the new SecurityKey, refuses that error
  reply, and closes; `integration/run.py` checks this.
- **Finding, reported as s7commplus#152.** s7commplus `_check_set_variable_response`
  accepts that generic error frame as a successful renewal, because the error code
  (0x04b1) has no sign bit. It then installs a new session key the controller never
  accepted. A real controller answering SetVariable with the error function would hit
  the same path.

## Phase 7d results (legitimation)

- **Correction to the plan.** Real controllers' legitimation does not use AES-GCM;
  that is PLCSIM's (family 03, 7f). For families 00 and 01 the answer is a second
  authenticator round, so 7d needed SHA-1 and a key2 of any length, not GCM.
- **Module** (`LeanS7CommPlus.Legitimation`), ported from s7commplus
  `legitimation.py` and `connection.py` (HarpoS7's `LegitimateScheme`, MIT).
  - `legitimationAnswer`: the 248-byte answer. key1 is
    `deriveLegitimationChallengeKey sessionKey`, and key2 is `SHA-1(password)` followed
    by the 20-byte challenge. The blob's challenge block encrypts zeros. A 64-byte
    `DEADBEEF` seed header, the seed, and three `DEADBEEF` fragments frame it.
  - `encryptChallengeAndKey2` now takes a key2 of any length; the setup blob and the
    answer share it.
  - The messages: GetVarSubstreamed of address 303 in the S7-1200 layout (fixed key
    qualifier, three fill bytes) and SetVarSubstreamed of the answer to address 1846.
  - `decodeLegitimationChallenge` reads the challenge from a BLOB or a USINT array.
    `legitimationRefused` treats a negative return value as a refusal, and also one
    whose code is SessionDelegitimated or an access-denied answer (`credentialsRefused`,
    shared with the TLS exchange): a CPU 1211C refused a wrong password with the
    positive `0x2605990006990016`, which the negative check alone took for success
    (2026-12-06).
- **SHA-1** (`Sha1.hash`) for the password hash. Checked on the empty string, `abc`,
  and 1000 bytes against `hashlib`.
- **Known answers.**
  - An S7-1500 (family 00) answer with a non-ASCII password, from
    `solve_legitimate_challenge_real_plc` with recorded draws.
  - A recorded s7commplus session with the password `secret`. With its random draws,
    Lean reproduces the setup frame (blob included), the activation, the challenge
    read and the answer frame byte for byte. It opens the emulator's replies and
    reads its challenge.
- **Live.** The SessionKey pass of `integration/run.py` legitimates both clients with
  a password. A spy on the emulator confirmed one 1846 write of 293 bytes: the
  header and a payload with the 248-byte answer.
- **Not checked.** The emulator accepts any answer. Only the known answers show the
  Lean answer is right, and no controller has checked one.

## Phase 7c results (the SessionKey blob)

- **Modules.** `LeanS7CommPlus.Aes` (AES-128 encryption, its S-box computed from the
  definition) and `LeanS7CommPlus.Blob`, ported from s7commplus `real_plc/` and
  `blob_metadata.py` (HarpoS7, MIT), with constants generated from the s7commplus
  modules:
  - `Present`: the PRESENT-80 variant;
  - `Curve`: the x-only ladder on `y² = x³ − x + B` over GF(2¹⁶⁰ − 47);
  - `Checksum`: GF(2)[x] modulo x¹²⁸ + x³² + x¹⁵ + x² + 1;
  - `Seed`: the pre-seed, the ECDH seed field and the three blob keys;
  - `buildRealPlcBlob`: the 180-byte blob and the session key, a pure function of the
    public key, the challenge and the five random draws (key1, key2, IV, blinding,
    ladder input).
- **Known answers.**
  - AES-128 on FIPS-197 C.1 and three keys from Python's `cryptography`.
  - PRESENT, the ladder (including the point at infinity), the checksum multiply, the
    pre-seed and the blob keys, each against s7commplus.
  - Three whole blobs, built by s7commplus `authenticate_real_plc` with its
    `os.urandom` recorded, equal byte for byte with their session keys. A changed
    blob vector makes the tests fail.
- **Real controller.** The CPU 1214C blob (s7commplus#136) has our header: magic,
  length, constants, flags and the public key id. The key id of key2 and everything
  after the header depend on the unrecorded random draws.
- **Client.** `Client.connectSessionKey` draws the randomness with `IO.getRandomBytes`
  and builds the blob; the CLI's `--sessionkey` uses it. `--test-key2` fixes only key2,
  so that the session key matches the emulator's configured one; the other draws stay
  random. Live: both clients build real blobs, the emulator accepts their key ids and
  flags, and the keyed session runs. With a random key2 the emulator drops the
  connection, as it should.
- **Not checked.** No controller has decrypted a Lean-built blob: the emulator cannot,
  and the only real capture lacks its random draws. Known-answer agreement with
  s7commplus is the evidence; s7commplus's blobs were accepted
  by real controllers (an S7-1215C in s7commplus#44, a CPU 1214C in s7commplus#136).
  PLCSIM (family 03, a 216-byte blob) is not supported (7f, optional).

## Phase 7b results (SessionKey key derivation)

- **Module** (`LeanS7CommPlus.KeyDerivation`), ported from s7commplus
  `key_derivation.py` and `real_plc/fingerprint.py` (HarpoS7's `KeyUtilities` and
  `HarpoFingerprint`, MIT). Its constants are generated from the s7commplus module, not
  transcribed.
  - `fingerprintChallenge`: the 8-byte challenge fingerprint, a 13-round
    substitution-permutation network on AES's inverse S-box with fixed keys, wiring
    and output encodings.
  - `deriveSessionKey`: `HMAC-SHA256(key2[:24], fingerprint ‖ challenge[2:18])[:24]`.
  - `deriveChallengeEncryptionKey`, `deriveSeedEncryptionKeyAndIv` and
    `deriveLegitimationChallengeKey`, for the blob (7c) and the legitimation (7d).
  - Proved: the fingerprint has 8 bytes and the session key 24.
- **Known answers from s7commplus:** fingerprints of 8 challenges, session keys from 4
  key2 values, each of the other three KDFs, and the key ids of all 25 bundled public
  keys. A changed fingerprint vector makes the tests fail.
- **Live.** The SessionKey pass of `integration/run.py` now gives both clients key2
  instead of the session key. Each derives the session key from key2 and the
  emulator's challenge (attribute 303 of the CreateObject reply), and the emulator holds
  the key s7commplus derives. The Lean CLI option is now `--test-key2`. A wrong key2
  makes the emulator drop the connection. Passes against s7commplus 0.3.0 and `master`.
- **Still not checked live:** drawing key2 and building the blob (7c); the emulator
  accepts any blob.

## Phase 7a results (SessionKey wire layer and a live keyed session)

Decisions taken 2026-10-29 (the defaults of the phase 7 plan): port the compact
s7commplus runtime with HarpoS7's notice, families 00 and 01 first, a test-only key
injection for the emulator, and the public-key table shipped as data.

- **Wire layer** (`LeanS7CommPlus.SessionKey`, `LeanS7CommPlus.PublicKeys`): key
  families and flags, fingerprints, the bundled public keys (25, from HarpoS7 through
  s7commplus), key ids (`SHA-256(key[:24] ‖ "DERIVE")[:8]`, little-endian), and the
  SecurityKey struct 1800. The struct is a tree struct, so the phase 2b codec carries
  it: `decodeSecurityKey_encode`, with `SecurityKey.closes` and `SecurityKey.fits`.
  `setupSessionKeyPayload`, `activationPayload`, `getVarSubstreamedPayload` and
  `stripPaomString` (the order string the controller refuses to get back) follow
  s7commplus byte for byte.
- **Keyed sessions** (`LeanS7CommPlus.KeyedSession`): `Session.sendKeyed` seals the
  request message, with the next IntegrityId of its counter before its fill (three
  bytes for the activation, four otherwise), under HMAC-SHA256 of the session key.
  `Keyed.openReply` checks replies with the state-resume chain. Theorems:
  `Session.sendKeyed_spec` (exactly what goes on the wire; phase, header and sequence
  as a plain send), `Session.sendKeyed_opens`, `Session.sendKeyed_counter` (a read
  steps only the read counter, anything else only the write counter),
  `Keyed.openReply_sound`, and `Session.ready_only_after_setup` now with the SessionKey
  setup as the second way to a ready session. The S7-1200 skip of one id on both
  counters is `Keyed.skipFirstRead` and `Keyed.skipFirstWrite`.
- **Real controller.** The CPU 1214C capture (s7commplus#136): its SecurityKey
  decodes, its public key id is `keyId` of the bundled `01:BD426B091F08731A` key, its
  symmetric flags are `0x10101`, and its SetupSession payload, activation and
  protection-level read re-encode byte for byte, with IntegrityIds 0 and 1.
- **Emulator transcript** (`fixtures/emulator-sessionkey-session.json`): the s7commplus
  client's SessionKey session against the emulator. Every Lean request frame, the
  setup and five keyed requests, equals the Python one byte for byte, HMAC tags
  included, and every reply, split into 8-byte fragments, opens under the key.
- **Live.** `integration/run.py` runs a third pass with the emulator in SessionKey mode
  and 8-byte fragments: the Lean CLI with `--test-session-key` reads, writes, browses
  and gets the missing-DB error, and agrees with the Python client in both directions.
  A wrong key makes the emulator drop the connection. Passes against s7commplus 0.3.0
  and `master`.
- **What the live run does not check.** Both clients get the emulator's configured
  session key and an all-zero blob, as s7commplus's own tests do; the emulator checks
  only the SecurityKey's structure, key id and flags, never the blob. Legitimation is
  not exercised: the Python client skips it without a password, the emulator does not
  require it, and its answer needs AES-GCM (7d).
- **Emulator finding.** In SessionKey mode the emulator writes the ServerSessionVersion
  struct id as a VLQ (`82 3a`); a real CPU 1214C writes a 4-byte word (`00 00 01 3a`,
  s7commplus#136), as the tree codec expects. The Python client then reads the struct
  short and never reaches the order string it is meant to strip. The integration uses
  `integration/sessionkey_emulator.py`, which writes the struct as the controller does.
  Reported as s7commplus#151.

## Phase 5d results (SHA-256 and HMAC-SHA256)

- **Hash** (`LeanS7CommPlus.Sha256`): SHA-256 (FIPS 180-4) and HMAC (RFC 2104) in
  plain Lean. `Sha256.hashFrom` compresses padded data from any chaining state with the
  length given separately, which the state-resume dialect needs. Checked against
  Python's `hashlib.sha256` on 16 lengths around the block boundaries (0 to 4097
  bytes), `hmac` on 32 key and data length pairs (keys of 0 to 131 bytes, so longer
  than a block too), and RFC 4231 case 2. Proved: tags are 32 bytes, padding fills
  whole blocks. Not proved: equality with the standard. Not constant-time.
- **Tags.** `Mac.hmacSha256` keys HMAC-SHA256 with the first 24 bytes of the session
  key. `ChainedMac.stateResume` resumes the finalized inner and outer states for each
  later fragment, as the Python `FragmentHMACVerifier` and the emulator's
  `_protect_v3_fragments` do. `stateResume_first_tag` and
  `sealFragments_stateResume_single`: its first tag is the standard HMAC.
- **Interop.** A 40-byte response in three fragments, sealed by Lean in each dialect,
  equals byte for byte the emulator's state-resume sealing and the Python verifier's
  independent and feed-forward forms; the verifier accepts all three, and Lean opens
  Python's frames.
- **No live V3 session.** With a session key configured, the emulator rejects a
  session setup that lacks a valid SecurityKey blob (return value 1), and the Python
  client stops there. Building that blob needs the SessionKey handshake: AES, key
  derivation and the public-key fingerprint, ported in s7commplus from HarpoS7 (MIT,
  attribution required). That stays out of scope; going on after a rejected setup
  would test the emulator's leniency, not the protocol.

## Phase 6 result (TLS)

Done on 2026-11-29 as option (b) of decision 3, kept out of the library: the optional
`tls/` package (its own Lake package, Linux, the system OpenSSL 3) has

- **`c/s7tls.c`**, OpenSSL as a TLS 1.3 client over two memory BIOs: the caller feeds the
  records the PLC sent and drains the records to send, because the PLC carries TLS in
  COTP data units after InitSSL. It exposes the peer certificate and the RFC 8446
  exporter (for legitimation, not used yet). OpenSSL verifies no chain; the caller pins
  the certificate's SHA-256 fingerprint.
- **`LeanS7CommPlusTls.Engine`**, the `@[extern]` bindings: the trusted boundary, as the
  MAC is for V3 frames. Nothing there is proved.
- **`LeanS7CommPlusTls.Client`**: InitSSL in the clear, the handshake, then CreateObject
  (V1 frame), SetupSession (V2) and V2 requests with IntegrityIds and no HMAC.

The proved part is in the library: **`Session.sendV2`** sends the keyed request message
(`Session.keyedMessage`) in a V2 frame, and `Session.sendV2_spec` states it. Its frames
for the protection-level read and a DB read are byte-identical to s7commplus's
(`testV2Session`). The engine was chosen over a Lean TLS stack because none fits yet: the
three TLS PLCs negotiate TLS 1.3 with AES-GCM (`TLS_AES_256_GCM_SHA384`, and they accept
`TLS_AES_128_GCM_SHA256`) and refuse ChaCha20-Poly1305, the only suite of
`keithadler/tls13-lean`, which also has no exporter. The engine's interface (feed,
drain, read, write, certificate, exporter) is what such a stack would have to offer.

On hardware: `s7commplus-lean-tls-cli` reads DB1 of a CPU 1211C FW V4.7.4, a CPU 1511-1
PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6 over `TLS_AES_256_GCM_SHA384`, the same
bytes as s7commplus, and refuses a wrong certificate fingerprint. Since 2026-11-29 it also
writes (read back and restored) and browses over TLS, on a CPU 1511-1 PN FW V2.9.9 and a
CPU 1512SP F-1 PN FW V3.0.3: a write reply carries its IntegrityId after the body before four
zero bytes, and the EXPLORE reply has the ExploreId and IntegrityId before the objects
(`dataBlockList`, shared with the keyed client). Not done yet: legitimation over TLS (the
exporter secret is there).

**2026-11-30: the engine is tls13-lean.** `gijzelaerr/tls13-lean` (Apache-2.0), a sans-I/O
TLS 1.3 client in Lean over HACL* primitives, now has what the paragraph above asked for:
`TLS_AES_128_GCM_SHA256` (pure-Lean AES-GCM) besides ChaCha20-Poly1305, X25519 and P-256
key shares, HelloRetryRequest, the leaf certificate and the RFC 8446 exporter. Its
`tls13-s7probe` completed the handshake in COTP data units on two S7-1500s
(`TLS_AES_128_GCM_SHA256`, X25519, ECDSA P-256 certificates, with and without a
HelloRetryRequest). `c/s7tls.c` and the OpenSSL link are gone; `LeanS7CommPlusTls.Engine`
keeps its interface over tls13-lean's `Client.start`, `feedWithFailure`,
`sealApplication` and `exportKeyingMaterial`, with the client's pure state in an
`IO.Ref`. tls13-lean checks the CertificateVerify signature against the leaf certificate
and is given no chain policy: the leaf's SHA-256 pin stays the certificate check. The
build needs a C compiler for HACL*, no OpenSSL. `tls/integration.py` runs the CLI against
the Python emulator with TLS (session setup, browse, a write, a wrong pin) in CI; since
2026-12-12 also a read and the decoding of the write reply (see the 2026-12-12 section). The CLI's read,
write and browse over this engine on hardware are still to be run.

**2026-12-21: tls13-lean from upstream.** The Lake build, the client HelloRetryRequest and
the OpenSSL client interop that `gijzelaerr/tls13-lean` carried are now on
`pb64-lean/tls13-lean`'s `main` (095c691; pinned at a477594, which builds on newer Lean toolchains), so `tls/lakefile.lean` requires that repository
instead of the fork. The client state names its negotiated suite `suite : CipherSuite`
(formerly `aead : Record.Aead`), and the default offer adds `TLS_AES_256_GCM_SHA384`;
`Engine` follows both. Upstream pins Lean v4.35.0; Lake builds it with this repository's
toolchain (from a477594, where its native build no longer requires v4.35.0).

## Legitimation over TLS

Added on 2026-11-30, ported from s7commplus `authenticate()` at commit 8c530f8. The pure
part is in the library (`LeanS7CommPlus.TlsLegitimation`), the IO in `tls/`:

- **The two exchanges.** The firmware in the ServerSessionVersion's device string picks
  one (`decideLegitimationMode`: S7-1500 legacy from FW V2.9, new from V3.1; S7-1200
  legacy from V4.3, new from V4.7; the S7-1200 G2 and PLCSIM Advanced new; the S7-1507S
  legacy from V21.9). Legacy writes `SHA-1(password)` XOR the 20-byte challenge to
  address 304. New writes a struct (type, user name, password, ids 40400–40403) under
  AES-256-CBC to address 1846; the key is SHA-256 of the 32-byte TLS exporter secret for
  `EXPERIMENTAL_OMS`, the IV the first 16 challenge bytes, and the secret rolls to its
  SHA-256 after each attempt. Only the new exchange carries a user name, so on an
  S7-1500 FW V3.0 a user name is not sent (the CLI warns), as in s7commplus.
- **The flow** (`legitimate`, over any monad and a send function): plan
  (`planLegitimation`: no level is an error, level ≤ 1 or an empty password needs
  nothing), challenge from address 303, response (`legitimationRequest`, a new
  `Request.setVariable`), the verdict on its reply (`legitimationVerdict`, with
  `legitimationVerdict_accepted`), then the protection level again, which must have
  dropped (`legitimationOutcome_ok_iff`).
- **Decoders.** `decodeProtectionLevel_canonical` and `readPaomValue_canonical` (lossy,
  characterised); `sessionVersionString_spec` and `paomStringAt_spec` for the device-string
  search. `valueStart` generalises `challengeStart` to the level read.
- **AES-256** (`Aes.encryptBlock256`, `Aes.cbcEncrypt256`, `Aes.pkcs7Pad` with
  `pkcs7Pad_size`), checked against FIPS-197 C.3 and SP 800-38A F.2.5.
- **Evidence.** `Tests.lean` runs `legitimate` over s7commplus's recorded
  `legitimation_golden.json` cases (requests byte for byte, results, level and OMS secret
  after) and checks the user-name responses and a table of device strings against
  s7commplus. `integration/fuzz.py` compares the level decoder and the mode decision with
  s7commplus. `tls/integration.py` extends the emulator, which cannot legitimate,
  with a device string, the level read and a check of the legitimation write, and checks each response against
  s7commplus's own `build_legacy_response` and `build_new_response`, the latter with the
  exporter secret from the emulator's side of the TLS session: a byte-exact new response
  also confirms tls13-lean's exporter.

## What remains

The phases are done as far as the decisions allow. What is left, and what it waits for:

**Phase 8 is done** for the named decoders in its table (see the phase 8 results).

**Phase 9 is done** (see the phase 9 results). The keyed IntegrityId layouts for an
S7-1500, PLCSIM and the S7-1200 functions not listed come from s7commplus's rules, not
from Lean-side captures; a capture of each would confirm them.

**s7-lean pin:** done. `lakefile.toml` pins s7-lean `v0.4.0` (released 2026-11-30).
It moved from `v0.3.0` (2026-11-11) with the toolchain: s7-lean 0.4.0 is on Lean
v4.37.0-rc1, the first Lean release whose Windows build has the libuv fix for
s7-lean#58, and tls13-lean, which the TLS client is to use, is on the same toolchain.

**Optional (phase 7f):** PLCSIM's key family 03 (a 216-byte blob, an AES-GCM
legitimation answer, and its own request layouts), only if wanted. Phase 7 (7a–7e) is
done for families 00 and 01.

**Checked against hardware:** a CPU 1512SP F-1 PN FW V2.6.1 and a CPU 1511-1 PN FW V2.9.9
(family 00, phase 10) and a CPU 1211C FW V4.5.2 (family 01, phase 11) have accepted a
Lean-built blob and key, and the CPU 1512SP and the CPU 1211C a renewal as well. The
CPU 1211C accepted a Lean-built legitimation answer and refused a wrong password
(2026-12-06). PLCSIM has not met hardware; for it the known-answer agreement with
s7commplus is the evidence. [The completeness
contract](../COMPLETENESS.md) lists what is left as gates.

**TLS (phase 6):** reads, writes and browse work over the optional `tls/` package, and
so does legitimation (see "Legitimation over TLS" below). Its legacy exchange met a CPU
1512SP F-1 PN configured as V3.0 on 2026-12-06; the new exchange has not met a PLC.

**Captured on 2026-12-06** (Lean keyed sessions on a CPU 1211C FW V4.5.2, family 01, and
on a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9, family 00; read, write,
browse, renewal, and on the CPU 1211C a legitimation):

- **The response IntegrityId.** Every captured GetMultiVariables, SetMultiVariables,
  SetVariable, GetVarSubstreamed and legitimation reply carries its id after the body,
  then four zero bytes; EXPLORE replies keep their id before the first tree. The id's
  value settles the layout where the bytes alone do not: on every captured reply it is
  the request's id plus the sequence number. `responseIntegrity` now says after-body for
  SetVariable and GetVarSubstreamed on both families. Before, it said leading for an
  S7-1200's SetVariable, so a renewal reply whose return value is a short error code
  (`82 82 04 05 00000000`) read as id `0x8104`, return value 5, and was accepted;
  s7commplus already read that reply return value first. Since 2026-12-12 the client
  checks the id's value (see "Reply IntegrityId values"). An S7-1500's GetMultiVariables reply is now checked like an S7-1200's:
  the id, then exactly four zero bytes. Reads of an optimized DB (DB9, DB90), which the
  three CPUs refuse with an error for the item, end the same way. The other after-body
  rows are not tightened to the fill. s7commplus stripped a leading value from
  GetVarSubstreamed replies until gijzelaerr/s7commplus-python#293, which reads them return
  value first on both key families.
- **Fragment sizes.** The largest V3 frame of a multi-fragment EXPLORE reply (length
  field, the 33-byte digest envelope included): 976 on the CPU 1211C, 1009 on the CPU
  1512SP F-1 PN FW V1.8.4, 979 on the CPU 1511-1 PN FW V2.9.9. The last fragment and the
  trailer share one TPKT. The CPU 1511-1 PN sent a 16-byte SystemEvent before an EXPLORE
  reply, not between its fragments.
- The CPU 1512SP F-1 PN FW V1.8.4 answers the session activation (SetVariable to
  address 323) with a refusal-shaped return value (`d0 8b b1 80 80 83 e7 ff e0`); the
  session works afterwards, and the client does not check that reply.

**Waiting for a hardware run:** batch reads and writes (2026-12-12): the default limits,
a 51-item read on an S7-1200, and an S7-1500's item cap.

**Waiting for captures:**

- VLQ-element arrays, packed structs, and the EXPLORE elements `A5`–`AA`. The
  type-information container of a CPU 1211C FW V4.5.2, a CPU 1512SP F-1 PN FW V1.8.4 and a
  CPU 1511-1 PN FW V2.9.9 (2026-12-07) uses `A1`–`A3`, `AB` (vartype lists) and `AC`
  (varname lists) only; Python skips no unknown byte in it. `TypeInfo` decodes `AB` and
  `AC`; the tree decoder still stops at the first `AB`.
- SystemEvent frames between fragments, if a controller sends them.

## Phase 5c results (IntegrityIds)

- **Counters** (`LeanS7CommPlus.IntegrityId`): a read counter for the Python client's
  `READ_FUNCTION_CODES` (GetMultiVariables, EXPLORE, GetVarSubstreamed, GetLink,
  GetVariable, GetVariablesAddress) and a write counter for every other function. A
  request carries its counter's value, which then steps by one modulo 2³².
  Theorems: `IntegrityCounters.next_read`, `next_write`, `run_counters`,
  `ids_consecutive`, `ids_nodup` (no id repeats within 2³² requests of a kind).
- **Request placement.** `insertIntegrityId` puts the id before the last `tail` bytes,
  as the Python client's `integrity_tail` does. `ReadRequest.encode_insert` and
  `WriteRequest.encode_insert` show that the phase 3 encoders do exactly that with four
  fill bytes, so their round trips cover requests with an id.
- **Response position** (`ResponseIntegrity`: none, leading, or trailing before `tail`
  fill bytes) is a controller fact, kept as a named parameter.
  `decodeLeadingIntegrityId_encode` and `decodeTrailingIntegrityId_encode` are the
  round trips. The CPU 1214C capture (s7commplus#136) shows the trailing form on the
  GetMultiVariables reply (id 7, then four zero bytes). For SetVariable (`00 06` then
  four zero bytes) and GetVarSubstreamed the capture alone does not say which VLQ is
  the IntegrityId; the Python client strips a leading one. Those positions wait for
  more captures.
- **Not modelled.** The S7-1200 skip of one id on both counters after legitimation,
  and the per-family request tails of the SessionKey handshake (`_v1_integrity_tail`),
  which belong with the SessionKey work (decision 3).

## Phase 5b results (V3 framing over an abstract MAC)

- **Single frames** (`LeanS7CommPlus.Integrity`): `sealV3` puts a message in a V3 frame
  behind the envelope `0x20 ‖ tag ‖ message`; `openV3` checks the frame version, the
  envelope and the tag. `Mac` is any function to 32-byte tags; on the wire it is
  HMAC-SHA256 under the first 24 bytes of the session key.
- **Fragmented responses.** `ChainedMac` is a state machine that gives each fragment its
  tag. Two of the Python client's dialects are instances over a plain MAC:
  `ChainedMac.independent` (each fragment tagged on its own) and
  `ChainedMac.feedForward` (PLCSIM: `HMAC(key, tag₍ₙ₋₁₎ ‖ fragmentₙ)`). Both reduce to
  `sealV3` for a single fragment.
- **Theorems.** Round trips `openV3_sealV3` and `openFragments_sealFragments`.
  Soundness `sealV3_of_openV3` and `openFragments_sound`: an accepted frame or
  response is exactly the seal of the data it yields, so it carries the MAC tags of
  that data. They follow from the canonical theorems for frames, fragments and the
  envelope.
- **Tests** use an order-sensitive toy MAC: changed bytes, a V1 frame, and dropped or
  swapped feed-forward fragments are refused.
- **Blocked on decision 3 (since done in phase 5d, except the live session).** HMAC-SHA256 itself (and so known-answer checks against
  `hashlib` and a live V3 session), and the state-resume dialect of real S7-1200/1500
  firmware, which continues finalized SHA-256 states and so needs SHA-256 internals.
  It fits `ChainedMac` with the two SHA-256 states as σ.

## Phase 5a results (fragment reassembly)

- **Fragments** (`LeanS7CommPlus.Fragments`): a message is one or more fragments
  (`72 vv len data`) followed by one trailer `72 vv 00 00`, as the Python client's
  `_recv_reassembled_payload` reads it: after each fragment, four bytes equal to the
  trailer end the message, anything else must be the next fragment's header, and every
  fragment carries the first fragment's version. A complete frame is a message of one
  fragment (`reassemble_encodeFrame`).
- **Theorems.** `decodeFragments_encode` and `reassemble_encodeFragments` (round trip;
  the reassembled data is the fragments joined in order), `decodeFragments_canonical`
  (every accepted message is exactly the encoding of its fragments),
  `reassemble_bound` (at most `maxFragments` = 4096 fragments, as in the Python
  client, and at most 65535 bytes per fragment), `reassemble_splitData` (reassembly
  undoes the emulator's `max_response_pdu` split).
- **An empty fragment is ambiguous.** Its header `72 vv 00 00` equals the trailer, so a
  message of several fragments cannot contain one. `Fragmented` requires every fragment
  of a multi-fragment message to be nonempty; the emulator's split never produces an
  empty one. The Python client stops at a zero-length header (`frag_len == 0`); the
  Lean decoder reads it as the trailer and requires the end of the message after it.
- **Client.** `receiveMessage` reads ISO data units until the fragment headers reach a
  trailer (`fragmentsComplete`), capped at 4096 units and 16 MiB as in the Python
  client, then `reassemble` checks the message.
- **Integration.** `integration/run.py` runs every check twice: against whole replies,
  and against an emulator started with `max_response_pdu=8`, which splits every reply
  after the session setup. With the earlier single-frame decoder, the split pass fails
  on the first read.
- **Not covered.** SystemEvent frames that a PLC interleaves between fragments (the
  Python client skips up to 16; later handled by `LeanS7CommPlus.SystemEvents`), and V3
  fragments, whose data carries a chained HMAC.

## Phase 4 results (plain V1 against the emulator)

- **Session** (`LeanS7CommPlus.Session`): the requests of a plain V1 session, byte for
  byte those of the Python client: InitSSL, CreateObject (the ServerSession object
  tree, built from tree items), SetupSession (SetMultiVariables on the session object,
  in a V2 frame, echoing attribute 306), GetMultiVariables, SetMultiVariables and
  EXPLORE. The emulator sends attribute 306 twice; like the Python client, the last
  one is echoed.
- **State machine.** `Session.send` allows a request only in its phase and stamps it
  with the next sequence number; `Session.receive` accepts a reply only if it answers
  the outstanding request (sequence number, and function or the generic error
  function; InitSSL's function is not checked, as real PLCs answer it with ERROR2).
  Theorems: `Session.send_spec`, `Session.receive_spec`, `Phase.after_spec`,
  `Session.ready_only_after_setup`.
- **Client and CLI** (`LeanS7CommPlus.Client`, `s7commplus-lean-cli`): COTP with the
  S7CommPlus TSAPs (the called TSAP `SIMATIC-ROOT-HMI` needs a connection request
  that s7-lean's 2-byte TSAP encoder cannot express), then s7-lean's TPKT and COTP
  data transport. Connect, read, write and browse data blocks.
- **Integration** (`integration/run.py`, in CI against s7commplus 0.3.0 from PyPI):
  reads, writes, browsing and a missing-DB read against the Python emulator, and a
  cross-check with the Python client in both directions. s7commplus 0.3.0 sends the
  browsed data blocks as consecutive top-level objects, `master` wraps them in
  thePLCProgram; the client reads both.
- **Differential fuzzer** (`integration/fuzz.py`, `s7commplus-lean-decode`): mutated VLQ
  and PValue encodings decoded by both. 3599 inputs: no input that both accept with
  different results, none that only Python rejects; the Lean-only rejections are the
  intended strictness (out-of-range VLQs, truncated values, arrays).
- **Python finding.** The emulator answers the protection-level query
  (GetVarSubstreamed) with a USINT array, and the Python client logs it as malformed
  ("expected a scalar UDInt"). The Lean client does not send that query.

## Phase 3c results (SetMultiVariables and per-item read results)

- **`LeanS7CommPlus.Write`**: the SetMultiVariables request payload (zero word, item
  count, field count, addresses, values numbered from 1 ending with `0x00`, object
  qualifier, fill, with the IntegrityId before the fill) and reply (return value and
  error list). Round trips: `decodeNumberedValues_encode`,
  `decodeWriteRequestBody_encode`, `decodeWriteRequest_encode`, `decodeWriteReply_encode`.
- **Per-item read results.** `ReadReply.results` maps a GetMultiVariables reply to one
  `ItemResult` (value or PLC error) per requested item. It ignores the overall return
  value, counts a NULL value next to an error as that error (the missing-DB answer of
  gijzelaerr/s7commplus-python#130), and refuses duplicate, out-of-range or unanswered items
  and items with both a non-NULL value and an error. `ReadReply.results_spec` proves it
  sound: exactly one result per item, a value result is that item's value with no error
  for it, an error result is that item's error.
- **Evidence.** The CPU 1214C write request (one byte, value 42, to DB1, which the PLC
  rejected) decodes with IntegrityId 2 and re-encodes byte for byte. The four S7-1500
  partial-failure replies give the per-item results gijzelaerr/s7commplus-python#129 asks for:
  the good items keep their values despite the nonzero return value.

## Phase 3b results (GetMultiVariables)

- **`LeanS7CommPlus.Access`**: item addresses (symbol CRC, access area, id count,
  sub-area, LIDs), the object qualifier in its fixed (`00 04` + word) and VLQ
  (`00 04` + VLQ + `00`) forms, the GetMultiVariables request payload (zero word,
  item count, field count, addresses, qualifier, fill) with the request IntegrityId
  spliced in before the fill, and the reply (return value, value list, error list).
- **Theorems.** Round trips for VLQ lists, addresses, the qualifier (both forms), the
  request body, the complete request payload with and without an IntegrityId
  (`decodeReadRequest_encode`), and the reply (`decodeReadReply_encode`).
- **Evidence.** The CPU 1214C read request decodes to one address (DB1, offset 0,
  one byte) with IntegrityId 2 and re-encodes byte for byte; it uses the VLQ
  qualifier form although the session is V1, as the Python client does on its data
  paths. Its reply decodes to the value 42 (a BLOB), followed by the PLC's
  IntegrityId and fill. The four S7-1500 partial-failure replies decode with their
  nonzero return value and re-encode exactly; a missing DB is answered with both a
  NULL value and an error for the same item (gijzelaerr/s7commplus-python#130).
- **Next:** SetMultiVariables, the per-item result semantics of #129 and #130 as
  theorems, and the response IntegrityId position as a per-family parameter.

## Phase 3a results (headers and the integrity envelope)

- **`LeanS7CommPlus.Message`**: the request header (opcode `0x31`, reserved word,
  function, reserved word, sequence, session id, transport flags; 14 bytes), the
  response header (opcode `0x32` or `0x02`, reserved word, function, reserved word,
  sequence, transport flags; 10 bytes, no session id), and the integrity envelope of
  V3 frames (`0x20`, the 32-byte HMAC-SHA256 digest, the message). The digest is
  carried as bytes; computing it stays out of scope (decision 3).
- **Theorems.** Round trips for all three, inside arbitrary surrounding bytes where
  that applies. Canonical forms: the header decoders ignore exactly the two reserved
  words (`decodeRequestHeader_canonical`, `decodeResponseHeader_canonical`), and the
  envelope decoder is strict (`decodeIntegrityEnvelope_canonical`). A reverse lemma
  for big-endian u32 reads (`readUInt32BE_value`) was needed and is not in s7-lean.
- **Evidence.** All 13 frames of the CPU 1214C session decode to the function code
  and sequence number of the capture; the V3 envelopes split and re-encode exactly.
  The PLC answers InitSSL with the ERROR2 function `0x05a9`, as expected on a
  session without TLS.
- **Python finding.** `codec.decode_response_header` decodes a 14-byte layout with a
  session id, but responses have a 10-byte header without one. The client does not
  use the helper (it slices responses at 10 bytes and checks them with
  `_validate_response_header`); only a unit test does.

## Phase 2b results (object trees)

- **`LeanS7CommPlus.Tree`**: attribute values (a scalar PValue or a fixed-size array:
  flags `0x10`, element type, VLQ count, elements), normal structs (struct id,
  `[nonzero VLQ key][value]` members, `0x00` terminator), and the object tree:
  `A1` object start, `A2` end, `A3` attribute, `A4` relation.
- **Design.** The tree is decoded as a flat sequence of items with a stack of open
  objects and structs, so nesting needs no recursive datatype and the proofs are
  plain inductions over lists. `Closes stack items` says a sequence is well nested
  and ends exactly when the outermost object closes.
- **Theorems.** `decodeValue_encode`, `decodeSlot_value`, `decodeSlot_struct`,
  `decodeItem_encode` (all eight item kinds), `decodeItems_encode` and
  `decodeTree_encode`: every well-nested tree, inside arbitrary surrounding bytes,
  decodes to exactly its items and consumes exactly its encoding.
- **Evidence.** The CreateObject request (13 items) and reply (15 items, with the
  USINT-array session challenge and the ServerSessionVersion struct) of the CPU
  1214C session decode and re-encode byte for byte; the four bytes after each
  tree are left unread.
- **Still rejected:** arrays of VLQ element types, packed structs, and the EXPLORE
  elements (`A5`–`AC`). The Python findings from phases 1 and 2a are filed as
  gijzelaerr/s7commplus-python#146 to #150.

## Phase 2a results (scalar PValues)

- **`LeanS7CommPlus.PValue`**: the PValue type for all 22 scalar datatypes (NULL,
  the fixed-width and VLQ integers, BYTE/WORD/DWORD/LWORD, REAL/LREAL as IEEE
  bits, TIMESTAMP, TIMESPAN, RID, AID), BLOB (root id, length, bytes) and WSTRING
  (length and UTF-8 bytes, kept as bytes). The encoder matches Python's
  `encode_pvalue_typed` byte for byte for every type. `decodePValue_encode` proves
  the round trip inside arbitrary surrounding bytes, built from per-field lemmas
  (`decodePValueBody_encodeBody`, `decodeBytes_encodeBytes`).
- **Not yet:** arrays (flags `0x10`), structs and S7STRING, and a canonical-form
  theorem. The decoder rejects them for now. The canonical form follows the field
  structure: the fixed-width kinds are strict and the VLQ kinds inherit the VLQ
  leniency (overlong encodings).
- **Python findings**, each reproduced against s7commplus `master`:
  1. Arrays of 64-bit VLQ types (ULINT, LINT, TIMESPAN) are read with the 32-bit
     VLQ reader: `decode_pvalue_to_bytes` raises for an element of 2^40, and
     `skip_typed_value` stops one byte short, desynchronising the walk.
  2. `encode_typed_value(BLOB)` omits the BlobRootId that `decode_pvalue_to_bytes`
     and `skip_typed_value` expect; decoding its output returns the wrong bytes.
  3. `encode_pvalue_typed(S7STRING)` produces a value `decode_pvalue_to_bytes`
     rejects ("Unsupported PValue datatype: 0x19").
  4. `skip_typed_value` does not handle packed structs: on a packed struct it stops
     at offset 7 where `decode_pvalue_to_bytes` correctly consumes 19 bytes.

  Arrays and structs wait until their element encodings are pinned with captures,
  because the Python reference cannot serve as the oracle there.

## Phase 1 results (VLQ and frames)

Phase 1 is done: all four VLQ widths and complete frames.

- **Signed 32- and 64-bit VLQ** (`LeanS7CommPlus.VlqSigned`): a signed VLQ of `n`
  groups is the `7n`-bit two's-complement value of its groups (the 64-bit nine-byte
  form is a 64-bit two's-complement value). The encoders reproduce Python byte for
  byte. (At the time Python sized the encoding from the absolute value, so -64 became
  `ff 40` although `40` decodes to -64 too; since gijzelaerr/s7commplus-python#272 both write
  the shortest form.) Theorems:
  round trips for both widths inside arbitrary surrounding bytes, and the int32
  canonical form: the accepted bytes are exactly the two's-complement pattern of
  the value over the number of groups read. The group count is the only freedom,
  which covers both sign extension and Python's non-minimal encodings. The decoders
  reject values outside the type's range, which `decode_int32_vlq` returns.

- **Unsigned 32- and 64-bit VLQ** (`LeanS7CommPlus.Vlq`): encoders that match the
  Python reference byte for byte (known-answer tests on boundary values, including
  the nine-byte 64-bit form for values of 2^56 and above), decoders, and theorems:
  round trip inside arbitrary surrounding bytes for both widths, encoded size
  bounds, and a canonical-form theorem for 32 bits: the only non-minimal input the
  decoder accepts is the minimal encoding preceded by `0x80` bytes.
- **Frames** (`LeanS7CommPlus.Frame`): strict decoding of a complete frame
  (header, data, trailer with the same version and a zero word, nothing after it),
  with a round trip and a canonical-form theorem. All 13 complete frames of the
  CPU 1214C session in `fixtures/` decode and re-encode byte for byte: V1 for
  InitSSL and CreateObject, V2 for SetupSession, V3 for everything after it.
- **Divergences from the Python decoders**, found while porting and kept as
  intended (decision 4 keeps only the overlong-encoding leniency):
  - `decode_uint32_vlq` returns values that do not fit 32 bits: `ff ff ff ff 7f`
    gives 2^35 − 1. The Lean decoder rejects it.
  - `decode_uint32_vlq` stops after five bytes and ignores a continuation flag on
    the fifth: `80 80 80 80 80` gives 0. The Lean decoder rejects it.
  - `decode_int32_vlq` returns values outside the int32 range: `8f ff ff ff 7f`
    gives 4294967295. The Lean decoder rejects it.
- **Effort.** The proof style from s7-lean carried over unchanged: the cursor
  append lemmas give the round trips by induction over the group list, and the
  reverse-read lemmas give the canonical forms. Each codec took a few build
  iterations, mostly offset arithmetic.

## Phase 0 results

- **Skeleton.** A Lake project on Lean 4.33.1 with s7-lean as a dependency, pinned
  to s7-lean `main` at `69dbcb8` until s7-lean 0.3.0 is released. `LeanS7CommPlus.Protocol`
  holds the protocol id, frame versions, opcodes and the function codes the
  Python client sends. CI builds and runs the tests and the axiom audit on Linux
  and macOS; Windows is informational, as in s7-lean.
- **Fixtures.** `fixtures/` holds two captures from real controllers, each with
  device, firmware, source and capturer:
  - a complete V1 SessionKey session on a CPU 1214C FW V4.2.2 (s7commplus#136):
    InitSSL, CreateObject, SetupSession, the session activation, two reads and a
    write the PLC rejects with a SystemEvent. It shows the V2 setup frame and the
    V3/HMAC frames that follow;
  - four GetMultiVariables replies with failing items from a CPU 1512SP-1 FW V2.9
    (s7commplus#129).
- **Decoder classification.** The Python decoders examined so far:

| Python decoder | Class | Ignored or ambiguous input |
| --- | --- | --- |
| `codec.decode_header` | strict | none of the four header bytes; the version byte is passed through unchecked |
| `vlq.decode_{uint,int}{32,64}_vlq` | lenient | overlong encodings: leading zero groups (`80 00` = `00` = 0), and for signed values redundant sign groups (`ff 7f` = `7f` = −1) |
| `codec.decode_response_header` | lenient | the reserved words at offsets 1–2 and 5–6; the opcode is returned but not checked |
| `codec.decode_wstring` | strict, but truncation-lenient | UTF-8 decoding is injective; a field shorter than `length` decodes the shorter string and still reports `length` bytes consumed |
| `codec.decode_pvalue_to_bytes` | lossy | returns only the value bytes, not the flags or datatype; VLQ arrays are re-encoded minimally, which normalises overlong input; fixed-size reads slice and can silently come up short |
| `codec.parse_create_object_session_id` | lenient prefix reader | a missing object-count byte reads as 0; no end-of-input check |
| `codec.parse_create_object_attributes` | scanner | skips elements it does not recognise; stops silently on truncation |
| `client._parse_read_response` | lenient | bytes after the error list (IntegrityId, fill) are unread; a special one-byte S7-1200 scalar shape is accepted |
| `subscription.parse_subscription_notification` | lenient | an item list without its `0x00` terminator; two items with one reference (the last wins); the three reserved words are skipped unchecked |
| `codec.decode_blob` | strict | root id ≥ 2 reads the type-safe header (8 bytes, VLQ flags `0x02`, `0x03` or `0x83`, or `0` followed by members up to the key 0); other flags are rejected |
| `alarm.parse_alarm_notification` | lenient, lossy | a value list cut off at the frame's end; scalars with any flags byte, arrays with flags `0x20`, sparse arrays of any datatype; an object's attribute flags are not read; only alarm-class objects and named attributes are kept (before gijzelaerr/s7commplus-python#306 it also reported a change counter of 0 after a timestamp) |
| `client._parse_cpu_state` | scanner | finds attribute tags anywhere in the bytes, also inside opaque data; never rejects a reply (before gijzelaerr/s7commplus-python#307 it took the state values only with flags 0x00) |
| `block_properties.parse_block_properties` | scanner, lossy | finds the block by searching the bytes for `0xA1` and its relation id; steps over unknown elements byte by byte; stops at a value it cannot read and keeps what came before; values of another form are dropped (before gijzelaerr/s7commplus-python#307 it also read a relation's target bytes as elements) |
| `identification.parse_variable_reply` | lenient | the zero byte before the PValue is optional; bytes after the PValue are unread; the value is read by `decode_pvalue_to_bytes` (above) |
| `identification.parse_im0`, `parse_im1`, `parse_im2`, `parse_im3` | lossy | bytes after the record's fields are unread and the block length and version are not checked; text fields are decoded as ASCII (other bytes become U+FFFD) and stripped of spaces and zero bytes; I&M0's vendor id and the reserved fields after the firmware are dropped |
| `identification.clock_from_reply` | lossy | nanoseconds are cut to microseconds |
| `typeinfo`, `values` parsers | to classify | when their layer is ported (phases 2–3) |

  The recurring pattern is **silent truncation**: Python slices return short
  data instead of failing. The Lean decoders will reject truncated input, and the
  differential fuzzer will report those cases as "Lean rejects"; that is an
  intended divergence, not a bug in either.

## Goal

An executable specification of S7CommPlus in Lean 4, with machine-checked
properties at the protocol boundaries, tested differentially against the Python
[s7commplus](https://github.com/gijzelaerr/s7commplus-python) package. This is the same
role [s7-lean](https://github.com/gijzelaerr/s7-lean) plays for classic S7 and
python-snap7: an independent implementation whose disagreements with the Python
code expose ambiguous assumptions, and whose proofs pin down what the codecs
accept.

Concretely, the end state is:

- pure codecs for every layer the Python client uses, each with a round-trip
  theorem and a canonical-form theorem (or an explicit, proved list of what it
  ignores);
- a client that can connect, read, write and browse against the Python
  `S7CommPlusServer` emulator, then against captures from real PLCs;
- a portable conformance corpus that the Python package can run as well.

## Non-goals

- A production driver. Like s7-lean, this is exploratory and must not be
  connected to production equipment.
- Classic S7comm. That is s7-lean.
- Proving anything about what a PLC *does*. Proofs are about bytes and state
  machines. Controller behaviour comes from captures and hardware runs and is
  recorded as evidence, not as theorems.
- Proving cryptographic algorithms correct. Where crypto is needed, the plan
  treats it as a black box checked against known-answer vectors (see open
  decision 3).

## What S7CommPlus looks like on the wire

Facts below are from the Python implementation and the captures in its issues.
Where the Python docstrings and code disagree, the code wins.

- **Transport.** TPKT (RFC 1006) and COTP class 0, as in classic S7. TLS 1.3 is
  layered on top after an InitSSL exchange for V2 sessions.
- **Frame.** Each S7CommPlus PDU sits in a frame: `0x72`, a version byte, a
  big-endian length, the data, and a trailer `72 vv 00 00`. Large PDUs are split
  over several fragments.
- **Frame version is not the session version.** The session version comes from
  the PLC's CreateObject reply. The frame version depends on the session's
  security: plain V1 sessions use V1 frames; sessions with a V1 SessionKey use
  **V3 frames with an HMAC-SHA256 prefix** (seen in s7commplus#136); the session
  setup write is always a V2 frame. The model must keep the two apart.
- **Versions.** V1: no TLS, optionally the legacy SessionKey (S7-1200 FW V4.2,
  S7-1500 FW V2.6–2.9). V2: TLS plus IntegrityId tracking; the client refuses V2
  without TLS. V3: HMAC-protected frames.
- **Headers.** A request is opcode `0x31`, a reserved word, the function code, a
  reserved word, a sequence number, the session id and transport flags. A
  response mirrors it with opcode `0x32`. With integrity tracking, an IntegrityId
  (a VLQ) follows, and its position differs by key family (PLCSIM puts it after
  the body for set operations).
- **VLQ.** Unsigned and signed 32/64-bit variable-length integers, 7 bits per
  byte with a continuation bit; the signed form uses bit 6 of the first byte as
  the sign; the 64-bit form uses all 8 bits of a ninth byte. **The Python
  decoder accepts overlong encodings**: `80 00` decodes to 0 and `ff 7f` to −1,
  the same values as `00` and `7f`. VLQ decoding is therefore lenient, not
  canonical.
- **PValues.** Typed values: a flags byte, a datatype byte, then the value
  (fixed-width integers, floats, VLQ-encoded integers, WStrings, BLOBs, arrays
  and structs).
- **Object model.** A tagged tree: `A1` start of object (relation id, class id,
  class flags, attribute id), `A3` attribute, `A4` relation, `A2` end of object,
  plus tag descriptions, type info and variable-name lists in EXPLORE replies.
- **Integrity and security.** IntegrityId counters (separate for reads and
  writes), HMAC-SHA256 over V3 frames (fragments chained in two dialects:
  state-resume on real PLCs, feed-forward on PLCSIM), the V1 SessionKey handshake
  (AES-GCM/ECB, key derivation, a 180- or 216-byte blob), and password
  legitimation (legacy SHA-1 XOR, or AES-256-CBC with a TLS-derived key).

## Layer inventory

Each row is a candidate Lean module. "Python source" is the reference for
behaviour and test vectors, not code to translate.

| Layer | Python source | Encode / decode entry points | Proof target |
| --- | --- | --- | --- |
| TPKT / COTP | `transport.py` | connect, data TPDUs | Reuse s7-lean (open decision 1) |
| Frame and fragments | `codec.py` `encode_header`/`decode_header`, `connection.py` reassembly | frame, trailer, fragment split/join | round trip, exact length, fragment reassembly order and bound |
| VLQ | `vlq.py` (4 encoders, 4 decoders) | `encode_/decode_{uint,int}{32,64}_vlq` | round trip, encoded size, **lenient** canonical form (overlong prefixes) |
| Fixed-width scalars, floats, WString | `codec.py` | `encode_/decode_uint8…float64`, `encode_/decode_wstring` | round trip; floats through bits |
| PValue | `codec.py` | `encode_typed_value`, `encode_pvalue_*`, `decode_pvalue_to_bytes`, `skip_typed_value` | round trip per datatype, extent of `skip_typed_value` |
| Request/response headers | `codec.py` | `encode_request_header`, `decode_response_header` | round trip, reserved-field leniency |
| Object tree | `codec.py`, `object_model.py` | `parse_create_object_*`, EXPLORE builders | balanced start/end, attribute extent, canonical form |
| IntegrityId | `connection.py` | `_strip_response_integrity_id`, `_response_payload` | position by key family as a parameter, counter monotonicity |
| HMAC framing | `connection.py`, `_fragment_hmac.py` | V3 frame build/verify, fragment chaining | composition with a black-box HMAC (open decision 3) |
| SessionKey | `v1_session_key/` | `authenticate_*`, blob metadata, key derivation | blob layout only; crypto per open decision 3 |
| Legitimation | `legitimation.py`, `v1_session_key/legitimation.py` | legacy and new | message layout only |
| Data access | `client.py` | GetMultiVariables, SetMultiVariables builders/parsers | item correlation and per-item errors (cf. s7commplus#129, #130) |
| Browse and typeinfo | `typeinfo.py`, `tag_browser.py`, `catalog.py` | EXPLORE parsing, symbol tree | extent and tree well-formedness |
| Subscriptions and alarms | `subscription.py`, `alarm.py` | CreateObject subscription, notifications | encoding round trip, notification extent |
| Session state machine | `connection.py` | InitSSL → CreateObject → SetupSession → activation → legitimation | legal transitions, as s7-lean's `Lifecycle` |

## Phase 0: skeleton and classification

1. Lake project on the s7-lean toolchain (Lean 4.33.1), with the same required
   checks: build, tests, an axiom audit that resolves every theorem cited in the
   docs, and Linux/macOS CI (Windows informational, as in s7-lean).
2. Classify every decoder in the inventory as **strict**, **lenient** or
   **lossy** before proving anything about it, as the s7-lean canonical-decoding
   plan did. Known so far: VLQ is lenient (overlong encodings); request and
   response headers are lenient (reserved words); `decode_pvalue_to_bytes` is
   lossy by design (it returns raw bytes regardless of type).
3. Collect fixtures: frames and replies from real hardware already in the
   s7commplus issues (the CPU 1214C V4.2 session in #136, the four S7-1500
   GetMultiVariables replies in #129, the EXPLORE captures behind #135/#137), with
   CPU, firmware and source recorded for each.

## Phase 1: pilot — VLQ and frames

VLQ and the frame header are small, self-contained and used everywhere. The
pilot measures effort per codec and fixes the proof style.

- `Vlq.encode/decode` for the four widths, with round trip, size bounds
  (1–5 bytes for 32-bit, 1–9 for 64-bit) and a lenient canonical theorem:
  decoding accepts exactly the minimal encoding plus overlong zero-group
  prefixes (or the minimality check of open decision 4).
- Frame header and trailer encode/decode, with round trip and exact length.
- Known-answer tests against the Python encoders for every boundary value.

## Phase 2: values and the object tree

- Scalars, floats, WString, BLOB, PValue with flags and datatype, arrays.
- The object tree as an inductive type with an encoder and a decoder; proofs that
  decoded trees are balanced, that every attribute's extent is exact, and a
  canonical-form theorem.
- `skip_typed_value` extent: it consumes exactly the value `decode` would read.

## Phase 3: messages

- Request and response headers, IntegrityId placement as an explicit parameter
  (`IntegrityLayout` per key family), CreateObject / SetupSession / GetMultiVariables
  / SetMultiVariables / EXPLORE / DeleteObject builders and parsers.
- Per-item result correlation for multi-reads and multi-writes, including the
  partial-failure replies of s7commplus#129 and the duplicate missing-DB answer of
  #130.

## Phase 4: plain V1 against the emulator

The Python `S7CommPlusServer` serves three session paths: plain V1, V1 with a
SessionKey (V3/HMAC frames), and V2 over TLS. The first live milestone is the
only one that needs no crypto: **plain V1**.

- Connect, CreateObject, SetupSession, read, write and browse against
  `python -m s7commplus.server`, driven from a Python harness as s7-lean does with
  python-snap7.
- A session state machine with proved legal transitions.
- A differential fuzzer: mutate valid replies and compare the Lean decoders with
  the Python ones (accept-equal, both-reject, one-rejects, accept-different).

## Phase 5: integrity and security

Depends on open decision 3.

- HMAC-SHA256 framing for V3 frames and both fragment-chaining dialects, proved
  correct *relative to* an HMAC function; the HMAC itself is checked with
  known-answer vectors.
- IntegrityId counters.
- The V1 SessionKey blob layout and handshake sequence; the cipher steps behind
  the same black-box boundary.
- Live milestone: V1 with a SessionKey against the emulator's `session_key`
  mode.

## Phase 6: TLS (V2)

TLS needs a native library; Lean core has none. Only if open decision 3 chooses
FFI. Otherwise V2 stays out of scope and the plan says so. *Result: out of scope; see
"Phase 6 result" above.*

## Phase 7: the V1 SessionKey handshake (plan, 2026-10-29)

Requested after phase 5d. This is the handshake that V1 S7-1200 (FW < V4.5) and
S7-1500 (FW 2.6–2.9) controllers need before they accept data requests without TLS.
The reference is s7commplus `v1_session_key/` (MIT), a port of
[bonk-dev/HarpoS7](https://github.com/bonk-dev/HarpoS7) (MIT, attribution required).
s7commplus has reduced HarpoS7's transpiled monoliths to a compact runtime of about 750
lines; that runtime, not the monoliths, is what this phase ports.

### What the handshake does

1. CreateObject's reply carries the public-key fingerprint (`01:BD426B091F08731A`), a
   20-byte challenge and the ServerSessionVersion. Already decoded in phase 4.
2. The client draws key1 and key2 (24 bytes each), an IV (16 bytes) and two 20-byte
   values for the seed, and builds the 180-byte SecurityKeyEncryptedKey blob (216
   bytes for PLCSIM, family 03). The session key is
   `HMAC-SHA256(key2, fingerprint(challenge) ‖ challenge[2:18])[:24]`.
3. SetupSession, in a V2 frame, writes the SecurityKey struct (address 1830: key ids,
   key flags, the blob) next to the ServerSessionVersion echo (address 306). Only an
   accepted reply installs the session key.
4. From then on every frame is V3 with an HMAC-SHA256 tag (phase 5), and requests carry
   IntegrityIds (phase 5c). The client activates the session (SetVariable, address
   323) and legitimates (GetVarSubstreamed of a new challenge at address 303, then
   SetVarSubstreamed of a 248-byte answer at address 1846), with an empty password
   too.
5. Every 25 minutes the client renews the key: a fresh address-303 challenge, a new
   SecurityKey write, and the new key installed only after the reply verifies under
   the old one.

### The cryptography involved

| Piece | s7commplus module | Size | Evidence |
| --- | --- | --- | --- |
| Key id: `SHA-256(key[:24] ‖ "DERIVE")[:8]` | `utils.py` | small | SHA-256 from phase 5d |
| KDFs: session key, challenge key, seed key and IV | `key_derivation.py` | 127 lines | SHA-256 and HMAC from phase 5d |
| Challenge fingerprint: 13-round SPN on AES's inverse S-box | `real_plc/fingerprint.py` | 129 lines | KATs |
| PRESENT-80 variant (seed and blob keys) | `real_plc/present.py` | 96 lines | KATs |
| 160-bit prime-order curve, x-only Montgomery ladder | `real_plc/curve.py` | 77 lines | KATs |
| GF(2¹²⁸) multiply for the blob checksum | `real_plc/checksum.py` | 28 lines | KATs |
| Seed, blob keys, blob assembly with AES-128-ECB blocks | `real_plc/seed.py`, `authenticator.py`, `blob_metadata.py` | 420 lines | KATs |
| AES-128, AES-GCM with a 24-bit counter, GHASH | `aes_ecb.py`, `aes_gcm.py`, `ghash.py` | 254 lines | FIPS-197 and Python KATs |
| Legitimation answer (the "DEADBEEF" blob) | `legitimation.py` | 203 lines | KATs |
| Public-key table, fingerprint parsing | `keys.py` | 208 lines | data from HarpoS7 |

AES is needed by the blob (its ECB blocks) and by the legitimation answer (GCM), not
only by passwords.

### What can be checked, and against what

- **The emulator cannot check the blob.** It holds a configured session key and
  validates only the SecurityKey struct: its layout, the public key id and the key
  flags (`_is_valid_session_key_setup`). Nobody but the controller has the private
  key that decrypts the blob. s7commplus's own live tests therefore patch the
  authenticator to return a fixed blob and the emulator's key. A live run against the
  emulator checks the wire format, the key-installation order and the V3 session
  after it; it says nothing about the blob's cryptography.
- **The blob's cryptography is checked by known-answer tests** against s7commplus with
  all randomness injected (key1, key2, IV, and the seed's two 20-byte draws, which
  s7commplus takes from `os.urandom`; the vector generator patches it). The session key
  depends only on key2 and the challenge, so it has exact KATs with no patching.
- **Real-PLC evidence.** The s7commplus#44 capture (S7-1215C FW V4.2, in s7commplus's tests)
  shows an accepted SetupSession, but the client randomness was not recorded, so the
  blob cannot be regenerated; its layout, key ids and echoed values can be checked.
  A capture whose client randomness is recorded would give the first end-to-end KAT
  against a controller.
- **Proofs** stay where they have been: wire round trips and canonical decoding for
  the SecurityKey struct, the activation and the legitimation messages, and the
  session state machine. The ciphers get KATs, not proofs of equality with their
  specifications; a GF(2¹²⁸) or ladder algebra proof is possible later but not
  planned.

### Sub-phases (one PR each)

- **7a. Wire layer and a live V3 session against the emulator.** Encoders and
  decoders for the SecurityKey struct (addresses 1801–1805, 1826–1828), the
  activation write, the address-303 read and the address-1846 write, with round
  trips and canonical theorems; the s7commplus#44 SetupSession request decoded and
  re-encoded byte for byte. Session phases extended with `keyed`, `activated`,
  `legitimated`. Theorems: the session key is installed only by an accepted setup
  reply; after it, every request goes out in a V3 frame sealed with that key and
  with the next IntegrityId of its counter; a reply is accepted only if it opens
  under that key. Live: the emulator with `session_key` and
  `public_key_fingerprint`, the Lean client given the same key and a fixed blob
  through an explicit test-only entry point (as s7commplus's tests do), then
  activation, legitimation with a placeholder answer, reads, writes and browsing,
  including state-resume fragmented replies with `max_response_pdu`. The report must
  say that this run does not exercise the blob's cryptography.
- **7b. Key ids and KDFs.** Key id, session key, challenge key, seed key and IV, and
  the challenge fingerprint SPN, with KATs from s7commplus. Afterwards the session key
  of the live run can come from a real key2 and the emulator's challenge, not a
  pre-shared constant: configure the emulator with the key the KAT gives.
- **7c. Blob for families 00 and 01.** PRESENT-80 variant, the curve and ladder, the
  checksum multiply, the seed and the 180-byte blob, with AES-128 (FIPS-197 vectors)
  for its ECB blocks. KATs: whole blobs from s7commplus with injected randomness. Lean
  draws randomness with `IO.getRandomBytes`; the blob builder itself is a pure
  function of the drawn bytes.
- **7d. Legitimation.** AES-GCM with a 24-bit counter, GHASH, and the 248-byte answer,
  with KATs. Optional password support, with the same KATs.
- **7e. Renewal.** The 25-minute renewal, with a theorem that the new key is installed
  only after the renewal reply verifies under the old key, and that a failed renewal
  closes the session.
- **7f (optional). PLCSIM, family 03.** The 216-byte blob and its legitimation.

### Licensing and provenance

Porting this brings HarpoS7-derived algorithms and its public-key table into the
repository. Each ported module names its s7commplus source file and HarpoS7, the
repository adds HarpoS7's MIT notice as `LICENSE-HarpoS7`, and the README says which
modules derive from it. Constants are copied from the s7commplus runtime, whose tests
check them against HarpoS7's tables; nothing is taken from HarpoS7's transpiled
monoliths or from `thomas-v2/S7CommPlusDriver` (LGPL).

### Decisions for the owner

- **Port the compact s7commplus runtime with HarpoS7 attribution?** The alternative,
  re-deriving from HarpoS7's C#, is much larger and would need the same notice.
  *Recommended: port.*
- **Families.** 00 and 01 (real controllers) first, PLCSIM (03) only if wanted.
- **Test-only key injection for the live run (7a).** It mirrors s7commplus's tests;
  without it no live V3 session against the emulator is possible before 7b, and the
  blob is never checkable against the emulator at all.
- **Public-key table.** Ship HarpoS7's keys as data with the notice, or require the
  caller to supply the public key.
- **A capture with recorded client randomness** from an S7-1200 FW V4.2, if one can be
  made, for an end-to-end KAT.

## Phase 8: canonical decoding for the remaining decoders (plan, 2026-11-11)

The repository's rule is now that a decoder comes with its round-trip theorem and its
canonical-form theorem (or proved leniency) in the same PR (`CLAUDE.md`). Most decoders
predate that rule: they have round trips, which say the decoder accepts what the encoder
writes, but nothing says what else they accept. Phase 8 closes that gap, as s7-lean's
[canonical-decoding plan](https://github.com/gijzelaerr/s7-lean/blob/main/docs/plans/canonical-decoding.md)
did for classic S7. It needs no hardware and changes no decoder unless a proof finds
something wrong (see "Findings" below).

### Classification

Each decoder is classified before anything is proved: **strict** (an accepted input is
exactly the encoding of its result), **lenient** (accepted inputs differ from the
encoding only in a named freedom), or **lossy** (the result drops information, so the
theorem characterises the input instead of re-encoding it).

| Decoder | Round trip | Canonical | Class and freedom | Sub-phase |
| --- | --- | --- | --- | --- |
| `Vlq.decodeUInt32`, `Vlq.decodeInt32` | yes | yes | lenient: leading `0x80` groups (unsigned) or sign groups (signed) | done |
| `decodeFrame`, `decodeFragments`, `readFragment`, `decodeRequestHeader`, `decodeResponseHeader`, `decodeIntegrityEnvelope`, `openV3`, `openFragments`, `Keyed.openReply` | yes | yes | strict, apart from the two reserved header words | done |
| `Vlq.decodeUInt64` | yes | yes (8a) | lenient: leading `0x80` groups, and a nine-byte form for every value. After eight continuation groups the ninth byte counts all 8 bits, so any value below 2⁶⁴ is also eight groups carrying its top 56 bits followed by its low byte. `encodeUInt64` uses that form only from 2⁵⁶ up; below that, both forms are accepted (e.g. `80 80 80 80 80 80 80 80 05` decodes to 5) | done |
| `Vlq.decodeInt64` | yes | yes (8a) | lenient: sign-group padding, plus the nine-byte form with width 2⁶⁴ | done |
| `decodeBytes`, `decodePValue`, `decodePValueBody` | yes | yes (8b) | strict flags byte (must be 0); `real` and `lreal` are kept as raw bits, so no float loss. Lenient only through the VLQ fields: `udint`, `aid`, `dint`, `ulint`, `lint`, `timespan`, the BLOB root and the BLOB/WSTRING lengths | done |
| `decodeValue`, `decodeArray`, `decodeSlot`, `decodeItem`, `decodeItems`, `decodeTree` | yes | yes (8c) | lenient through PValue and VLQ only; the stack adds none (`Closes`), and the fuel bound only rejects | done |
| `decodeSecurityKey` | yes | yes (8d) | lenient through the tree codec only: struct 1800 and exactly the members of `SecurityKey.items` | done |
| `decodeCreateObjectReply` | no | characterised (8d) | lossy: keeps the first object id and three attributes, ignores the bytes after the tree | done |
| `decodeLegitimationChallenge` | no | characterised (8d) | lossy: an optional zero marker, a BLOB root that is discarded, a BLOB flags byte that is not checked, and ignored trailing bytes. Rejects a non-zero return value. Fixed in 8d (see below) | done |
| `decodeVlqList` | yes | yes (8d) | lenient through VLQ | done |
| `decodeItemAddress`, `decodeAddresses` | yes | yes (8e) | lenient through VLQ; the LID count must equal the LIDs plus one | done |
| `decodeObjectQualifier` | yes | yes (8e) | strict prefix; the fixed form is strict, the VLQ form has VLQ freedom and a zero terminator | done |
| `decodeReadRequest`, `decodeReadRequestBody`, `decodeReadReply`, `decodeValueList`, `decodeErrorList` | yes | yes (8e) | through the above; the list terminators (item 0) may be padded | done |
| `decodeLeadingIntegrityId`, `decodeTrailingIntegrityId` | yes | yes (8e) | lenient through VLQ; the trailing form requires exactly `tail` zero bytes | done |
| `decodeWriteRequest`, `decodeWriteRequestBody`, `decodeNumberedValues`, `decodeWriteReply` | yes | yes (8f) | through the above; values numbered from 1 in any VLQ form, a strict `00` terminator, a zero fill | done |
| `parseFingerprint` | no | characterised (8d) | lossy and not a wire decoder: it parses a string and upper-cases the key id | done |
| `Client.decodeName` | no | no | lossy display helper for browse results (`Char.ofNat` maps invalid code points). Out of scope | — |
| `findFingerprint`, `findChallenge`, `attributeBytes` | — | — | projections over a decoded tree, not decoders. Out of scope | — |

`drawBlob` and `drawLegitimationAnswer`, the two `partial def`s in `Client.lean`, are
retry loops over random draws, not decoders. They stay out of scope.

### Statement forms

- **Field decoders** (VLQ, PValue, tree, item addresses, qualifiers) take the cursor
  form of `decodeRequestHeader_canonical`: `next.data = cursor.data`, a bound on
  `next.offset`, and `cursor.data.extract cursor.offset next.offset` equal to an
  encoding of the result. That way they compose inside larger messages.
- **Whole-payload decoders** (the CreateObject reply, the read and write replies, the
  legitimation challenge) take the buffer form of `decodeFrame_canonical`: an accepted
  payload equals an encoding of the result.
- **Leniency is stated once, in 8a.** The freedom of each VLQ kind is captured by an
  encoder that takes the number of groups. The signed one exists already:
  `decodeInt32_canonical` says the accepted bytes are `encodeSignedGroups count value`.
  8a adds the unsigned counterpart and the nine-byte 64-bit forms. The compound
  theorems then say that the input "is the encoding with these group counts", and
  don't restate the freedom.

### Sub-phases (one PR each)

- **8a. 64-bit VLQ and the padded encoders.** Canonical theorems for `decodeUInt64` and
  `decodeInt64`, including the nine-byte form; a group-count encoder for each VLQ kind
  (reusing `encodeSignedGroups` for the signed ones), each with the theorem that the
  minimal encoding is one of its cases; `decodeUInt32_canonical` restated through the
  unsigned one. Check what `s7commplus`'s VLQ
  decoder does with the nine-byte form of a small value, and add that case to
  `integration/fuzz.py` if it doesn't produce it today.
- **8b. PValues**, including `decodeBytes` and the BLOB and WSTRING lengths.
- **8c. Object trees.** The largest step. `decodeItems` is fuel-bounded over a stack
  of open frames, so the proof needs an invariant over the items decoded so far and the
  stack, by induction on the fuel, in the style of s7-lean's phase 9 loop invariant.
  The theorem: an accepted tree is the padded encoding of its item sequence, and that
  sequence is well nested.
- **8d. Session payloads**, the first bytes a controller controls in a SessionKey
  session: `decodeSecurityKey`, `decodeCreateObjectReply` and
  `decodeLegitimationChallenge`. The last two get an encoder first (as s7-lean's
  phase 7 added one for USER_DATA responses), then a round trip and the canonical or
  lossy theorem; the CPU 1214C fixtures must re-encode byte for byte through the new
  encoders. `parseFingerprint` gets its characterisation. Known finding:
  `decodeLegitimationChallenge` peeks at the optional zero byte with `payload.get!`,
  the panicking indexing the conventions forbid. A payload that ends right after the
  return value panics and reads a default 0. Replace it with a bounded cursor read
  first, as its own commit.
- **8e. GetMultiVariables and IntegrityIds**: item addresses, both qualifier forms, the
  read request and reply, and the leading and trailing IntegrityId decoders.
- **8f. SetMultiVariables**: numbered values, the write request and reply.

8a is first because every later theorem uses its padded encoders; 8b and 8c come before
the messages built from them. 8d goes before 8e and 8f because it covers controller
input that precedes any data request.

### Findings and checks

- If a proof shows that a decoder accepts input it shouldn't, the fix goes in a
  separate commit in the same PR. The PR states the input, the old and new behaviour,
  and what `s7commplus` does with that input, and adds it to `integration/fuzz.py`
  (accept-different must stay 0).
- Every PR runs the required checks in `CLAUDE.md`, including the axiom audit.
- New theorem names go into `README.md` only in the PR that proves them: the axiom
  audit fails on a cited theorem that doesn't exist.
- Phase 8 is done when every decoder in the table above has a canonical-form, proved
  leniency or lossy characterisation theorem, or an explicit out-of-scope line.

### Decisions for the owner

- **VLQ strictness (open decision 4).** *Recommended: keep `s7commplus`'s leniency and
  prove it, as the 32-bit theorems already do.* Strict decoding would make every
  canonical theorem a plain equality, but it would change all VLQ decoders, diverge
  from the Python reference, and might reject something a controller sends; no capture
  shows a controller sending, or refusing, a padded VLQ.
- **Proof standard (open decision 2).** `CLAUDE.md` already requires the canonical
  theorem in the same PR for new decoders. *Recommended: record decision 2 as yes, and
  treat phase 8 as clearing the backlog.*
- **Phase 8 or something else next.** The alternatives are 7f (PLCSIM's family 03) and
  a first release (open decision 5). Phase 8 is recommended first: it is the only one
  that strengthens what the project claims to prove, and it needs neither hardware nor
  new cryptography.

## Phase 9: the client's inline parses and the response IntegrityId (plan, 2026-11-11)

Phase 8 covered the named `decode*` functions. The client still reads controller bytes
in code outside them, and some of that code drops bytes or skips a check:

| Where | What it reads | What it ignores |
| --- | --- | --- |
| `Client.exchange` | `decodeResponseHeader`, then `message.extract 10 message.size` | nothing; but the split is not a named function |
| `Client.checkSetupReply` | the SetupSession return value | the rest of the reply |
| `legitimationRefused` | the first value, as a signed return value | the rest |
| `setVariableAccepted` | the header function, a leading IntegrityId, the return value's low 16 bits | the id's value and the rest |
| `Client.listDataBlocks` (`trees`) | the EXPLORE return value, then trees while the next byte is `A1` | whatever follows the last tree |
| `Client.readDb` | `decodeReadReply` of the payload | the bytes after the error list, in keyed sessions the trailing IntegrityId |
| `Client.writeDb` | a leading IntegrityId (keyed), then `decodeWriteReply` | the id's value, the bytes after the error list |

### The response IntegrityId is a peer fact the client gets wrong for an S7-1200

`ResponseIntegrity` names the three positions, but the client uses none of them: keyed
reads pass the whole payload to `decodeReadReply`, and keyed writes strip a leading
VLQ. The evidence:

- **The emulator** (s7commplus 0.3.0 `SessionKeyServer`, key family 01), probed
  2026-11-11 with the Python client: the SetMultiVariables reply payload is
  `02 00 00 00` (IntegrityId `02` first), and the GetMultiVariables reply is
  `00 01 0014 00 02 aabb 00 00 02` (return value, one value, both terminators, then a
  trailing IntegrityId `02` and no fill).
- **A CPU 1214C FW V4.2** (key family 01): the GetMultiVariables reply carries the id
  after the body and before four fill bytes (the `fixtures/` capture, s7commplus#136).
  The SetMultiVariables reply starts with the return value, and the id follows the
  body. That comes from s7commplus `_integrity_id_follows_body`, which pmpn8ez's
  hardware runs for s7commplus#136 exercised (58 tests passed on 2026-11-09).
- **s7commplus** never checks a response IntegrityId's value. For every V1
  SessionKey session it keeps GetMultiVariables and EXPLORE replies whole. It also
  keeps them whole for every PLCSIM reply and for S7-1200 CreateObject and
  SetMultiVariables replies. Otherwise it strips a leading VLQ. Its write check only
  looks for a negative first value, so it accepts both the emulator's and the
  1214C's layout.

So the emulator and a real 1214C, with the same key family, put the write reply's
IntegrityId in different places. The Lean client's leading strip works against the
emulator and would misread a real 1214C's write reply. The client cannot tell the two
apart from the session. This is the case `CLAUDE.md` describes, controller behaviour
as a named parameter with evidence, and the parameter has to be chosen per peer.

### Sub-phases

- **9a. Pure decoders for the inline parses, no behaviour change.** Factor each row of
  the table into a total, named function that the IO code calls, and prove what it
  accepts:
  - `splitResponse`, the response header and the payload;
  - `decodeReturnValue` for `checkSetupReply` and `legitimationRefused`;
  - `setVariableAccepted`;
  - `decodeExploreReply`: the return value, then trees while the next byte is `A1`.

  The theorems are built from the phase 8 lemmas. Lossy ones say what is ignored.
  `Client.lean`'s IO code is not proved; the functions it calls are.
- **9b. Response IntegrityId profiles (waits for the owner).** Replace the hard-coded
  read and write handling with a named `ResponseIntegrity` per function, chosen by a
  peer profile:
  - the emulator: reads trailing with no fill, writes leading;
  - an S7-1200 FW V4.2: reads trailing with four fill bytes, writes after the body;
  - an S7-1500 FW 2.9 and PLCSIM, from s7commplus's rules.

  The decoders would check the id's shape (`decodeTrailingIntegrityId`), not its value,
  as s7commplus does. That changes what the client accepts, so it is its own commit
  with fixture tests and the emulator run.

### Decisions for the owner

- **How the client picks the peer profile (9b).** A command-line option, a default per
  key family with an emulator override, or s7commplus's approach of tolerating both
  layouts with a weaker write check. *Decided 2026-11-11: a default per key family that
  follows s7commplus's hardware rules, and an explicit emulator profile
  (`--emulator`) for `integration/run.py`.*
- **Checking the id's value.** In a keyed session, the HMAC and the sequence number
  already bind a reply to its request, so checking the value adds little. No capture
  shows how the value relates to the request's. *Recommended: check the shape only.*
  *Superseded 2026-12-12: the captures of 2026-12-06 show the rule (the request's id
  plus the sequence number), and the client checks the value where they fix it (see
  "Reply IntegrityId values").*

## Evidence and hardware boundaries

These are controller facts, not theorems. Each is a named parameter in the Lean
model, with the evidence that fixes its value:

- whether a key family needs the address-323 session activation, and what breaks
  if it is sent (s7commplus#104, #136);
- the IntegrityId position per key family and function code;
- the legitimation mode per family and firmware;
- the multi-item cap per request (50 on an S7-1200) and the request-size limit
  (`BatchLimits`);
- frame and fragment sizes per firmware.

A capture qualifies only the conversation it shows, as in s7-lean's H1 gate.

## Provenance and licensing

- This repository is MIT, like s7-lean and s7commplus.
- `thomas-v2/S7CommPlusDriver` is LGPL-3.0. Do not translate its code. Constants
  and ids may be used with a citation (file and line), as the s7commplus pull
  request template requires.
- The V1 SessionKey algorithm in s7commplus is a port of
  [bonk-dev/HarpoS7](https://github.com/bonk-dev/HarpoS7) (MIT), itself a
  clean-room re-implementation. If any of it is ported here, its licence notice
  and attribution must come with it.
- Siemens, S7, SIMATIC and TIA Portal are trademarks of Siemens AG. This project
  is not affiliated with Siemens.

## Open decisions for the owner

1. **Depend on s7-lean?** *Decided: yes, pinned to s7-lean `v0.4.0` (2026-11-30; `v0.3.0` from 2026-11-11).* A Lake
   dependency reuses `Binary`/`Cursor`, TPKT, COTP and the reverse-read and
   `ByteArray.extract` lemmas from the canonical-decoding work, and ties this repo
   to s7-lean's toolchain. Those lemmas landed after s7-lean 0.2.0, so phase 0
   pins s7-lean `main` at `69dbcb8`; the pin moves to the 0.3.0 tag once that is
   released. The alternative is copying the few modules needed.
2. **Proof standard.** Require a canonical-form theorem (or proved leniency) for
   every decoder in the same PR that adds it, as s7-lean's plan now asks? That
   keeps the proofs current but slows the first live milestone.
3. **Crypto and TLS.** *Decided 2026-10-29: plain V1 first; then option (a) for
   SHA-256 and HMAC-SHA256 (phase 5d). TLS stays out of scope; the SessionKey handshake,
   with AES, is planned as phase 7.* *Revised 2026-11-29: TLS by option (b), OpenSSL
   behind a C shim in the optional `tls/` package (phase 6 result).* *Revised 2026-11-30: TLS by
   [tls13-lean](https://github.com/pb64-lean/tls13-lean), a pure-Lean TLS 1.3 client over
   HACL*, which replaces the OpenSSL shim (#39) and ran on two real S7-1500s.* Lean core has no SHA,
   HMAC, AES or TLS. Options for later:
   (a) pure-Lean implementations, checked only against known-answer vectors from
   the Python code; (b) FFI to a C library (OpenSSL or mbedTLS), which gives TLS
   too but adds a native dependency; (c) stop at plain V1 and keep crypto out of
   scope for now. Phases 5 and 6 depend on this.
4. **VLQ strictness.** Keep the Python decoder's leniency (overlong encodings
   accepted, proved as such), or decode strictly and record the difference as a
   divergence? Strict decoding could reject something a PLC sends; there is no
   capture showing either way.
5. **Scope of the first release.** *Decided 2026-11-30: everything on `main`, released as
   0.1.0: the codecs, the plain V1 and SessionKey clients, and the optional TLS package.*
   The alternatives were codecs only (phases 1–3), or codecs plus the plain V1 client
   (phase 4). See [the 0.1.0 notes](../releases/0.1.0.md). Version 0.2.0 (everything
   on `main` up to #55, released 2026-12-09) is described in [its notes](../releases/0.2.0.md).
   Version 0.3.0 (up to #131, released 2026-12-23) is described in [its notes](../releases/0.3.0.md).
