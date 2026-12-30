# Plan: full coverage of S7CommPlus

Status (2026-12-15): the owner decided all five questions below. Phase 1 is done (#80:
the axiom audit's codec coverage check and [COVERAGE.md](../COVERAGE.md)). Phase 2 has
started (#80: the identification replies, `decodeName` and five other codecs; #81: the
batch loops in a pure trace, `MultiAssurance`). Phase 3 has started (#73: the conformance
corpus; #82: read and write replies in the differential fuzzer and the corpus).

## What 100% means

Decision 1 accepts this definition. Coverage is complete when all four hold:

1. **Surface.** Every message, structure and exchange that the Python client (the
   reference, and a superset of the ports) sends or parses has a Lean model, or is out of
   scope by decision 2.
2. **Proof.** Every Lean decoder has a round-trip theorem plus a canonical-form,
   proved-leniency or lossy characterisation; every encoder the client uses is byte-equal
   to Python on the corpus; every state machine has its safety theorems. Nothing depends
   on `sorry`, and the axiom audit allows only `propext`, `Classical.choice` and
   `Quot.sound`.
3. **Implementation.** The Lean client's IO is proved to send exactly the planned request
   sequence through the proved state machines (s7-lean's `IOPlan` pattern). Every other
   implementation (s7commplus-python and the C, Go, Rust and Java ports) runs the
   Lean-generated conformance corpus and the differential fuzzer for every decoder kind in
   CI.
4. **Named trust boundaries.** What is not proved is listed by name with its evidence:
   controller facts (captures), crypto primitives' equality to their standards (known-answer
   vectors) and the TCP and TLS libraries.

Hardware gates (H2 to H4 in [COMPLETENESS.md](../COMPLETENESS.md)) are evidence, not
proof, and stay outside this definition.

## Gaps: proofs missing in existing modules

| Gap | What to prove | Size |
| --- | --- | --- |
| `decodeVariableReply`, `decodeClockReply`, `decodeName` | Canonical forms and which input picks which reading | done (#80) |
| `Multi` batch loops | They send exactly the planned requests and map replies back one per item | done (#81) |
| Tags by name (`TagTree`) | Finding a tag by its name gives the tag of the program's list with that name; distinct tags get distinct names | done (`findTag_eq`, `resolveTag_only`, `programTags_nodup`) |
| AES-128, AES-256-CBC, PRESENT-80 | Decrypt after encrypt is the identity; CBC and PKCS#7 padding inverse; AES equals FIPS 197's (`Fips197Assurance`); PRESENT-80 equals its published definition but for three key-schedule constants (`Present80Assurance`) | Done |
| SHA-1, SHA-256, HMAC | HMAC equals the RFC 2104 definition; SHA-1 and SHA-256 equal FIPS 180-4's (`Fips180Assurance`) | Done |
| Blob assembly | The 180-byte blob is the documented layout of its parts; header fields round-trip | 1 PR |
| SystemEvent between fragments | Reassembly skips a SystemEvent anywhere in a fragment run | 1 PR |
| Curve ladder, P-256, GF(2^128) checksum | The ladder and P-256's double-and-add give scalar multiples under the affine group law, proved associative (`CurveAssurance`, `P256Assurance`); the checksum is GF multiplication (`Gf2Assurance`) | Done |

Decision 3: structural properties only. Equality to the published definition has since been
proved for SHA-1, SHA-256, AES, PRESENT-80, the GF(2¹²⁸) checksums and both curves, beyond what
the decision asks (`Fips180Assurance`, `Fips197Assurance`, `Present80Assurance`, `Gf2Assurance`,
`CurveAssurance`, `P256Assurance`). `native_decide` and
`bv_decide` stay out: they add `Lean.ofReduceBool`, which the audit refuses.

## Gaps: protocol surface not modelled

Decision 2: model everything the ports ship. Out of scope: a Lean server or emulator,
and block upload and download (not implemented in Python either).

| Python operation | Lean today | What it takes | Size |
| --- | --- | --- | --- |
| `write_tag`, `write_value` typed forms | Done for `write_tags`: `writeForm`, `typedValue_spec`, `PlcSession.writeTags`, fuzz kind `tagwrite`. `read_value` and `write_value` of one tag: `TagValues`, fuzz kinds `tagvalue`, `tagvaluewrite`, `tagvalueint` ; structs and arrays: `TagStructures`, fuzz kinds `assemble` and `split`; `read_values` and `write_values` by name: `NamedValues` (`Client.readValues`, `Client.writeValues`, CLI `read-values`, `copy-value`) | | done |
| `protection_level`, session info getters, `device_info` | Done: `Client.serverSessionRoles`, `sessionOmsVersion`, `deviceInfo` (device table generated from s7commplus), fuzz kinds `sessioninfo`, `createobj`. The TLS client keeps the reply too | | done |
| `read_area`, `write_area` | Done: `ItemAddress.area`, `PlcSession.readArea`/`writeArea`; DB and area request payloads fuzzed byte for byte | | done |
| `set_plc_time`, `set_plc_operating_state`, `request_operating_state` | Done: `operatingStatePayload`, `clockWritePayload`, `PlcSession.setOperatingState`/`setClock`, CLI behind `--allow-control`, fuzz kinds `opstate`, `clockset` | | done |
| Subscriptions as client operations, `resubscribe` | Done in the plain and SessionKey client: `Client.subscribe`, `receiveNotification` (routing by `SubscriptionRegistry`, credit updates), `unsubscribe`; frame sorting `sortIncoming` (fuzz kind `incoming`); CLI `subscribe`; `Client.subscribeAll` splits a large one (`SubscriptionGroups`, fuzz kind `subgroups`); `Client.resubscribe` (CLI `subscribe-reconnect`). Over TLS too: the TLS client runs the same operations (`SessionWireAssurance` in the TLS package) | See TLA+ | done |
| Alarm subscriptions, `read_alarms`, alarm texts | Done in the plain and SessionKey client: `encodeAlarmSubscription`, `alarmExplorePayload` (fuzz kinds `alarmsub`, `alarmexplore`), `alarmRecords` (fuzz and corpus kind `alarmrecords`), `Client.subscribeAlarms`, `receiveAlarmNotification`, `unsubscribeAlarms`, `readAlarms`; CLI `alarms`, `subscribe-alarms`; the values in the texts: `AlarmText`, fuzz kind `alarmtext`. s7commplus cannot acknowledge | | done |
| `get_comments`, `explore_xml`, IdentES, `program_objects` | Inflate, XML reader, preset streams, comment documents, block interfaces, comment resolution and the client's `comments` command done (`Inflate`, `Xml`, `Comments`, `BlockInterface`, `CommentResolution`, `ProgramComments`, `IdentEs`), `program_objects` (`ProgramObjects`, fuzz kind `programobjects`, CLI `program-objects`), `explore_xml` (`ExploreXml`, fuzz kind `explorexml`, CLI `explore-xml`) | zlib inflate with preset dictionaries in Lean (dictionaries loaded at runtime: LGPL), then LineComm and XML extraction | 3 PRs |
| `SymbolTree`, `block_properties` by name, `tag_browser`, `session_role` | Done: `tagsInside`, `symbolChildren`, `symbolLeaves`, `symbolCount` (fuzz kind `tagpaths`), `BlockLookup` (fuzz kind `findblock`, CLI `properties`), `ExploreTags` (fuzz kinds `identtags`, `areatags`, `blockreply`, `listedblocks`), `createObjectItems` (CLI `--session-role`) | | done |
| `get_station_name`, `get_network_parameters` | Done: `Network`, fuzz kinds `station` and `network`, CLI `station-name` and `network-parameters` | | done |
| `reconnect`, `auto_reconnect`, `refresh_caches_if_program_changed` | `Client.reconnect`, `Lifecycle.recover` and `Lifecycle.withAutoReconnect` (CLI `reconnect`, `--auto-reconnect`), tested against an emulator that resets the connection after every read. `refresh_caches_if_program_changed` and browsing some data blocks: `Browse` (`ProgramCatalog`, `BrowseAssurance.refreshCatalog_unchanged`, `BrowseAssurance.programTags_selected`), fuzz kinds `wantedblocks`, `typewalk` and `typeobject` | The concurrent lifecycle in TLA+ | done |
| PLCSIM key family 03 | Done: `Plcsim` (AES-GCM with a 24-bit counter, P-256, the 216-byte blob, the 284-byte legitimation, the echo rewrite of elements 315-318), fuzz kinds `gcm24`, `plcsimblob`, `plcsimlegit`, `plcsimecho`, the client's family-03 setup (no activation, no renewal), `integration/run.py` against a family-03 emulator | Hardware run on PLCSIM Advanced | done |
| Legacy S7-1500 FW V1.8 option | Done: it is s7commplus's default V1 SessionKey profile, which the client implements | The classic layout (`legacy_s7_1500=False`) is out of scope: no port ships it | done |
| EXPLORE elements A5 to AA, VLQ-element arrays, packed structs | None | Waits for a capture that contains them | blocked |

## Gaps: implementations

**The Lean client.** Write the client operations once over any monad, as s7-lean's
`IOPlan` and this repository's `Multi` do, and prove per public operation that the frames
sent are the pure encoders' output in order (through `Session.send_spec` and
`Session.sendKeyed_spec`), that every reply byte goes through a proved decoder and an
error stops the operation without a further send, and that a batch's results are
`readBatch_one_per_item`'s. Then the same for the `tls/` record framing. About 4 PRs.

Status: the request path is done ([ClientIO](../../LeanS7CommPlus/ClientIO.lean)): every
request goes through `Client.exchangeW`, which is proved to send the prepared frame once
and to return only what `Client.acceptReply` makes of the reply to that request's
sequence number. The single-request operations ([OperationsIO](../../LeanS7CommPlus/OperationsIO.lean))
and the SessionKey setup ([SessionKeyIO](../../LeanS7CommPlus/SessionKeyIO.lean)) are done too,
and so are the batch, tag and identification operations ([MultiIO](../../LeanS7CommPlus/MultiIO.lean)).
Key probing across connections is done ([ProbeIO](../../LeanS7CommPlus/ProbeIO.lean)).
Subscriptions, alarms and operating-state changes are done ([SubscriptionIO](../../LeanS7CommPlus/SubscriptionIO.lean)).
What the CLI's commands can change on the controller is done ([CliAssurance](../../LeanS7CommPlus/CliAssurance.lean)); the comments command is one proved EXPLORE.
The session inside TLS is done ([TlsSessionIO](../../LeanS7CommPlus/TlsSessionIO.lean)); the TLS package joins the certificate pin to tls13-lean's authentication proofs, and the session's messages to the engine ([tls/README.md](../../tls/README.md#what-is-proved)).

**Python and the ports.** Run `conformance.py check-python` in s7commplus-python's CI and
pin the ports to the merged corpus; fuzz every decoder kind (frames, fragments, headers
and requests are in the corpus but not the fuzzer); extend the corpus from decoders to
encoders (request bytes for every operation) and to session traces; add a corpus entry
for every operation phase 4 models.

## Lean and TLA+

Lean stays the main tool: almost everything proved is about bytes, which TLA+ cannot
state usefully, and the proved code is the client that runs on controllers. Decision 4
adds TLA+ specs in `tla/` of this repository for behaviour with concurrency
or time, checked by TLC in CI:

| Behaviour | Property |
| --- | --- |
| Async client request lock and reconnect | No reply reaches the wrong task; no request runs on a closed session; waiting tasks finish or fail |
| SessionKey renewal with requests in flight | No request is sealed with a key the PLC no longer accepts; counters never repeat across the switch |
| Subscriptions: credit ticks, sequence numbers, resubscribe | No notification is lost or duplicated unreported; resubscribe restores every active subscription once |
| Session lifecycle: connect, legitimate, renew, reconnect, close | Every path ends closed or ready; a failed legitimation never leaves a session legitimated |
| IntegrityId counters across a 16-bit sequence wrap | The reply id rule holds after the wrap |

Status: all five are in [tla/](../../tla/README.md) and checked by TLC in CI (the request
lock and reconnect in `AsyncClient`, renewal in `Renewal`, subscriptions in `Resubscribe`,
the lifecycle in `Lifecycle`, the wrap in `SequenceWrap`). `Renewal` and `Resubscribe` each
found an s7commplus bug (gijzelaerr/s7commplus-python#317). Credit ticks are not modelled:
s7commplus sends an update whenever the tick reaches the limit, a rule the Lean registry's
proofs already cover. Trace validation ties `Resubscribe` to s7commplus's registry (`tla/trace/resubscribe.py`, in CI) and found two more bugs (gijzelaerr/s7commplus-python#318); the other models' events are not observable from outside the clients and are not trace-validated.

A spec checks a design, not code: trace validation ties it to the implementations, with
s7commplus-python's tests logging their session events and TLC checking each log is a
behaviour of the spec.

## Phases

1. **Measure it.** Done (#80).
2. **Close proof gaps in existing modules** (about 7 PRs): the gap table above, curve and
   GF(2^128) last.
3. **Hold every implementation to the model** (about 4 PRs, across repositories).
4. **Model the missing surface** (about 12 PRs), in the order of the surface table.
5. **Prove the Lean client's IO** (about 4 PRs).
6. **TLA+ for concurrency and time** (about 3 PRs), in parallel with phases 4 and 5.
7. **Declare the boundary.** COMPLETENESS.md: every row proved, or a named trust boundary
   with its evidence. That is the 100% point.

## Decisions

1. **Definition of 100%.** The four parts above; hardware gates separate.
2. **Scope.** Everything the ports ship, including subscriptions and alarms as client
   operations, comments and XML with a Lean inflate, CPU control and the clock, PLCSIM
   family 03 and the V1.8 option. Out: a server and block upload and download.
3. **Crypto.** Structural proofs only; the three-axiom audit stays, without `bv_decide`.
4. **TLA+.** Yes, in `tla/` of this repository, TLC in CI, trace validation from
   s7commplus-python's tests.
5. **This plan in the repository.** Yes, this file.
