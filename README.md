# s7commplus-lean

[![CI](https://github.com/gijzelaerr/s7commplus-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/gijzelaerr/s7commplus-lean/actions/workflows/ci.yml)

An exploratory Lean 4 implementation of Siemens S7CommPlus, the protocol S7-1200 and
S7-1500 controllers use for optimized and symbolic access. Its codecs and session state
machines carry machine-checked properties (round trips, exact lengths, the exact set of
bytes each decoder accepts), and a client built on them reads, writes and browses real
controllers.

> [!WARNING]
> Experimental, unofficial and not a Siemens product. Do not connect this software to
> production equipment.

## Status

| Session kind | Emulator | Real controllers (runs of this client) |
| --- | --- | --- |
| Plain V1 | Reads, writes, browse, fragmented replies | None: every tested CPU needs a SessionKey or TLS |
| V1 SessionKey, key family 00 | Yes | CPU 1512SP F-1 PN FW V2.6.1 (browse, read, write, key renewal); CPU 1511-1 PN FW V2.9.9 without TLS; CPU 1512SP F-1 PN FW V1.8.4 (symbolic reads) |
| V1 SessionKey, key family 01 | Yes | CPU 1211C FW V4.5.2 configured as V4.2: browse, read, write, renewal, and password legitimation (right password accepted, wrong one refused); CPU 1215C FW V4.0: browse and symbolic reads |
| TLS 1.3 ([`tls/`](tls/README.md)) | Yes | CPU 1511-1 PN FW V2.9.9 and CPU 1512SP F-1 PN FW V3.0.3: browse, read, write, a wrong certificate pin refused. Legacy legitimation on a CPU 1512SP F-1 PN FW V4.1.6 configured as V3.0; the new exchange with a user name on a CPU 1211C FW V4.7 and a CPU 1512SP F-1 PN FW V4.1 |
| PLCSIM key family 03 | Emulator only: reads, writes, browse, password legitimation; renewal refused as s7commplus refuses it | None |

Not yet met by a controller: the new TLS legitimation exchange (AES-256-CBC, with a user
name), and batch limits measured on hardware.
[The completeness contract](docs/COMPLETENESS.md) lists every feature with what is
proved, tested and seen on hardware, and the gates still open.

### Client operations

Read and write data blocks at absolute offsets; read and write by access area and LID path
(which reaches the members of optimized data blocks) and by tag name; read and write many
items in as few requests as s7commplus's limits allow, with one result per item; list the
data blocks and the type information; read the CPU operating state, block properties, the
CPU identification (I&M0 to I&M3) and clock; legitimate with a password; renew the
SessionKey.

Out of scope for now (owner decisions, not unfinished work): process areas by name and a
Lean server.

## What is proved

Every theorem cited below, in [docs/PROOFS.md](docs/PROOFS.md) and in
[docs/COMPLETENESS.md](docs/COMPLETENESS.md) is checked by `lake exe
s7commplus-lean-axioms`, which also fails if any project theorem depends on an axiom
beyond `propext`, `Classical.choice` and `Quot.sound` (no `sorry`), or if a codec
appears in no theorem without being listed in [docs/COVERAGE.md](docs/COVERAGE.md).

| Area | Modules | Main theorems |
| --- | --- | --- |
| VLQ integers, 32 and 64 bits, signed and unsigned | `Vlq`, `VlqSigned`, `VlqAssurance` | Round trips (`Vlq.decodeUInt32_encodeUInt32`, `Vlq.decodeInt64_encodeInt64`), shortest encodings (`Vlq.decodeUInt32_minimal`), the exact accepted sets (`Vlq.decodeUInt32_eq_ok_iff`, `Vlq.decodeInt64_eq_ok_iff`) |
| Values and object trees | `PValue`, `Tree`, `TypeInfo` | `decodePValue_encode`, `decodePValue_canonical`, `decodeTree_encode`, `decodeTree_canonical`, `decodeVartypeList_canonical` |
| Frames, fragments, headers | `Frame`, `Fragments`, `Message` | `decodeFrame_canonical`, `decodeFragments_canonical`, `reassemble_bound`, `decodeRequestHeader_canonical` |
| Reads and writes | `Access`, `Write`, `Batch`, `Multi`, `MultiAssurance` | `decodeReadRequest_canonical`, `decodeWriteRequest_canonical`, `ReadReply.results_spec`, `planRequests_spec`, `readBatch_one_per_item`, `readBatchWith_recorded`, `writeEach_stops` |
| Notifications and subscriptions | `Notification`, `Alarm`, `AlarmText`, `Subscription` | `decodeNotification_canonical`, `decodeAlarmNotification_canonical`, `AlarmText.fill_token`, `Subscription.decodeReferenceList_canonical` |
| CPU state, block properties, identification, network parameters | `CpuState`, `BlockProperties`, `Identification`, `Network` | `cpuState_run_iff`, `Network.parametersOf_ok`, `kindOfTypeInfo_global_iff`, `decodeImRecord_canonical` |
| Texts, alarm classes, folders, CPU usage, snapshots, trace jobs | `TextLibrary`, `AlarmClasses`, `ProgramStructure`, `CpuUsage`, `Snapshot`, `Traces` | `TextLibrary.index_canonical`, `TextLibrary.textAt_canonical`, `Snapshot.mayLoad_ok`, `Traces.traceJob_decode` |
| Session state machines | `Session`, `KeyedSession` | `Session.send_spec`, `Session.receive_spec`, `Session.ready_only_after_setup`, `Session.sendKeyed_spec`, `Keyed.openReply_sound`, `Keyed.finishRenewal_spec` |
| V3 integrity and IntegrityIds | `Integrity`, `IntegrityId` | `openV3_sealV3`, `openFragments_sound`, `IntegrityCounters.ids_nodup`, `checkReplyIntegrityId_ends` |
| SHA-256, SHA-1, HMAC | `Fips180`, `Fips180Assurance`, `Sha256` | `Fips180.sha256_eq`, `Fips180.sha1_eq` (the code computes the hashes FIPS 180-4 defines, bit for bit), `Fips180.k256_roots`, `Hmac.sha256_eq` |
| AES-128, AES-256, CBC | `Fips197`, `Fips197Assurance`, `Aes`, `AesInverse` | `Fips197.aes128_eq`, `Fips197.aes256_eq` (the code computes the cipher FIPS 197 defines), `Fips197.sbox_eq`, `Aes.cbcDecrypt256_cbcEncrypt256` |
| PRESENT-80, the GF(2¹²⁸) checksums | `Present80`, `Present80Assurance`, `Gf2`, `Gf2Assurance` | `Present80.rounds_eq` (the code computes the published cipher with three stated changes to its key schedule), `Checksum.multiply_eq`, `Plcsim.Ghash.mul_eq` |
| The SessionKey ladder, P-256 | `CurveGroup`, `PrimeField`, `CurveAssurance`, `P256Assurance` | `Curve.xMultiply_eq` (the ladder gives the x-coordinate of the scalar multiple), `Plcsim.P256.point_mul`, `CurveGroup.Curve.add_assoc`, `Curve.xMultiply_shared` |
| Legitimation | `Legitimation`, `TlsLegitimation` | `legitimationRefused_iff`, `legitimationOutcome_ok_iff`, `legitimate_omsSecret_after_response` |

**Not proved:** that the blobs built from the cryptographic primitives are what the
controllers expect is evidence (known answers and accepted keys), and none of the primitives is constant-time; the
sockets and the random source are trusted. Over TLS, that data comes from the PLC whose
certificate is pinned is proved on tls13-lean's proofs, if the cryptography holds
([tls/](tls/README.md#what-is-proved)). The IO code of the clients
is proved on a trace of the wire: the request path (`ClientIO.exchange_ok`), the plain,
SessionKey and TLS session setup (`ClientIO.openPlain_ok`, `SessionKeyIO.openSessionKey_ok`,
`TlsSessionIO.openTls_ok`), every operation (`OperationsIO.readBlob_ok`, `MultiIO.readTags_ok`,
`SubscriptionIO.trySubscribe_ok`, `ProbeIO.probe_ok`) and what the CLI's commands can change
(`CliAssurance.runCommand_withoutControl`). Behaviour that only a controller decides (where a reply carries its
IntegrityId, fragment sizes, operating-state codes) is a named parameter with the capture
that fixes it, not a theorem.

## Testing

Besides the proofs, every change runs:

- `s7commplus-lean-tests`: unit tests, VLQ vectors from s7commplus's `vlq.py`, and
  [fixtures](fixtures/) from real controllers (every frame of a CPU 1214C V4.2.2 session
  decodes and re-encodes byte for byte);
- `integration/run.py`: the Lean client against the Python s7commplus emulator, with whole
  and fragmented replies and in a SessionKey session;
- `integration/fuzz.py`: a differential fuzzer comparing the Lean decoders with the Python
  ones on mutated input (no input may be accepted with a different value);
- [`tla/`](tla/README.md): TLA+ models of the concurrent and long-lived behaviour (the
  asyncio client, key renewal, resubscribe, the sequence wrap, the session lifecycle),
  checked by TLC. They found four bugs in s7commplus.

## Build and use

The toolchain is pinned in `lean-toolchain` and must match
[s7-lean](https://github.com/gijzelaerr/s7-lean)'s, which this package depends on.

[`conformance/v1/`](conformance/v1/README.md) is a corpus of decoder cases (21,701 today) with
the Lean decoders' answers, for implementations in other languages: each one provides
a decoder oracle with the line protocol of `DecodeMain.lean`, and
`python integration/conformance.py check-oracle ORACLE` must report every case passing.
`check-python` runs s7commplus's decoders against it.

```console
lake build LeanS7CommPlus s7commplus-lean-tests s7commplus-lean-axioms s7commplus-lean-cli s7commplus-lean-decode
lake exe s7commplus-lean-tests
lake exe s7commplus-lean-axioms
python -m pip install "s7commplus==<release pinned in .github/workflows/ci.yml>"
python integration/run.py
python integration/fuzz.py
```

The command-line client reads, writes and browses a controller:

```console
lake exe s7commplus-lean-cli --sessionkey HOST 102 browse
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-tag GT_Scratch_Opt.Counter
lake exe s7commplus-lean-cli 127.0.0.1 PORT read 1 0 4
```

[docs/CLI.md](docs/CLI.md) lists its options and commands; `s7commplus-lean-tls-cli` in
[`tls/`](tls/README.md) runs the same commands over TLS 1.3.

## Documentation

- [docs/PROOFS.md](docs/PROOFS.md): the theorem catalogue, module by module.
- [docs/CLI.md](docs/CLI.md): the command-line client's options and commands.
- [conformance/v1/](conformance/v1/README.md): the conformance corpus for other implementations.
- [tla/](tla/README.md) and [tls/](tls/README.md): the TLA+ models and the TLS 1.3 client.
- [docs/COVERAGE.md](docs/COVERAGE.md): the proof gaps and trust boundaries, checked in CI.
- [docs/COMPLETENESS.md](docs/COMPLETENESS.md): the completeness contract, a feature and
  assurance matrix and its gates.
- [docs/plans/implementation.md](docs/plans/implementation.md): the phases, their results,
  hardware evidence and the owner's decisions.
- [docs/plans/coverage.md](docs/plans/coverage.md): the plan to full coverage of the protocol and
  its implementations, with the owner's decisions.
- [docs/releases/](docs/releases/): release notes.

## Related projects

This project is one of a family of open-source Siemens S7 libraries and tools:

**Classic S7 (S7-300/400, and PUT/GET on S7-1200/1500)**

- [python-snap7](https://github.com/gijzelaerr/python-snap7): Python client, server emulator and tools (`pip install python-snap7`).
- [s7-lean](https://github.com/gijzelaerr/s7-lean): Lean 4 implementation with machine-checked codec properties; its conformance corpus checks python-snap7.

**S7CommPlus (S7-1200/1500)**

- [s7commplus-python](https://github.com/gijzelaerr/s7commplus-python): Python client and server emulator (`pip install s7commplus`); the behavioural reference for the other implementations.
- [s7commplus-c](https://github.com/gijzelaerr/s7commplus-c): C11 client with a header-only C++17 wrapper.
- [s7commplus-go](https://github.com/gijzelaerr/s7commplus-go): Go client.
- [s7commplus-rust](https://github.com/gijzelaerr/s7commplus-rust): Rust client.
- [s7commplus-java](https://github.com/gijzelaerr/s7commplus-java): Java client.

**Other S7CommPlus libraries**

- [S7CommPlusDriver](https://github.com/thomas-v2/S7CommPlusDriver) (C#, LGPL-3.0) by Thomas Wiens: much of the public knowledge of the protocol comes from it and from his Wireshark dissector, including ids and the zlib preset dictionaries that the libraries above use.
- [dotnetprojects/S7CommPlusDriver](https://github.com/dotnetprojects/S7CommPlusDriver) (C#, LGPL-3.0): a further developed version of it, with text lists, trace jobs and an online block view among its additions.
- [node-projects/s7commplus](https://github.com/node-projects/s7commplus) (TypeScript, LGPL-3.0): a port of that version to Node.js.
- [S7CommRust](https://github.com/sullibar/S7CommRust) (Rust, LGPL-3.0): a port of S7CommPlusDriver to Rust.
- [HarpoS7](https://github.com/bonk-dev/HarpoS7) (C#, MIT): the authentication of PLCs without TLS; the V1 SessionKey code of the libraries above derives from it.

**Applications, research and test material**

- [ha-s7](https://github.com/gijzelaerr/ha-s7): Home Assistant integration built on python-snap7 and s7commplus-python.
- [s7-ground-truth](https://github.com/gijzelaerr/s7-ground-truth): TIA Portal test project with expected values, for checking S7 client libraries against real PLCs.
- [s7commplus-research](https://github.com/gijzelaerr/s7commplus-research): Research behind the V1 SessionKey implementation of s7commplus-python.

## License

MIT; see [LICENSE](LICENSE). The SessionKey public-key table and key ids derive from
HarpoS7 (MIT, [LICENSE-HarpoS7](LICENSE-HarpoS7)). Siemens, S7, SIMATIC and TIA Portal are
trademarks of Siemens AG. This project is not affiliated with or endorsed by Siemens.
