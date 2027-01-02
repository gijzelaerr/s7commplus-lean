# s7commplus-lean TLS

An optional package that runs an S7CommPlus session over TLS 1.3, for S7-1200 from FW
V4.3 and S7-1500 from FW V2.9. It is a separate Lake package so that the library, its
proofs and its CI need no native dependency.

The TLS 1.3 client is [tls13-lean](https://github.com/pb64-lean/tls13-lean) (Apache-2.0),
a sans-I/O state machine in Lean whose primitives come from HACL* (C). It offers
`TLS_CHACHA20_POLY1305_SHA256`, `TLS_AES_128_GCM_SHA256` and `TLS_AES_256_GCM_SHA384`
with X25519 and P-256 key shares, handles a HelloRetryRequest, checks the server's CertificateVerify signature and
provides the RFC 8446 exporter. It verifies no certificate chain here: PLC certificates
are self-signed or come from a project CA, so the client pins the leaf certificate.

- `LeanS7CommPlusTls/Engine.lean`: the engine over tls13-lean's client. The PLC carries
  TLS records in COTP data units after InitSSL, so the engine does not own the socket:
  it is fed the records the PLC sent and drained of the records to send. The engine holds
  the certificate check: until the handshake is done and the certificate accepted, it
  neither encrypts nor hands out application data, and after a rejected record it takes
  nothing more.
- `LeanS7CommPlusTls/EngineAssurance.lean` (with `ClientFacts.lean`): the proofs about the
  engine, below.
- `LeanS7CommPlusTls/TlsWire.lean`: the code between the engine and the session: the
  handshake, one request and its reply, the password legitimation over the library's
  `LeanS7CommPlus.legitimate`, and opening a session with the library's
  `openTlsSessionW`. It runs over any way to send and receive COTP data units.
- `LeanS7CommPlusTls/TlsWireAssurance.lean`: the proofs about that code, below.
- `LeanS7CommPlusTls/SessionWireAssurance.lean`: the proofs about the client's operations over
  it, below.
- `LeanS7CommPlusTls/Client.lean`: that code on a socket, after InitSSL. The open session is a
  `Client` of the library with IntegrityId counters, and every operation is the library's own,
  run over `sessionWire`: reads, writes, browsing, subscriptions, alarms and reconnecting.
- `TlsCliMain.lean`: `s7commplus-lean-tls-cli`.
- `integration.py`: the CLI against the Python s7commplus emulator with TLS.

## Build

Tested on Linux. tls13-lean compiles HACL*, BearSSL, fiat-crypto and mlkem-native with
the system C compiler, and the first build downloads their pinned archives and checks
their SHA-256, so it needs `cc`, `curl`, `tar`, `sha256sum` (or `shasum`) and network
access. No OpenSSL.

```console
cd tls
lake build
```

`lake-manifest.json` pins the tls13-lean commit; `lake update tls13-lean` moves it to
tls13-lean's current `main`.

## What is proved

`received_from_pinned` joins this client to tls13-lean's authentication proofs. For every
sequence of engine operations, whatever bytes arrive: what the engine hands out is a prefix,
in order, of the application records the TLS client opened, and each was opened after a full
handshake whose CertificateVerify signature was checked with the key of one certificate,
the same for the whole session, whose SHA-256 is the pinned fingerprint. tls13-lean's
`client_origin` then says the record was sealed by the holder of that key in that session.
`write_needs_accepted` and `read_needs_accepted` say nothing is encrypted or handed out
before the certificate is accepted, so a password goes to no other peer, and
`failed_refuses` that a failed session stays closed.

`open_from_pinned`, `step_from_pinned` and `legitimate_from_pinned` carry this to what the
client uses. The code of `TlsWire`, which the client runs on its socket, is run on a trace,
for every sequence of data units that can arrive. Opening the session, any later request
with an IntegrityId, and a legitimation succeed only with whole messages read from the
engine, so from the holder of the pinned certificate's key, and they return what the
session makes of those messages in the library's own proofs (`TlsSessionIO.openTls_ok`,
`TlsSessionIO.stepReply_ok`). While the certificate is not accepted, a request or a
legitimation sends nothing (`step_refused`, `legitimate_refused`, `open_refused`), so
nothing made of the password leaves the client. A request sends the engine's records once,
in order, whatever comes back (`roundTrip_sent`, `units_join`).

`operation_from_pinned` does the same for the operations of an open session. Each theorem
`Joined.…` in `SessionWireAssurance` says that an operation that succeeds through TLS gives what
it gives on a plain trace of the frames the PLC sent inside TLS: one request, a credit update,
waiting for a frame, creating and deleting a data or alarm subscription, receiving a notification
or an alarm, reading the active alarms, an EXPLORE, and a read or write exchange. So the library's
theorems about these operations hold over TLS, no other peer can put a value, a notification or
an alarm into the session, and `operation_step_refused` and `sendOnly_refused` say that nothing is
sent while the certificate is not accepted.

This is conditional. It assumes that the C primitives compute their models, that signatures
are not forged and the PLC's key is not stolen, that transcript hashes do not collide, that
the key exchange, HKDF and AEAD keep their integrity (`ClientSecurity` lists these; see
tls13-lean's [AUTHENTICATION.md](https://github.com/pb64-lean/tls13-lean/blob/main/AUTHENTICATION.md)),
and that no other certificate has the pinned SHA-256. It is about where data comes from, not
about secrecy, and says nothing with `--insecure`. The socket, the random source and the COTP
units around the records are trusted, and InitSSL goes in the clear before the handshake,
so nothing authenticates its reply. The build fails if the main theorems use an axiom
beyond Lean's three standard ones.

The proofs name some of tls13-lean's private definitions, so moving its pin may need
changes in `ClientFacts.lean`.

## Use

```console
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 read DB START SIZE
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 write DB START HEX
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 browse
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 read-multi 1:0:4 7:2:2
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 write-multi 1:0:aabb 7:2:01
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX --password PW HOST 102 browse
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX --password PW --user NAME HOST 102 browse
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 symbols
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 read-tag Motor.Speeds[3]
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX --max-items 20 HOST 102 read-tags Motor.Speed Motor.State
.lake/build/bin/s7commplus-lean-tls-cli --pin SHA256HEX HOST 102 read-lids 0x8A0E005A 11
```

The commands, their output and the `--max-items` and `--max-request-bytes` limits are
those of `s7commplus-lean-cli` (see the main README), such as `read`, `write`, `browse`,
`read-lids`, `type-of`, `type-info`, `symbols`, `read-tag`, `read-values`, `read-multi`, `write-multi`,
`read-lids-multi`, `write-lids-multi` and `read-tags`. Both CLIs parse and run them in
`LeanS7CommPlus.Cli`, on the library's `PlcSession` operations, which `TlsClient`
implements with its TLS exchanges. `--emulator` says the peer is the s7commplus
emulator, whose EXPLORE replies have no ExploreId and IntegrityId before the objects.

`--pin` checks the SHA-256 fingerprint of the PLC certificate (the DER bytes); TIA Portal
shows it, and `openssl x509 -fingerprint -sha256` prints it. `--insecure` accepts any
certificate and warns. The multi-item commands send their items in as few requests as
the limits allow (by default s7commplus's: 50 items, 900 frame bytes) and print one line
per item: the value or `ok`, or `error 0xCODE`. Return values and PLC error codes print
in hex.
A read reply must carry the request's IntegrityId plus its sequence number, as a CPU
1511-1 PN FW V2.9.9 sends. The s7commplus emulator sends the same value since
gijzelaerr/s7commplus-python#288, so `integration.py` checks it too.

`--password` legitimates the session after it opens, as s7commplus `authenticate()` does,
and the CLI reports the exchange and the protection level before and after. The firmware
picks the exchange: legacy (S7-1500 FW V2.9 to V3.0, S7-1200 FW V4.3 to V4.6) or new
(S7-1500 from FW V3.1, S7-1200 from FW V4.7). `--user` adds a user name for a PLC with
user management; only the new exchange carries one, so with the legacy exchange the CLI
sends the password alone and warns. A PLC that already grants full access is not
legitimated. A refused password, a level that does not drop, or firmware without
legitimation end the session with an error. The password is on the command line, so it
shows in the process list and the shell history.

## Test

```console
python -m pip install "s7commplus @ git+https://github.com/gijzelaerr/s7commplus-python@052deb7e81319e39162226eed99d763063e4dacb" cryptography
python integration.py
```

It makes a self-signed P-256 certificate, starts the emulator with TLS and protocol V2,
and checks with the right pin and with `--insecure` that the session opens over TLS 1.3,
browses, reads, writes and reads the write back, and reads and writes two items in one
request (`read-multi`, `write-multi`); a read of a missing data block and a wrong pin
must fail, the pin before the session opens. The emulator serves DB41 symbolically
(`register_symbolic_db`) with the type information and bytes of a standard-access DB
captured from a CPU 1512C-1 PN FW V2.9, so `symbols`, `type-of`, `type-info`,
`read-tag`, `read-tags`, `read-lids`, `read-lids-multi` and `write-lids-multi` run
against it too, some split over several requests with `--max-items`. A data subscription runs past
its first credits, is created again after a reconnect, and the emulator's refusal of an alarm
subscription is reported. The read and write replies end with the
IntegrityId and four zero bytes, as a real PLC's over TLS do, so the client's decoding
of them, one item or several, is checked here as well as on hardware. That layout needs
the emulator from s7commplus#284: up to 0.9.0 the V2 emulator sent
the IntegrityId last, and the client refuses such a reply. The read replies' IntegrityId
values are checked too, which needs the emulator from gijzelaerr/s7commplus-python#288
(merged): before it, the emulator sent its own counter. The install line pins a release
with all of them, as CI does.

The emulator cannot legitimate over TLS: its ServerSessionVersion has no device string,
it answers the protection-level read with the session challenge, and it accepts any
SetVariable. So `--password` against it must fail cleanly. A subclass of it in
`integration.py` adds the device string and the level read, checks the legitimation
write, and covers the legacy and new responses, with and without a user name, a wrong
password, full access and unsupported firmware. It compares each response with
s7commplus's own, using the exporter secret from its side of the session. Legitimation
over TLS has met real PLCs in both exchanges (gate H2 in
[COMPLETENESS.md](../docs/COMPLETENESS.md)).
