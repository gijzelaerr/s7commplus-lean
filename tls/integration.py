"""The TLS CLI against the Python s7commplus emulator with TLS.

Makes a self-signed ECDSA P-256 certificate, starts the emulator with TLS (records in
COTP data units after InitSSL, as on a real S7-1500) and protocol V2, and runs
s7commplus-lean-tls-cli against it with the right pin and with --insecure: the
handshake, then CreateObject, SetupSession and the protection-level read inside TLS, a
browse, a read, and a write the emulator must apply and the CLI must accept. A wrong pin
must fail before the session opens. The read and write replies end with the
IntegrityId and four zero bytes, as a real PLC's over TLS do; the CLI refuses them
without those four bytes, so this needs an emulator with s7commplus#284. The CLI also
checks the value of each read reply's IntegrityId (the request's id plus its sequence
number), which the emulator sends from gijzelaerr/s7commplus-python#288 on.

The symbolic commands (symbols, type-of, type-info, read-tag, read-tags, read-lids,
read-lids-multi, write-lids-multi) run against DB41, which the emulator serves with
`register_symbolic_db` from the type information and bytes of a standard-access DB
captured from an S7-1500 (see `TYPE_INFO_REPLY`). The batch limits (--max-items,
--max-request-bytes) split the multi-item commands over several requests. The emulator's
EXPLORE replies carry no ExploreId and IntegrityId before the objects, so these runs pass
--emulator.

The emulator still cannot legitimate over TLS: its ServerSessionVersion carries no
device string, it answers the protection-level read with the session challenge, and it
accepts any SetVariable. With it, --password must fail cleanly. `LegitimatingServer`
adds a device string and a protection level and checks each legitimation write against
s7commplus's own `build_legacy_response` and `build_new_response`, the latter with the
OMS secret from the emulator's side of the TLS session (its key log and the RFC 8446
exporter). So a byte-exact response also confirms the client's exporter.

Run from tls/ after `lake build`.

usage: integration.py
"""

import datetime
import hashlib
import hmac
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Optional

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import NameOID
from s7commplus.legitimation import build_legacy_response, build_new_response
from s7commplus.protocol import DataType, FunctionCode, ProtocolVersion
from s7commplus.server import S7CommPlusServer
from s7commplus.vlq import decode_uint32_vlq, encode_uint32_vlq, encode_uint64_vlq

CLI = Path(__file__).resolve().parent / ".lake" / "build" / "bin" / "s7commplus-lean-tls-cli"

SET_VARIABLE = 0x04F2
SERVER_SESSION_VERSION = 306
EFFECTIVE_PROTECTION_LEVEL = 1842
SERVER_SESSION_REQUEST = 303
SERVER_SESSION_RESPONSE = 304
LEGITIMATE = 1846
# How a CPU 1211C FW V4.7 refuses a wrong access-level password (s7commplus _handshake.py).
ACCESS_DENIED = 0x80008318FFFFFF9C

# DB_AllTypes_Std, DB41 of a CPU 1512C-1 PN (6ES7 512-1CK01-0AB0) FW V2.9, from s7commplus
# tests/fixtures/s7_1500_db_alltypes_std.py (gijzelaerr/s7commplus-python, MIT): the reply body to
# an EXPLORE of the OMS type-info container, cut to the DB's type object 0x92000029, and
# 50 bytes of the DB from offset 926. The PLC sent the return value (00), the ExploreId
# (000000c9) and the IntegrityId (0c) before the objects; the emulator sends its EXPLORE
# replies without the last two, so they are cut here as well.
SYMBOLIC_DB = 41
SYMBOLIC_AREA = 0x8A0E0000 + SYMBOLIC_DB
TYPE_INFO_RID = 0x92000029
CAPTURED_TYPE_INFO = bytes.fromhex(
    "00000000c90ca10000021984163000a38169001500a192000029837f2000a38169001500a38308000c80000003a38314"
    "000400a384110005b0e8edbbdab3d1f328a38b5e00048750a38b5f000801a384630017000006068c07000487508c0800"
    "04008c0900040400a3831a00058cba9cf4cac3aeff94a3831c000b0001a3831d000400ab00e4020000800900000068c1"
    "e394018ac008000000000a000000d169765c028ac008010001000b000000d93d2358048ac008020002000c00000046ab"
    "9685068ac008040004000d00000060857f06338ac008080008000e00000044df7225378ac008100010000f000000ec58"
    "7902348ac00811001100100000002ec4b4f9058ac00812001200110000002b26282e358ac00814001400120000005e5d"
    "919d078ac008160016001300000028963b63368ac0081a001a0014000000144de9a0328ac0081e001e0015000000bcca"
    "e287318ac0082600260016000000be81ecf4088ac0082e002e0000dc170000009fe1d70f308ac0083200320018000000"
    "1af788b30c8ac0083a003a00190000006cf6c90f0b8ac0083c003c001a0000000671078e408ac008400040001b000000"
    "0576cab9098ac008480048001c000000dfee0d540a8ac0084a004a001d0000003658c2d2418ac0084e004e001e000000"
    "8374681e0e8ac008560056001f000000bac33a9a428ac0085e005e0020000000551c6b1143cac0080000000066000000"
    "6600000043000002102938315c37393118133a31000000002100000057e8303d038ac00872007200220000001418c344"
    "3d8ac0087400740000cc23000000475a42fa139ac008fe00000176000000760000002400000097c38741139ac0080a00"
    "0c00760100007601000025000000ee96fde43e9ac008fe000001820100008201000026000000ac79cd5f3e9ac0080a00"
    "0c008203000082030000270000004d0ccab811cac008000000009a0300009a0300002900019200093a31000000000000"
    "000000000000280000007350b4f001aac008000000009e0300009e030000000000000a00000029000000e75b747d05aa"
    "c00800000000a0030000a0030000feffffff0500000000d02a0000001960e9b305bac00800000000aa030000aa030000"
    "000000000600000000000000000000000000000000000000000000000000000003000000020000000000000000000000"
    "00000000000000002b00000003cff60b13aac00808000a00b6030000b603000000000000020000002c0000002ded9922"
    "01bac00800000000ca030000ca030000000000000f000000000000000000000000000000000000000000000000000000"
    "0500000003000000000000000000000000000000000000002d000000467bef0b058ac008ce03ce030000ac011e057642"
    "6f6f6c00057642797465000576576f726400067644576f72640006764c576f726400057653496e740006765553496e74"
    "000476496e7400057655496e7400057644496e740006765544496e740005764c496e74000676554c496e740005765265"
    "616c0006764c5265616c000776533554696d6500057654696d650006764c54696d6500057644617465000476546f6400"
    "05764c546f6400037644740004764c647400047644746c000576436861720006765743686172000776537472696e6700"
    "0976537472696e67313000087657537472696e67000a7657537472696e673130000776537472756374000561426f6f6c"
    "000461496e74000661496e743264000761537472696e67000761426f6f6c326400086141667465723264000000a2a200"
    "000000"
)
TYPE_INFO_REPLY = CAPTURED_TYPE_INFO[:1] + CAPTURED_TYPE_INFO[6:]
RAW_OFFSET = 926
RAW = bytes.fromhex("0d03ff38ff9c012c006400c8000b000c000d0015001600170805666972737400000008067365636f6e64000019020b007777")
# LID path after the DB, type, byte and bit offset, as TIA Portal shows them for that DB.
SYMBOLS = {
    **{(0x28, i): ("Bool", 926 + i // 8, i % 8) for i in range(10)},
    **{(0x29, i): ("Int", 928 + 2 * i, 0) for i in range(5)},
    (0x2D,): ("Int", 974, 0),
}


def self_signed(directory: Path) -> tuple[Path, Path, bytes]:
    """A P-256 key and certificate as PEM files, and the certificate's DER."""
    key = ec.generate_private_key(ec.SECP256R1())
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "s7commplus-lean test PLC")])
    now = datetime.datetime.now(datetime.timezone.utc)
    certificate = (
        x509.CertificateBuilder()
        .subject_name(name)
        .issuer_name(name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - datetime.timedelta(days=1))
        .not_valid_after(now + datetime.timedelta(days=1))
        .sign(key, hashes.SHA256())
    )
    key_path, cert_path = directory / "key.pem", directory / "cert.pem"
    key_path.write_bytes(
        key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    )
    cert_path.write_bytes(certificate.public_bytes(serialization.Encoding.PEM))
    return key_path, cert_path, certificate.public_bytes(serialization.Encoding.DER)


def cli(check: list[str], port: int, *args: str, options: tuple[str, ...] = ()) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(CLI), *check, *options, "127.0.0.1", str(port), *args],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def expect(condition: bool, message: str, result: subprocess.CompletedProcess[str] | None = None) -> None:
    if not condition:
        detail = f"\nstdout: {result.stdout}\nstderr: {result.stderr}" if result is not None else ""
        raise SystemExit(f"FAIL: {message}{detail}")
    print(f"ok: {message}")


def hkdf_expand_label(secret: bytes, label: bytes, context: bytes, length: int, hash_name: str) -> bytes:
    """RFC 8446 section 7.1 HKDF-Expand-Label."""
    full_label = b"tls13 " + label
    info = struct.pack(">H", length) + bytes([len(full_label)]) + full_label + bytes([len(context)]) + context
    output, block, counter = b"", b"", 1
    while len(output) < length:
        block = hmac.new(secret, block + info + bytes([counter]), hash_name).digest()
        output += block
        counter += 1
    return output[:length]


def oms_secret(exporter_master_secret: bytes) -> bytes:
    """RFC 8446 section 7.5 exporter for EXPERIMENTAL_OMS, 32 bytes, no context. The
    exporter master secret is as long as the suite's hash: 32 bytes for SHA-256, 48 for
    TLS_AES_256_GCM_SHA384's SHA-384, which the client also offers."""
    hash_name = {32: "sha256", 48: "sha384"}[len(exporter_master_secret)]
    empty = hashlib.new(hash_name, b"").digest()
    derived = hkdf_expand_label(exporter_master_secret, b"EXPERIMENTAL_OMS", empty, len(empty), hash_name)
    return hkdf_expand_label(derived, b"exporter", empty, 32, hash_name)


class LegitimatingServer(S7CommPlusServer):  # type: ignore[misc]
    """The emulator with a device string, a protection level and a legitimation check."""

    def __init__(self, device: str, password: str, user: str = "", level: int = 3) -> None:
        super().__init__(protocol_version=ProtocolVersion.V2)
        self.device = device
        self.password = password
        self.user = user
        self.level = level
        self.keylog: Optional[Path] = None
        self.challenge: Optional[bytes] = None
        self.responses: list[tuple[int, bool]] = []

    def _handle_create_object(self, seq_num: int, request_data: bytes) -> bytes:
        response = super()._handle_create_object(seq_num, request_data)
        # Its last ServerSessionVersion is a bare UDInt; a real PLC sends a struct with
        # the device string (element 319).
        udint = encode_uint32_vlq(SERVER_SESSION_VERSION) + bytes([0x00, DataType.UDINT])
        udint += encode_uint32_vlq(self._protocol_version)
        at = response.rfind(udint)
        if at < 0:
            raise SystemExit("FAIL: the emulator's CreateObject reply has no ServerSessionVersion")
        paom = self.device.encode("utf-8")
        version = bytes([0x00, DataType.STRUCT]) + struct.pack(">I", 314)
        version += encode_uint32_vlq(319) + bytes([0x00, DataType.WSTRING]) + encode_uint32_vlq(len(paom)) + paom
        version += b"\x00"
        return response[:at] + encode_uint32_vlq(SERVER_SESSION_VERSION) + version + response[at + len(udint) :]

    def _handle_get_var_substreamed(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        # [object id][20 04 01][address]...
        address, _ = decode_uint32_vlq(request_data, 7)
        header = self._build_response_header(FunctionCode.GET_VAR_SUBSTREAMED, seq_num) + encode_uint64_vlq(0) + b"\x00"
        if address == EFFECTIVE_PROTECTION_LEVEL:
            return header + bytes([0x00, DataType.UDINT]) + encode_uint32_vlq(self.level)
        if address == SERVER_SESSION_REQUEST:
            self.challenge = os.urandom(20)
            return header + bytes([0x10, DataType.USINT]) + encode_uint32_vlq(20) + self.challenge
        return bytes(super()._handle_get_var_substreamed(seq_num, session_id, request_data))

    def oms_secret(self) -> bytes:
        assert self.keylog is not None
        secrets = [line.split() for line in self.keylog.read_text().splitlines() if line.startswith("EXPORTER_SECRET ")]
        return oms_secret(bytes.fromhex(secrets[-1][2]))

    def _handle_set_variable(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        # [object id][count][address][value]
        _, used = decode_uint32_vlq(request_data, 4)
        address, more = decode_uint32_vlq(request_data, 4 + used)
        if address not in (SERVER_SESSION_RESPONSE, LEGITIMATE):
            return bytes(super()._handle_set_variable(seq_num, session_id, request_data))
        offset = 4 + used + more
        if address == SERVER_SESSION_RESPONSE and request_data[offset : offset + 2] == bytes([0x10, DataType.USINT]):
            offset += 2
            expected = build_legacy_response(self.password, self.challenge or b"")
        elif address == LEGITIMATE and request_data[offset : offset + 3] == bytes([0x00, DataType.BLOB, 0x00]):
            offset += 3
            expected = build_new_response(self.password, self.challenge or b"", self.oms_secret(), self.user)
        else:
            expected = None
        size, used = decode_uint32_vlq(request_data, offset)
        accepted = expected is not None and request_data[offset + used : offset + used + size] == expected
        self.responses.append((address, accepted))
        if accepted:
            self.level = 1
        response = self._build_response_header(SET_VARIABLE, seq_num)
        return bytes(response + encode_uint64_vlq(0 if accepted else ACCESS_DENIED) + struct.pack(">I", 0))


def legitimation(directory: Path, key_path: Path, cert_path: Path) -> None:
    """--password and --user against `LegitimatingServer`, and against the stock emulator."""
    legacy_device = "1;6ES7 512-1DK01-0AB0 ;V2.9"
    new_device = "1;6ES7 512-1DK01-0AB0 ;V3.1"
    cases: list[tuple[str, str, str, str, int, tuple[str, ...], int, str, list[tuple[int, bool]]]] = [
        # label, device, server password, server user, level, CLI options, exit, stderr, responses
        (
            "legacy",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "secret"),
            0,
            "legitimated (legacy), protection level 3 -> 1",
            [(SERVER_SESSION_RESPONSE, True)],
        ),
        (
            "legacy with a user",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "secret", "--user", "admin"),
            0,
            "--user was not sent",
            [(SERVER_SESSION_RESPONSE, True)],
        ),
        (
            "new",
            new_device,
            "secret",
            "",
            3,
            ("--password", "secret"),
            0,
            "legitimated (new), protection level 3 -> 1",
            [(LEGITIMATE, True)],
        ),
        (
            "new with a user",
            new_device,
            "sécret",
            "admin",
            4,
            ("--user", "admin", "--password", "sécret"),
            0,
            "legitimated (new), protection level 4 -> 1",
            [(LEGITIMATE, True)],
        ),
        (
            "new with a wrong password",
            new_device,
            "secret",
            "admin",
            3,
            ("--password", "wrong", "--user", "admin"),
            1,
            "wrong password",
            [(LEGITIMATE, False)],
        ),
        (
            "legacy with a wrong password",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "wrong"),
            1,
            "wrong password",
            [(SERVER_SESSION_RESPONSE, False)],
        ),
        (
            "full access",
            new_device,
            "secret",
            "",
            1,
            ("--password", "secret"),
            0,
            "not legitimated: the PLC grants full access (protection level 1)",
            [],
        ),
        (
            "firmware without legitimation",
            "1;6ES7 215-1AG40-0XB0 ;V4.2",
            "secret",
            "",
            3,
            ("--password", "secret"),
            1,
            "PLC firmware version does not support legitimation",
            [],
        ),
    ]
    for label, device, password, user, level, options, code, message, responses in cases:
        server = LegitimatingServer(device, password, user, level)
        server.register_raw_db(1, bytearray(range(16)))
        server.start(port=0, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
        port = server.port
        server.keylog = directory / f"keylog-{port}"
        server._ssl_context.keylog_filename = str(server.keylog)
        try:
            result = cli(["--insecure"], port, "browse", options=(*options, "--emulator"))
            expect(result.returncode == code, f"{label}: exits {code}", result)
            expect(message in result.stderr, f"{label}: reports {message!r}", result)
            expect(server.responses == responses, f"{label}: the emulator got the expected response", result)
            if not responses:
                expect(server.challenge is None, f"{label}: no challenge is read", result)
        finally:
            server.stop()

    stock = S7CommPlusServer(protocol_version=ProtocolVersion.V2)
    stock.start(port=0, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
    port = stock.port
    try:
        result = cli(["--insecure"], port, "browse", options=("--password", "secret", "--emulator"))
        expect(result.returncode == 1, "stock emulator: --password exits 1", result)
        expect(
            "does not report a protection level" in result.stderr,
            "stock emulator: its protection level is unreadable",
            result,
        )
    finally:
        stock.stop()
    lone = cli(["--insecure"], 102, "browse", options=("--user", "admin"))
    expect(lone.returncode == 2 and "--user needs --password" in lone.stderr, "--user needs --password", lone)


def symbolic(check: list[str], port: int, server: S7CommPlusServer) -> None:
    """The symbolic commands against DB41, and the batch limits."""
    area = f"0x{SYMBOLIC_AREA:X}"
    browse = cli(check, port, "browse", options=("--emulator",))
    expect(browse.stdout.splitlines() == ["1 DB1", "7 DB7", "41 DB41"], "browse lists the data blocks", browse)
    type_of = cli(check, port, "type-of", area, options=("--emulator",))
    expect(type_of.returncode == 0 and type_of.stdout.strip() == str(TYPE_INFO_RID), "type-of DB41", type_of)
    type_info = cli(check, port, "type-info", options=("--emulator",))
    expect(type_info.returncode == 0 and f"type {TYPE_INFO_RID}" in type_info.stdout.splitlines(), "type-info", type_info)
    symbols = cli(check, port, "symbols", options=("--emulator",))
    lines = symbols.stdout.splitlines()
    expect(
        symbols.returncode == 0
        and any(line.startswith("DB41.aBool[1] 8A0E0029.28.1 ") for line in lines)
        and any(line.startswith("DB41.aAfter2d 8A0E0029.2D ") for line in lines),
        "symbols lists DB41's tags with their access sequences",
        symbols,
    )
    only = cli(check, port, "symbols", "41", options=("--emulator",))
    expect(
        only.returncode == 0 and only.stdout.splitlines() == [line for line in lines if line.startswith("DB41.")],
        "symbols 41 lists the tags of DB41 that symbols lists",
        only,
    )
    tag = cli(check, port, "read-tag", "DB41.aBool[0]", options=("--emulator",))
    expect(tag.returncode == 0 and tag.stdout.strip() == "0x01 01", "read-tag DB41.aBool[0]", tag)
    tags = cli(check, port, "read-tags", "DB41.aBool[0]", "DB41.aBool[1]", "DB41.aAfter2d", options=("--emulator", "--max-items", "2"))
    expect(
        tags.returncode == 0 and tags.stdout.splitlines()[:2] == ["0x01 01", "0x01 00"] and tags.stdout.splitlines()[2].endswith(" 7777"),
        "read-tags over two requests",
        tags,
    )
    lids = cli(check, port, "read-lids", area, "0x28", "8", options=("--emulator",))
    expect(lids.returncode == 0 and lids.stdout.strip() == "0x01 01", "read-lids DB41 [0x28, 8]", lids)
    missing = cli(check, port, "read-lids", area, "0x99", options=("--emulator",))
    expect(missing.returncode == 1 and "PLC error 0x" in missing.stderr, "read-lids of a missing symbol fails in hex", missing)
    multi = cli(check, port, "read-lids-multi", f"{area}:0x28:9", f"{area}:0x99", f"{area}:0x2D", options=("--emulator", "--max-items", "1"))
    lines = multi.stdout.splitlines()
    expect(
        multi.returncode == 0 and len(lines) == 3 and lines[0] == "0x01 01" and lines[2].endswith(" 7777")
        and re.fullmatch(r"error 0x[0-9A-F]+", lines[1]) is not None,
        "read-lids-multi over three requests",
        multi,
    )
    written = cli(check, port, "write-lids-multi", f"{area}:0x28:1=01", f"{area}:0x99=00", options=("--emulator",))
    lines = written.stdout.splitlines()
    expect(
        written.returncode == 0 and len(lines) == 2 and lines[0] == "ok" and re.fullmatch(r"error 0x[0-9A-F]+", lines[1]) is not None,
        "write-lids-multi",
        written,
    )
    db = server.get_db(SYMBOLIC_DB)
    expect(db is not None and bytes(db.data)[926] == RAW[0] | 0x02, "write-lids-multi set DB41.aBool[1]", written)
    back = cli(check, port, "read-tag", "DB41.aBool[1]", options=("--emulator",))
    expect(back.returncode == 0 and back.stdout.strip() == "0x01 01", "read-tag DB41.aBool[1] after the write", back)
    assert db is not None
    db.data[926] = RAW[0]
    too_large = cli(check, port, "read-multi", "1:0:4", options=("--emulator", "--max-request-bytes", "50"))
    expect(too_large.returncode == 1 and "alone needs" in too_large.stderr, "an item too large for --max-request-bytes is refused", too_large)
    values = cli(check, port, "read-values", "DB41.aInt", "DB41.aBool", "DB41.aInt[0]", options=("--emulator", "--max-items", "4"))
    expect(
        values.returncode == 0
        and values.stdout.splitlines() == ["[-200;-100;300;100;200;]", "[1;0;1;1;0;0;0;0;1;1;]", "300"],
        "read-values reads arrays and a tag",
        values,
    )
    copied = cli(check, port, "copy-value", "DB41.aInt[1]", "DB41.aAfter2d", options=("--emulator",))
    expect(copied.returncode == 0 and bytes(db.data)[974:976].hex() == "0064", "copy-value writes a tag", copied)
    db.data[974:976] = b"\x77\x77"
    before = bytes(db.data)
    for target in ("DB41.aBool", "DB41.aAfter2d", "DB41.nothing"):
        misfit = cli(check, port, "copy-value", "DB41.aInt", target, options=("--emulator",))
        expect(misfit.returncode == 1 and bytes(db.data) == before, f"copy-value of an array to {target} writes nothing", misfit)
    same = cli(check, port, "copy-value", "DB41.aInt", "DB41.aInt", options=("--emulator",))
    expect(same.returncode == 0 and bytes(db.data) == before, "an array that was read is written back", same)
    unknown = cli(check, port, "read-tag", "DB41.nothing", options=("--emulator",))
    expect(unknown.returncode == 1, "read-tag of an unknown name fails", unknown)


def subscriptions(check: list[str], port: int, server: S7CommPlusServer) -> None:
    """Data subscriptions, alarms, several commands and reconnecting, all inside TLS.

    More notifications than the initial credit limit (10): without the client's credit
    updates the emulator would stop notifying.
    """
    label, count = check[0], 15
    db = server.get_db(7)
    assert db is not None
    db.data[:4] = b"\x01\x02\x03\x04"
    items = ["0x8A0E0007:3:0:4", "0x8A0E0001:3:0:2", "0x8A0E0063:2"]
    process = subprocess.Popen(
        [str(CLI), *check, "--emulator", "127.0.0.1", str(port), "subscribe", str(count), *items],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    try:
        assert process.stdout is not None
        first = process.stdout.readline().strip()
        expect(re.fullmatch(r"1=01020304 2=[0-9a-f]{4} 3=error 19", first) is not None, f"{label}: first notification {first!r}")
        later = []
        for value in range(10, 10 + count - 1):
            db.data[:4] = bytes([value]) * 4
            later.append(process.stdout.readline().strip())
        expected = [f"1={bytes([value]).hex() * 4}" for value in range(10, 10 + count - 1)]
        expect(later == expected, f"{label}: later notifications carry only the changed item, past the credit limit: {later!r}")
        _, stderr = process.communicate(timeout=30)
        expect(process.returncode == 0, f"{label}: subscribe unsubscribes and exits cleanly: {stderr.strip()!r}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    again = cli(check, port, "subscribe-reconnect", "1", *items[:2], options=("--emulator",))
    lines = again.stdout.splitlines()
    expect(
        again.returncode == 0 and len(lines) == 3 and lines[0] == lines[2] and lines[1].startswith("restored "),
        f"{label}: a subscription is created again after reconnecting", again,
    )
    commands = ("read", "1", "2", "4", ";", "alarms", ";", "reconnect", ";", "read", "1", "2", "4")
    several = cli(check, port, *commands, options=("--emulator",))
    expect(
        several.returncode == 0 and several.stdout.splitlines() == ["02030405", "0 alarms", "02030405"],
        f"{label}: reads, the active alarms and a reconnect on one command line", several,
    )
    refused = cli(check, port, "subscribe-alarms", "1", options=("--emulator",))
    expect(
        refused.returncode == 1 and "0x800000000000fff1" in refused.stderr.lower(),
        f"{label}: the emulator's refusal of an alarm subscription is reported", refused,
    )


def main() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        key_path, cert_path, der = self_signed(Path(temporary))
        pin = hashlib.sha256(der).hexdigest()
        server = S7CommPlusServer(protocol_version=ProtocolVersion.V2)
        server.register_raw_db(1, bytearray(range(16)))
        server.register_raw_db(7, bytearray(4))
        server.register_symbolic_db(
            SYMBOLIC_DB, bytearray(RAW_OFFSET) + bytearray(RAW), TYPE_INFO_RID, TYPE_INFO_REPLY, SYMBOLS
        )
        server.start(port=0, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
        port = server.port
        try:
            for check in (["--pin", pin], ["--insecure"]):
                label = check[0]
                # The emulator sends no ExploreId before the objects of an EXPLORE reply.
                browse = cli(check, port, "browse", options=("--emulator",))
                expect(browse.returncode == 0, f"{label}: browse exits 0", browse)
                expect("connected over TLSv1.3" in browse.stderr, f"{label}: the session runs over TLS 1.3", browse)
                if label == "--insecure":
                    expect("warning: --insecure" in browse.stderr, "--insecure warns", browse)
                read = cli(check, port, "read", "1", "2", "4")
                expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"{label}: read DB1.2..6", read)
                value = "deadbeef" if label == "--pin" else "01020304"
                write = cli(check, port, "write", "7", "0", value)
                expect(write.returncode == 0, f"{label}: write exits 0", write)
                data = bytes(server.get_db(7).data)
                expect(data.hex() == value, f"{label}: the emulator's DB7 holds {value}", write)
                back = cli(check, port, "read", "7", "0", "4")
                expect(back.returncode == 0 and back.stdout.strip() == value, f"{label}: read DB7 back", back)
                # Two items in one SetMultiVariables request: both reach the emulator, and the
                # CLI decodes the reply.
                multi = cli(check, port, "write-multi", f"7:0:{value[4:]}", f"1:14:{value[:4]}")
                expect(multi.returncode == 0, f"{label}: write-multi exits 0", multi)
                expect(
                    bytes(server.get_db(7).data)[:2].hex() == value[4:] and bytes(server.get_db(1).data)[14:].hex() == value[:4],
                    f"{label}: write-multi wrote both items",
                    multi,
                )
                # Two items and a missing data block in one GetMultiVariables request.
                many = cli(check, port, "read-multi", "7:0:2", "1:14:2", "99:0:1")
                lines = many.stdout.splitlines()
                expect(many.returncode == 0 and lines[:2] == [value[4:], value[:4]], f"{label}: read-multi reads both items", many)
                expect(
                    len(lines) == 3 and re.fullmatch(r"error 0x[0-9A-F]+", lines[2]) is not None,
                    f"{label}: read-multi reports the missing DB in hex",
                    many,
                )
                symbolic(check, port, server)
                subscriptions(check, port, server)
            missing = cli(["--insecure"], port, "read", "99", "0", "1")
            expect(missing.returncode == 1 and "PLC error 0x" in missing.stderr, "a read of a missing DB is refused", missing)
            wrong = cli(["--pin", "00" * 32], port, "browse")
            expect(wrong.returncode == 1, "a wrong pin exits 1", wrong)
            expect("does not match the pinned fingerprint" in wrong.stderr, "a wrong pin is reported", wrong)
            expect(wrong.stdout == "", "a wrong pin reads nothing", wrong)
        finally:
            server.stop()
        legitimation(Path(temporary), key_path, cert_path)
    print("all TLS integration checks passed")


if __name__ == "__main__":
    sys.exit(main())
