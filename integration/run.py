"""End-to-end test of the Lean client against the Python s7commplus emulator.

Starts integration/emulator.py, runs s7commplus-lean-cli against it, and checks each
result against the emulator's data and against the Python client. The checks run
against whole replies, against replies split into 8-byte fragments, and in V1
SessionKey sessions with split replies and a key of family 01, then of family 00. In the SessionKey pass both clients get key2
instead of drawing it, so that the session key they derive from key2 and the emulator's
challenge is the one the emulator holds. Each builds a real blob from the other random
draws and legitimates with a password, but the emulator cannot decrypt a blob, checks
only its key ids and flags, and accepts any legitimation answer; the blob and the
answer are checked by the known-answer tests.

usage: run.py
"""

import os
import re
import subprocess
import sys
from pathlib import Path

from s7commplus import Client

sys.path.insert(0, str(Path(__file__).resolve().parent))
from program_checks import program_checks
from sessionkey_emulator import KEY2, SESSION_KEY

ROOT = Path(__file__).resolve().parent.parent
CLI = ROOT / ".lake" / "build" / "bin" / ("s7commplus-lean-cli.exe" if os.name == "nt" else "s7commplus-lean-cli")


KEYED = False
PASSWORD = "secret"


def cli(port: int, *args: str, flags: tuple[str, ...] = ()) -> subprocess.CompletedProcess[str]:
    # --emulator: the emulator places keyed replies' IntegrityIds differently from a real
    # controller of the same key family (LeanS7CommPlus.responseIntegrity and
    # emulatorReplyIdFill; on family 00 only for EXPLORE and DeleteObject since
    # gijzelaerr/s7commplus-python#292 and #294), and its EXPLORE reply has no ExploreId before the objects,
    # plain or keyed. The ids' values are checked as a controller's: the request's id plus its
    # sequence number (gijzelaerr/s7commplus-python#288).
    prefix = ["--emulator", "--test-key2", KEY2.hex(), "--password", PASSWORD] if KEYED else ["--emulator"]
    return subprocess.run(
        [str(CLI), *prefix, *flags, "127.0.0.1", str(port), *args],
        capture_output=True, text=True, encoding="utf-8", timeout=60, check=False,
    )


def patch_python_authenticator() -> None:
    """Give the Python client key2; it builds the blob and derives the session key."""
    from s7commplus.v1_session_key.real_plc import authenticator

    original = authenticator.RealPlcAuthenticator.__init__

    def with_key2(self: authenticator.RealPlcAuthenticator, key1: bytes | None = None, key2: bytes | None = None) -> None:
        original(self, key1, KEY2)

    authenticator.RealPlcAuthenticator.__init__ = with_key2  # type: ignore[method-assign]


def expect(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    print(f"ok: {message}")


NOTIFICATIONS = 15


def alarm_checks(port: int) -> None:
    """Read the active alarms (the emulator has none) and see the emulator refuse an alarm
    subscription with CLASS_NOT_SUPPORTED, as it refuses the Python client's."""
    alarms = cli(port, "alarms")
    expect(alarms.returncode == 0 and alarms.stdout.strip() == "0 alarms", f"alarms: {alarms.stdout!r} {alarms.stderr!r}")
    refused = cli(port, "subscribe-alarms", "1")
    expect(refused.returncode != 0 and "0x800000000000fff1" in refused.stderr.lower(),
           f"the emulator refuses an alarm subscription: {refused.stderr.strip()!r}")
    after = cli(port, "read", "7", "0", "4")
    expect(after.stdout.strip() == "01020304", f"the session works after the refusal: {after.stdout!r}")


def subscription_checks(port: int, sessionkey: bool) -> None:
    """Subscribe with the Lean client, change a value with the Python client, see only that item again.

    More notifications than the initial credit limit (10): the Lean client must send credit
    updates, or the emulator stops notifying.
    """
    prefix = ["--emulator", "--test-key2", KEY2.hex(), "--password", PASSWORD] if sessionkey else ["--emulator"]
    items = ["0x8A0E0007:3:0:4", "0x8A0E0001:3:0:2", "0x8A0E0063:2"]
    process = subprocess.Popen(
        [str(CLI), *prefix, "127.0.0.1", str(port), "subscribe", str(NOTIFICATIONS), *items],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        assert process.stdout is not None
        first = process.stdout.readline().strip()
        expect(
            re.fullmatch(r"1=01020304 2=[0-9a-f]{4} 3=error 19", first) is not None,
            f"first notification carries every item: {first!r}",
        )
        client = Client()
        client.connect("127.0.0.1", port=port, password=PASSWORD if sessionkey else None)
        try:
            later = []
            for value in range(10, 10 + NOTIFICATIONS - 1):
                client.db_write(7, 0, bytes([value]) * 4)
                later.append(process.stdout.readline().strip())
            client.db_write(7, 0, b"\x01\x02\x03\x04")
        finally:
            client.disconnect()
        expect(
            later == [f"1={value:02x}{value:02x}{value:02x}{value:02x}" for value in range(10, 10 + NOTIFICATIONS - 1)],
            f"later notifications carry only the changed item, past the credit limit: {later[:2]!r}...",
        )
        _, stderr = process.communicate(timeout=30)
        expect(process.returncode == 0, f"subscribe unsubscribes and exits cleanly: {stderr.strip()!r}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()


DICTIONARIES = Path(__import__("s7commplus").__file__).resolve().parent / "zlib_dicts"
PLAIN_COMMENTS: list[str] = []


def unescape(field: str) -> str:
    return re.sub(r"\\(.)", lambda m: {"t": "\t", "n": "\n", "r": "\r"}.get(m.group(1), m.group(1)), field)


def comment_checks(port: int, sessionkey: bool) -> None:
    """comments: the Lean client resolves the emulator's documents as s7commplus get_comments() does."""
    lean = cli(port, "comments", str(DICTIONARIES))
    expect(lean.returncode == 0, f"comments: {lean.stderr!r}")
    lines = lean.stdout.splitlines()
    if sessionkey:
        # s7commplus does not explore for comments in a V1 SessionKey session; the Lean client does
        expect(lines == PLAIN_COMMENTS, f"comments in a SessionKey session agree with a plain one: {lines!r}")
        return
    client = Client()
    client.connect("127.0.0.1", port=port)
    try:
        comments = client.get_comments()
    finally:
        client.disconnect()
    python = [(name, language, text) for name in comments for language, text in comments._entries[name].items()]
    entries = [tuple(unescape(field) for field in line.split("\t")) for line in lines]
    expect(entries == python, f"comments agree with get_comments(): {entries!r} {python!r}")
    expect(("DB1.limits", "en-US", "Limits\ttab & line\nfeed") in entries and ("IArea.Drive.speed", "de-DE", "Drehzahl") in entries,
           f"comments resolve UDTs, FBs and areas: {entries!r}")
    PLAIN_COMMENTS[:] = lines


PLAIN_OBJECTS: list[str] = []


def program_object_checks(port: int, sessionkey: bool) -> None:
    """program-objects: the objects s7commplus program_objects() lists, in its order."""
    lean = cli(port, "program-objects")
    lines = lean.stdout.splitlines()
    expect(lean.returncode == 0 and len(lines) >= 4, f"program-objects: {lean.stdout!r} {lean.stderr!r}")
    if sessionkey:
        # s7commplus does not explore the program in a V1 SessionKey session; the Lean client does
        expect(lines == PLAIN_OBJECTS, f"program-objects in a SessionKey session agree with a plain one: {lines!r}")
        return
    client = Client()
    client.connect("127.0.0.1", port=port)
    try:
        objects = client.program_objects()
    finally:
        client.disconnect()
    from s7commplus.protocol import BlockLanguage

    def language(name: str | None) -> str:
        if name is None:
            return "-"
        return name.removeprefix("language ") if name.startswith("language ") else str(BlockLanguage[name].value)

    python = [
        f"0x{o.rid:X} {o.class_id} {'-' if o.block_number is None else o.block_number} {language(o.language)} "
        f"{int(o.knowhow_protected)} {int(o.unlinked)} {o.name}"
        for o in objects
    ]
    expect(lines == python, f"program-objects agrees with program_objects(): {lines!r} {python!r}")
    PLAIN_OBJECTS[:] = lines
    # properties: a block by its name or number is the block block-properties gives by its relation id
    kinds = {2574: "DB", 2578: "FB", 2579: "FC", 2647: "OB"}
    found = [o for o in objects if o.class_id in kinds]
    expect(len(found) >= 2, f"the emulator lists blocks: {lines!r}")
    for o in found:
        by_id = cli(port, "block-properties", f"0x{o.rid:X}")
        for block in (o.name, *([] if o.block_number is None else [str(o.block_number)])):
            by_name = cli(port, "properties", kinds[o.class_id], block)
            expect(
                (by_name.returncode, by_name.stdout) == (by_id.returncode, by_id.stdout),
                f"properties {kinds[o.class_id]} {block}: {by_name.stdout!r} {by_name.stderr!r} {by_id.stdout!r} {by_id.stderr!r}",
            )
    nothing = cli(port, "properties", "FB", "No such block")
    expect(nothing.returncode == 1 and "No FB named No such block" in nothing.stderr, f"an unknown block: {nothing.stderr!r}")


def ident_es_checks(port: int) -> None:
    """block-properties with the dictionaries: the IdentES fields s7commplus block_properties() reads."""
    client = Client()
    client.connect("127.0.0.1", port=port, password=PASSWORD if KEYED else None)
    try:
        expected = {number: client.block_properties(number) for number in (1, 7)}
    finally:
        client.disconnect()
    for number, props in expected.items():
        lean = cli(port, "block-properties", f"0x8A0E{number:04X}", str(DICTIONARIES))
        fields = dict(line.split(" ", 1) for line in lean.stdout.splitlines())
        python = {
            "author": props.author, "family": props.family, "user-defined-id": props.user_defined_id,
            "version": props.version, "datablock-type": props.datablock_type,
            "db-kind": None if props.db_kind is None else props.db_kind.value, "db-type-name": props.db_type_name,
            "db-type-number": None if props.db_type_number is None else str(props.db_type_number),
        }
        mine = {key: fields.get(key) for key in python}
        expect(lean.returncode == 0 and mine == python, f"block-properties DB{number} with IdentES agrees: {mine!r} {python!r}")
    expect(expected[1].db_kind is not None and expected[1].db_kind.value == "instance" and expected[1].author == "Gijs",
           f"DB1's IdentES decides its kind: {expected[1]!r}")


def explore_xml_checks(port: int) -> None:
    """explore-xml: the first document s7commplus explore_xml() finds in an EXPLORE reply."""
    client = Client()
    client.connect("127.0.0.1", port=port, password=PASSWORD if KEYED else None)
    try:
        expected = {rid: client.explore_xml(rid) for rid in (0x8A0E0001, 0x8A0E0007, 0x8A120001, 0x89FD0001, 3)}
    finally:
        client.disconnect()
    for rid, text in expected.items():
        lean = cli(port, "explore-xml", f"0x{rid:08X}", str(DICTIONARIES))
        python = "none" if text is None else text.replace("\\", "\\\\").replace("\t", "\\t").replace("\n", "\\n").replace("\r", "\\r")
        expect(lean.returncode == 0 and lean.stdout.rstrip("\n") == python,
               f"explore-xml 0x{rid:08X} agrees with explore_xml(): {lean.stdout[:80]!r} {python[:80]!r} {lean.stderr!r}")
    expect(any(text for text in expected.values()), f"explore_xml() finds a document: {expected!r}")


def reconnect_checks() -> None:
    """reconnect, auto-reconnect and resubscribe against an emulator that resets the connection
    after every read, as s7commplus's reconnect(), auto_reconnect and resubscribe() behave."""
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), "--rst-after-read"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())
        twice = ["read", "1", "2", "4", ";", "read", "1", "2", "4"]
        dropped = cli(port, *twice)
        expect(dropped.returncode != 0 and dropped.stdout == "02030405\n",
               f"a second read after the reset fails without auto-reconnect: {dropped.stdout!r} {dropped.stderr!r}")
        retried = cli(port, *twice, flags=("--auto-reconnect",))
        expect(retried.returncode == 0 and retried.stdout == "02030405\n02030405\n",
               f"auto-reconnect runs the read again on a new session: {retried.stdout!r} {retried.stderr!r}")
        manual = cli(port, "read", "1", "2", "4", ";", "reconnect", ";", "read", "1", "2", "4")
        expect(manual.returncode == 0 and manual.stdout == "02030405\n02030405\n",
               f"reconnect opens a new session: {manual.stdout!r} {manual.stderr!r}")
        write = cli(port, "read", "1", "2", "4", ";", "write", "1", "0", "aa", flags=("--auto-reconnect",))
        expect(write.returncode != 0 and write.stdout == "02030405\n",
               f"auto-reconnect never runs a write again: {write.stdout!r} {write.stderr!r}")
        recent = cli(port, *twice, ";", "read", "1", "2", "4", flags=("--auto-reconnect",))
        expect(recent.returncode != 0 and recent.stdout == "02030405\n02030405\n",
               f"no second automatic reconnect within a second: {recent.stdout!r} {recent.stderr!r}")

        python = Client()
        python.connect("127.0.0.1", port=port, auto_reconnect=True)
        try:
            reads = [python.db_read(1, 2, 4).hex() for _ in range(2)]
        finally:
            python.disconnect()
        expect(reads == ["02030405", "02030405"], f"s7commplus's auto_reconnect reads twice the same way: {reads!r}")
        items = ["0x8A0E0007:3:0:4", "0x8A0E0001:3:0:2"]
        resub = cli(port, "subscribe-reconnect", "1", *items)
        lines = resub.stdout.splitlines()
        expect(resub.returncode == 0 and len(lines) == 3 and lines[0] == lines[2] and lines[1].startswith("restored "),
               f"resubscribe recreates the subscription on the new session: {lines!r} {resub.stderr!r}")
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_checks(max_response_pdu: int | None, sessionkey: bool = False) -> None:
    global KEYED
    KEYED = sessionkey
    arguments = ([] if max_response_pdu is None else [str(max_response_pdu)]) + (["--sessionkey"] if sessionkey else [])
    print(f"emulator max_response_pdu={max_response_pdu} sessionkey={sessionkey}")
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), *arguments],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())

        read = cli(port, "read", "1", "2", "4")
        expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"read DB1.2..6: {read.stdout!r} {read.stderr!r}")
        whole = cli(port, "read", "1", "0", "16")
        expect(whole.stdout.strip() == bytes(range(16)).hex(), f"read DB1.0..16: {whole.stdout!r} {whole.stderr!r}")

        write = cli(port, "write", "1", "0", "aabb")
        expect(write.returncode == 0, f"write DB1.0..2: {write.stderr!r}")
        after = cli(port, "read", "1", "0", "4")
        expect(after.stdout.strip() == "aabb0203", f"read after write: {after.stdout!r}")

        # Several items per request: two per request forces three requests, and the
        # missing DB99 and the range past the end of DB1 fail on their own.
        multi_items = ["1:0:4", "7:0:4", "99:0:1", "1:12:4", "1:14:4"]
        multi = cli(port, "--max-items", "2", "read-multi", *multi_items)
        lines = multi.stdout.splitlines()
        expect(
            multi.returncode == 0 and lines[:2] == ["aabb0203", "00000000"] and lines[3] == "0c0d0e0f"
            and lines[2].startswith("error ") and lines[4].startswith("error ") and len(lines) == 5,
            f"read-multi over three requests: {multi.stdout!r} {multi.stderr!r}",
        )
        one = cli(port, "--max-items", "0", "--max-request-bytes", "0", "read-multi", *multi_items)
        expect(one.stdout == multi.stdout, f"read-multi in one request agrees: {one.stdout!r}")
        too_large = cli(port, "--max-request-bytes", "50", "read-multi", "1:0:4")
        expect(too_large.returncode != 0 and "alone needs" in too_large.stderr, f"an item too large is refused: {too_large.stderr.strip()!r}")
        written = cli(port, "--max-items", "1", "write-multi", "7:0:0102", "99:0:aa", "7:2:0304")
        expect(
            written.returncode == 0 and written.stdout.splitlines()[0] == "ok" and written.stdout.splitlines()[2] == "ok"
            and written.stdout.splitlines()[1].startswith("error "),
            f"write-multi over three requests: {written.stdout!r} {written.stderr!r}",
        )
        back = cli(port, "read", "7", "0", "4")
        expect(back.stdout.strip() == "01020304", f"read after write-multi: {back.stdout!r}")
        lids_written = cli(port, "--max-items", "1", "write-lids-multi", "0x8A0E0007:3:0:2=0a0b", "0x8A0E0001:10=00")
        lid_written = lids_written.stdout.splitlines()
        expect(
            lids_written.returncode == 0 and len(lid_written) == 2 and lid_written[0] == "ok" and lid_written[1].startswith("error "),
            f"write-lids-multi: {lids_written.stdout!r} {lids_written.stderr!r}",
        )
        lid_back = cli(port, "read", "7", "0", "4")
        expect(lid_back.stdout.strip() == "0a0b0304", f"read after write-lids-multi: {lid_back.stdout!r}")
        lids_multi = cli(port, "--max-items", "2", "read-lids-multi", "0x8A0E0001:3:0:4", "0x8A0E0001:10", "0x8A0E0007:3:0:4")
        lid_lines = lids_multi.stdout.splitlines()
        expect(
            lids_multi.returncode == 0 and len(lid_lines) == 3 and lid_lines[0] == "0x14 aabb0203"
            and lid_lines[1].startswith("error ") and lid_lines[2] == "0x14 0a0b0304",
            f"read-lids-multi: {lids_multi.stdout!r} {lids_multi.stderr!r}",
        )

        # read-lids: the emulator resolves only the ClassicBlob path [3, start, size] and
        # answers any other LID path with an item error.
        lids = cli(port, "read-lids", "0x8A0E0001", "3", "0", "4")
        expect(lids.returncode == 0 and lids.stdout.strip() == "0x14 aabb0203", f"read-lids DB1 [3, 0, 4]: {lids.stdout!r} {lids.stderr!r}")
        member = cli(port, "read-lids", "0x8A0E0001", "10")
        expect(member.returncode != 0 and "PLC error" in member.stderr, f"read-lids of a member path fails: {member.stderr.strip()!r}")

        browse = cli(port, "browse")
        expect(browse.returncode == 0 and browse.stdout.split("\n")[:2] == ["1 DB1", "7 DB7"], f"browse: {browse.stdout!r}")
        role = cli(port, "browse", flags=("--session-role", "2"))
        expect(role.returncode == 0 and role.stdout == browse.stdout, f"browse with a session role: {role.stdout!r} {role.stderr!r}")
        expect(cli(port, "browse", flags=("--session-role", "4294967296")).returncode == 2, "a session role is a UInt32")
        # cpu-state: the emulator's theCPUexecUnit carries the operating-state struct (RUN).
        state = cli(port, "cpu-state")
        expect(state.returncode == 0 and state.stdout.strip() == "RUN", f"cpu-state: {state.stdout!r} {state.stderr!r}")
        # station-name and network-parameters: the emulator's defaults.
        named = cli(port, "station-name")
        expect(named.returncode == 0 and named.stdout == "PLC_1\n", f"station-name: {named.stdout!r} {named.stderr!r}")
        interface = cli(port, "network-parameters")
        expect(
            interface.returncode == 0 and interface.stdout.splitlines() == [
                "address 192.168.0.1", "mask 255.255.255.0", "router 0.0.0.0", "device-name plc_1"],
            f"network-parameters: {interface.stdout!r} {interface.stderr!r}",
        )
        # block-properties: DB1 with the emulator's IdentES document, DB7 with texts and without one.
        db1 = cli(port, "block-properties", "0x8A0E0001")
        expect(
            db1.returncode == 0 and db1.stdout.splitlines()[:6] == [
                "type DB", "name DB1", "number 1", "language 5", "load-memory 4112", "work-memory 16"]
            and "type-info 0x92000001" in db1.stdout and "db-kind" not in db1.stdout,
            f"block-properties DB1: {db1.stdout!r} {db1.stderr!r}",
        )
        db7 = cli(port, "block-properties", "0x8A0E0007")
        lines = db7.stdout.splitlines()
        expect(
            db7.returncode == 0 and "title 1033 Recipe data" in lines and "title 1031 Rezeptdaten" in lines
            and "comment 1033 Set by the HMI" in lines and lines[-1] == "db-kind global",
            f"block-properties DB7: {db7.stdout!r} {db7.stderr!r}",
        )
        missing = cli(port, "block-properties", "0x8A0E0009")
        expect(missing.returncode != 0 and "return value" in missing.stderr, f"block-properties of a missing DB fails: {missing.stderr.strip()!r}")
        # identify: the emulator's default I&M records and module name; it refuses the I&M3
        # read, which leaves that field out. clock: its default time.
        identify = cli(port, "identify")
        expect(
            identify.returncode == 0 and identify.stdout.splitlines() == [
                "order-number 6ES7 215-1AG40-0XB0", "serial-number S C-EMULATOR0001", "hardware-revision 5",
                "firmware V4.2.0", "plant-designation Plant", "location Location",
                "installation-date 2026-01-01 00:00", "module-name PLC_1"],
            f"identify: {identify.stdout!r} {identify.stderr!r}",
        )
        clock = cli(port, "clock")
        expect(clock.returncode == 0 and clock.stdout.strip() == "1796000000000000000", f"clock: {clock.stdout!r} {clock.stderr!r}")

        if sessionkey:
            # Without --emulator the client expects a key-family-01 controller, which ends
            # its challenge-read reply with the IntegrityId (here 3: one plus the sequence
            # number 2) and four zero bytes. The emulator sends the same id with no fill
            # after it, so the session setup's challenge read is refused for its layout.
            controller = subprocess.run(
                [str(CLI), "--test-key2", KEY2.hex(), "--password", PASSWORD, "127.0.0.1", str(port),
                 "read", "1", "0", "4"],
                capture_output=True, text=True, timeout=60, check=False,
            )
            expect(
                controller.returncode != 0 and "reply does not end with IntegrityId 3" in controller.stderr,
                f"a controller-profile session with the emulator refuses its reply layout: {controller.stderr.strip()!r}",
            )
            # The emulator answers the renewal's SecurityKey write with a generic error
            # frame; the Lean client refuses it, keeps the old key and closes.
            renewed = cli(port, "read", "1", "0", "4", flags=("--renew",))
            expect(
                renewed.returncode != 0 and "did not accept the renewed SessionKey" in renewed.stderr,
                f"renewal against the emulator is refused: {renewed.stderr.strip()!r}",
            )

        missing = cli(port, "read", "99", "0", "1")
        expect(missing.returncode != 0, f"read of a missing DB fails: {missing.stderr.strip()!r}")

        again = cli(port, "--max-items", "2", "read-multi", *multi_items)
        lean_multi = [line.split()[0] for line in again.stdout.splitlines()]
        # Differential: the Python client sees the same data the Lean client wrote.
        client = Client()
        client.connect("127.0.0.1", port=port, password=PASSWORD if sessionkey else None)
        if sessionkey:
            expect(client._connection._session_key == SESSION_KEY, "Python client runs a SessionKey session")
        try:
            expect(client.db_read(1, 0, 4).hex() == after.stdout.strip(), "Python client agrees on DB1.0..4")
            ranges = [tuple(int(part) for part in item.split(":")) for item in multi_items]
            python_multi = [value.hex() if value else "error" for value in client.db_read_multi(ranges)]
            client.db_write(7, 0, b"\x01\x02\x03\x04")
        finally:
            client.disconnect()
        mine = cli(port, "read", "7", "0", "4")
        expect(mine.stdout.strip() == "01020304", f"Lean client reads the Python client's write: {mine.stdout!r}")
        expect(python_multi == lean_multi, f"Python db_read_multi agrees with read-multi: {python_multi!r}")
        comment_checks(port, sessionkey)
        ident_es_checks(port)
        if not sessionkey:
            explore_xml_checks(port)
        program_object_checks(port, sessionkey)
        program_checks(cli, expect, port, sessionkey)
        subscription_checks(port, sessionkey)
        alarm_checks(port)
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_family00_checks() -> None:
    """A SessionKey session with a key of family 00 (S7-1500), split replies.

    Since gijzelaerr/s7commplus-python#292 the emulator ends its family-00 read, write and
    SetVariable replies with the IntegrityId and four zero bytes, as a CPU 1512SP F-1 PN
    FW V1.8.4 does, so the controller profile reads and writes too; only its EXPLORE
    reply, without an ExploreId, still needs --emulator.
    """
    global KEYED
    KEYED = True
    print("emulator max_response_pdu=8 sessionkey=True family=00")
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), "8", "--sessionkey", "--family00"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())
        read = cli(port, "read", "1", "2", "4")
        expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"family 00: read DB1.2..6: {read.stdout!r} {read.stderr!r}")
        write = cli(port, "write", "1", "0", "aabb")
        expect(write.returncode == 0, f"family 00: write DB1.0..2: {write.stderr!r}")
        after = cli(port, "read", "1", "0", "4")
        expect(after.stdout.strip() == "aabb0203", f"family 00: read after write: {after.stdout!r}")
        multi = cli(port, "--max-items", "1", "read-multi", "1:0:2", "99:0:1", "7:0:4")
        lines = multi.stdout.splitlines()
        expect(
            multi.returncode == 0 and len(lines) == 3 and lines[0] == "aabb" and lines[1].startswith("error ") and lines[2] == "00000000",
            f"family 00: read-multi: {multi.stdout!r} {multi.stderr!r}",
        )
        written = cli(port, "--max-items", "1", "write-multi", "7:0:0102", "7:2:0304")
        expect(written.returncode == 0 and written.stdout.split() == ["ok", "ok"], f"family 00: write-multi: {written.stdout!r} {written.stderr!r}")
        browse = cli(port, "browse")
        expect(browse.returncode == 0 and browse.stdout.split("\n")[:2] == ["1 DB1", "7 DB7"], f"family 00: browse: {browse.stdout!r}")
        state = cli(port, "cpu-state")
        expect(state.returncode == 0 and state.stdout.strip() == "RUN", f"family 00: cpu-state: {state.stdout!r} {state.stderr!r}")

        def controller(*args: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [str(CLI), "--test-key2", KEY2.hex(), "--password", PASSWORD, "127.0.0.1", str(port), *args],
                capture_output=True, text=True, timeout=60, check=False,
            )

        # The controller profile: the read, write and SetVariable replies end as an
        # S7-1500's; the EXPLORE reply has no ExploreId, so the id is not where it reads it.
        read = controller("read", "7", "0", "4")
        expect(read.returncode == 0 and read.stdout.strip() == "01020304", f"family 00, controller profile: read: {read.stdout!r} {read.stderr!r}")
        write = controller("write", "7", "0", "0a0b")
        expect(write.returncode == 0, f"family 00, controller profile: write: {write.stderr!r}")
        refused = controller("browse")
        expect(
            refused.returncode != 0 and "reply IntegrityId" in refused.stderr,
            f"family 00, controller profile: the EXPLORE reply is refused: {refused.stderr.strip()!r}",
        )

        client = Client()
        client.connect("127.0.0.1", port=port, password=PASSWORD)
        try:
            expect(client._connection._session_key == SESSION_KEY, "family 00: Python client runs a SessionKey session")
            expect(client.db_read(7, 0, 4).hex() == "0a0b0304", "family 00: Python client reads the Lean client's write")
            client.db_write(7, 0, b"\x05\x06")
        finally:
            client.disconnect()
        mine = cli(port, "read", "7", "0", "2")
        expect(mine.stdout.strip() == "0506", f"family 00: Lean client reads the Python client's write: {mine.stdout!r}")
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_plcsim_checks(max_response_pdu: int | None) -> None:
    """A SessionKey session with a PLCSIM key (family 03): 216-byte blob, no activation,
    the S7-1500's elements 315-318 in the echo, a 284-byte legitimation and no renewal.

    The emulator cannot open the blob; it holds the session key derived from KEY2, so the
    client passes KEY2 as its key1 (PLCSIM derives the session key from key1). The blob
    and legitimation bytes are checked against Python by the fuzz kinds plcsimblob and
    plcsimlegit.
    """
    print(f"emulator max_response_pdu={max_response_pdu} sessionkey=True family=03")
    arguments = ([] if max_response_pdu is None else [str(max_response_pdu)]) + ["--sessionkey", "--plcsim"]
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), *arguments],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())

        def plcsim(
            *args: str, key: bytes = KEY2, password: str | None = PASSWORD, options: tuple[str, ...] = ()
        ) -> subprocess.CompletedProcess[str]:
            # The CLI takes its flags in this order: --test-key2, --password, --renew, then the rest.
            flags = ["--emulator", "--test-key2", key.hex()] + ([] if password is None else ["--password", password]) + list(options)
            return subprocess.run(
                [str(CLI), *flags, "127.0.0.1", str(port), *args], capture_output=True, text=True, timeout=60, check=False
            )

        read = plcsim("read", "1", "2", "4", password=None)
        expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"family 03: read DB1.2..6: {read.stdout!r} {read.stderr!r}")
        read = plcsim("read", "1", "2", "4")
        expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"family 03: read after legitimation: {read.stdout!r} {read.stderr!r}")
        write = plcsim("write", "1", "0", "aabb")
        expect(write.returncode == 0, f"family 03: write DB1.0..2: {write.stderr!r}")
        after = plcsim("read", "1", "0", "4")
        expect(after.stdout.strip() == "aabb0203", f"family 03: read after write: {after.stdout!r}")
        multi = plcsim("read-multi", "1:0:2", "99:0:1", "7:0:4", options=("--max-items", "1"))
        lines = multi.stdout.splitlines()
        expect(
            multi.returncode == 0 and len(lines) == 3 and lines[0] == "aabb" and lines[1].startswith("error ") and lines[2] == "00000000",
            f"family 03: read-multi: {multi.stdout!r} {multi.stderr!r}",
        )
        written = plcsim("write-multi", "7:0:0102", "7:2:0304", options=("--max-items", "1"))
        expect(written.returncode == 0 and written.stdout.split() == ["ok", "ok"], f"family 03: write-multi: {written.stdout!r} {written.stderr!r}")
        browse = plcsim("browse")
        expect(browse.returncode == 0 and browse.stdout.split("\n")[:2] == ["1 DB1", "7 DB7"], f"family 03: browse: {browse.stdout!r}")
        renew = plcsim("read", "1", "0", "4", options=("--renew",))
        expect(renew.returncode != 0 and "renewal" in renew.stderr, f"family 03: renewal refused: {renew.stderr!r}")
        wrong = plcsim("read", "1", "0", "4", key=bytes(24), password=None)
        expect(wrong.returncode != 0, f"family 03: a wrong key1 gets no session: {wrong.stdout!r} {wrong.stderr!r}")
        short = plcsim("read", "1", "0", "4", key=bytes(23), password=None)
        expect(short.returncode != 0 and "24 bytes" in short.stderr, f"family 03: a short key1 is refused: {short.stderr!r}")
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_blob_key_checks() -> None:
    """A CPU 1215C on FW V4.0: it advertises no key, so the client probes the S7-1200 keys, and
    it verifies frames with the key inside the blob (gijzelaerr/s7commplus-python#335)."""
    print("emulator sessionkey=True blob-key-signs=True")
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), "--sessionkey", "--blob-key-signs"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())
        for args, expected in ((("read", "1", "2", "4"), "02030405"), (("write", "7", "0", "aabb"), None), (("read", "7", "0", "2"), "aabb")):
            result = subprocess.run(
                [str(CLI), "--emulator", "--test-key2", KEY2.hex(), "127.0.0.1", str(port), *args],
                capture_output=True, text=True, timeout=60, check=False,
            )
            expect(
                result.returncode == 0 and (expected is None or result.stdout.strip() == expected),
                f"S7-1200 FW V4.0 without a key id: {' '.join(args)}: {result.stdout!r} {result.stderr!r}",
            )
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_high_oms_checks() -> None:
    """An S7-1200 that reports SystemOMS 897: it accepts a password only after a session setup that
    echoed 704 (gijzelaerr/s7commplus-python#353), and a client without one echoes 897."""
    print("emulator sessionkey=True high-oms=True")
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), "--sessionkey", "--high-oms"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())
        for flags in (["--password", PASSWORD], []):
            result = subprocess.run(
                [str(CLI), "--emulator", "--test-key2", KEY2.hex(), *flags, "127.0.0.1", str(port), "read", "1", "2", "4"],
                capture_output=True, text=True, timeout=60, check=False,
            )
            expect(
                result.returncode == 0 and result.stdout.strip() == "02030405",
                f"SystemOMS 897, {'a' if flags else 'no'} password: {result.stdout!r} {result.stderr!r}",
            )
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def main() -> None:
    reconnect_checks()
    run_checks(None)
    run_checks(8)
    patch_python_authenticator()
    run_checks(8, sessionkey=True)
    run_family00_checks()
    run_blob_key_checks()
    run_high_oms_checks()
    run_plcsim_checks(None)
    run_plcsim_checks(8)
    print("integration: all checks passed")


if __name__ == "__main__":
    main()
