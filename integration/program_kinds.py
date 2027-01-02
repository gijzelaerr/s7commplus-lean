"""The fuzzer's kinds of the program's texts, alarm classes, folders, limits, snapshots, traces and block watches.

fuzz.py compares them as its other kinds, and conformance.py takes their seeds. DecodeMain.lean describes what each
kind's answer holds.
"""

import datetime
import random
import struct
import xml.etree.ElementTree as ET
import zlib
from collections.abc import Callable

from s7commplus import alarm, cpu_limits, cpu_usage, program_structure, snapshot, text_library, trace, vlq
from s7commplus.block_properties import block_type_of, failsafe_from_class_flags
from s7commplus.codec import parse_or_raise_for_return_value
from s7commplus.protocol import Ids, ProtocolVersion
from s7commplus.subscription import parse_subscription_notification


class Reader:
    """Numbers and texts of a spec, one after another."""

    def __init__(self, data: bytes) -> None:
        self.data, self.offset = data, 0

    def number(self, size: int) -> int:
        self.offset += size
        if self.offset > len(self.data):
            raise ValueError("truncated")
        return int.from_bytes(self.data[self.offset - size : self.offset], "big")

    def text(self) -> str:
        size = self.number(2)
        self.offset += size
        if self.offset > len(self.data):
            raise ValueError("truncated")
        return self.data[self.offset - size : self.offset].decode()

    def finish(self) -> None:
        if self.offset != len(self.data):
            raise ValueError("bytes left over")

    def raw(self) -> bytes:
        size = self.number(2)
        self.offset += size
        if self.offset > len(self.data):
            raise ValueError("truncated")
        return self.data[self.offset - size : self.offset]

    def rest(self) -> bytes:
        return self.data[self.offset :]


def _hex(text: str) -> str:
    return text.encode("utf-8", errors="replace").hex()


def _opt(value: object) -> str:
    return "-" if value is None else str(int(value)) if isinstance(value, bool) else str(value)


def _reply(data: bytes) -> bytes:
    """An EXPLORE reply, refused as the clients refuse it."""
    parse_or_raise_for_return_value(data, "EXPLORE")
    return data


def _language(data: bytes) -> tuple[int, bytes]:
    return Reader(data).number(2), _reply(data[2:])


def text_lists(data: bytes) -> str:
    language, reply = _language(data)
    return ";".join(
        f"{found.number}/{found.language_id}/" + ",".join(f"{value}={_hex(text)}" for value, text in sorted(found.texts.items()))
        for found in text_library.parse_text_lists(reply, language)
    )


def alarm_texts(data: bytes) -> str:
    language, reply = _language(data)
    return ";".join(
        f"{number}/" + "/".join(_hex(part) for part in (texts.info_text, texts.alarm_text, *texts.additional_texts))
        for number, texts in sorted(text_library.parse_alarm_texts(reply, language).items())
    )


def alarm_classes(data: bytes) -> str:
    def names(texts: dict[int, str]) -> str:
        return ",".join(f"{lcid}={_hex(name)}" for lcid, name in texts.items())

    return ";".join(
        "/".join([str(c.id), _hex(c.name), _opt(c.priority), _opt(c.acknowledge), names(c.display_names), names(c.short_names)])
        for c in alarm.parse_alarm_classes(_reply(data))
    )


def hmi_info(data: bytes) -> str:
    info = alarm.parse_hmi_info(data)
    if info is None:
        raise ValueError("no HMI information")
    return "/".join(map(_opt, (info.syntax_id, info.version, info.client_alarm_id, info.priority, info.alarm_class, info.producer,
                               info.group_id, info.flags)))


def list_text(data: bytes) -> str:
    reader = Reader(data)
    language = reader.number(2)
    names = dict(text_library.PRODIAG_TEXT_LISTS)
    for _ in range(reader.number(1)):
        name = reader.text()
        names.setdefault(name, reader.number(2))
    lists = tuple(
        text_library.TextList(reader.number(2), reader.number(2), {reader.number(2): reader.raw().decode("utf-8", errors="replace")})
        for _ in range(reader.number(1))
    )
    values = [alarm._Blob(reader.number(4), reader.raw()) for _ in range(reader.number(1))]
    text = reader.rest().decode("utf-8", errors="replace")
    return _hex(alarm._interpolate_associated_values(text, values, text_library.TextLists((), lists, names), language))


def program(data: bytes) -> str:
    found = program_structure.parse_program_structure(_reply(data))

    def folder(names: tuple[str, ...]) -> str:
        return ">".join(map(_hex, names))

    blocks = ";".join(
        f"{b.relation_id}/{b.number}/" + "/".join(map(_hex, (b.name, b.block_type, b.subtype, b.language, b.modified))) + f"/{folder(b.folder)}"
        for b in found.blocks
    )
    return blocks + "|" + ";".join(f"{_hex(t.name)}/{_hex(t.modified)}/{folder(t.folder)}" for t in found.tag_tables)


def cpu_variables(data: bytes) -> str:
    reader = Reader(data)
    what = reader.number(1)
    if what == 0:
        variables = cpu_usage.CYCLE_TIME_VARIABLES
        times = cpu_usage.variables_from_reply(reader.rest(), variables, "read")
        order = (Ids.CPU_EXEC_UNIT_CURRENT_CYCLE_TIME, Ids.CPU_EXEC_UNIT_SHORTEST_CYCLE_TIME, Ids.CPU_EXEC_UNIT_LONGEST_CYCLE_TIME,
                 Ids.CPU_EXEC_UNIT_MINIMUM_CYCLE_TIME, Ids.CPU_EXEC_UNIT_CYCLE_MONITORING_TIME)
        return "/".join(_opt(times.get(variable)) for variable in order)
    if what == 1:
        count = range(len(cpu_limits.LIMIT_VARIABLES))
        found = cpu_limits.limits_from_values(cpu_usage.variables_from_reply(reader.rest(), count, "read"))
        return "/".join(map(_opt, (found.tags_per_read, found.tags_per_write, found.subscriptions, found.subscriptions_free,
                                   found.subscribed_tags, found.subscribed_tags_free, found.subscription_memory,
                                   found.subscription_memory_free)))
    if what != 2:
        raise ValueError("what")
    values = cpu_usage.variables_from_reply(reader.raw(), cpu_usage.MEMORY_VARIABLES, "read")
    usage = cpu_usage.memory_usage_from_values(values | cpu_usage.variables_from_reply(reader.rest(), cpu_usage.MEMORY_CARD_VARIABLES))
    return "/".join("-" if area is None else f"{area.total}:{area.used}"
                    for area in (usage.load, usage.work, usage.code, usage.data, usage.retain))


def snapshot_value(data: bytes) -> str:
    what, reply = Reader(data).number(1), data[1:]
    if what == 0:
        return str(snapshot.layout_from_replies(reply, _STAMP_REPLY, 1)[0])
    if what == 1:
        return str(snapshot.layout_from_replies(_TYPE_INFO_REPLY, reply, 1)[1])
    if what == 2:
        return snapshot.part_from_reply(reply, 1, 3).hex()
    if what == 3:
        return str(snapshot.part_size_from_reply(reply, 1, 3))
    raise ValueError("what")


def _microseconds(moment: datetime.datetime | None) -> str:
    if moment is None:
        return "-"
    return str((moment - datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)) // datetime.timedelta(microseconds=1))


def traces(data: bytes) -> str:
    return ";".join(
        "/".join([str(t.object_id), _hex(t.name), _opt(t.enabled), _opt(t.permanent), _microseconds(t.created), _opt(t.buffer_size),
                  t.request.hex(), t.trigger.hex(), t.interpretation.hex(), t.client_data.hex(), t.result.hex(), t.samples.hex(),
                  str(int(t.completed))])
        for t in trace.parse_traces(_reply(data))
    )


def measurements(data: bytes) -> str:
    return ";".join(
        "/".join([str(t.object_id), _hex(t.name), _microseconds(t.activated), _microseconds(t.saved), _opt(t.sequence_number),
                  _opt(t.buffer_size), t.request.hex(), t.trigger.hex(), t.interpretation.hex(), t.result.hex(), t.samples.hex()])
        for t in trace.parse_stored_traces(_reply(data))
    )


def watch(data: bytes) -> str:
    offset, body = Reader(data).number(2), data[2:]
    result = trace.watch_result(parse_subscription_notification(b"\x72\x01" + struct.pack(">H", len(body)) + body))

    def at(read: Callable[[int], object]) -> str:
        try:
            return _opt(read(offset))
        except (IndexError, ValueError, struct.error):
            return "end"

    return "/".join([str(result.sequence_number), _opt(result.enabled), result.data.hex(), at(result.rlo), at(result.executions)])


def job_request(data: bytes) -> str:
    reader = Reader(data)
    what = reader.number(1)

    def version() -> int:
        return (ProtocolVersion.V1, ProtocolVersion.V2)[reader.number(1)]

    def path() -> tuple[int, tuple[int, ...]]:
        return reader.number(4), tuple(reader.number(4) for _ in range(reader.number(1)))

    if what == 0:
        form = version()
        payload = cpu_usage.variables_read_payload(*path(), form)
    elif what == 1:
        payload = snapshot._build_get_var_substreamed_payload(*path())
    elif what == 2:
        return snapshot._build_set_var_substreamed_payload(*path(), reader.rest()).hex()
    elif what == 3:
        payload = cpu_limits.limits_read_payload(version())
    elif what == 4:
        name, request, trigger, interpretation = reader.text(), reader.raw(), reader.raw(), reader.raw()
        size, flags = reader.number(4), reader.number(1)
        if flags > 3:
            raise ValueError("flags")
        client_data = reader.raw() if flags & 1 else None
        payload = trace.create_trace_payload(name, request, trigger, interpretation, size, client_data, bool(flags & 2))
    elif what == 5:
        payload = trace.create_watch_payload(reader.number(4), reader.text(), reader.raw(), reader.raw())
    elif what == 6:
        payload = trace.create_watch_subscription_payload(reader.number(4), reader.number(4), reader.number(4), reader.text())
    else:
        raise ValueError("what")
    reader.finish()
    return payload.hex()


def block_type(data: bytes) -> str:
    reader = Reader(data)
    class_id, rid, class_flags = reader.number(4), reader.number(4), reader.number(4)
    reader.finish()
    return f"{_opt(block_type_of(class_id, rid))}/{_opt(failsafe_from_class_flags(class_flags))}"


PROGRAM_KINDS: dict[str, Callable[[bytes, int], tuple[object, int]]] = {
    "textlists": lambda data, offset: (text_lists(data), 0),
    "alarmtexts": lambda data, offset: (alarm_texts(data), 0),
    "languages": lambda data, offset: (",".join(map(str, text_library.parse_languages(_reply(data)))), 0),
    "listnames": lambda data, offset: (
        ",".join(f"{_hex(name)}={number}" for name, number in text_library.parse_text_list_names(_reply(data)).items()), 0),
    "alarmclasses": lambda data, offset: (alarm_classes(data), 0),
    "hmiinfo": lambda data, offset: (hmi_info(data), 0),
    "listtext": lambda data, offset: (list_text(data), 0),
    "program": lambda data, offset: (program(data), 0),
    "cpuvars": lambda data, offset: (cpu_variables(data), 0),
    "snapvalue": lambda data, offset: (snapshot_value(data), 0),
    "traces": lambda data, offset: (traces(data), 0),
    "measurements": lambda data, offset: (measurements(data), 0),
    "watch": lambda data, offset: (watch(data), 0),
    "jobrequest": lambda data, offset: (job_request(data), 0),
    "blocktype": lambda data, offset: (block_type(data), 0),
}


# -- Inputs --

_HEAD = b"\x00\x00\x00\x00\x40\x0b"  # ReturnValue, ExploreId and IntegrityId
_STAMP_REPLY = b"\x00\x00\x00\x05\x01"
_TYPE_INFO_REPLY = b"\x00\x00\x00\x12" + struct.pack(">I", 0x91000001)
NAMES = ["", "Pump", "Förderer", "机器", "a/b", "x" * 40]


def _attribute(number: int, value: bytes) -> bytes:
    return b"\xa3" + vlq.encode_uint32_vlq(number) + value


def _blob(data: bytes) -> bytes:
    return b"\x00\x14\x00" + vlq.encode_uint32_vlq(len(data)) + data


def _blobs(parts: list[bytes]) -> bytes:
    return b"\x10\x14" + bytes([len(parts)]) + b"".join(b"\x00" + vlq.encode_uint32_vlq(len(part)) + part for part in parts)


def _sparse(parts: list[bytes]) -> bytes:
    return b"\x40\x14" + b"".join(
        vlq.encode_uint32_vlq(key) + b"\x00" + vlq.encode_uint32_vlq(len(part)) + part for key, part in enumerate(parts, 1)) + b"\x00"


def _object(rid: int, class_id: int, attributes: list[bytes], children: list[bytes] = ()) -> bytes:
    return b"\xa1" + struct.pack(">I", rid) + vlq.encode_uint32_vlq(class_id) + b"\x00\x00" + b"".join(attributes) + b"".join(children) + b"\xa2"


def _explored(body: bytes) -> bytes:
    return _HEAD + body + bytes(4)


def _changed(rng: random.Random, data: bytes) -> bytes:
    """The data, now and then with one byte changed."""
    if not data or rng.random() < 0.7:
        return data
    at = rng.randrange(len(data))
    return data[:at] + bytes([rng.randrange(256)]) + data[at + 1 :]


def _name(rng: random.Random) -> str:
    return rng.choice(NAMES)


def random_library(rng: random.Random) -> tuple[str, bytes]:
    language = rng.choice([0, 1031, 1033])
    numbers = [1, 2, 7, 280, 0xFFFF]
    if rng.random() < 0.5:
        lists = {number: {value: _name(rng) for value in rng.sample(numbers, rng.randrange(4))} for number in rng.sample(numbers, rng.randrange(4))}
        tables, texts = text_library.encode_text_lists(lists)
        kind, rid = "textlists", 0x8A370000
    else:
        alarms = {
            rng.choice([0x8A120001, 0x8A160002]) << 32 | number << 16: alarm.AlarmText(
                language, _name(rng), _name(rng), tuple(_name(rng) for _ in range(9)))
            for number in rng.sample(numbers, rng.randrange(4))
        }
        tables, texts = text_library.encode_alarm_texts(alarms)
        kind, rid = "alarmtexts", 0x8A360000
    tables = [_changed(rng, table) for table in tables]
    if rng.random() < 0.05:
        tables.append(tables[0])
    body = _object(rid + language, 1, [_attribute(608, _blobs(tables)), _attribute(609, _blob(_changed(rng, texts)))])
    return kind, struct.pack(">H", language) + _explored(body)


def random_languages(rng: random.Random) -> tuple[str, bytes]:
    listed = [rng.choice([0, 1031, 1033, 2057, 1043]) for _ in range(rng.randrange(5))]
    value = b"\x10\x03" + bytes([len(listed)]) + b"".join(struct.pack(">H", lcid) for lcid in listed)
    if rng.random() < 0.2:
        value = b"\x00\x04" + vlq.encode_uint32_vlq(1036)
    children = [_object(rng.choice([0x8A380000, 0x8A380000, 0x8A370000]) + rng.choice([0, 1031, 1036]), 1, []) for _ in range(rng.randrange(4))]
    return "languages", _explored(_object(0x72, 1, [_attribute(2717, value)] * rng.choice([1, 1, 0]), children))


def random_list_names(rng: random.Random) -> tuple[str, bytes]:
    data = text_library.encode_text_list_names({name + str(k): rng.randrange(1 << 16) for k, name in enumerate(rng.sample(NAMES, rng.randrange(5)))})
    return "listnames", _explored(_object(0x8A7E0000, 1, [_attribute(3613, _blob(_changed(rng, data)))]))


def random_alarm_classes(rng: random.Random) -> tuple[str, bytes]:
    def document() -> bytes:
        root = ET.Element(rng.choice(["AlarmClassList"] * 5 + ["Alarms"]))
        for _ in range(rng.randrange(4)):
            attributes = {"Id": rng.choice(["33", "34", "35", "35", " 36 ", "x"][: 6 if rng.random() < 0.1 else 5]), "Name": _name(rng),
                          "Prio": rng.choice(["0", "12", "-3"]), "Ack": rng.choice(["true", "True", "false", "1", "0"])}
            element = ET.SubElement(root, "AlarmClass", {key: value for key, value in attributes.items() if key == "Id" or rng.random() < 0.8})
            for _ in range(rng.randrange(4)):
                lcid = {} if rng.random() < 0.1 else {"LCID": rng.choice(["1031", "1033"])}
                ET.SubElement(element, rng.choice(["DisplayName", "ShortName"]), lcid).text = rng.choice([_name(rng), None])
        return _changed(rng, ET.tostring(root, encoding="utf-8")) if rng.random() < 0.3 else ET.tostring(root, encoding="utf-8")

    def block(rid: int) -> bytes:
        value = _sparse([document() for _ in range(rng.randrange(1, 4))]) if rng.random() < 0.9 else _blob(document())
        return _object(rid, 2578, [_attribute(7853, value)])

    blocks = [block(0x8A120001 + k) for k in range(rng.randrange(4))]
    return "alarmclasses", _explored(_object(3, 1, [], blocks))


def random_hmi_info(rng: random.Random) -> tuple[str, bytes]:
    syntax = rng.choice([0, 255, 256, 257, 258, 259])
    return "hmiinfo", struct.pack(">H", syntax) + rng.randbytes(rng.choice([6, 7, 14, 15, 15, 20]))


def random_list_text(rng: random.Random) -> tuple[str, bytes]:
    def long(raw: bytes) -> bytes:
        return struct.pack(">H", len(raw)) + raw

    numbers = [1, 2, 7, 280, 0x8200]

    def token() -> str:
        name = rng.choice(["1", "2", "7", "280", "280K", "1W", "2B", "0X", "3D", "5W", "Mode", "Motor",
                           "SYSTEM_Global_ProDiag_SupervisionCategories", "", "nope"])
        element = rng.choice(["", "", "", "W", "B", "D", "I", "X", "Y", "C", "R"])
        conversion = rng.choice([f"%t#{name}", f"%t#{name}", f"%t#{name}", "%d", "%u", "%x", "%5.2f", "%s", "%c", "%b"])
        return f"@{rng.choice([1, 1, 2, 3, 4, 5, 9])}{element}{conversion}@"

    def template() -> str:
        return "".join(rng.choice(["Fault ", "@", "%", "ä", " "]) if rng.random() < 0.4 else token() for _ in range(rng.randrange(1, 4)))

    names = rng.sample(["Mode", "Motor"], rng.randrange(3))
    data = struct.pack(">H", rng.choice([0, 1031])) + bytes([len(names)])
    data += b"".join(long(name.encode()) + struct.pack(">H", rng.choice(numbers)) for name in names)
    lists: dict[tuple[int, int], tuple[int, str]] = {}
    for _ in range(rng.randrange(8)):
        lists[rng.choice(numbers), rng.choice([0, 1031])] = rng.randrange(4), template()
    data += bytes([len(lists)]) + b"".join(
        struct.pack(">HHH", number, language, value) + long(text.encode()) for (number, language), (value, text) in lists.items())
    values = []
    for _ in range(rng.randrange(1, 6)):
        kind, size = rng.choice([(1, 1), (2, 1), (4, 2), (4, 2), (5, 2), (6, 4), (7, 4), (0x34, 1), (0x35, 2), (0x36, 4), (0, 12), (9, 3), (0x3001, 8)])
        raw = bytes(size - 1) + bytes([rng.randrange(4)]) if rng.random() < 0.6 else rng.randbytes(size)
        values.append(struct.pack(">I", 0x02000000 + kind) + long(raw))
    if rng.random() < 0.3:
        words = b"".join(struct.pack(">H", rng.choice([1, 2, 7, 280, 0])) for _ in range(rng.randrange(1, 9)))
        values = [struct.pack(">I", rng.choice([0x02000000, 0x02000005, 0x02000002, 0x8A000001])) + long(words)]
    return "listtext", data + bytes([len(values)]) + b"".join(values) + template().encode()


def random_structure(rng: random.Random) -> tuple[str, bytes]:
    root = ET.Element("PlcContentInfo")
    target = ET.SubElement(root, "Entity", Id=rng.choice(["Target"] * 9 + ["Other"]))
    ids = ["2316173313", "2316173314", "2316435457", "Tags"]

    def group(parent: ET.Element, depth: int) -> None:
        element = ET.SubElement(parent, "Group", {"Name": _name(rng)} if rng.random() < 0.95 else {})
        for _ in range(rng.randrange(3)):
            online = rng.choice(ids)
            ET.SubElement(element, "OnlineId").text = rng.choice([f"_x{ord(online[0]):04x}_{online[1:]}", online, "_x00zz_", None])
        for _ in range(rng.randrange(3) if depth < 3 else 0):
            group(element, depth + 1)

    for _ in range(rng.randrange(1, 3)):
        unit = ET.SubElement(ET.SubElement(target, "GroupStructureV2"), "Unit", Name=rng.choice(["", "", "Unit"]))
        for section in ("ProgramBlocks", "TagTables"):
            section_element = ET.SubElement(unit, section)
            for _ in range(rng.randrange(3)):
                group(section_element, 0)
    tables = ET.SubElement(target, "TagTables")
    for _ in range(rng.randrange(3)):
        ET.SubElement(tables, "TagTable", Name=rng.choice(["Tags", "Inputs"]), LoadRelevantModifiedTime="2026-01-01T00:00:00Z")
    for online in rng.sample(ids[:3], rng.randrange(4)):
        entity = ET.SubElement(root, "Entity", Id=rng.choice(["Block"] * 9 + ["Type"]), Rid=online)
        header = {"Name": _name(rng), "Number": rng.choice(["1", "30"]), "Type": "FB", "SubType": "FB", "ProgrammingLanguage": "SCL",
                  "LastModified": "2026-01-02T03:04:05Z"}
        ET.SubElement(entity, "Header", {key: value for key, value in header.items() if key in ("Number",) or rng.random() < 0.9})
    document = ET.tostring(root, encoding="utf-8")
    stream = zlib.compressobj()
    raw = stream.compress(document) + stream.flush(rng.choice([zlib.Z_SYNC_FLUSH, zlib.Z_SYNC_FLUSH, zlib.Z_FINISH]))
    return "program", _explored(_object(0x8A11FFFF, 1, [_attribute(4275, _blob(raw))]))


def _values(rng: random.Random, count: int) -> bytes:
    out = b""
    for item in range(1, count + 1):
        if rng.random() < 0.1:
            continue
        number = rng.choice([0, 1, 100, rng.randrange(1 << 20), rng.randrange(1 << 31)])
        out += vlq.encode_uint32_vlq(item if rng.random() < 0.97 else rng.randrange(20))
        out += rng.choice([b"\x00\x04" + vlq.encode_uint32_vlq(number), b"\x00\x08" + vlq.encode_int32_vlq(-number),
                           b"\x00\x05" + vlq.encode_uint64_vlq(number << 20), b"\x00\x11" + vlq.encode_int64_vlq(-number),
                           b"\x00\x04" + vlq.encode_uint32_vlq(number), b"\x00\x03" + b"\x00\x01" if rng.random() < 0.05 else b"\x00\x04\x05"])
    return vlq.encode_uint64_vlq(0 if rng.random() < 0.9 else 0x8020AB001992FFF4) + out + b"\x00\x00" + bytes(4)


def random_cpu_variables(rng: random.Random) -> tuple[str, bytes]:
    what = rng.randrange(3)
    if what < 2:
        return "cpuvars", bytes([what]) + _values(rng, (5, 8)[what])
    values = _values(rng, 10)
    return "cpuvars", b"\x02" + struct.pack(">H", len(values)) + values + _values(rng, rng.choice([0, 2]))


def random_snapshot_value(rng: random.Random) -> tuple[str, bytes]:
    what = rng.randrange(4)
    value = [b"\x12" + rng.randbytes(4), b"\x05" + vlq.encode_uint64_vlq(rng.randrange(1 << 64)),
             _blob(rng.randbytes(rng.randrange(20)))[1:], b"\x04" + vlq.encode_uint32_vlq(rng.randrange(1 << 20))]
    return "snapvalue", bytes([what]) + b"\x00\x00\x00" + value[what if rng.random() < 0.9 else rng.randrange(4)] + bytes(4)


def random_traces(rng: random.Random) -> tuple[str, bytes]:
    def raw() -> bytes:
        return rng.randbytes(rng.choice([0, 1, 5, 20]))

    def moment() -> datetime.datetime | None:
        return rng.choice([None, datetime.datetime(2026, 12, 31, tzinfo=datetime.timezone.utc) + datetime.timedelta(microseconds=rng.randrange(1 << 40))])

    def flag() -> bool | None:
        return rng.choice([None, True, False])

    result = bytes([rng.choice([0x0C, 0x0C, 0x0B])]) + bytes(15) + bytes(rng.choice([0, 1, 1, 1]) for _ in range(rng.choice([2, 3, 4])))
    if rng.random() < 0.5:
        jobs = [trace.Trace(rng.randrange(1 << 32), _name(rng), flag(), flag(), moment(), rng.choice([None, 0, 5000]), raw(), raw(), raw(), raw(),
                            rng.choice([result, b""]), raw()) for _ in range(rng.randrange(3))]
        return "traces", _explored(trace.encode_traces(jobs))
    saved = [trace.StoredTrace(rng.randrange(1 << 32), _name(rng), moment(), moment(), rng.choice([None, 1]), rng.choice([None, 0, 5000]), raw(), raw(),
                               raw(), result, raw()) for _ in range(rng.randrange(3))]
    return "measurements", _explored(trace.encode_stored_traces(saved))


def random_watch(rng: random.Random) -> tuple[str, bytes]:
    data = b"".join(struct.pack(">I", rng.choice([0, 1, 0x80000001, 0x80000007, rng.randrange(1 << 32)])) for _ in range(rng.randrange(4)))
    items = [bytes([0x92]) + struct.pack(">I", 9) + _blob(data), bytes([0x92]) + struct.pack(">I", 11) + b"\x00\x01" + bytes([rng.randrange(2)]),
             bytes([0x92]) + struct.pack(">I", 10) + b"\x00\x02\x01"]
    chosen = rng.sample(items, rng.randrange(4))
    body = b"\x33" + struct.pack(">IHHH", 0x70000001, 0, 0, 0) + bytes([1]) + vlq.encode_uint32_vlq(rng.randrange(300)) + b"\x01"
    return "watch", struct.pack(">H", rng.choice([0, 4, 8, 2])) + body + b"".join(chosen) + b"\x00"


def random_job_request(rng: random.Random) -> tuple[str, bytes]:
    def long(raw: bytes) -> bytes:
        return struct.pack(">H", len(raw)) + raw

    def raw() -> bytes:
        return long(rng.randbytes(rng.choice([1, 5, 200]) if rng.random() < 0.97 else 0))

    def number() -> bytes:
        return struct.pack(">I", rng.choice([rng.randrange(200), rng.randrange(1 << 32)]))

    def path() -> bytes:
        count = rng.randrange(6)
        return number() + bytes([count]) + b"".join(number() for _ in range(count))

    name = long(_name(rng).encode())
    what = rng.randrange(7)
    body = [
        lambda: bytes([rng.randrange(2)]) + path(),
        path,
        lambda: path() + _blob(rng.randbytes(rng.randrange(20))),
        lambda: bytes([rng.randrange(2)]),
        lambda: name + raw() + raw() + raw() + number() + rng.choice([b"\x00", b"\x02", b"\x01" + raw(), b"\x03" + raw()]),
        lambda: number() + name + raw() + raw(),
        lambda: number() + number() + number() + name,
    ][what]()
    return "jobrequest", bytes([what]) + body


def random_block_type(rng: random.Random) -> tuple[str, bytes]:
    class_id = rng.choice([2574, 4600, 2578, 2579, 2640, 2647, 4637, 4639, 9])
    rid = rng.choice([0x8A0E0001, 0x8A120001, 0x8A130001, 0x8A200001, 0x8A210001])
    return "blocktype", struct.pack(">III", class_id, rid, rng.choice([0, 2, 0x40000000, 0x40000002]))


_RANDOM = [random_library, random_library, random_languages, random_list_names, random_alarm_classes, random_hmi_info, random_list_text,
           random_list_text, random_structure, random_cpu_variables, random_snapshot_value, random_traces, random_traces, random_watch,
           random_job_request, random_job_request, random_block_type]


def random_program_kind(rng: random.Random) -> tuple[str, bytes]:
    return rng.choice(_RANDOM)(rng)


def program_seeds() -> list[tuple[str, bytes]]:
    """Seeds of each kind, the same on every run."""
    out: list[tuple[str, bytes]] = []
    counts: dict[str, int] = {}
    wanted = {"listtext": 24, "jobrequest": 20, "blocktype": 12, "cpuvars": 8, "snapvalue": 8}
    for k in range(600):
        kind, data = random_program_kind(random.Random(k))
        if counts.get(kind, 0) < wanted.get(kind, 5) and len(data) < 1500:
            counts[kind] = counts.get(kind, 0) + 1
            out.append((kind, data))
    return out
