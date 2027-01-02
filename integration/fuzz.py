"""Differential fuzzer: the Lean decoders against the Python reference.

Mutates valid VLQ and PValue encodings, GetVarSubstreamed, GetMultiVariables and
SetMultiVariables replies, ServerSessionVersions,
type-information vartype and varname lists, subscription and alarm notifications,
EXPLORE replies of the CPU execution unit and of blocks, the PLC clock and I&M records
(byte changes, truncation, extension), decodes each input with both, and counts the
outcomes. "accept-different" (both accept, but
the value or the bytes consumed differ) must be zero. "lean-rejects" is expected where
the Lean decoders are stricter on purpose: out-of-range VLQs, a continuation flag on
the last VLQ byte, truncated values, arrays and structs, list elements that cross their
block's end, names not followed by a zero byte, notifications whose item list has no
terminating status 0x00, and alarm notifications with trailing bytes, values that are not
in an accepted form, or an alarm field that is not an integer, and CPU execution unit
replies whose object tree is malformed or holds no execution unit object, and block
replies whose object tree is malformed, which s7commplus's byte scanner still reads.
A data block's kind is compared only where the Lean model decides it, without an IdentES
document (zlib-compressed XML, not modelled). A subscription reference list (`reflist`) is
compared with s7commplus's emulator, whose parser does not check the array flags, the
reserved words, the high halves of the list and item headers, or values left over.
GetMultiVariables and SetMultiVariables replies (`readreply`, `writereply`) are read item by
item as the clients use them. The Lean decoders reject a value or error list without its
terminating zero, values in a form they do not accept, and a non-zero return value followed
by lists they cannot read, which s7commplus takes as a request refused as a whole; inputs
that s7commplus reads as an S7-1200 single-byte value are counted as "python-quirk".
Whole fragmented responses (`reassemble`) are compared with s7commplus's receive path
outside SessionKey sessions, after the Lean client drops the skippable SystemEvents
between fragments. s7commplus rejects V3 fragments there (it checks their HMAC, which the
Lean reassembly leaves to the session layer), accepts bytes after the trailer and SystemEvents
the Lean client does not skip, and rejects a SystemEvent followed by its own trailer.

It then builds random data subscriptions and data-block and controller-area reads and writes,
and checks that the Lean encoders write the payloads of s7commplus `build_subscription_request`,
`build_delete_subscription_request`, `_build_read_payload`, `_build_write_payload`,
`_build_area_read_payload` and `_build_area_write_payload` byte for byte.

For every software datatype it also compares the value of a tag's raw bytes and the bytes of
a value with s7commplus's `values.decode` and `values.encode`, near the limits of each range, and random
structs, arrays and DTLs, some with malformed names or values, with `values.assemble` and `split`.

usage: fuzz.py [SEED]
"""

import base64
import datetime
import json
import logging
import os
import random
import re
import struct
import subprocess
import sys
import xml.etree.ElementTree as ET
import zlib
from collections import Counter, deque
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any
from unittest import mock

from s7commplus import typeinfo, values, vlq
from s7commplus.alarm import (
    _alarm_from_object,
    _alarm_texts,
    _decode_objects,
    build_alarm_explore_request,
    build_alarm_subscription_request,
    parse_alarm_notification,
)
from s7commplus.block_properties import _object_attributes, language_tag, parse_block_properties
from s7commplus.client import (
    ProgramObject,
    S7CommPlusClient,
    _build_area_read_payload,
    _build_area_write_payload,
    _block_rid,
    _build_read_payload,
    _build_write_payload,
    _check_block,
    _checked_datablocks,
    _parse_cpu_state,
    _parse_read_response,
    _plan_subscription_groups,
    _value_tags,
    _wanted_datablocks,
    _write_errors_or_refusal,
)
from s7commplus.codec import parse_or_raise_for_return_value
from s7commplus.catalog import _WIRE_TYPES, _WRITE_FORMS, SymbolCatalog
from s7commplus.codec import (
    PValueArray,
    decode_header,
    decode_object_name,
    decode_pvalue_to_bytes,
    encode_pvalue_array,
    encode_pvalue_typed,
    parse_create_object_attributes,
)
from s7commplus.devices import parse_device_string
from s7commplus._handshake import _build_set_operating_state_payload
from s7commplus._session_core import SessionCore, _Incoming, _ReplyWait
from s7commplus.connection import _parse_get_var_substreamed_response, _parse_protection_level_response
from s7commplus.identification import (
    _IM0_ORDER,
    _IM0_SERIAL,
    _IM1_FUNCTION,
    _IM1_LOCATION,
    _IM2_DATE,
    _IM3_DESCRIPTOR,
    _text,
    clock_from_reply,
    clock_write_payload,
    datetime_to_timestamp,
    parse_im0,
    parse_im1,
    parse_im2,
    parse_im3,
    parse_variable_reply,
)
from s7commplus.legitimation import decide_legitimation_mode, extract_session_oms_version, extract_session_version_string
from s7commplus.network import (
    NETWORK_PARAMETERS_ATTRIBUTE,
    NETWORK_PARAMETERS_RID,
    STATION_NAME_ATTRIBUTE,
    STATION_RID,
    NetworkParameters,
    decode_network_parameter_records,
    encode_network_parameter_records,
    parse_network_parameters,
)
from s7commplus.protocol import DataType, Ids, ProtocolVersion
from s7commplus.server import _parse_subscription_object
from s7commplus.subscription import (
    SubscriptionItem,
    SubscriptionNotification,
    SubscriptionRegistry,
    _reference_list,
    build_delete_subscription_request,
    build_subscription_request,
    parse_subscription_notification,
)
from s7commplus.typeinfo import Softdatatype, parse_varname_list, parse_vartype_list
from s7commplus.values import _FORMATS
from s7commplus.values import _DTL_MEMBERS, assemble, decode as decode_value, encode as encode_value, split

from program_kinds import PROGRAM_KINDS, Reader as _Reader, program_seeds, random_program_kind

ROOT = Path(__file__).resolve().parent.parent
ORACLE = ROOT / ".lake" / "build" / "bin" / ("s7commplus-lean-decode.exe" if os.name == "nt" else "s7commplus-lean-decode")

PYTHON = {
    "u32": vlq.decode_uint32_vlq,
    "u64": vlq.decode_uint64_vlq,
    "i32": vlq.decode_int32_vlq,
    "i64": vlq.decode_int64_vlq,
    "pvalue": lambda data, offset: (lambda r: (r[0].hex(), r[1]))(decode_pvalue_to_bytes(data, offset)),
    "challenge": lambda data, offset: (_parse_get_var_substreamed_response(data).hex(), 0),
    "level": lambda data, offset: (_parse_protection_level_response(data), 0),
    "mode": lambda data, offset: (legitimation_mode(data), 0),
    "vartypes": lambda data, offset: (lambda r: (";".join(
        f"{e.lid}:{e.symbol_crc}:{e.softdatatype}:{e.attribute_flags}:{e.bitoffsetinfo_flags}" for e in r[0]), r[1]))(
        parse_vartype_list(data, offset)),
    "varnames": lambda data, offset: (lambda r: (",".join(name.encode().hex() for name in r[0]), r[1]))(
        parse_varname_list(data, offset)),
    "notification": lambda data, offset: notification(data),
    "reflist": lambda data, offset: reference_list(data),
    "alarm": lambda data, offset: alarm(data),
    "cpustate": lambda data, offset: cpu_state(data),
    "station": lambda data, offset: station(data),
    "network": lambda data, offset: network(data),
    "blockprops": lambda data, offset: block_properties(data),
    "varreply": lambda data, offset: (lambda r: (f"{r[0]}/{r[1].hex()}", 0))(parse_variable_reply(data, "fuzz")),
    "clock": lambda data, offset: (clock_microseconds(data), 0),
    "im0": lambda data, offset: (im0(data), 0),
    "im1": lambda data, offset: ("/".join(text.encode().hex() for text in parse_im1(data)), 0),
    "im2": lambda data, offset: (parse_im2(data).encode().hex(), 0),
    "im3": lambda data, offset: (parse_im3(data).encode().hex(), 0),
    "readreply": lambda data, offset: (read_reply(data), 0),
    "writereply": lambda data, offset: (write_reply(data), 0),
    "reassemble": lambda data, offset: (reassemble(data), 0),
    "sessioninfo": lambda data, offset: (session_info(data), 0),
    "createobj": lambda data, offset: (create_object(data), 0),
    "incoming": lambda data, offset: (incoming(data), 0),
    "alarmrecords": lambda data, offset: alarm_records(data),
    "inflate": lambda data, offset: inflate(data),
    "xml": lambda data, offset: (xml_text(ET.fromstring(data.decode("utf-8"))), 0),
    "linecomments": lambda data, offset: (line_comments(data), 0),
    "presets": lambda data, offset: (presets(data), 0),
    "explorexml": lambda data, offset: (explore_xml(data), 0),
    "identtags": lambda data, offset: (ident_tags(data), 0),
    "areatags": lambda data, offset: (area_tags(data), 0),
    "blockreply": lambda data, offset: (block_reply(data), 0),
    "listedblocks": lambda data, offset: (listed_blocks(data), 0),
    "gcm24": lambda data, offset: (gcm24(data), 0),
    "plcsimblob": lambda data, offset: (plcsim_blob(data), 0),
    "plcsimecho": lambda data, offset: (__import__("s7commplus._handshake", fromlist=["x"])._patch_plcsim_server_session_version(data).hex() or "-", 0),
    "legacyoms": lambda data, offset: (__import__("s7commplus._handshake", fromlist=["x"])._downgrade_system_oms_in_session_version(data).hex() or "-", 0),
    "plcsimlegit": lambda data, offset: (plcsim_legitimation(data), 0),
    "interface": lambda data, offset: (block_interface(data), 0),
    "resolve": lambda data, offset: (resolve_comments(data), 0),
    "commentobjects": lambda data, offset: (comment_objects(data), 0),
    "identes": lambda data, offset: (ident_es(data), 0),
    "programobjects": lambda data, offset: (program_objects(data), 0),
    "tagxml": lambda data, offset: (tag_interface(data), 0),
    "idpath": lambda data, offset: (id_path(data), 0),
    "tags": lambda data, offset: (program_tags(data), 0),
    "tagpaths": lambda data, offset: (tag_paths(data), 0),
    "findblock": lambda data, offset: (find_block(data), 0),
    "wantedblocks": lambda data, offset: (wanted_blocks(data), 0),
    "typewalk": lambda data, offset: (type_walk(data), 0),
    "typeobject": lambda data, offset: (type_object(data), 0),
    "tagflags": lambda data, offset: (tag_flags(data), 0),
    **PROGRAM_KINDS,
}

_SERIAL = b"S C-ABC123456789".hex()
_IM0_RECORD = "002000380100002a" + b"6ES7 512-1SK01-0AB0 ".hex() + _SERIAL + "0003560108040000000000000101000e"
IDENTIFICATION_REPLIES = (
    "00000014003c" + _IM0_RECORD,
    (
        "00000014003c00210038010043505532202d205044202020202020202020202020202020202020202020202043505532202d204c4920"
        "202020202020202020202020"
    ),
    "000000140016002200120100323032362d31312d32362031323a3331",
    (
        "00000014003c00230038010043505532202d2041492020202020202020202020202020202020202020202020202020202020"
        "20202020202020202020202020202020"
    ),
    "000000150d" + b"PLC2-1500-V18".hex(),
    "d7fd90b08089d3ff9c00",
)
CLOCK_REPLY = "00001018ecf4e152536000"


def _program(data: bytes) -> tuple[list[typeinfo.PObject], list[typeinfo.Node], list[str]]:
    """The type objects, roots and asked names of a small program, as `program_tags` describes them."""
    reader = _Reader(data)
    types = []
    for _ in range(reader.number(1)):
        relation_id, size = reader.number(4), reader.number(4)
        type_object = typeinfo.PObject(relation_id=relation_id, attributes={typeinfo.TI_TCOM_SIZE: size.to_bytes(4, "big")})
        type_object.vartype_list, reader.offset = typeinfo.parse_vartype_list(data, reader.offset)
        type_object.varname_list, reader.offset = typeinfo.parse_varname_list(data, reader.offset)
        types.append(type_object)
    roots = [
        typeinfo.Node(node_type=typeinfo.NodeType.ROOT, name=reader.text(), access_id=reader.number(4), relation_id=reader.number(4))
        for _ in range(reader.number(1))
    ]
    return types, roots, [reader.text() for _ in range(reader.number(1))]


def _refuse_large(tree: typeinfo.SymbolTree, types: list[typeinfo.PObject], limit: int) -> None:
    """Refuse a program with many tags, and one with an array of structs whose type is not there.

    s7commplus gives an element of such an array twice the array's address, and no CPU has been seen
    to send one with a readable software datatype.
    """
    elements = [element for type_object in types for element in type_object.vartype_list]
    arrays = [element for element in elements if element.offset_info.is_1dim or element.offset_info.is_mdim]
    if tree.count() > limit or any(array.offset_info.array_element_count > 1000 for array in arrays):
        raise ValueError("too many tags to list")
    listed = {type_object.relation_id for type_object in types if type_object.vartype_list}
    if any(
        array.offset_info.has_relation and array.offset_info.relation_id not in listed
        and typeinfo.is_softdatatype_supported(array.softdatatype)
        for array in arrays
    ):
        raise ValueError("a struct array without its type")


def tag_paths(data: bytes) -> str:
    """What s7commplus gives for each asked name as a path, for the oracle's `tagpaths`."""
    types, roots, names = _program(data)
    tree = typeinfo.SymbolTree(roots, types)
    _refuse_large(tree, types, 1000)
    one_path = tree._one_path_per_name()

    def hex_names(tags: Iterable[Any]) -> str:
        return ",".join(tag.name.encode().hex() for tag in tags)

    def attempt(text: Callable[[], str]) -> str:
        try:
            return text()
        except (KeyError, ValueError):
            return "err"

    def children(name: str) -> str:
        return ",".join(
            f"{node.name.encode().hex()}/{node.softdatatype}/"
            f"{'+'.join(f'{lower}:{count}' for lower, count in node.dimensions)}/{int(node.has_children)}"
            for node in tree.children(name)
        )

    def plan(name: str) -> str:
        if one_path:
            leaf, tags = _value_tags(SymbolCatalog._from_tree(tree), name)
            return f"{int(leaf)}:{hex_names(tags)}"
        # s7commplus refuses a program in which two tags share a name; Lean refuses only those names
        named = [tag for tag in tree.iter_leaves() if tag.name == name]
        tags = named or inside(name)
        if len(named) > 1 or not tags:
            raise KeyError(name)
        return f"{int(bool(named))}:{hex_names(tags)}"

    def inside(name: str) -> list[Any]:
        found = [tag for tag in tree.iter_leaves() if values._is_member(name, tag.name)]
        if one_path and [tag.name for tag in tree._iter_inside(name)] != [tag.name for tag in found]:
            raise AssertionError(f"_iter_inside({name!r}) misses tags")
        return found

    return ";".join(
        "|".join([
            hex_names(inside(name)), attempt(lambda: children(name)), attempt(lambda: str(tree.count(name))),
            attempt(lambda: hex_names(tree.iter_leaves(name))), attempt(lambda: plan(name)),
        ])
        for name in names
    )


def find_block(data: bytes) -> str:
    """The relation id s7commplus `block_properties()` looks up, for the oracle's `findblock`."""
    reader = _Reader(data)
    objects = [
        ProgramObject(rid=reader.number(4), class_id=reader.number(4), name=reader.text(), block_number=reader.number(4) or None)
        for _ in range(reader.number(1))
    ]
    number = reader.number(1)
    block_type = ("DB", "FB", "FC", "OB", "SFB", "SFC")[number if number < 6 else 3]
    block: str | int = reader.text() if reader.number(1) == 0 else reader.number(4)
    reader.finish()
    _check_block(block, block_type)
    return str(_block_rid(block, block_type, objects))


def random_find_block(rng: random.Random, system: bool = True) -> bytes:
    """Program objects of every class, and a block that mostly is among them. Without `system`,
    what the corpus had before the system blocks."""
    areas = [0x8A0E0000, 0x8A0E0000, 0x8A120000, 0x8A200000] + ([0x8A210000] if system else [])
    classes = [2574, 4600, 2578, 2578, 2579, 2579, 2640, 2647, 4637, 4639, 9] if system else [2574, 4600, 2578, 2578, 2579, 2640, 2647, 9]
    long_text = lambda text: len(text.encode()).to_bytes(2, "big") + text.encode()  # noqa: E731
    objects = [
        (rng.choice(areas) + n, rng.choice(classes), rng.choice([f"B{n}", "Motor", "ö"]), rng.choice([n, n, 7, 0]))
        for n in rng.sample(range(1, 40), rng.randint(0, 8))
    ]
    spec = bytes([len(objects)])
    for rid, class_id, name, number in objects:
        spec += rid.to_bytes(4, "big") + class_id.to_bytes(4, "big") + long_text(name) + number.to_bytes(4, "big")
    chosen = rng.choice(objects) if objects and rng.random() < 0.9 else (0, 2578, "Pump", rng.choice([0, 7, 65535, 65536]))
    kinds = {2574: 0, 4600: 0, 2578: 1, 2579: 2, 2640: 3, 2647: 3, 4637: 3, 4639: 3}
    spec += bytes([kinds.get(chosen[1], 1) if rng.random() < 0.9 else rng.randrange(7 if system else 4)])
    return spec + (b"\0" + long_text(chosen[2]) if rng.random() < 0.5 else b"\1" + chosen[3].to_bytes(4, "big"))


def tag_flags(data: bytes) -> str:
    """Retain, accessible, writable and visible of every tag of a small program."""
    types, roots, _ = _program(data)
    _refuse_large(typeinfo.SymbolTree(roots, types), types, 1000)
    typeinfo.build_tree(roots, types)
    return ";".join(
        f"{tag.name.encode().hex()}/" + "".join(str(int(bool(flag))) for flag in (tag.retain, tag.accessible, tag.writable, tag.visible))
        for tag in typeinfo.build_flat_list(roots)
    )


def program_tags(data: bytes) -> str:
    """Every tag of a small program, how many there are, whether each name has one path, and the tags some names find.

    The type objects (relation id, size in standard access, vartype and varname list), the roots
    (name, access area, type-info id) and the names follow each other, each behind its count.
    """
    types, roots, names = _program(data)

    def shown(tag: typeinfo.VarInfo) -> str:
        dimensions = ",".join(f"{lower}+{count}" for lower, count in tag.array_dimensions)
        return (
            f"{tag.name.encode().hex()}/{tag.access_sequence}/{tag.softdatatype}/{tag.opt_address}.{tag.opt_bitoffset}/"
            f"{tag.nonopt_address}.{tag.nonopt_bitoffset}/{tag.symbol_crc}/{dimensions}/{tag.string_length}"
        )

    def found(name: str) -> str:
        try:
            return shown(tree.resolve(name))
        except KeyError:
            return "none"

    tree = typeinfo.SymbolTree(roots, types)
    _refuse_large(tree, types, 5000)
    typeinfo.build_tree(roots, types)
    tags = [shown(tag) for tag in typeinfo.build_flat_list(roots)]
    for root in roots:
        root.children.clear()
    one_path = "one" if tree._one_path_per_name() else "many"
    return ";".join([*tags, str(tree.count()), one_path, *map(found, names)])


def wanted_blocks(data: bytes) -> str:
    """The blocks s7commplus `browse(datablocks=...)` chooses, for the oracle's `wantedblocks`."""
    reader = _Reader(data)
    blocks = [
        ProgramObject(rid=reader.number(4), class_id=2574, name=reader.text(), block_number=reader.number(4))
        for _ in range(reader.number(1))
    ]
    wanted: list[str | int] = [reader.text() if reader.number(1) == 0 else reader.number(4) for _ in range(reader.number(1))]
    reader.finish()
    return ",".join(f"{block.rid}:{block.number}" for block in _wanted_datablocks(blocks, _checked_datablocks(wanted)))


def type_walk(data: bytes) -> str:
    """What s7commplus `_explore_types` asks for and gives, for the oracle's `typewalk`."""
    reader = _Reader(data)
    limit = reader.number(1)
    types: dict[int, typeinfo.PObject] = {}
    for _ in range(reader.number(1)):
        type_id = reader.number(4)
        reader.number(4)
        type_object = typeinfo.PObject(relation_id=type_id)
        type_object.vartype_list, reader.offset = typeinfo.parse_vartype_list(data, reader.offset)
        type_object.varname_list, reader.offset = typeinfo.parse_varname_list(data, reader.offset)
        types.setdefault(type_id, type_object)
    roots = [reader.number(4) for _ in range(reader.number(1))]
    reader.finish()
    asked: list[int] = []

    def answer(_response: bytes, type_id: int) -> typeinfo.PObject | None:
        asked.append(type_id)
        return types.get(type_id)

    client = S7CommPlusClient()
    with (
        mock.patch.object(client, "_require_connected", return_value=mock.Mock()),
        mock.patch.object(client, "_explore_type_info_container", return_value=None),
        mock.patch.object(typeinfo, "find_type_object", answer),
        mock.patch("s7commplus.client.MAX_BROWSED_TYPES", limit),
    ):
        found = client._explore_types(roots)
    given = "whole" if found is None else ",".join(str(type_object.relation_id) for type_object in found)
    return f"{','.join(map(str, asked))};{given}"


def type_object(data: bytes) -> str:
    """A type in the reply to an EXPLORE of it, as the oracle's `typeobject` prints it."""
    type_id = int.from_bytes(data[:4], "big")
    found = typeinfo.find_type_object(data[4:], type_id)
    if found is None:
        raise ValueError("no such type")
    modified = typeinfo.find_object_attribute(data[4:], type_id, Ids.VARIABLE_TYPE_STRUCT_MODIFICATION_TIME)
    return (
        f"{','.join(map(str, typeinfo.member_type_ids(found)))};{len(found.vartype_list)};{len(found.varname_list)};"
        f"{'none' if modified is None else modified.hex()}"
    )


def random_wanted_blocks(rng: random.Random) -> bytes:
    """A data-block list, some without a number or an area, and names and numbers that mostly are on it."""
    long_text = lambda text: len(text.encode()).to_bytes(2, "big") + text.encode()  # noqa: E731
    blocks = [
        (rng.choice([0x8A0E0000 + n, 0x8A0E0000 + n, 0]), rng.choice([f"DB{n}", "Motor", "ö"]), rng.choice([n, n, n, 0]))
        for n in rng.sample(range(1, 40), rng.randint(0, 6))
    ]
    spec = bytes([len(blocks)])
    for area, name, number in blocks:
        spec += area.to_bytes(4, "big") + long_text(name) + number.to_bytes(4, "big")
    wanted = [rng.choice(blocks)[rng.choice([1, 2])] for _ in range(rng.randint(0, 3))] if blocks else []
    if rng.random() < 0.2:
        wanted.append(rng.choice(["Pump", 0, 65535, 65536, 7]))
    spec += bytes([len(wanted)])
    for entry in wanted:
        spec += b"\0" + long_text(entry) if isinstance(entry, str) else b"\1" + entry.to_bytes(4, "big")
    return spec


def random_type_walk(rng: random.Random) -> list[tuple[str, bytes]]:
    """The types of a random program to walk, and one of them as a controller's EXPLORE reply gives it."""
    program = random_tag_program(rng)
    offset, types = 1, []
    for _ in range(program[0]):
        start = offset
        _, offset = typeinfo.parse_vartype_list(program, offset + 8)
        names = offset
        _, offset = typeinfo.parse_varname_list(program, offset)
        types.append((program[start : start + 4], program[start + 8 : names], program[names:offset]))
    kept = [entry for entry in types if rng.random() < 0.95]
    roots = [rng.choice(types)[0] for _ in range(rng.randint(0, 3))]
    walk = bytes([rng.choice([1, 2, 3, 255, 255, 255]), len(kept)])
    walk += b"".join(type_id + bytes(4) + members + names for type_id, members, names in kept)
    walk += bytes([len(roots)]) + b"".join(roots)
    type_id, members, names = rng.choice(types)
    modified = encode_pvalue_typed(DataType.TIMESTAMP, rng.randbytes(8))
    attributes = [b"\xa3" + vlq.encode_uint32_vlq(Ids.VARIABLE_TYPE_STRUCT_MODIFICATION_TIME) + modified] if rng.random() < 0.8 else []
    attributes += [b"\xa3" + vlq.encode_uint32_vlq(233) + b"\0\x15\x02ab", b"\xab" + members, b"\xac" + names]
    if rng.random() < 0.2:
        rng.shuffle(attributes)
    reply = b"\0\0\0\0\1\6\xa1" + type_id + b"\x83\x7f\0\0" + b"".join(attributes) + b"\xa2\0\0\0\0"
    asked = type_id if rng.random() < 0.9 else rng.choice(types)[0]
    return [("typewalk", walk), ("typeobject", asked + reply)]


def random_tag_program(rng: random.Random) -> bytes:
    """A program for `program_tags`: nested types, arrays of every form, and names that hold `.` or `[`."""
    le = lambda *values: b"".join((value & 0xFFFFFFFF).to_bytes(4, "little") for value in values)  # noqa: E731
    names = ["a", "b", "x", "a.b", "a[1]", "b[0,1]", "", "a.b[1]", "ö", "Speed", "a]", "["]
    leaves = sorted(typeinfo.SUPPORTED_SOFTDATATYPES)
    count = rng.randint(1, 4)
    ids = [0x100 + k for k in range(count)]

    def element(level: int) -> bytes:
        kind = rng.randrange(16)
        softdatatype = rng.choice([1, 1, 40, 5, 19, 62, rng.choice(leaves), rng.choice(leaves), rng.randrange(256)])
        short = bytes(rng.randrange(256) for _ in range(4))
        addresses = le(rng.randrange(1 << 16), rng.randrange(1 << 16))
        # A type refers only to later ones, so no type holds itself; some references lead nowhere.
        relation = rng.choice([*ids[level + 1 :], *ids[level + 1 :], 0x999])
        lower, size = rng.choice([0, 0, 1, -2, 5]), rng.choice([0, 1, 2, 3, 9])
        axes = rng.choice([1, 2, 2, 3, 6])
        counts = [rng.choice([1, 2, 3, 3, 8, 9]) if axis < 2 else rng.randint(1, 2) for axis in range(axes)] + [0] * (6 - axes)
        total = 1
        for value in counts[:axes]:
            total *= value
        total = min(total, 40)
        if rng.random() < 0.1:
            total = rng.randrange(20)
            rng.shuffle(counts)
        grid = le(lower, total) + le(*(rng.choice([0, 1, -1]) for _ in range(6))) + le(*counts)
        rest, sizes = le(1, 2, 3, 4), le(rng.randrange(64), rng.randrange(64))
        if kind in (6, 13, 7, 14) or (kind in (0, 5, 12, 15) and rng.random() < 0.8):
            softdatatype = 17
        if kind in (1, 8):
            info = short
        elif kind in (2, 9):
            info = short + addresses
        elif kind in (3, 10):
            info = short + addresses + le(lower, size)
        elif kind in (4, 11):
            info = short + addresses + grid
        elif kind in (5, 12):
            info = short + addresses + le(relation) + rest
        elif kind in (6, 13):
            info = short + addresses + le(lower, min(size, 3)) + sizes + le(relation) + rest
        elif kind in (7, 14):
            small = le(lower, rng.choice([1, 2, 4])) + le(0, 1, 0, 0, 0, 0) + le(2, 2, 0, 0, 0, 0)
            info = short + addresses + small + sizes + le(relation) + rest
        elif kind == 15:
            info = short + addresses + le(relation) + rest + le(5, 6)
        else:
            info = short + addresses + le(relation) + rest + le(1, 2, 3, 4, 5, 6) + grid[8:]
        flags = bytes([kind << 4 | rng.randrange(16), rng.randrange(256), rng.randrange(256)])
        return le(rng.randrange(1, 200), rng.randrange(1 << 32)) + bytes([softdatatype]) + flags + info

    def block(body: bytes) -> bytes:
        return len(body).to_bytes(2, "big") + body if body else b""

    program = bytes([count])
    for level, type_id in enumerate(ids):
        members = [element(level) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
        chosen = rng.sample(names, len(members)) if rng.random() < 0.8 else rng.choices(names[:3], k=len(members))
        if rng.random() < 0.1:
            chosen = chosen[:-1]
        encoded = [bytes([len(name.encode())]) + name.encode() + b"\0" for name in chosen]
        program += type_id.to_bytes(4, "big") + rng.randrange(200).to_bytes(4, "big")
        program += block((le(0) if members else b"") + b"".join(members)) + b"\0\0" + block(b"".join(encoded)) + b"\0\0"
    roots = rng.sample(["DB", "DB.a", "Motor", "MArea", "DB[1]"], rng.randint(1, 3))
    program += bytes([len(roots)])
    for k, name in enumerate(roots):
        type_id = rng.choice([ids[0], ids[0], rng.choice(ids), 0x999])
        program += len(name).to_bytes(2, "big") + name.encode() + (0x8A0E0001 + k).to_bytes(4, "big") + type_id.to_bytes(4, "big")
    listed = [bytes.fromhex(entry.split("/")[0]).decode() for entry in program_tags(program + b"\0").split(";")[:-2]]
    asked = rng.sample(listed, min(len(listed), 12)) + ["DB", "DB.a", "", "DB.a[01]", "DB.a[1"]
    for name in rng.sample(listed, min(len(listed), 6)):
        cut = rng.randrange(len(name) + 1)
        asked.append(name[:cut] + rng.choice(["", ".", "[", "]", "1", "[1]", "-"]) + name[cut + rng.randrange(2) :])
    program += bytes([len(asked)])
    for name in asked:
        program += len(name.encode()).to_bytes(2, "big") + name.encode()
    return program


# The text fields of each I&M kind, as (start, length) in the record: the Lean oracle prints
# them raw, s7commplus decodes them as ASCII and strips spaces and zero bytes.
IM_TEXT_FIELDS = {"im0": (_IM0_ORDER, _IM0_SERIAL), "im1": (_IM1_FUNCTION, _IM1_LOCATION), "im2": (_IM2_DATE,),
                  "im3": (_IM3_DESCRIPTOR,)}

# Vartype and varname lists of two s7-ground-truth types (Tests.lean, testTypeInfoLists).
GT_SCRATCH_VARTYPES = "00d40200008009000000b861d3e8018ac008000000000a000000b3d89e43018ac019000000000b0000004fceac7c058ac008020002000c0000002a9e9064078ac008040004000d000000141e3c2a088ac008080008000e00000035967396308ac0080c000c000f000000a8af7114038ac008140014001000000044d5edab139ac008140016001600000016000000110000006842608b3e9ac0080a000c002c0000002c000000120000008e9569f60b8ac00844004400130000005146b3ab018ac0084800480014000000890571f9078ac0084a004a000000"
GT_SCRATCH_VARNAMES = "006905466c6167300005466c6167310007436f756e7465720005546f74616c0005526174696f00075072656369736500064c657474657200054c6162656c0006574c6162656c00084475726174696f6e000c416c61726d54726967676572000a416c61726d56616c7565000000"
GT_TIME_VARTYPES = "00d0020000800900000047aa325e0b8ac000040000000a000000d76b0b360b8ac000080004000b000000f173cb9b0b8ac0000c0008000c0000007e3a1e720b8ac00010000c000d000000f0ee8c37098ac000440010000e000000602fb55f098ac000460012000f0000002cb0b52e098ac000480014001000000042e2fec30a8ac0001400160011000000d223c7ab0a8ac00018001a0012000000485fb3a90a8ac0001c001e0013000000560997c243cac00000000000200000002200000043000002181cd03da0bbcf3d28f3cf3d00000000005814000000c6c8aeaa43cac000000000002c0000002e00000043000002181cd03dd4f2cf3d54f3cf3d00000000150000008a57aedb43cac00000000000380000003a00000043000002181cd03d28f3cf3d2cf5cf3d000000000000"

# An alarm object (class 2681) as s7commplus's tests/test_s7_alarm.py builds it: id, state,
# domain, message type, sequence counter, name, HMI info, the "coming" struct with its
# timestamp and associated values (an array of plain and type-safe BLOBs), then the texts
# (a sparse BLOB array keyed by language and text id).
ALARM_OBJECT_WITHOUT_TEXTS = (
    "a18a7e000194790000a3946e000d8a7e0001002a0000a3946f000203a3947000030100a39f6f000801a3bd6d000411"
    "a381690015064d6f746f7231a3bd0500140003686d69a39471001700000a719b13001000000000075bcd159b141014"
    "060109747970652d696e666f9080800500000000000000000302000401000100010090a8817e000000000000000003"
    "0bfe093d46362b53322d473100a2"
)
ALARM_OBJECT = (
    ALARM_OBJECT_WITHOUT_TEXTS[:-2]
    + "a3951b4014a09c80010004496e666fa09c80020011416c61726d204031256440204035257340a0a480020005416c65727400"
    + "a2"
)


CPU_EXEC_UNIT_REPLIES = [
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a39316000400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008089b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a39c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d0003000600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c00500030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f6000140000a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c0011bd8440a3907d001183c3ef47a3907e0011bd9d6aa3907f001180c89023a3a3660003000aa3bf0000030000a3bf010003000aa3be5400030000a3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e30222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a140401500a3a452401400a3bc5100140000a4915d00000031a200000000",
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a39316000400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008089b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a39c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d0003000600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c00500030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f6000140000a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c0011bd8440a3907d001180f09f12a3907e0011bda408a3907f001180c5db57a3a3660003000aa3bf0000030000a3bf0100030008a3be5400030000a3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e30222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a140401500a3a452401400a3bc5100140000a4915d00000031a200000000",
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a39316000400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008049b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a39c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d0003000600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c00500030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f6000140000a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c0011bd8440a3907d001183c3ef47a3907e0011bd9d6aa3907f0011bdb43ca3a3660003000aa3bf0000030000a3bf0100030000a3be540003ffffa3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e30222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a140401500a3a452401400a3bc5100140000a4915d00000031a200000000",
]


def lean_varnames(line: str) -> str:
    """The Lean oracle prints names as raw bytes; s7commplus decodes them as UTF-8 with replacement."""
    parts = line.split(" ")
    if parts[0] != "ok" or len(parts) != 3 or not parts[1]:
        return line
    names = ",".join(bytes.fromhex(name).decode("utf-8", errors="replace").encode().hex() for name in parts[1].split(","))
    return f"ok {names} {parts[2]}"


# decide_legitimation_mode warns about every device string it cannot read.
logging.getLogger("s7commplus.legitimation").setLevel(logging.ERROR)
# parse_block_properties warns about every mangled IdentES document and partial block.
logging.getLogger("s7commplus.block_properties").setLevel(logging.ERROR)
# _parse_read_response logs every refused or partly failed read.
logging.getLogger("s7commplus.client").setLevel(logging.CRITICAL)


def legitimation_mode(raw: bytes) -> str:
    """The exchange s7commplus picks for a ServerSessionVersion, or "none"."""
    text = extract_session_version_string(raw)
    mode = decide_legitimation_mode(text) if text is not None else None
    return "none" if mode is None else mode.name.lower()


def cpu_state(payload: bytes) -> tuple[str, int]:
    """An EXPLORE(theCPUexecUnit) reply payload, read as get_cpu_state() reads it."""
    parse_or_raise_for_return_value(payload, "CPU state read")
    return _parse_cpu_state(payload), 0


def clock_microseconds(payload: bytes) -> int:
    """The PLC clock as clock_from_reply() reads it, in microseconds since 1970."""
    delta = clock_from_reply(payload) - datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    return (delta.days * 86_400 + delta.seconds) * 1_000_000 + delta.microseconds


def im0(record: bytes) -> str:
    v = parse_im0(record)
    assert v.order_number is not None and v.serial_number is not None
    return f"{v.order_number.encode().hex()}/{v.serial_number.encode().hex()}/{v.hardware_revision}/{v.firmware}"


def lean_im_texts(kind: str, line: str) -> str:
    """Decode the raw text fields the Lean oracle prints as s7commplus does."""
    parts = line.split(" ")
    if parts[0] != "ok" or len(parts) != 3:
        return line
    fields = parts[1].split("/")
    count = len(IM_TEXT_FIELDS[kind])
    texts = [_text(bytes.fromhex(field), (0, len(field) // 2)).encode().hex() for field in fields[:count]]
    return f"ok {'/'.join(texts + fields[count:])} {parts[2]}"


def _texts(texts: dict[str, str]) -> str:
    return ",".join(f"{tag}={text.encode().hex()}" for tag, text in sorted(texts.items()))


def block_properties(data: bytes) -> tuple[str, int]:
    """A block's relation id (four bytes) and the EXPLORE reply, read as block_properties() reads it."""
    if len(data) < 4:
        raise ValueError("no relation id")
    rid = int.from_bytes(data[:4], "big")
    payload = data[4:]
    parse_or_raise_for_return_value(payload, "Block properties")
    p = parse_block_properties(payload, rid)

    def opt(value: object) -> str:
        return "-" if value is None else str(value)

    fields = [
        opt(p.block_type), "-" if p.name is None else p.name.encode().hex(), opt(p.number), opt(p.language),
        opt(p.load_memory), opt(p.work_memory), opt(p.block_modified_ns), opt(p.interface_modified_ns),
        opt(p.data_modified_ns), opt(p.last_loaded_ns), _texts(p.title), _texts(p.comment), opt(p.type_info_rid),
        "-" if p.db_kind is None else p.db_kind.value,
    ]
    return "/".join(fields), 0


def lean_block_properties(line: str, python_line: str) -> str:
    """The Lean oracle prints the name and texts as raw bytes keyed by LCID; s7commplus decodes them and keys the
    texts by language tag. A data block's kind that the IdentES document decides ("?") is taken from s7commplus."""
    parts = line.split(" ")
    if parts[0] != "ok" or len(parts) != 3:
        return line
    fields = parts[1].split("/")
    if fields[1] != "-":
        raw = bytes.fromhex(fields[1])
        fields[1] = decode_object_name(raw).encode().hex()
    for index in (10, 11):
        texts: dict[str, str] = {}
        for entry in filter(None, fields[index].split(",")):
            lcid, text = entry.split("=")
            texts[language_tag(int(lcid))] = bytes.fromhex(text).decode("utf-8", errors="replace")
        fields[index] = _texts(texts)
    python_parts = python_line.split(" ")
    if fields[13] == "?" and python_parts[0] == "ok" and len(python_parts) == 3:
        fields[13] = python_parts[1].split("/")[13]
    return f"ok {'/'.join(fields)} {parts[2]}"


def alarm(body: bytes) -> tuple[str, int]:
    """An alarm notification body (from its opcode) in a V2 frame, as the oracle prints it."""
    n = parse_alarm_notification(b"\x72\x02" + struct.pack(">H", len(body)) + body)
    timestamp = "-" if n.timestamp is None else n.timestamp
    alarms = ",".join(
        f"{a.cpu_alarm_id}/{a.all_states_info}/{a.domain}/{a.message_type}/{a.sequence_counter}" for a in n.alarms
    )
    return f"{n.subscription_id}:{n.credit_tick}:{n.sequence_number}:{timestamp}:{n.subscription_change_counter}:{alarms}", len(body)


def inflate(data: bytes) -> tuple[str, int]:
    """A dictionary length, the dictionary and a raw DEFLATE stream, inflated as decompress_blob does."""
    (size,) = struct.unpack_from(">H", data)
    if 2 + size > len(data):
        raise ValueError("dictionary length")
    dictionary, stream = data[2 : 2 + size], data[2 + size :]
    inflater = zlib.decompressobj(wbits=-15, zdict=dictionary) if dictionary else zlib.decompressobj(wbits=-15)
    output = inflater.decompress(stream)
    if not inflater.eof:
        return "truncated", 0
    # How many bytes zlib reads past the stream's last bit depends on its buffering: not compared.
    return output.hex(), 0


def explore_xml(data: bytes) -> str:
    """A dictionary length, the dictionary and an EXPLORE reply, read by s7commplus find_and_decompress."""
    from s7commplus import blob_decompressor

    (size,) = struct.unpack_from(">H", data)
    if 2 + size > len(data):
        raise ValueError("dictionary length")
    dictionary, reply = data[2 : 2 + size], data[2 + size :]
    saved = blob_decompressor.ZLIB_DICTIONARIES
    blob_decompressor.ZLIB_DICTIONARIES = {zlib.adler32(dictionary): dictionary} if dictionary else {}
    try:
        text = blob_decompressor.find_and_decompress(reply)
    finally:
        blob_decompressor.ZLIB_DICTIONARIES = saved
    return "none" if text is None else "t" + text.encode().hex()


def _zlib_stream(text: bytes, dictionary: bytes | None, level: int = 6) -> bytes:
    """A zlib stream as a PLC sends it: with a preset dictionary the 78 7D header, its Adler-32,
    the raw DEFLATE stream and the text's Adler-32; without one a standard stream."""
    trailer = zlib.adler32(text).to_bytes(4, "big")
    if dictionary is None:
        return zlib.compress(text, level)
    c = zlib.compressobj(level, zlib.DEFLATED, -15, zdict=dictionary)
    return b"\x78\x7d" + zlib.adler32(dictionary).to_bytes(4, "big") + c.compress(text) + c.flush() + trailer


def random_explore_xml(rng: random.Random) -> bytes:
    """A reply with object bytes around zero to three zlib streams, some cut short, broken or
    named for another dictionary, and the dictionary (or none) to read it with."""
    dictionary = rng.choice([INFLATE_DICTIONARY, INFLATE_DICTIONARY[:40], b""])
    parts = [bytes(rng.randrange(256) for _ in range(rng.randrange(12)))]
    for _ in range(rng.randrange(4)):
        text = rng.choice(INFLATE_TEXTS[:4] + [b"<a/>", "<\u00e4/>".encode(), b"\xff\xfe"])
        stream = _zlib_stream(text, rng.choice([dictionary or None, None, INFLATE_DICTIONARY[:20]]), rng.choice([0, 1, 6, 9]))
        if stream[:2] == b"\x78\x9c" and rng.randrange(2):
            stream = stream[:1] + rng.choice([b"\x01", b"\x5e", b"\xda"]) + stream[2:]
        cut = rng.randrange(6)
        if cut == 0:
            stream = stream[: rng.randrange(len(stream) + 1)]
        elif cut == 1:
            position = rng.randrange(len(stream))
            stream = stream[:position] + bytes([rng.randrange(256)]) + stream[position + 1 :]
        parts.append(stream)
        parts.append(bytes(rng.randrange(256) for _ in range(rng.randrange(6))))
    return struct.pack(">H", len(dictionary)) + dictionary + b"".join(parts)


def _area_tags_text(tags: list) -> str:
    return "[" + ",".join(":".join([
        t.name.encode().hex(), t.data_type.encode().hex(), t.address.encode().hex(), str(t.lid), str(t.byte_offset),
        "-" if t.bit_offset is None else str(t.bit_offset)]) for t in tags) + "]"


def ident_tags(data: bytes) -> str:
    """The tags of an <IdentContainer> document, read by s7commplus parse_ident_container."""
    from s7commplus.tag_browser import parse_ident_container

    return _area_tags_text(parse_ident_container(data.decode()))


def _with_dictionary(data: bytes, read):
    """A dictionary length, the dictionary and a reply, read by `read` with only that dictionary known."""
    from s7commplus import blob_decompressor

    (size,) = struct.unpack_from(">H", data)
    if 2 + size > len(data):
        raise ValueError("dictionary length")
    dictionary, reply = data[2 : 2 + size], data[2 + size :]
    saved = blob_decompressor.ZLIB_DICTIONARIES
    blob_decompressor.ZLIB_DICTIONARIES = {zlib.adler32(dictionary): dictionary} if dictionary else {}
    try:
        return read(reply)
    finally:
        blob_decompressor.ZLIB_DICTIONARIES = saved


def area_tags(data: bytes) -> str:
    """A process area's EXPLORE reply, read by s7commplus tags_from_explore."""
    from s7commplus.tag_browser import tags_from_explore

    return _area_tags_text(_with_dictionary(data, tags_from_explore))


def block_reply(data: bytes) -> str:
    """A block's EXPLORE reply, read by s7commplus BlockInterface.from_explore."""
    from s7commplus.block_interface import BlockInterface

    return interface_text(_with_dictionary(data, BlockInterface.from_explore))


def listed_blocks(data: bytes) -> str:
    """The program's EXPLORE reply, read by s7commplus datablocks_from_explore."""
    from s7commplus.tag_browser import datablocks_from_explore

    return "[" + ",".join(f"{b.name.encode().hex()}:{b.number}:{b.rid}" for b in datablocks_from_explore(data)) + "]"


IDENT_VALUES = ["0", "3", "102", "-1", " 7 ", "1_0", "x", "", "+5"]
# The M area of an S7-1200 G2 FW V4.1 from its zlib header on (s7commplus tests/test_tag_browser.py).
G2_M_AREA = (
    "eH3Om4Ibs7GvyM1RKEstKs7MzwNmJj1gMZCal5yfkpmXbqtUWpKma6Fkb2eDrgs5AHJTi7JTi2hVgOG"
    "MSCNiii8sgQEPChQ/lABjMQloHHZPGBqi+QKokhJfIBdfBkguBzuAHKeXg1MAVqejlWCgtEI1pxthL3t"
    "JcnoKHrejFWEuVHW8CfEZCE+aAaZnHI43o1XKN1BC84kFyWkfvRgAACgQWbajk3JAFAIAOJgAAAJ4fe"
    "JynqGzsa/IzVEoSy0qBgoAvatnoKSQmpecn5KZl26rVFqSpmuhZI/NBiLNBwAy/SHEAKKiogAAAAA="
)


def random_ident_container(rng: random.Random) -> str:
    """An <IdentContainer> whose tags have an address in any area and width, or miss parts of it."""
    def attrs(**values: str) -> str:
        return "".join(f' {k}="{v}"' for k, v in values.items() if rng.randrange(12))

    def number() -> str:
        return rng.choice(IDENT_VALUES) if rng.randrange(8) == 0 else str(rng.randrange(9000))

    idents = []
    for i in range(rng.randrange(6)):
        width = rng.choice(["Bit", "Bit", "Byte", "Word", "DWord", "LWord", "Array"])
        simple = f"<SimpleAccess{attrs(ByteNumber=number(), Width=width, Range=rng.choice(['Input', 'Output', 'Memory', 'Timer']))}"
        if width == "Bit" or rng.randrange(8) == 0:
            simple += f' BitNumber="{rng.randrange(8) if rng.randrange(8) else rng.choice(IDENT_VALUES)}"'
        access = rng.choice(["", "<Access/>", f"<Access>{simple}/>{simple}/></Access>", *[f"<Access>{simple} /></Access>"] * 6])
        kind = rng.choice(["", "<SimpleType/>", *[f"<SimpleType>{rng.choice(['Bool', 'Byte', 'Word', 'DWord'])}</SimpleType>"] * 6])
        idents.append(f"<{'Ident' if rng.randrange(12) else 'Other'}{attrs(Name=f't\u00e4g_{i}', LID=number())}>{kind}{access}</Ident>")
    text = "<IdentContainer>" + "".join(idents).replace("<Other", "<Ident") + "</IdentContainer>"
    return mutate_xml(rng, text) if rng.randrange(6) == 0 else text


def _around(rng: random.Random, streams: list[bytes]) -> bytes:
    """Streams with object bytes around them, some streams cut short or with a wrong byte."""
    out = bytes(rng.randrange(256) for _ in range(rng.randrange(12)))
    for stream in streams:
        fault = rng.randrange(10)
        if fault == 0:
            stream = stream[: rng.randrange(len(stream) + 1)]
        elif fault == 1:
            position = rng.randrange(len(stream))
            stream = stream[:position] + bytes([rng.randrange(256)]) + stream[position + 1 :]
        out += stream + bytes(rng.randrange(256) for _ in range(rng.randrange(6)))
    return out


def random_dictionary_reply(rng: random.Random) -> tuple[str, bytes]:
    """The reply of a process area (areatags) or a block (blockreply): streams of several dictionaries,
    and the one dictionary that is known. The dictionaries are s7commplus's, loaded at run time
    (LGPL-3.0), so these inputs are not in the corpus."""
    from s7commplus.zlib_dicts import ZLIB_DICT_IDENTITIES, ZLIB_DICTIONARIES

    dictionaries = {p.kind: ZLIB_DICTIONARIES[a] for a, p in ZLIB_DICT_IDENTITIES.items()}
    kind, wanted = rng.choice([("areatags", ["IntfDescTag"]), ("blockreply", ["DebugInfo IntfDesc", "IntfDesc"])])
    streams = []
    for _ in range(rng.randrange(4)):
        stream_kind = rng.choice([*wanted, *wanted, "LineComm"])
        text = random_ident_container(rng) if kind == "areatags" else random_interface(rng)
        streams.append(_zlib_stream(text.encode(), dictionaries[stream_kind]))
    known = rng.choice([*[dictionaries[rng.choice(wanted)]] * 6, b"", dictionaries["LineComm"]])
    return kind, struct.pack(">H", len(known)) + known + _around(rng, streams)


def random_block_list(rng: random.Random) -> bytes:
    """A program's EXPLORE reply: a PlcContentInfo document in a standard zlib stream of any level."""
    entities = []
    for i in range(rng.randrange(6)):
        def number() -> str:
            return rng.choice(IDENT_VALUES) if rng.randrange(8) == 0 else str(rng.randrange(1 << 32))
        parts = [f' {k}="{v}"' for k, v in (
            ("Name", f"DB_{i}"), ("Number", number()), ("Type", rng.choice(["DB", "DB", "FB", "OB"]))) if rng.randrange(12)]
        header = "<Header" + "".join(parts) + "/>"
        rid = f' Rid="{number()}"' if rng.randrange(12) else ""
        entity = f'<Entity Id="{rng.choice(["Block", "Block", "Block", "Tag"])}"{rid}>'
        entity += rng.choice([header, header, header, header + header, "", "<Other/>" + header])
        if rng.randrange(5) == 0 and entities:
            entity += entities.pop()
        entities.append(entity + "</Entity>")
    text = "<PlcContentInfo>" + "".join(entities) + "</PlcContentInfo>"
    if rng.randrange(6) == 0:
        text = mutate_xml(rng, text)
    streams = [zlib.compress(text.encode(), rng.choice([0, 1, 5, 6, 9]))]
    return _around(rng, streams * rng.choice([0, 1, 1, 1, 1, 2]))


def check_area_tags() -> None:
    """The tags in the captured M area of an S7-1200 G2 FW V4.1, read by the Lean oracle and by
    tags_from_explore. They must be equal."""
    from s7commplus.zlib_dicts import ZLIB_DICTIONARIES

    dictionary = ZLIB_DICTIONARIES[0xCE9B821B]
    data = struct.pack(">H", len(dictionary)) + dictionary + base64.b64decode(G2_M_AREA)
    line = subprocess.run([str(ORACLE)], input=f"areatags {data.hex()}\n",
                          capture_output=True, text=True, encoding="utf-8", check=True, timeout=300).stdout.strip()
    expected = python_decode("areatags", data)
    if line != expected or "%MW102".encode().hex() not in line:
        raise SystemExit(f"captured M area: {line} instead of {expected}")
    print("the captured M area of an S7-1200 G2 read, 0 differ")


def gcm24(data: bytes) -> str:
    """A key, an IV and a plaintext, encrypted by s7commplus AesGcm24."""
    from s7commplus.v1_session_key.aes_gcm import AesGcm24

    if len(data) < 32:
        raise ValueError("key and IV")
    gcm = AesGcm24(data[:16])
    gcm.start(data[16:32])
    return gcm.encrypt(data[32:]).hex() + "/" + gcm.tag().hex()


def plcsim_blob(data: bytes) -> str:
    """The PLCSIM blob and session key from s7commplus's authenticator, with the draws given."""
    from s7commplus.v1_session_key.plcsim.authenticator import authenticate

    if len(data) != 180:
        raise ValueError("sizes")
    blob, session_key = authenticate(
        data[0:20], data[116:180], key1=data[20:44], key2=data[44:68], iv=data[68:84],
        scalar=int.from_bytes(data[84:116], "big"),
    )
    return blob.hex() + "/" + session_key.hex()


def plcsim_legitimation(data: bytes) -> str:
    """The PLCSIM legitimation answer from s7commplus, with the IV and the seed's scalar given."""
    from s7commplus.v1_session_key.key_derivation import (
        derive_challenge_encryption_key, derive_legitimation_challenge_key,
    )
    from s7commplus.v1_session_key.legitimation import solve_legitimate_challenge_plcsim
    from s7commplus.v1_session_key.plcsim.seed import encrypt_seed

    if len(data) < 156:
        raise ValueError("sizes")
    challenge, session_key, iv, scalar, public_key = data[0:20], data[20:44], data[44:60], data[60:92], data[92:156]
    password = data[156:].decode("utf-8")
    challenge_key = derive_challenge_encryption_key(derive_legitimation_challenge_key(session_key))
    seed = encrypt_seed(public_key, challenge_key, int.from_bytes(scalar, "big"))
    return solve_legitimate_challenge_plcsim(challenge, public_key, session_key, password, seed=seed, iv=iv).hex()


_P256_ORDER = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


def plcsim_public_keys() -> list[bytes]:
    """The bundled family-03 public keys of s7commplus."""
    from s7commplus.v1_session_key.keys import fingerprints_for_family, get_public_key

    return [get_public_key(fingerprint) for fingerprint in fingerprints_for_family(3)]


def random_scalar(rng: random.Random) -> bytes:
    return rng.choice([1, 2, _P256_ORDER - 1, _P256_ORDER, 0, rng.randrange(1, _P256_ORDER)]
                      + [rng.randrange(1, _P256_ORDER)] * 6).to_bytes(32, "big")


def random_plcsim(rng: random.Random) -> list[tuple[str, bytes]]:
    """Inputs of the three PLCSIM kinds: bundled keys, now and then a key off the curve."""
    keys = plcsim_public_keys()
    def key() -> bytes:
        chosen = rng.choice(keys)
        if rng.randrange(8) == 0:
            position = rng.randrange(64)
            chosen = chosen[:position] + bytes([chosen[position] ^ 1]) + chosen[position + 1 :]
        return chosen
    def draw(n: int) -> bytes:
        return bytes(rng.randrange(256) for _ in range(n))
    password = rng.choice(["", "secret", "p\u00e4ss", "x" * 40])
    return [
        ("gcm24", draw(32) + draw(rng.randrange(80))),
        ("plcsimblob", draw(20) + draw(24) + draw(24) + draw(16) + random_scalar(rng) + key()),
        ("plcsimlegit", draw(20) + draw(24) + draw(16) + random_scalar(rng) + key() + password.encode()),
    ]


# Made-up preset dictionaries and documents in the style of the Siemens ones (which are
# LGPL-3.0 and stay out of the corpus).
INFLATE_DICTIONARY = b'<?xml version="1.0" encoding="utf-8"?><Comments><Comment Path="" UId=""><DictEntry Language="en-US">'
INFLATE_TEXTS = [
    b"",
    b"a",
    INFLATE_DICTIONARY + b"Motor speed</DictEntry></Comment></Comments>",
    b'<Comment Path="1.2.3"><DictEntry Language="de-DE">Drehzahl \xc3\xa4</DictEntry></Comment>' * 30,
    bytes(range(256)) * 3,
]


def deflate_seeds() -> list[bytes]:
    """Raw DEFLATE streams of every block kind: stored, fixed and dynamic Huffman, with and without the dictionary."""
    out = []
    for text in INFLATE_TEXTS:
        for level, strategy in ((0, zlib.Z_DEFAULT_STRATEGY), (1, zlib.Z_FIXED), (6, zlib.Z_DEFAULT_STRATEGY),
                                (9, zlib.Z_HUFFMAN_ONLY), (9, zlib.Z_RLE)):
            for dictionary in (b"", INFLATE_DICTIONARY):
                kwargs = {"zdict": dictionary} if dictionary else {}
                c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy, **kwargs)
                stream = c.compress(text) + c.flush()
                out.append(struct.pack(">H", len(dictionary)) + dictionary + stream + b"\x00\x01")
    return out


def xml_text(element: ET.Element) -> str:
    """An element tree in the form the Lean oracle prints it."""
    def opt(text: str | None) -> str:
        return "-" if text is None else "t" + text.encode().hex()
    attrs = "".join(f",{k.encode().hex()}={v.encode().hex()}" for k, v in element.attrib.items())
    children = "".join("," + xml_text(child) for child in element)
    return f"({element.tag.encode().hex()}{attrs},{opt(element.text)}{children},{opt(element.tail)})"


def line_comments(data: bytes) -> str:
    """A key and a document, read by s7commplus _parse_comments."""
    from s7commplus.blob_decompressor import PresetStream
    from s7commplus.comments import _parse_comments
    from s7commplus.zlib_dicts import PresetIdentity

    size = data[0]
    if 1 + size > len(data):
        raise ValueError("key length")
    key = data[1 : 1 + size].decode("utf-8")
    text = data[1 + size :].decode("utf-8")
    comments = _parse_comments([PresetStream(PresetIdentity(0, "LineComm", 0), text)], "LineComm", key)
    out = ";".join(
        value.encode().hex() + "=" + ",".join(f"{lang.encode().hex()}:{t.encode().hex()}" for lang, t in texts.items())
        for value, texts in comments.items()
    )
    return out or "none"


def presets(data: bytes) -> str:
    """The preset-dictionary headers s7commplus iter_preset_headers finds."""
    from s7commplus.blob_decompressor import iter_preset_headers

    out = ";".join(f"{o}:{p.kind.replace(' ', '_')}:{p.version:08x}" for o, p in iter_preset_headers(data))
    return out or "none"


XML_SEEDS = [
    '<?xml version="1.0" encoding="utf-8"?><Comments><Comment Path="52:51"><DictEntry Language="en-US">Motor speed'
    '</DictEntry><DictEntry Language="de-DE">Drehzahl \u00e4</DictEntry></Comment><Comment UId="7">'
    '<DictEntry Language="en-US">library</DictEntry></Comment><Comment Path="52:51"><DictEntry Language="en-US">again'
    '</DictEntry></Comment></Comments>',
    '<TagLineComm><Comment RefID="1234"><DictEntry Language="en-US">Start &amp; stop</DictEntry>'
    '<DictEntry Language="en-US"></DictEntry><DictEntry>no language</DictEntry></Comment></TagLineComm>',
    '<IdentES version="2.0"><AutoNumber>False</AutoNumber><TimeStampData T0="639319969907268181" />'
    '<DatablockType type="SharedDB" oftype="Undef" ofnumber="0" /><HeaderData Author="A" Family="F" Name="10" '
    'Version="10.0" /><DownloadHistory>DB10-6;</DownloadHistory></IdentES>',
    "<a x='1&#9;2'\r\n y=\"&lt;&#x41;\">t<![CDATA[<c>]]><!-- c -->u<b/>tail</a>\n<!-- end -->",
]

XML_TOKENS = [
    "<", ">", "&", ";", "&amp;", "&lt;", "&gt;", "&quot;", "&apos;", "&#65;", "&#x41;", "&#X41;", "&#0;", "&#x0;",
    "&#xD800;", "&#x10FFFF;", "&#1114112;", "&#9;", "&#13;", "&#10;", "&foo;", "&#;", "&#x;", '"', "'", "=", " ",
    "\r\n", "\r", "\n", "\t", "<!--", "-->", "--", "<!---->", "<![CDATA[", "]]>", "<![CDATA[x]]>", "<?pi x?>",
    "<!DOCTYPE a>", "</a>", "<b/>", "<a>", ' xmlns="u"', "a:b", "\u00e9", "\u4e2d", "\x00", "\x01", "\x7f",
    "\ufffe", "\ufeff", "\U0001f600", "/", "?>", '<?xml version="1.0"?>', ' encoding="latin-1"', ' standalone="yes"',
    "<?xml", "x", "1", ".", "-", "_", ":", "/>", ' xmlns:p="u"', "p:", ' xml:lang="en"', ' xmlns=""', ' p:x="1"',
    ' xmlns:p=""', ' xmlns:xml="v"', "<p:a/>", "</p:a>",
]


def random_xml(rng: random.Random) -> str:
    """A small document in the style of the controller documents."""
    names = ["a", "Comment", "DictEntry", "b_1", "x.y", "_z-", "Member", "Root"]
    def text() -> str:
        parts = ["", "Motor", " speed ", "\u00e4\u00f6", "&amp;", "&#x41;", "<![CDATA[<x>&]]>", "<!-- c -->", "\n  ",
                 "\r\n", "1 &lt; 2", "&quot;"]
        return "".join(rng.choice(parts) for _ in range(rng.randrange(3)))
    def value() -> str:
        parts = ["", "1:2", "en-US", "a b", "\t", "\n", "&amp;", "&#9;", "'", "x&lt;y"]
        return "".join(rng.choice(parts) for _ in range(rng.randrange(3)))
    def element(depth: int) -> str:
        tag = rng.choice(names)
        attrs = ""
        for name in rng.sample(["Path", "RefID", "Language", "UId", "n"], rng.randrange(4)):
            quote = rng.choice(['"', "'"])
            space = rng.choice([" ", "  ", "\n"])
            attrs += f"{space}{name}{rng.choice(['=', ' = '])}{quote}{value().replace(quote, '')}{quote}"
        if depth == 0 or rng.random() < 0.3:
            return f"<{tag}{attrs}{rng.choice(['/>', ' />'])}"
        body = text() + "".join(element(depth - 1) + text() for _ in range(rng.randrange(4)))
        return f"<{tag}{attrs}>{body}</{tag}{rng.choice(['', ' '])}>"
    prolog = rng.choice(["", '<?xml version="1.0" encoding="utf-8"?>', "<?xml version='1.0'?>\n", "<!-- x -->", "\n "])
    return prolog + element(rng.randrange(1, 4)) + rng.choice(["", "\n", "<!-- end -->", " "])


def mutate_xml(rng: random.Random, text: str, tokens: list[str] | None = None) -> str:
    tokens = tokens or XML_TOKENS
    for _ in range(rng.randrange(1, 3)):
        i = rng.randrange(len(text) + 1)
        choice = rng.randrange(3)
        if choice == 0:
            text = text[:i] + rng.choice(tokens) + text[i:]
        elif choice == 1:
            text = text[:i] + text[i + rng.randrange(1, 4):]
        else:
            text = text[:i] + rng.choice(tokens) + text[i + rng.randrange(1, 4):]
    return text


def xml_inputs(rng: random.Random, count: int) -> list[tuple[str, bytes]]:
    """Generated and mutated documents for the xml and linecomments kinds."""
    out: list[tuple[str, bytes]] = []
    for i in range(count):
        text = random_xml(rng)
        if i % 2:
            text = mutate_xml(rng, text)
        data = text.encode("utf-8", "surrogatepass")
        out.append(("xml", data))
        key = rng.choice([b"Path", b"RefID", b"Language", b"", b"n"])
        out.append(("linecomments", bytes([len(key)]) + key + data))
    return out


def member_text(m) -> str:
    referenced = "-" if m.referenced_type is None else m.referenced_type.encode().hex()
    head = ":".join([m.name.encode().hex(), m.data_type.encode().hex(), str(m.lid), str(m.offset), str(m.rid),
                     m.section.encode().hex(), str(m.id), referenced])
    return "(" + head + "".join("," + member_text(f) for f in m.fields) + ")"


def interface_text(i) -> str:
    source = "-" if i.source is None else i.source.encode().hex()
    kind = "-" if i.kind is None else i.kind.encode().hex()
    refs = ",".join(r.encode().hex() for r in sorted(i.references))
    return "[" + "".join(member_text(m) for m in i.members) + f"];{source};{kind};{refs}"


def block_interface(data: bytes) -> str:
    """Limits and a <BlockInterface> document, read by s7commplus BlockInterface.from_xml."""
    from s7commplus.block_interface import BlockInterface

    max_members, max_depth = struct.unpack_from(">HB", data)
    return interface_text(BlockInterface.from_xml(data[3:].decode("utf-8"), max_members, max_depth))


def tag_interface(data: bytes) -> str:
    from s7commplus.block_interface import BlockInterface

    return interface_text(BlockInterface.from_tag_xml([data.decode("utf-8")]))


def id_path(data: bytes) -> str:
    """A LineComm id path resolved by s7commplus resolve_id_path against an interface, with a second
    interface's members as the type of every reference of the first."""
    from s7commplus.block_interface import BlockInterface, resolve_id_path

    n = data[0]
    path = data[1 : 1 + n].decode("utf-8")
    (m,) = struct.unpack_from(">H", data, 1 + n)
    start = 3 + n
    if start + m > len(data):
        raise ValueError("document length")
    main = BlockInterface.from_xml(data[start : start + m].decode("utf-8"))
    rest = data[start + m :].decode("utf-8")
    types = {}
    if rest:
        members = BlockInterface.from_xml(rest).members
        types = {r: members for r in main.references}
    resolved = resolve_id_path(main.members, path, types=types)
    return "none" if resolved is None else resolved.encode().hex()


INTERFACE_SEEDS = [
    '<BlockInterface><Part Kind="DBSource" Block="DB1"><Payload><Root>'
    '<Member Name="arr" Type=\'Array[0..1] of "Motor"\' RID="0x02010011" ID="60" LID="1" StdO="0" SubPartIndex="0" />'
    '<Member Name="speed" RID="0x02000005" ID="61" LID="2" StdO="4" />'
    '<Member Name="s" RID="0x12345678" ID="62" LID="3" StdO="6" SubPartIndex="1" />'
    '</Root></Payload><SubParts><Part Kind="DataTypeSource" Block="Motor"><Payload><Root>'
    '<Member Name="on" RID="0x02000001" ID="51" LID="1" StdO="0" /></Root></Payload></Part>'
    '<Part Kind="Structure"><Payload><Member><Member Name="x" RID="0x02000030" ID="3" LID="9" StdO="0" />'
    '</Member></Payload></Part></SubParts></Part><ExternalType Name="Other" /></BlockInterface>',
    '<BlockInterface><Part Kind="BlockSource" Block="FB1"><Payload><Root>'
    '<Member Name="Input" SubPartIndex="0" /><Member Name="Static" SubPartIndex="1" />'
    '<Member Name="Return"><Member Name="Ret_Val" RID="0x02000005" ID="9" LID="1" StdO="0" /></Member>'
    '</Root></Payload><SubParts><Part Kind="InputSection"><Payload><Member>'
    '<Member Name="start" RID="0x02000001" ID="1" LID="1" StdO="0" /></Member></Payload></Part>'
    '<Part Kind="StaticSection"><Payload><Member><Member Name="t" Type="IEC_TIMER" RID="0x0200001f" ID="2" LID="2" '
    'StdO="0" SubPartIndex="3" /></Member></Payload></Part><Part Kind="ConstantSection"><Payload><Member>'
    '<Member Name="N" RID="0x02000005" ID="3" LID="3" StdO="0" /></Member></Payload></Part>'
    '<Part Block="IEC_TIMER" /></SubParts></Part></BlockInterface>',
    '<BlockInterface><Part Kind="Values" Block="IDB"><SubParts><Part Kind="BlockSource" Block="FB1"><Payload><Root>'
    '<Member Name="v" RID="0x02000005" ID="5" LID="1" StdO="0" /></Root></Payload></Part></SubParts></Part>'
    '</BlockInterface>',
]

TAG_SEEDS = [
    '<Tags><Ident Name="Start" LID="12"><UserDataType>UDT_A</UserDataType></Ident><Ident Name="Stop" LID="13" />'
    '<Ident Name="" LID="14" /><Ident Name="Bad" LID="x" /><Group><Ident Name="Deep" LID="007"><UserDataType />'
    '</Ident></Group></Tags>',
]

INTERFACE_TOKENS = [
    ' RID="0x02000005"', ' RID=""', ' RID="zz"', ' RID="-0x5"', ' RID="0x_2000001"', ' RID="0X02000011"',
    ' Type="Int"', ' Type=\'"Motor"\'', ' Type="Array[0..1, 0..2] of Int"', ' Type=\'Array[0.."N"] of Bool\'',
    ' Type="Struct"', ' ID="0"', ' ID="51"', ' ID=" 7 "', ' ID="1_0"', ' ID="+7"', ' ID="x"', ' LID="-3"',
    ' SubPartIndex="0"', ' SubPartIndex="1"', ' SubPartIndex="2"', ' SubPartIndex="9"', ' SubPartIndex="-1"',
    ' Kind="Structure"', ' Kind="Values"', ' Kind="BlockSource"', ' Kind="DataTypeSource"', ' Kind="StaticSection"',
    ' Kind=""', ' Block="Motor"', ' Block=""', '<Member Name="m" RID="0x02000001" ID="7" />', "<Member>", "</Member>",
    "<Part>", "</Part>", "<SubParts>", "</SubParts>", "<Payload>", "</Payload>", '<ExternalType Name="E" />',
]

ID_PATHS = ["60", "61", "62", "60[0]", "60[0]:51", "60:51", "60[0,1]:51", "62:3", "51", "1", "2", "2:1", "5", "9",
            "0", "x", "", "60[-1]", "12345678901", "60:51:1", "3", "61[0]"]


def random_interface(rng: random.Random) -> str:
    """A seed with attributes and elements added, replaced or removed where they stay well-formed."""
    text = rng.choice(INTERFACE_SEEDS)
    for _ in range(rng.randrange(5)):
        choice = rng.randrange(3)
        if choice == 0:
            token = rng.choice(INTERFACE_TOKENS)
            spots = [m.start() for m in re.finditer(r" ?/?>", text)] if token.startswith(" ") else \
                [m.end() for m in re.finditer(r">", text)]
            if spots:
                i = rng.choice(spots)
                text = text[:i] + token + text[i:]
        elif choice == 1:
            attrs = list(re.finditer(r' [A-Za-z]+="[^"]*"', text))
            if attrs:
                m = rng.choice(attrs)
                text = text[: m.start()] + text[m.end():]
        else:
            attrs = list(re.finditer(r' (RID|ID|SubPartIndex|Kind|Type|Block)="[^"]*"', text))
            same = [t for t in INTERFACE_TOKENS if attrs and t.startswith(" ")]
            if attrs and same:
                m = rng.choice(attrs)
                text = text[: m.start()] + rng.choice(same) + text[m.end():]
    return text


def interface_inputs(rng: random.Random, count: int, real: list[str]) -> list[tuple[str, bytes]]:
    """Generated, mutated and captured interface documents for interface, tagxml and idpath."""
    out: list[tuple[str, bytes]] = []
    for i in range(count):
        text = rng.choice(real) if real and i % 4 == 0 else random_interface(rng)
        if i % 3 == 0:
            text = mutate_xml(rng, text)
        limits = struct.pack(">HB", rng.choice([250, 250, 60000, 3, 0]), rng.choice([64, 64, 2, 1]))
        out.append(("interface", limits + text.encode()))
        path = rng.choice(ID_PATHS).encode()
        types = random_interface(rng).encode() if rng.random() < 0.5 else b""
        main = text.encode()
        out.append(("idpath", bytes([len(path)]) + path + struct.pack(">H", len(main)) + main + types))
        tags = mutate_xml(rng, TAG_SEEDS[0]) if i % 2 else TAG_SEEDS[0]
        out.append(("tagxml", tags.encode()))
    return out


def real_interfaces() -> tuple[list[str], list[tuple[str, list[str]]]]:
    """The interface documents and LineComm paths of the captured blocks, inflated with s7commplus's
    dictionaries at run time (they are LGPL-3.0 and not in the corpus)."""
    from s7commplus.blob_decompressor import iter_preset_streams

    captured = json.loads((ROOT / "fixtures" / "s7-1200-1500-block-interfaces.json").read_text())
    docs, pairs = [], []
    for reply in captured["replies"]:
        streams = list(iter_preset_streams(bytes.fromhex(reply["hex"])))
        interfaces = [s.text for s in streams if s.preset.kind in ("DebugInfo IntfDesc", "IntfDesc")]
        paths = [c.get("Path") for s in streams if s.preset.kind == "LineComm" for c in s.xml.iter("Comment") if c.get("Path")]
        docs += interfaces[:1]
        if interfaces:
            pairs.append((interfaces[0], paths))
    return docs, pairs


def check_real_interfaces() -> None:
    """Every captured block interface and every LineComm path in its block, read by the Lean oracle and
    by s7commplus. They must be equal."""
    docs, pairs = real_interfaces()
    cases = [("interface", struct.pack(">HB", 60000, 64) + doc.encode()) for doc in docs]
    for doc, paths in pairs:
        main = doc.encode()
        cases += [("idpath", bytes([len(p.encode())]) + p.encode() + struct.pack(">H", len(main)) + main) for p in paths]
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {data.hex()}\n" for kind, data in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [kind for (kind, data), line in zip(cases, lean) if line != python_decode(kind, data)]
    resolved = sum(1 for (kind, data), line in zip(cases, lean) if kind == "idpath" and not line.startswith("ok none"))
    print(f"{len(docs)} captured block interfaces and {len(cases) - len(docs)} LineComm paths ({resolved} resolved) read, {len(wrong)} differ")
    if len(lean) != len(cases) or wrong or not docs:
        raise SystemExit(f"{len(wrong)} captured interfaces or paths differ")


def _str16(data: bytes, pos: int) -> tuple[str, int]:
    (n,) = struct.unpack_from(">H", data, pos)
    if pos + 2 + n > len(data):
        raise ValueError("string")
    return data[pos + 2 : pos + 2 + n].decode("utf-8"), pos + 2 + n


class _Warnings(logging.Handler):
    def __init__(self) -> None:
        super().__init__(logging.WARNING)
        self.seen = False

    def emit(self, record: logging.LogRecord) -> None:
        self.seen = True


def program_objects(data: bytes) -> str:
    """The objects _parse_program_objects() lists, as the Lean oracle prints them. A reply it reads only in part
    (it logs a warning: an undecodable value, or objects left open) is a quirk: the Lean reader refuses it."""
    from s7commplus.client import _parse_program_objects

    handler = _Warnings()
    log = logging.getLogger("s7commplus.client")
    log.addHandler(handler)
    try:
        objects = _parse_program_objects(data)
    finally:
        log.removeHandler(handler)
    if handler.seen:
        raise PythonQuirk()

    def opt(value: object) -> str:
        return "-" if value is None else str(value)

    def language(name: str | None) -> str:
        from s7commplus.protocol import BlockLanguage

        if name is None:
            return "-"
        return name.removeprefix("language ") if name.startswith("language ") else str(BlockLanguage[name].value)

    return ";".join(
        f"{o.rid}:{o.class_id}:{o.name.encode().hex()}:{language(o.language)}:{int(o.knowhow_protected)}:{int(o.unlinked)}:{opt(o.block_number)}"
        for o in objects
    ) or "none"


def random_program_objects(rng: random.Random) -> bytes:
    """An EXPLORE reply of the program with names, numbers, languages, know-how and unlinked flags in several forms."""

    def number() -> bytes:
        return rng.choice([
            b"\x00\x03" + struct.pack(">H", rng.randrange(65536)), b"\x00\x04" + vlq.encode_uint32_vlq(rng.randrange(1 << 20)),
            b"\x00\x02" + bytes([rng.randrange(256)]), b"\x10\x03\x01\x00\x05", _wstring("7"),
        ])

    def language() -> bytes:
        return rng.choice([
            b"\x00\x02" + bytes([rng.choice([1, 2, 3, 4, 5, 0x80, 200])]), b"\x00\x03" + struct.pack(">H", rng.choice([5, 300])),
            b"\x00\x0b" + struct.pack(">H", 4), b"\x10\x02\x01\x05", b"\x00\x03\x00\x00", _blob_value(b""),
        ])

    def flag() -> bytes:
        return rng.choice([b"\x00\x01" + bytes([rng.randrange(2)]), b"\x00\x02\x00", _blob_value(b""), _blob_value(b"\x01")])

    def struct_value() -> bytes:
        members = b"".join(vlq.encode_uint32_vlq(key) + b"\x00\x02" + bytes([rng.randrange(256)]) for key in range(1, rng.randrange(1, 4)))
        return b"\x00\x17" + struct.pack(">I", 0x00000D77) + members + b"\x00"

    def make(depth: int) -> bytes:
        attributes = []
        for _ in range(rng.randrange(5)):
            attribute = rng.choice([233, 2521, 2523, 0x9DC, 0x9DF, 1])
            value = {
                233: lambda: rng.choice([_wstring(rng.choice(["DB1", "Pump", "", "A\u00e9"])), _blob_value("Motor".encode("utf-16-be"))]),
                2521: number, 2523: language, 0x9DC: lambda: rng.choice([struct_value(), flag()]), 0x9DF: flag, 1: struct_value,
            }[attribute]()
            attributes.append((attribute, value))
        children = [make(depth + 1) for _ in range(rng.randrange(3))] if depth < 3 else []
        rid = rng.choice([0x8A0E0001, 0x8A120001, 0x89FD0001, 3, 0x8A130002])
        return _explore_object(rid, rng.choice([2574, 2578, 2579, 3932, 2647]), attributes, children)

    return vlq.encode_uint64_vlq(0) + b"".join(make(0) for _ in range(rng.randrange(1, 4))) + b"\x00" * rng.randrange(3)


def ident_es(data: bytes) -> str:
    """A block's IdentES document read as parse_block_properties() reads it (flags, type info, number, text)."""
    from s7commplus.block_properties import _datablock_kind, _element_attributes, _int

    if len(data) < 9:
        raise ValueError("flags, type info and number")
    flags, rid, number = data[0], int.from_bytes(data[1:5], "big"), int.from_bytes(data[5:9], "big")
    text = data[9:].decode("utf-8")
    document = None
    if text:
        try:
            document = ET.fromstring(text)
        except ET.ParseError:
            document = None
    header = _element_attributes(document, "HeaderData")
    kind = type_name = type_number = datablock_type = None
    if flags & 1:
        datablock = _element_attributes(document, "DatablockType")
        datablock_type = datablock.get("type")
        kind = _datablock_kind(datablock, rid if flags & 2 else None, number if flags & 4 else None)
        if kind.value in ("instance", "udt"):
            type_name = datablock.get("ofname")
            type_number = _int(datablock.get("ofnumber"))

    def hexed(value: str | None) -> str:
        return "-" if value is None else value.encode().hex()

    return "/".join([
        hexed(header.get("Author")), hexed(header.get("Family")), hexed(header.get("Name")), hexed(header.get("Version")),
        hexed(datablock_type), "-" if kind is None else kind.value, hexed(type_name), "-" if type_number is None else str(type_number),
    ])


IDENT_ES_SEEDS = [
    '<IdentES version="1.0"><CoreSubtype>DB</CoreSubtype><HeaderData Version="0.1" /><IsSystem>false</IsSystem></IdentES>',
    '<IdentES><HeaderData Author="Gijs" Family="Pumps" Name="P1" Version="1.2" />'
    '<DatablockType type="IDBofFB" oftype="FB" ofname="Pump" ofnumber="60" /></IdentES>',
    '<IdentES><HeaderData Version="0.1" /><DatablockType type="DBOfType" oftype="UDT" ofname="Motor" ofnumber=" +7 " /></IdentES>',
    '<IdentES><HeaderData /><DatablockType type="SharedDB" /></IdentES>',
    '<IdentES><X><HeaderData Author="a" /></X><HeaderData Author="b" /><DatablockType type="TechnologyDB" /></IdentES>',
    '<HeaderData Author="root"><HeaderData Author="child" /></HeaderData>',
    '<IdentES><DatablockType oftype="FB" ofname="F" ofnumber="1_000" /></IdentES>',
]
IDENT_ES_TOKENS = [
    "<HeaderData ", "<DatablockType ", 'type="SharedDB" ', 'type="IDBofFB" ', 'type="DBOfType" ', 'oftype="FB" ',
    'oftype="UDT" ', 'ofname="M" ', 'ofnumber="12" ', 'ofnumber="-3" ', 'ofnumber="x" ', 'Author="&amp;" ', "/>", ">",
    "</IdentES>", "<IdentES>", "<!-- c -->", '"', "<", "&lt;",
]


def random_ident_es(rng: random.Random) -> bytes:
    text = rng.choice(IDENT_ES_SEEDS)
    for _ in range(rng.randrange(4)):
        position = rng.randrange(len(text) + 1)
        if rng.randrange(2):
            text = text[:position] + rng.choice(IDENT_ES_TOKENS) + text[position:]
        else:
            text = text[:position] + text[position + rng.randrange(1, 6):]
    if rng.randrange(8) == 0:
        text = ""
    flags = rng.randrange(8)
    rid = rng.choice([0x92000005, 0x93000001, 0x91FD0002, 0x91FF0003, 0x12345678])
    return bytes([flags]) + struct.pack(">II", rid, rng.choice([5, 6])) + text.encode()


def comment_objects(data: bytes) -> str:
    """The objects `CommentCollector.add` takes from an EXPLORE reply, as the Lean oracle prints them."""
    from s7commplus.comments import _AREAS, _BLOCK_CLASS_IDS
    from s7commplus.typeinfo import START_OF_OBJECT, parse_object_list

    _return_value, offset = vlq.decode_uint64_vlq(data, 0)
    offset = data.find(START_OF_OBJECT, offset)
    pending = deque(parse_object_list(data, offset)[0] if offset >= 0 else [])
    out = []
    while pending:
        obj = pending.popleft()
        pending.extend(obj.objects)
        rid = obj.relation_id
        raw_name = obj.attributes.get(Ids.OBJECT_VARIABLE_TYPE_NAME, b"")
        name = decode_object_name(raw_name)
        if rid not in _AREAS and not (name and obj.class_id in _BLOCK_CLASS_IDS):
            continue
        root = obj.class_id == Ids.DB_CLASS_RID and rid & 0xFFFF0000 == Ids.DB_ACCESS_AREA_BASE
        documents = [obj.attributes.get(attribute, b"").hex() for attribute in COMMENT_ATTRIBUTES]
        out.append(":".join([str(rid), str(obj.class_id), name.encode().hex(), str(int(rid in _AREAS)), str(int(root)), *documents]))
    return ";".join(out) or "none"


COMMENT_ATTRIBUTES = (Ids.OBJECT_VARIABLE_TYPE_NAME, Ids.DATA_INTERFACE_INTERFACE_DESCRIPTION, Ids.DATA_INTERFACE_LINE_COMMENTS)


def _explore_object(rid: int, class_id: int, attributes: list[tuple[int, bytes]], children: list[bytes] = ()) -> bytes:
    out = b"\xa1" + struct.pack(">I", rid) + vlq.encode_uint32_vlq(class_id) + b"\x00\x00"
    for attribute, value in attributes:
        out += b"\xa3" + vlq.encode_uint32_vlq(attribute) + value
    return out + b"".join(children) + b"\xa2"


def _wstring(text: str) -> bytes:
    raw = text.encode()
    return b"\x00\x15" + vlq.encode_uint32_vlq(len(raw)) + raw


def _blob_value(data: bytes) -> bytes:
    return b"\x00\x14\x00" + vlq.encode_uint32_vlq(len(data)) + data


def _sparse_blobs(parts: list[bytes]) -> bytes:
    out = b"\x40\x14"
    for key, part in enumerate(parts, 1):
        out += vlq.encode_uint32_vlq(key) + b"\x00" + vlq.encode_uint32_vlq(len(part)) + part
    return out + b"\x00"


def random_comment_objects(rng: random.Random) -> bytes:
    """An EXPLORE reply of the program: blocks, areas and other objects, some nested, with names and documents."""
    names = ["DB1", "Motor", "Pump", "", "A\u00e9", "\u00ff", "x" * 3]
    rids = [0x8A0E0001, 0x8A0E0002, 0x8A120001, 0x89FD0001, 80, 81, 82, 83, 84, 85, 3, 0x8A0E0001]
    classes = [Ids.DB_CLASS_RID, Ids.FB_CLASS_RID, Ids.UDT_CLASS_RID, 2577, 0]

    def name_value() -> bytes:
        choice = rng.randrange(6)
        name = rng.choice(names)
        if choice == 0:
            return _blob_value(name.encode("utf-16-be") + b"\x00" * rng.randrange(3))
        if choice == 1:
            return _blob_value(bytes(rng.randrange(256) for _ in range(rng.randrange(5))))
        if choice == 2:
            return _blob_value(name.encode("latin-1"))
        return _wstring(name)

    def document() -> bytes:
        data = bytes(rng.randrange(256) for _ in range(rng.randrange(8))) + bytes.fromhex(rng.choice(["787d66052b13", "787d3c55436a", ""]))
        return _sparse_blobs([data, data[:3]]) if rng.randrange(3) == 0 else _blob_value(data)

    def make(depth: int) -> bytes:
        attributes = []
        for attribute in COMMENT_ATTRIBUTES + (Ids.OBJECT_VARIABLE_TYPE_NAME, 1):
            if rng.randrange(3):
                attributes.append((attribute, name_value() if attribute == Ids.OBJECT_VARIABLE_TYPE_NAME else document()))
        children = [make(depth + 1) for _ in range(rng.randrange(3))] if depth < 3 else []
        return _explore_object(rng.choice(rids), rng.choice(classes), attributes, children)

    return vlq.encode_uint64_vlq(rng.choice([0, 0, 0, 5])) + b"".join(make(0) for _ in range(rng.randrange(1, 4)))


def resolve_comments(data: bytes) -> str:
    """Blocks and areas collected as CommentCollector.add collects them, resolved, and looked up."""
    from s7commplus.blob_decompressor import PresetStream
    from s7commplus.comments import CommentCollector, _BlockComments
    from s7commplus.typeinfo import PROCESS_AREAS
    from s7commplus.zlib_dicts import PresetIdentity

    def stream(kind: str, text: str) -> list[PresetStream]:
        return [PresetStream(PresetIdentity(0, kind, 0), text)] if text else []

    max_comments, max_depth, count = struct.unpack_from(">IBB", data)
    pos = 6
    collector = CommentCollector()
    for _ in range(count):
        kind = data[pos]
        pos += 1
        if kind <= 1:
            name, pos = _str16(data, pos)
            iface, pos = _str16(data, pos)
            lc, pos = _str16(data, pos)
            if not name:
                continue
            if kind == 0:
                collector._roots[name] = None
            streams = stream("DebugInfo IntfDesc", iface) + stream("LineComm", lc)
            if not streams:
                continue
            try:
                collector._blocks[name] = _BlockComments.for_block(streams)
            except ValueError:
                pass
        elif kind == 2:
            idx = data[pos]
            tags, pos = _str16(data, pos + 1)
            tlc, pos = _str16(data, pos)
            if idx >= len(PROCESS_AREAS):
                raise ValueError("area index")
            streams = stream("IntfDescTag", tags) + stream("TagLineComm", tlc)
            if not streams:
                continue
            try:
                collector._areas[PROCESS_AREAS[idx][1]] = _BlockComments.for_area(streams)
            except ValueError:
                pass
        else:
            raise ValueError("record kind")
    queries = []
    query_count = data[pos]
    pos += 1
    for _ in range(query_count):
        name, pos = _str16(data, pos)
        language, pos = _str16(data, pos)
        queries.append((name, language or None))
    comments = collector.resolve(max_comments=max_comments, max_depth=max_depth)

    def texts_text(texts: dict[str, str]) -> str:
        return ",".join(f"{lang.encode().hex()}:{t.encode().hex()}" for lang, t in texts.items())

    entries = ";".join(f"{n.encode().hex()}={texts_text(comments._entries[n])}" for n in comments)
    languages = ",".join(lang.encode().hex() for lang in comments.languages_present)
    answers = ",".join(
        ("-" if (found := comments.find(n, lang)) is None else found.encode().hex()) + "/" + texts_text(comments.languages(n))
        for n, lang in queries
    )
    out = f"{entries}|{languages}|{answers}"
    return out or "none"


def _member(name: str, member_id: int, rid: str = "0x02000005", type_: str = "", sub: int | None = None) -> str:
    attrs = f' Name="{name}" RID="{rid}" ID="{member_id}" LID="{member_id}" StdO="0"'
    if type_:
        attrs += f" Type='{type_}'"
    if sub is not None:
        attrs += f' SubPartIndex="{sub}"'
    return f"<Member{attrs} />"


def _interface(kind: str, block: str, members: list[str], subparts: list[str] = ()) -> str:
    sub = f"<SubParts>{''.join(subparts)}</SubParts>" if subparts else ""
    return (f'<BlockInterface><Part Kind="{kind}" Block="{block}"><Payload><Root>{"".join(members)}</Root></Payload>'
            f"{sub}</Part></BlockInterface>")


def _linecomm(rng: random.Random, paths: list[str], key: str = "Path", root: str = "Comments") -> str:
    entries = []
    for path in paths:
        texts = "".join(f'<DictEntry Language="{lang}">{rng.choice(["Speed", "Drehzahl", "x", "", "A &amp; B"])}</DictEntry>'
                        for lang in rng.sample(["en-US", "de-DE", "fr-FR", ""], rng.randrange(1, 3)))
        entries.append(f'<Comment {key}="{path}">{texts}</Comment>')
    return f"<{root}>{''.join(entries)}</{root}>"


def random_program(rng: random.Random) -> bytes:
    """A small program in the shape get_comments() sees: UDTs, an FB, data blocks and a process area."""
    motor_part = _interface("DataTypeSource", "Motor", [_member("speed", 51), _member("on", 52, "0x02000001")])
    motor_part = motor_part[len("<BlockInterface>") : -len("</BlockInterface>")]
    records: list[tuple[int, str, str, str]] = []
    pick = lambda options: rng.choice(options)  # noqa: E731
    records.append((1, "Motor", _interface("DataTypeSource", "Motor", [
        _member("speed", 51), _member("on", 52, "0x02000001"),
        _member("pump", 53, "0x91010000", pick(['"Pump"', '"Motor"', "Int"]))]),
        _linecomm(rng, rng.sample(["51", "52", "53", "53:1", "9"], rng.randrange(4)))))
    records.append((1, "Pump", _interface("DataTypeSource", "Pump", [_member("level", 1), _member("back", 2, "0x91010000", pick(['"Motor"', '"Pump"', "Int"]))]),
                    _linecomm(rng, rng.sample(["1", "2", "2:51"], rng.randrange(3)))))
    db_members = [_member("m", 60, "0x91010000", '"Motor"', pick([0, None])),
                  _member("arr", 61, "0x02010011", pick(['Array[0..1] of "Motor"', "Array[0..1, 0..2] of Int"])),
                  _member("plain", 62), _member("s", 63, "0x91010000", "", 1)]
    struct_part = '<Part Kind="Structure"><Payload><Member>' + _member("x", 3) + "</Member></Payload></Part>"
    records.append((pick([0, 0, 1]), "DB1", _interface("DBSource", "DB1", db_members, [motor_part, struct_part]),
                    _linecomm(rng, rng.sample(["62", "60:51", "61[0]", "61[0]:52", "61", "63:3", "63", "60[1]", "0"], rng.randrange(6)))))
    records.append((0, "IDB", '<BlockInterface><Part Kind="Values" Block="IDB"><SubParts><Part Kind="BlockSource" Block="FB1">'
                    "<Payload><Root>" + _member("v", 5) + _member("t", 6, "0x91010000", '"Motor"') + "</Root></Payload></Part></SubParts></Part></BlockInterface>",
                    pick(["", _linecomm(rng, ["5"])])))
    records.append((1, "FB1", _interface("BlockSource", "FB1", [_member("v", 5), _member("t", 6, "0x91010000", '"Motor"')]),
                    _linecomm(rng, rng.sample(["5", "6", "6:51"], rng.randrange(3)))))
    rng.shuffle(records)
    records = records[: rng.randrange(2, len(records) + 1)]
    if rng.random() < 0.2:
        records.append((0, "DB1", "", ""))
    out = bytearray()
    body = bytearray()
    n = 0
    for kind, name, iface, lc in records:
        if rng.random() < 0.15:
            # ASCII only: the Lean reader refuses names outside ASCII, and a block it skips changes the result
            iface = mutate_xml(rng, iface, [t for t in XML_TOKENS if t.isascii()])
        body += bytes([kind]) + _s16(name) + _s16(iface) + _s16(lc)
        n += 1
    if rng.random() < 0.7:
        tags = '<Tags><Ident Name="Start" LID="12" /><Ident Name="Valve" LID="13"><UserDataType>Motor</UserDataType></Ident></Tags>'
        tlc = _linecomm(rng, rng.sample(["12", "13", "99"], rng.randrange(3)), key="RefID", root="TagLineComm")
        body += bytes([2, rng.choice([0, 0, 2])]) + _s16(tags) + _s16(tlc)
        n += 1
    queries = ["DB1.plain", "DB1.m.speed", "DB1.arr[0].speed", "DB1.arr[1].speed", "DB1.arr[1].on", "DB1.arr[0,1]",
               "DB1.arr", "DB1.s.x", "IDB.v", "IDB.t.speed", "IArea.Start", "IArea.Valve.speed", "MArea.Start", "x", ""]
    chosen = rng.sample(queries, rng.randrange(1, 6))
    tail = bytes([len(chosen)]) + b"".join(_s16(q) + _s16(rng.choice(["", "", "en-US", "de-DE"])) for q in chosen)
    limits = struct.pack(">IB", rng.choice([1000000, 1000000, 3, 1, 0]), rng.choice([64, 64, 1, 0]))
    out += limits + bytes([n]) + body + tail
    return bytes(out)


def _s16(text: str) -> bytes:
    raw = text.encode()
    return struct.pack(">H", len(raw)) + raw


def alarm_records(data: bytes) -> tuple[str, int]:
    """The alarm objects among consecutive objects as _alarm_from_object reads them, with the
    texts before interpolation (the Lean model leaves the @N%fmt@ tokens in place)."""
    objects, offset = _decode_objects(data, 0)
    records = []
    for obj in objects:
        if obj.class_id != 2681:
            continue
        a = _alarm_from_object(obj, None)
        raw_name = obj.attributes.get(233, "")
        name = raw_name.encode().hex() if isinstance(raw_name, str) else "?"
        texts = _alarm_texts(obj.attributes.get(2715), None, ())

        def stamp(value: int | None) -> str:
            return "-" if value is None else str(int(value))

        text_list = ",".join(
            f"{t.language_id}=" + "/".join(x.encode().hex() for x in (t.info_text, t.alarm_text, *t.additional_texts))
            for t in texts.values()
        )
        records.append("|".join([
            str(a.cpu_alarm_id), str(a.all_states_info), str(a.domain), str(a.message_type), str(a.sequence_counter),
            name, a.state, stamp(a.timestamp), stamp(a.acknowledge_timestamp), a.hmi_info.hex(),
            ",".join(v.hex() for v in a.associated_values), text_list,
        ]))
    return ";".join(records), offset


def alarm_text(rng: random.Random) -> tuple[list[tuple[int, bytes]], str]:
    """Associated values of every datatype, some with the wrong number of bytes, and a text with tokens for them."""
    reals = [0.0, -0.0, 0.5, 1.5, 2.5, 21.5, 0.1, -3.14, 1e16, 1e15, 123456.789, 9.995, 0.00012345, 1e-5, 99999.5,
             1e22, 5e-324, 2.0**-1022, 1.7976931348623157e308, 2.0**52, 2.0**64, float("inf"), float("-inf"), float("nan")]

    def real(width: int) -> bytes:
        kind = rng.randrange(4)
        if kind == 0:
            return rng.randbytes(width)
        value = rng.choice(reals) if kind == 1 else rng.choice([-1, 1]) * (
            rng.randrange(10**6) / 10 ** rng.randrange(7) if kind == 2 else 2.0 ** rng.randrange(-140, 128))
        return struct.pack(">f" if width == 4 else ">d", value if width == 8 or abs(value) < 3e38 or value - value != 0 else 1.0)

    def text(count: int) -> str:
        return "".join(rng.choice("abc XYZ019'\"\\\n\x07éäß\xad\x85") for _ in range(count))

    values: list[tuple[int, bytes]] = []
    for _ in range(rng.randrange(1, 6)):
        root = 0x02000000 + rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 0x13, 0x30, 0x34, 0x35, 0x36, 0x37, 0x3D, 0x3E, 9])
        kind = root & 0xFF
        if kind == 0x13:
            root = rng.choice([root, 0x020A0000 + rng.randrange(256)])
            shown = text(rng.randrange(6)).encode("latin-1")
            data = bytes([254, max(0, len(shown) + rng.choice([0, 0, 0, 2, -1]))]) + shown + bytes(rng.randrange(3))
        elif kind == 0x3E:
            root = rng.choice([root, 0x020B0000 + rng.randrange(256)])
            shown = rng.choice([text(rng.randrange(6)).encode("utf-16-be"), "a机😀".encode("utf-16-be"), rng.randbytes(5)])
            data = struct.pack(">HH", 254, max(0, len(shown) // 2 + rng.choice([0, 0, 0, 1, -1]))) + shown
        elif kind in (8, 0x30):
            data = real(4 if kind == 8 else 8)
        else:
            size = {4: 2, 5: 2, 0x35: 2, 6: 4, 7: 4, 0x36: 4, 0x3D: 2}.get(kind, 1)
            data = rng.choice([rng.randbytes(size), bytes(size - 1) + rng.randbytes(1), b"\xff" * size])
        if rng.random() < 0.05:
            data = data[:-1] if rng.random() < 0.5 else data + b"\x00"
        values.append((root, data))

    def token() -> str:
        flags = "".join(rng.choice("-+ #0") for _ in range(rng.choice([0, 0, 0, 1, 1, 2])))
        width = rng.choice(["", "", str(rng.randrange(1, 40))] + (["*"] if rng.random() < 0.1 else []))
        precision = rng.choice(["", "", ".", f".{rng.randrange(8)}", f".{rng.randrange(40)}"])
        letter = rng.choice(["", "", "", "", "l", "h", "L", "ll"])
        conversion = rng.choice("dddiuoxXeEfFfgGcrsa%b" + ("y" if rng.random() < 0.1 else ""))
        spec = f"%{flags}{width}{precision}{letter}{conversion}" + rng.choice(["", "", "", " bar", "%%", "%", "%d", "°C"])
        if rng.random() < 0.05:
            spec = rng.choice(["%", "%5", "%.", "5d", "%(a)d", "%-", "%*%", "%.*%", "%%"])
        index = rng.choice([rng.randrange(6), rng.randrange(6), f"0{rng.randrange(6)}"])
        return f"@{index}{spec}@"

    parts = [rng.choice(["Pump ", "", "@", "ä", " 50% ", "@1", "1%d@", "机"]) if rng.random() < 0.5 else token()
             for _ in range(rng.randrange(1, 5))]
    return values, "".join(parts)


def check_alarm_texts(rng: random.Random, count: int) -> None:
    """Alarm texts with their tokens filled in by the Lean oracle and by _interpolate_associated_values.

    Release 0.11.0 raises OverflowError for some values and builds texts of any width; gijzelaerr/s7commplus-python#351
    keeps the token instead, and those cases are compared once the installed s7commplus has it."""
    from s7commplus import alarm as python_alarm

    fixed = hasattr(python_alarm, "_HUGE_CONVERSION")
    cases: list[tuple[bytes, str]] = []
    skipped = filled = 0
    for _ in range(count):
        values, text = alarm_text(rng)
        if fixed and rng.random() < 0.03:
            text += rng.choice(["@0%99999999d@", "@0%.12345f@", "@0123456789%d@", "@\u0661%d@", "@0% 1000s@", "@0%d 12345@"])
        raw = text.encode() if rng.random() < 0.9 else mutate(rng, text.encode() or b"a")
        text = raw.decode("utf-8", errors="replace")
        if not fixed and re.search(r"\d{4}", text):
            continue
        try:
            shown = python_alarm._interpolate_associated_values(text, [python_alarm._Blob(r, v) for r, v in values])
            expected = shown.encode().hex()
        except (OverflowError, UnicodeEncodeError):  # the second: %c of a surrogate code point
            skipped += 1
            continue
        if re.search(r"%[^@a-zA-Z%]*[hlL]?r", text) and any(r & 0xFF in (0x3D, 0x3E) or r >> 16 == 0x20B for r, _ in values):
            continue  # Lean does not know which characters above U+00FF are printable
        filled += shown != text
        spec = bytes([len(values)]) + b"".join(struct.pack(">IB", r, len(v)) + v for r, v in values) + raw
        cases.append((spec, expected))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"alarmtext {spec.hex()}\n" for spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [(spec, expected, line) for (spec, expected), line in zip(cases, lean) if line != f"ok {expected} 0"]
    print(f"{len(cases)} alarm texts ({filled} with values filled in, {skipped} Python cannot show), {len(wrong)} differ")
    for spec, expected, line in wrong[:8]:
        got = bytes.fromhex(line.split(" ")[1]).decode() if line.startswith("ok ") else line
        print(f"  DIFFERENT {spec!r}: lean {got!r} python {bytes.fromhex(expected).decode()!r}")
    if len(lean) != len(cases) or wrong or not filled:
        raise SystemExit(f"{len(wrong)} alarm texts differ")


def lean_alarm_records(line: str) -> str:
    """The Lean oracle prints alarm names and texts raw; s7commplus decodes them as UTF-8 with replacement."""
    if not line.startswith("ok "):
        return line
    value, consumed = line[3:].rsplit(" ", 1)

    def text(hexed: str) -> str:
        return bytes.fromhex(hexed).decode("utf-8", errors="replace").encode().hex()

    records = []
    for record in value.split(";") if value else []:
        fields = record.split("|")
        if fields[5] != "?":
            fields[5] = text(fields[5])
        if fields[11]:
            fields[11] = ",".join(
                entry.split("=", 1)[0] + "=" + "/".join(text(t) for t in entry.split("=", 1)[1].split("/"))
                for entry in fields[11].split(",")
            )
        records.append("|".join(fields))
    return f"ok {';'.join(records)} {consumed}"


class PythonQuirk(Exception):
    """An input that s7commplus reads by a heuristic the Lean model does not have."""


# s7commplus reads a GetMultiVariables reply `XX 00 00 04 00 00 00 00` as the single-byte
# value XX ("S7-1200 wraps a single BOOL/USINT", client.py `_SCALAR_RESPONSE_SUFFIX`); no
# capture of it is checked in, so the Lean model reads XX as the return value. Such inputs are
# counted as "python-quirk" and not compared.
SCALAR_RESPONSE_SUFFIX = bytes.fromhex("000400000000")


def read_reply(data: bytes) -> str:
    """An item count (a byte) and a GetMultiVariables reply, read as `_parse_read_response` reads it."""
    if not data or data[0] == 0:
        raise ValueError("no items")
    count, response = data[0], data[1:]
    if response.endswith(SCALAR_RESPONSE_SUFFIX) and len(response) == 8 and response[1] == 0:
        raise PythonQuirk
    results = _parse_read_response(response, count)
    if not results:
        return "refused"
    return ",".join("-" if result is None else "v" + result.hex() for result in results)


def write_reply(data: bytes) -> str:
    """An item count (a byte) and a SetMultiVariables reply, read as `_write_errors_or_refusal` reads it."""
    if not data or data[0] == 0:
        raise ValueError("no items")
    count = data[0]
    errors = _write_errors_or_refusal(data[1:], count)
    if errors is None:
        return "refused"
    return ",".join(str(errors[item]) if item in errors else "-" for item in range(1, count + 1))


class _PlainSession:
    """What `SessionCore._reassemble` reads of a session without a SessionKey."""

    _session_key = None
    legacy_s7_1500 = False
    _MAX_REASSEMBLED_BYTES = SessionCore._MAX_REASSEMBLED_BYTES
    _MAX_REASSEMBLED_FRAGMENTS = SessionCore._MAX_REASSEMBLED_FRAGMENTS

    def _keep_surplus(self, surplus: bytes) -> None:
        """The bytes after the reply, which a parallel read keeps for the next one, are not compared."""


def session_info(raw: bytes) -> str:
    """What s7commplus reports from a ServerSessionVersion: `session_oms_version` and `device_info`."""
    versions = extract_session_oms_version(raw)
    oms = "-" if versions is None else f"{versions[0]}/{'-' if versions[1] is None else versions[1]}"
    device_string = extract_session_version_string(raw)
    info = None if device_string is None else parse_device_string(device_string)
    if info is None:
        return f"{oms}|-"
    name = "-" if info.name is None else info.name.encode().hex()
    return f"{oms}|{info.order_number.encode().hex()}/{info.firmware.encode().hex()}/{name}/{info.family or '-'}"


def create_object(payload: bytes) -> str:
    """The session attributes s7commplus keeps from a CreateObject reply payload (from the return value on)."""
    _, offset = vlq.decode_uint64_vlq(payload, 0)
    if offset >= len(payload) or payload[offset] == 0:
        raise ValueError("no object id")
    count = payload[offset]
    offset += 1
    for _ in range(count):
        _, consumed = vlq.decode_uint32_vlq(payload, offset)
        offset += consumed
    attributes = parse_create_object_attributes(payload[offset:])
    if attributes.server_session_version is None:
        raise ValueError("no ServerSessionVersion")

    def number(value: int | None) -> str:
        return "-" if value is None else str(value)

    fingerprint = attributes.public_key_fingerprint
    challenge = attributes.session_challenge
    return (f"{attributes.server_session_version.hex()}/{'-' if fingerprint is None else fingerprint.encode().hex()}/"
            f"{'-' if challenge is None else challenge.hex()}/{number(attributes.server_session_role)}/"
            f"{number(attributes.server_session_roles)}")


class _IncomingSession:
    """What `SessionCore._sort_incoming` reads of a session without a SessionKey."""

    _session_key = None

    def __init__(self) -> None:
        self._notification_frames: deque[bytes] = deque(maxlen=1000)
        self._notification_frame_overflows = 0

    def _authenticated_data(self, frame: bytes) -> bytes:
        return SessionCore._authenticated_data(self, frame)  # type: ignore[arg-type]


def incoming(data: bytes) -> str:
    """What s7commplus does with a frame while waiting for the reply with the sequence number in the
    first two bytes: `reply`, `stale`, `skip` (a SystemEvent) or `note:HEX` (a notification's data)."""
    expected, frame = int.from_bytes(data[:2], "big"), data[2:]
    session = _IncomingSession()
    outcome = SessionCore._sort_incoming(session, frame, expected, _ReplyWait())  # type: ignore[arg-type]
    if session._notification_frames:
        version, length, consumed = decode_header(frame)
        message = frame[consumed : consumed + length]
        if version == 3:
            message = message[1 + message[0] :]
        return "note:" + message.hex()
    if outcome == _Incoming.REPLY:
        return "reply"
    return "skip" if frame[1] == 0xFE else "stale"


def reassemble(data: bytes) -> str:
    """A whole fragmented response, reassembled as s7commplus's receive path does it outside SessionKey sessions."""
    reader = SessionCore._reassemble(_PlainSession(), data)  # type: ignore[arg-type]
    try:
        next(reader)
    except StopIteration as done:
        version = data[1]
        return f"{version}:{done.value.hex()}"
    raise ValueError("incomplete response")


def notification(body: bytes) -> tuple[str, int]:
    """A notification body (from its opcode) in a V1 frame, as the oracle prints it."""
    n = parse_subscription_notification(b"\x72\x01" + struct.pack(">H", len(body)) + body)
    values = ",".join(f"{reference}={value.hex()}" for reference, value in sorted(n.values.items()))
    errors = ",".join(f"{reference}={status}" for reference, status in sorted(n.errors.items()))
    timestamp = "-" if n.timestamp_microseconds is None else n.timestamp_microseconds
    text = f"{n.subscription_id}:{n.credit_tick}:{n.sequence_number}:{timestamp}:{n.change_counter}:{values}:{errors}"
    return text, len(body) - len(n.trailing_data)


def reference_list(data: bytes) -> tuple[str, int]:
    """A reference list attribute value, as the oracle prints it, read by s7commplus's emulator."""
    attribute = b"\xa3" + vlq.encode_uint32_vlq(Ids.SUBSCRIPTION_REFERENCE_LIST)
    request = _parse_subscription_object(0, b"\x00\x00" + attribute + data, 0)
    items = ",".join(
        f"{item.reference_id}/{item.access_area}/" + ".".join(str(lid) for lid in item.lids) for item in request.items
    )
    return f"{request.change_counter}|{items}", len(data)


def random_subscription(rng: random.Random) -> tuple[bytes, bytes]:
    """A random data subscription as the oracle's `subreq` spec and s7commplus's payload."""
    container, relation, cycle = rng.getrandbits(32), rng.choice([0x7FFFC001, rng.getrandbits(32)]), rng.getrandbits(32)
    credit = rng.choice([-1, 0, 10, 0x7FFF, rng.randrange(0x8000)])
    counter, route = rng.randrange(1, 256), rng.randrange(256)
    references = rng.sample(range(1, 1000), rng.randrange(1, 6))
    items, spec_items = [], b""
    for reference in references:
        area = rng.choice([0x8A0E0000 + rng.randrange(0x10000), 80, 81, 82, rng.getrandbits(32)])
        lids = tuple(rng.getrandbits(rng.choice([4, 16, 32])) for _ in range(rng.randrange(1, 6)))
        sub_area = rng.choice([None, rng.getrandbits(32)])
        item = SubscriptionItem(area, lids, sub_area, rng.choice([0, rng.getrandbits(32)]), reference)
        items.append(item)
        spec_items += struct.pack(">IIIIB", reference, area, item.symbol_crc, item.resolved_sub_area, len(lids))
        spec_items += b"".join(struct.pack(">I", lid) for lid in lids)
    spec = struct.pack(">IIIHBBB", container, relation, cycle, credit & 0xFFFF, counter, route, len(items)) + spec_items
    payload, _ = build_subscription_request(
        container, items, cycle_ms=cycle, credit_limit=credit, change_counter=counter, relation_id=relation, route_mode=route
    )
    return spec, payload


def random_access_requests(rng: random.Random) -> list[tuple[str, bytes, bytes]]:
    """Random data-block and controller-area reads and writes as the oracle's specs and s7commplus's payloads."""
    form = rng.randrange(2)
    version = ProtocolVersion.V1 if form == 0 else ProtocolVersion.V2
    head = bytes([form])

    def offset() -> int:
        return rng.choice([0, rng.randrange(0x80), rng.randrange(0x4000), rng.getrandbits(32)])

    ranges = [(rng.randrange(0x10000), offset(), offset()) for _ in range(rng.randrange(1, 6))]
    writes = [(rng.randrange(0x10000), offset(), rng.randbytes(rng.randrange(0, 40))) for _ in range(rng.randrange(1, 6))]
    area = rng.choice([80, 81, 82, 83, 84])
    start, size, data = offset(), offset(), rng.randbytes(rng.randrange(0, 40))
    return [
        ("dbread", head + bytes([len(ranges)]) + b"".join(struct.pack(">HII", *item) for item in ranges),
         _build_read_payload(ranges, version)),
        ("dbwrite", head + bytes([len(writes)])
         + b"".join(struct.pack(">HIH", db, at, len(value)) + value for db, at, value in writes),
         _build_write_payload([(db, at, value, DataType.BLOB) for db, at, value in writes], version)),
        ("arearead", head + struct.pack(">III", area, start, size), _build_area_read_payload(area, start, size, version)),
        ("areawrite", head + struct.pack(">IIH", area, start, len(data)) + data,
         _build_area_write_payload(area, start, data, version)),
    ]


def python_tag_write(softdatatype: int, data: bytes) -> bytes | None:
    """The value s7commplus `write_tags` sends for a tag's raw bytes, or None when it refuses them."""
    write_type = _WRITE_FORMS.get(softdatatype, _WIRE_TYPES.get(softdatatype))
    if write_type is None:
        return None
    try:
        if isinstance(write_type, PValueArray):
            return encode_pvalue_array(write_type.element, data)
        return encode_pvalue_typed(write_type, data)
    except ValueError:
        return None


def random_tag_writes(rng: random.Random) -> list[tuple[str, bytes, bytes | None]]:
    """Typed tag writes: every software datatype once, with bytes of a fitting or random size."""
    cases: list[tuple[str, bytes, bytes | None]] = []
    for softdatatype in range(256):
        fitting = [size for size in (1, 2, 4, 8, 2 * rng.randrange(1, 12))
                   if python_tag_write(softdatatype, bytes(size)) is not None]
        size = rng.choice(fitting) if fitting and rng.random() < 0.8 else rng.randrange(0, 24)
        data = rng.randbytes(size)
        cases.append(("tagwrite", bytes([softdatatype]) + data, python_tag_write(softdatatype, data)))
    return cases


def random_control_requests(rng: random.Random) -> list[tuple[str, bytes, bytes | None]]:
    """Operating-state requests and clock writes, as s7commplus builds them."""
    code = rng.choice([1, 2, 3, 4, 0, -1, rng.randrange(-(2**31), 2**31)])
    moment = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(
        microseconds=rng.choice([0, 1, rng.randrange(0, 2**62 // 1000)]))
    nanoseconds = datetime_to_timestamp(moment)
    return [
        ("opstate", struct.pack(">i", code), _build_set_operating_state_payload(Ids.NATIVE_THE_CPU_EXEC_UNIT_RID, code)),
        ("clockset", struct.pack(">Q", nanoseconds), clock_write_payload(moment)),
    ]


def random_alarm_subscription(rng: random.Random) -> tuple[str, bytes, bytes | None]:
    """A random alarm subscription as the oracle's `alarmsub` spec and s7commplus's payload."""
    container = rng.getrandbits(32)
    credit = rng.choice([-1, 0, 10, 255, rng.randrange(-1, 256)])
    full = rng.random() < 0.7
    domains = [rng.choice([0xFFFF, rng.randrange(0x10000)]) for _ in range(rng.randrange(0, 5))] if full else []
    languages = [rng.choice([1031, 1033, rng.getrandbits(32)]) for _ in range(rng.randrange(0, 4))] if full else []
    spec = struct.pack(">IHB", container, credit & 0xFFFF, int(full)) + bytes([len(domains)])
    spec += b"".join(struct.pack(">H", d) for d in domains) + bytes([len(languages)])
    spec += b"".join(struct.pack(">I", lang) for lang in languages)
    if full:
        payload = build_alarm_subscription_request(container, languages, domains, credit)
    else:
        payload = build_alarm_subscription_request(container, None, None, credit, texts_and_domain_filter=False)
    return "alarmsub", spec, payload


def check_preset_streams() -> None:
    """Every preset-dictionary stream in the captured block properties of a CPU 1512SP F-1 PN
    FW V1.8.4, inflated by the Lean oracle with s7commplus's dictionaries (loaded at run time,
    LGPL-3.0, not in the corpus) and by decompress_blob. They must be equal."""
    from s7commplus.blob_decompressor import decompress_blob, iter_preset_headers
    from s7commplus.zlib_dicts import ZLIB_DICTIONARIES

    captured = json.loads((ROOT / "fixtures" / "s7-1500-v1.8-block-properties.json").read_text())
    cases = []
    for reply in captured["replies"]:
        data = bytes.fromhex(reply["hex"])
        for offset, preset in iter_preset_headers(data):
            try:
                text = decompress_blob(data, offset).encode().hex()
            except Exception:
                text = None
            dictionary = ZLIB_DICTIONARIES[preset.adler]
            cases.append((struct.pack(">H", len(dictionary)) + dictionary + data[offset + 6 :], text))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"inflate {spec.hex()}\n" for spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [i for i, ((_, text), line) in enumerate(zip(cases, lean))
             if text is not None and not line.startswith(f"ok {text} ")]
    print(f"{len(cases)} preset-dictionary streams of a CPU 1512SP F-1 PN inflated, {len(wrong)} differ")
    if len(lean) != len(cases) or wrong or not cases:
        raise SystemExit(f"{len(wrong)} preset-dictionary streams differ")


def check_block_details() -> None:
    """The IdentES fields of the captured block properties of a CPU 1512SP F-1 PN FW V1.8.4, read by
    the Lean oracle with s7commplus's dictionaries and by parse_block_properties. They must be equal."""
    from s7commplus.zlib_dicts import ZLIB_DICTIONARIES

    dictionaries = bytes([len(ZLIB_DICTIONARIES)]) + b"".join(
        struct.pack(">H", len(d)) + d for d in ZLIB_DICTIONARIES.values())
    captured = json.loads((ROOT / "fixtures" / "s7-1500-v1.8-block-properties.json").read_text())
    cases = []
    for reply in captured["replies"]:
        rid = int(reply["relation_id"], 16)
        p = parse_block_properties(bytes.fromhex(reply["hex"]), rid)

        def hexed(value: str | None) -> str:
            return "-" if value is None else value.encode().hex()

        expected = "/".join([
            hexed(p.author), hexed(p.family), hexed(p.user_defined_id), hexed(p.version), hexed(p.datablock_type),
            "-" if p.db_kind is None else p.db_kind.value, hexed(p.db_type_name),
            "-" if p.db_type_number is None else str(p.db_type_number),
        ])
        cases.append((dictionaries + struct.pack(">I", rid) + bytes.fromhex(reply["hex"]), expected))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"blockdetails {spec.hex()}\n" for spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [(line, expected) for (_, expected), line in zip(cases, lean) if line != f"ok {expected} 0"]
    known = sum(1 for _, expected in cases if not expected.startswith("-/-/-/-/"))
    print(f"{len(cases)} captured blocks' IdentES read ({known} with header fields), {len(wrong)} differ")
    if len(lean) != len(cases) or wrong or not known:
        raise SystemExit(f"captured IdentES differs: {wrong[:3]}")


def check_encoders(rng: random.Random, count: int) -> None:
    """The Lean subscription, data-access and typed tag-write encoders against s7commplus, byte for byte."""
    cases: list[tuple[str, bytes, bytes | None]] = []
    for _ in range(max(1, count // 50)):
        cases.extend(random_tag_writes(rng))
    for _ in range(count):
        cases.extend(random_access_requests(rng))
        cases.extend(random_control_requests(rng))
        spec, payload = random_subscription(rng)
        cases.append(("subreq", spec, payload))
        subscription_id, version = rng.getrandbits(32), rng.choice([1, 2, 3])
        cases.append(("subdel", struct.pack(">IB", subscription_id, 0 if version == 1 else 1),
                      build_delete_subscription_request(subscription_id, version)))
        cases.append(random_alarm_subscription(rng))
    cases.append(("alarmexplore", b"", build_alarm_explore_request()))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {spec.hex()}\n" for kind, spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    expected = ["err" if payload is None else f"ok {payload.hex()} 0" for _, _, payload in cases]
    wrong = [f"{kind} {spec.hex()}: lean {line} python {want}"
             for (kind, spec, _), line, want in zip(cases, lean, expected) if line != want]
    print(f"{len(cases)} subscription, data-access, tag-write and control payloads encoded, {len(wrong)} differ")
    for line in wrong[:20]:
        print("  DIFFERENT", line)
    if len(lean) != len(cases) or wrong:
        raise SystemExit(f"{len(wrong)} encoded payloads differ")


# The types whose Python value loses the nanoseconds; they also take the exact count.
NANOSECOND_TYPES = (Softdatatype.LTIME, Softdatatype.LTOD, Softdatatype.LDT)
VALUE_SIZES = {
    Softdatatype.BOOL: 1, Softdatatype.BBOOL: 1, Softdatatype.CHAR: 1, Softdatatype.WCHAR: 2, Softdatatype.DATE: 2,
    Softdatatype.TIME: 4, Softdatatype.TIMEOFDAY: 4, Softdatatype.S5TIME: 2, Softdatatype.DATEANDTIME: 8,
    Softdatatype.LTIME: 8, Softdatatype.LTOD: 8, Softdatatype.LDT: 8,
}
VALUE_SIZES |= {sdt: struct.calcsize(fmt) for sdt, fmt in _FORMATS.items()}
# The types s7commplus writes an int to, in the type's own unit.
COUNT_TYPES = [sdt for sdt in _FORMATS if sdt not in (Softdatatype.REAL, Softdatatype.LREAL)] + [
    Softdatatype.TIME, Softdatatype.LTIME, Softdatatype.S5TIME, Softdatatype.TIMEOFDAY, Softdatatype.LTOD, Softdatatype.LDT,
]


def value_text(sdt: Softdatatype, raw: bytes, value: object) -> str:
    """A value of s7commplus's `decode` as the Lean oracle writes it (`Scalar.text`)."""
    if sdt in NANOSECOND_TYPES:
        count = int.from_bytes(raw, "big", signed=sdt is not Softdatatype.LTOD)
        # What s7commplus returns is that count, cut to whole microseconds towards zero.
        if isinstance(value, datetime.timedelta):
            micros = value // datetime.timedelta(microseconds=1)
        elif isinstance(value, datetime.datetime):
            micros = (value - datetime.datetime(1970, 1, 1)) // datetime.timedelta(microseconds=1)
        else:
            assert isinstance(value, datetime.time)
            micros = ((value.hour * 60 + value.minute) * 60 + value.second) * 1_000_000 + value.microsecond
        if micros != (abs(count) // 1000) * (-1 if count < 0 else 1):
            return f"{micros} us, not {count} ns"
        return str(count)
    if isinstance(value, bool):
        return "1" if value else "0"
    if isinstance(value, float):
        # Compared as bits. A NaN's payload may not survive Python's float, so its bits are the raw ones.
        packed = raw if value != value else struct.pack(">f" if sdt is Softdatatype.REAL else ">d", value)
        return str(int.from_bytes(packed, "big"))
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        if sdt in (Softdatatype.CHAR, Softdatatype.WCHAR):
            return str(ord(value))
        return value.encode("latin-1" if sdt is Softdatatype.STRING else "utf-16-be").hex() or "-"
    if isinstance(value, datetime.datetime):
        fields = (value.year, value.month, value.day, value.hour, value.minute, value.second, value.microsecond // 1000,
                  value.isoweekday() % 7 + 1)
        return ":".join(map(str, fields))
    if isinstance(value, datetime.date):
        return str((value - datetime.date(1990, 1, 1)).days)
    if isinstance(value, datetime.timedelta):
        return str(value // datetime.timedelta(milliseconds=1))
    assert isinstance(value, datetime.time)
    return str(((value.hour * 60 + value.minute) * 60 + value.second) * 1000 + value.microsecond // 1000)


def random_value_raw(rng: random.Random, sdt: Softdatatype) -> bytes:
    """Raw bytes for a tag, mostly of the type's size and often near a limit of its range."""
    if sdt is Softdatatype.STRING:
        maximum, length = rng.choice([1, 5, 20, 253, 254, 255]), rng.choice([0, 1, 4, 5, 6, 20, 254])
        body = rng.randbytes(max(0, rng.choice([maximum, length, length - 1, maximum + 2])))
        return (bytes([maximum, length]) + body)[: rng.choice([1, 2, 600, 600, 600, 600])]
    if sdt is Softdatatype.WSTRING:
        maximum, length = rng.choice([1, 5, 20, 16382, 16383]), rng.choice([0, 1, 2, 5, 6, 20])
        units = b"".join(struct.pack(">H", unit) for unit in random_units(rng, max(length, min(maximum, 30))))
        return (struct.pack(">HH", maximum, length) + units)[: rng.choice([3, 4, 4 + 2 * length, 4 + 2 * length - 1, 999, 999])]
    size = VALUE_SIZES.get(sdt, rng.randrange(1, 9))
    if rng.random() < 0.05:
        return rng.randbytes(rng.choice([0, size - 1, size + 1]))
    if sdt is Softdatatype.DATEANDTIME and rng.random() < 0.9:
        fields = [rng.randrange(100), rng.randrange(14), rng.choice([rng.randrange(33), 28, 29, 30, 31]), rng.randrange(25),
                  rng.randrange(61), rng.randrange(61), rng.randrange(100)]
        return bytes(int(str(field), 16) for field in fields) + rng.randbytes(1)
    if sdt is Softdatatype.S5TIME and rng.random() < 0.8:
        return struct.pack(">H", rng.randrange(16) << 12 | int(str(rng.choice([rng.randrange(1000), rng.randrange(100) * 10])), 16))
    limits = {Softdatatype.DATE: 65378, Softdatatype.TIMEOFDAY: 86_400_000, Softdatatype.LTOD: 86_400_000_000_000,
              Softdatatype.LDT: 1 << 63}
    if sdt in limits and rng.random() < 0.8:
        count = rng.choice([limits[sdt] + rng.randrange(-2, 3), rng.randrange(limits[sdt]), rng.randrange(3)])
        return count.to_bytes(size, "big")
    return rng.choice([rng.randbytes(size), rng.randbytes(size), bytes(size), b"\xff" * size, b"\x80" + bytes(size - 1),
                       b"\xd8" * size, b"\xdf" * size])


def random_units(rng: random.Random, count: int) -> list[int]:
    """UTF-16 code units, now and then a surrogate pair or half of one."""
    units: list[int] = []
    while len(units) < count:
        kind = rng.random()
        if kind < 0.1:
            units += [rng.randrange(0xD800, 0xDC00), rng.randrange(0xDC00, 0xE000)]
        elif kind < 0.12:
            units.append(rng.randrange(0xD800, 0xE000))
        else:
            units.append(rng.choice([rng.randrange(0x20, 0x7F), rng.randrange(0xD800), 0xD7FF, 0xE000, 0xFFFF]))
    return units[:count]


def python_written(sdt: Softdatatype, value: object, declared: int = 0) -> str:
    try:
        return f"ok {encode_value(sdt, value, string_length=declared).hex()} 0"
    except (TypeError, ValueError):
        return "err"


def check_tag_values(rng: random.Random, count: int) -> None:
    """`TagValues` against s7commplus's `values`: the value of raw bytes, and the bytes of a value."""
    cases: list[tuple[str, bytes, str]] = []
    for sdt in Softdatatype:
        for _ in range(count):
            raw = random_value_raw(rng, sdt)
            value = decode_value(sdt, raw)
            decoded = not isinstance(value, bytes)
            text = f"ok {value_text(sdt, raw, value)} 0" if decoded else "err"
            cases.append(("tagvalue", bytes([sdt]) + raw, text))
            if isinstance(value, float) and value != value:
                continue
            declared = rng.choice([0, 1, 5, 20, 254, 255, rng.randrange(1, 300), 16382, 16383])
            source = int.from_bytes(raw, "big", signed=True) if decoded and sdt in NANOSECOND_TYPES else value
            written = python_written(sdt, source, declared) if decoded else "err"
            cases.append(("tagvaluewrite", struct.pack(">BH", sdt, declared) + raw, written))
    for sdt in COUNT_TYPES:
        limits = [0, 9990, 99900, 999000, 9990000, 86_400_000, 86_400_000_000_000]
        limits += [1 << bits for bits in (7, 8, 15, 16, 31, 32, 63, 64)]
        for _ in range(count):
            number = rng.choice([1, -1]) * rng.choice(limits) + rng.randrange(-2, 3)
            if rng.random() < 0.4:
                number = rng.randrange(1, 1000) * rng.choice([1, 10, 100, 1000, 10000])
            cases.append(("tagvalueint", bytes([sdt]) + number.to_bytes(17, "big", signed=True), python_written(sdt, number)))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {spec.hex()}\n" for kind, spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [f"{kind} {spec.hex()[:80]}: lean {line[:80]} python {want[:80]}"
             for (kind, spec, want), line in zip(cases, lean) if line != want]
    accepted = Counter(kind for kind, _, want in cases if want != "err")
    print(f"{len(cases)} tag values ({', '.join(f'{kind} accepted {n}' for kind, n in accepted.items())}), {len(wrong)} differ")
    for line in wrong[:20]:
        print("  DIFFERENT", line)
    if len(lean) != len(cases) or wrong:
        raise SystemExit(f"{len(wrong)} tag values differ")


def random_leaves(rng: random.Random, name: str, depth: int) -> list[tuple[str, object]]:
    """The leaves of a random struct, array or DTL (whose fields may be out of range), or one leaf."""
    kind = rng.random() if depth else 1.0
    if kind < 0.35:
        members = rng.sample(["a", "b", "YEAR", "Motor 1", "x_2", "DAY", "\u00e4"], rng.randrange(1, 5))
        return [leaf for member in members for leaf in random_leaves(rng, f"{name}.{member}", depth - 1)]
    if kind < 0.7:
        ranges = [range(low, low + rng.randrange(1, 4)) for low in (rng.choice([-12, -1, 0, 1, 9]) for _ in range(rng.choice([1, 1, 2, 3])))]
        labels: list[str] = [""]
        for places in ranges:
            labels = [f"{label},{place}".lstrip(",") for label in labels for place in places]
        return [leaf for label in labels for leaf in random_leaves(rng, f"{name}[{label}]", depth - 1)]
    if kind < 0.85:
        fields = [rng.choice([1970, 2026, 2262, 1969, 2263, 0, 9999, 10000]), rng.randrange(1, 13), rng.choice([1, 11, 12, 28, 29, 30, 31]),
                  rng.randrange(1, 8), rng.randrange(24), rng.randrange(60), rng.randrange(60),
                  rng.choice([0, 1000, 999_999_999, 854_775_807, rng.randrange(10**9), 10**9, -1])]
        if rng.random() < 0.2:
            fields[rng.randrange(8)] = rng.choice([0, 13, 24, 31, 32, 60, -1])
        values: list[object] = list(fields)
        if rng.random() < 0.1:
            values[rng.randrange(8)] = b"\x07"
        order = list(zip(_DTL_MEMBERS, values))
        if rng.random() < 0.2:
            rng.shuffle(order)
        return [(f"{name}.{member}", value) for member, value in order]
    return [(name, rng.choice([rng.randrange(-5, 100), rng.randrange(1 << 31), bytes([rng.randrange(256)])]))]


def spoil_leaves(rng: random.Random, leaves: list[tuple[str, object]]) -> list[tuple[str, object]]:
    """Leaves with a change now and then: another order, a leaf missing, twice or below another, or an odd name."""
    leaves = list(leaves)
    if not leaves or rng.random() < 0.5:
        return leaves
    index = rng.randrange(len(leaves))
    name, value = leaves[index]
    change = rng.randrange(7)
    if change == 0:
        rng.shuffle(leaves)
    elif change == 1:
        del leaves[index]
    elif change == 2:
        leaves.insert(rng.randrange(len(leaves) + 1), (name, value))
    elif change == 3:
        leaves.append((name + rng.choice([".a", "[0]", "[1,2]"]), value))
    elif change == 4:
        leaves[index] = (name + rng.choice([".", "..a", "[", "[]", "[1", "[a]", "[1,]", "[ 1]", "[-]", "[1_0]", "]", "x", "[--1]", "[007]"]), value)
    elif change == 5:
        cut = rng.randrange(1, len(name) + 1)
        leaves[index] = (name[:cut] + rng.choice([".b", "[3]", "[1,1]", ""]) + name[cut:], value)
    else:
        leaves.append(("DB.s" + rng.choice(["[0]", "[1,2]", ".a", ".NANOSECOND"]), value))
    return leaves


def spoil_value(rng: random.Random, value: object) -> object:
    """A value with a member or element missing, added or replaced somewhere, now and then."""
    if rng.random() < 0.3 or not isinstance(value, (dict, list)) or not value:
        return rng.choice([value, value, value, 5, [], [1], {}, datetime.datetime(2026, 12, 30, 6, 1, 4, 1), datetime.datetime(1969, 12, 31),
                           datetime.datetime(2262, 4, 11, 23, 47, 16, 854775), datetime.datetime(2262, 4, 11, 23, 47, 16, 854776)])
    if isinstance(value, list):
        elements = list(value)
        index = rng.randrange(len(elements))
        change = rng.randrange(5)
        if change == 0:
            return {rng.choice([(place,), place]): element for place, element in enumerate(elements)}
        if change == 1:
            del elements[index]
        elif change == 2:
            elements.append(elements[index])
        else:
            elements[index] = spoil_value(rng, elements[index])
        return elements
    members = dict(value)
    key = rng.choice(list(members))
    change = rng.randrange(4)
    if change == 0:
        del members[key]
    elif change == 1:
        members[rng.choice(["a", "b", "zz", (0,), (1, 2)])] = 5
    else:
        members[key] = spoil_value(rng, members[key])
    return members


def short_text(text: str) -> bytes:
    return bytes([len(text.encode())]) + text.encode()


def structure_bytes(value: object) -> bytes:
    """A value as the oracle's `split` reads it."""
    if isinstance(value, datetime.datetime):
        return b"\x02" + struct.pack(">7I", value.year, value.month, value.day, value.hour, value.minute, value.second, value.microsecond)
    if isinstance(value, dict):
        out = bytes([3, len(value)])
        for key, child in value.items():
            index = (key,) if isinstance(key, int) else key
            out += b"\x00" + short_text(index) if isinstance(index, str) else struct.pack(f">B{len(index)}i", len(index), *index)
            out += structure_bytes(child)
        return out
    if isinstance(value, list):
        return bytes([4, len(value)]) + b"".join(map(structure_bytes, value))
    if isinstance(value, bytes):
        return b"\x01" + value
    assert isinstance(value, int)
    return struct.pack(">Bi", 0, value)


def structure_text(value: object) -> str:
    """A value as the oracle prints it (`treeText`)."""
    if isinstance(value, datetime.datetime):
        fields = (value.year, value.month, value.day, value.hour, value.minute, value.second, value.microsecond)
        return "@" + ":".join(map(str, fields))
    if isinstance(value, dict):
        def label(key: object) -> str:
            if isinstance(key, str):
                return f".{key}"
            return f"[{','.join(map(str, key if isinstance(key, tuple) else (key,)))}]"
        return "{" + "".join(f"{label(key)}={structure_text(child)};" for key, child in value.items()) + "}"
    if isinstance(value, list):
        return "[" + "".join(f"{structure_text(child)};" for child in value) + "]"
    return f"x{value[0]}" if isinstance(value, bytes) else str(value)


def check_structures(rng: random.Random, count: int) -> None:
    """`TagStructures` against s7commplus's `assemble` and `split`, malformed names and values included."""
    cases: list[tuple[str, bytes, str]] = []
    back = 0
    while len(cases) < 2 * count:
        leaves = random_leaves(rng, "DB.s", 3)
        if len(leaves) > 60:
            continue
        given = spoil_leaves(rng, leaves)
        spec = short_text("DB.s") + b"".join(short_text(name) + structure_bytes(leaf) for name, leaf in given)
        try:
            value: object = assemble("DB.s", given)
            cases.append(("assemble", spec, f"ok {structure_text(value)} 0"))
        except (ValueError, IndexError):  # IndexError: indices of different dimensions, which no catalog lists
            cases.append(("assemble", spec, "err"))
            value = 5
        names = list(dict.fromkeys(name for name, _ in (given if rng.random() < 0.8 else leaves)))  # distinct, as in a catalog
        value = value if rng.random() < 0.4 else spoil_value(rng, value)
        spec = short_text("DB.s") + structure_bytes(value) + b"".join(map(short_text, names))
        try:
            parts = split("DB.s", value, names)
            back += list(parts.items()) == given
            cases.append(("split", spec, "ok " + "".join(f"{name}={structure_text(part)};" for name, part in parts.items()) + "end 0"))
        except (TypeError, ValueError, IndexError):
            cases.append(("split", spec, "err"))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {spec.hex()}\n" for kind, spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [f"{kind} {spec!r}: lean {line} python {want}" for (kind, spec, want), line in zip(cases, lean) if line != want]
    accepted = Counter(kind for kind, _, want in cases if want != "err")
    print(f"{len(cases)} structs and arrays ({', '.join(f'{kind} accepted {n}' for kind, n in accepted.items())}, "
          f"{back} given back leaf by leaf), {len(wrong)} differ")
    for line in wrong[:20]:
        print("  DIFFERENT", line)
    if len(lean) != len(cases) or wrong:
        raise SystemExit(f"{len(wrong)} structs and arrays differ")


def subscription_groups_case(rng: random.Random) -> tuple[bytes, str]:
    """Random subscription items as a `subgroups` spec, and the groups s7commplus creates for them."""
    limit = rng.choice([0, 900, 900, rng.randrange(150, 1200), 200_000])
    overhead, container, cycle = rng.randrange(60), rng.getrandbits(32), rng.getrandbits(32)
    credit = rng.choice([-1, 10, rng.randrange(0x8000)])
    count = rng.choice([0, 1, 2, rng.randrange(1, 12), rng.randrange(1, 200)])
    explicit = rng.choice([0, 0, 0.02, 1])
    items, spec = [], b""
    for index in range(count):
        area = rng.choice([0x8A0E0000 + rng.randrange(0x10000), 82, rng.getrandbits(32)])
        lids = tuple(rng.getrandbits(rng.choice([4, 16, 32])) for _ in range(rng.choice([1, 2, 5, 40 if rng.random() < 0.02 else 3])))
        reference = rng.choice([index + 1, 1000 + index, rng.randrange(1, 300)]) if rng.random() < explicit else 0
        item = SubscriptionItem(area, lids, None, 0, reference)
        items.append(item)
        spec += struct.pack(">IIIIB", reference, area, 0, item.resolved_sub_area, len(lids))
        spec += b"".join(struct.pack(">I", lid) for lid in lids)
    spec = struct.pack(">IBIIHB", limit, overhead, container, cycle, credit & 0xFFFF, count) + spec
    try:
        groups = _plan_subscription_groups(items, container, cycle, credit, limit, overhead)
    except ValueError:
        return spec, "err"
    return spec, "ok " + ";".join(",".join(str(item.reference_id) for item in group) for group in groups) + " 0"


def check_subscription_groups(rng: random.Random, count: int) -> None:
    """`Subscription.subscriptionGroups` against the groups `create_subscriptions()` makes."""
    cases = [subscription_groups_case(rng) for _ in range(count)]
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"subgroups {spec.hex()}\n" for spec, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [f"{spec.hex()}: lean {line} python {want}" for (spec, want), line in zip(cases, lean) if line != want]
    accepted = sum(want != "err" for _, want in cases)
    several = sum(";" in want for _, want in cases)
    print(f"{len(cases)} item lists split into subscriptions ({accepted} accepted, {several} into several), {len(wrong)} differ")
    for line in wrong[:5]:
        print("  DIFFERENT", line[:300])
    if len(lean) != len(cases) or wrong or not several:
        raise SystemExit(f"{len(wrong)} subscription plans differ")


def random_registry_script(rng: random.Random) -> tuple[bytes, str]:
    """A script of SubscriptionRegistry operations and s7commplus's results, as the
    `subregistry` kind of the Lean oracle prints them."""
    registry = SubscriptionRegistry()
    ids = [rng.getrandbits(32) for _ in range(3)]
    sequences: dict[int, int] = {}
    script, results = b"", []
    if rng.random() < 0.1:
        # More notifications for a subscription not yet registered than the orphan queue holds.
        for sequence in range(rng.randrange(95, 110)):
            script += struct.pack(">BIBIB", 3, ids[0], 0, sequence, 0)
            registry.route(SubscriptionNotification(ids[0], 0, sequence, 0, {}, {}))
            results.append("n")
    for _ in range(rng.randrange(1, 120)):
        op = rng.choices(range(1, 9), weights=[3, 1, 14, 4, 2, 1, 1, 1])[0]
        subscription_id = rng.choice(ids)
        if op == 1:
            counter, limit = rng.randrange(4), rng.choice([-1, 0, 1, 2, 5, 10, 254, 255, rng.randrange(-32768, 32768)])
            step, size = rng.choice([0, 1, 5, 200, 254, 255, rng.randrange(256)]), rng.choice([0, 1, 2, 3, 100])
            script += struct.pack(">BIBhBH", 1, subscription_id, counter, limit, step, size)
            try:
                registry.register(subscription_id, [], change_counter=counter, credit_limit=limit,
                                  credit_step=step, queue_size=size)
                results.append("r")
            except ValueError:
                results.append("E")
        elif op == 2:
            script += struct.pack(">BI", 2, subscription_id)
            registry.unregister(subscription_id)
            results.append("u")
        elif op == 3:
            counter, tick = rng.randrange(4), rng.randrange(256)
            sequence = sequences.get(subscription_id, 0) + rng.choice([1, 1, 1, 2, 5, 0, -1])
            sequence = rng.getrandbits(32) if rng.random() < 0.02 else sequence % 2**32
            sequences[subscription_id] = sequence
            script += struct.pack(">BIBIB", 3, subscription_id, counter, sequence, tick)
            notification = SubscriptionNotification(subscription_id, tick, sequence, counter, {}, {})
            matched, credit = registry.route(notification)
            results.append(("m" + ("" if credit is None else f",{credit}")) if matched else "n")
        elif op in (4, 5):
            script += struct.pack(">BI", op, subscription_id)
            try:
                if op == 4:
                    popped = registry.pop(subscription_id)
                    results.append("p" if popped is None else
                                   f"p{popped.subscription_id}/{popped.change_counter}/{popped.sequence_number}/{popped.credit_tick}")
                else:
                    d = registry.diagnostics(subscription_id)
                    results.append(f"d{d.queued_notifications}/{d.dropped_notifications}/{d.missed_sequence_updates}")
            except KeyError:
                results.append("E")
        elif op == 6:
            script += bytes([6])
            registry.clear()
            results.append("c")
        elif op == 7:
            script += bytes([7])
            results.append("s" + ",".join(f"{p.subscription_id}/{p.credit_limit}/{p.credit_step}/{p.queue_size}"
                                          for p in registry.pending_restore))
        else:
            script += struct.pack(">BI", 8, subscription_id)
            registry.mark_restored(subscription_id)
            results.append("k")
    results.append(f"x{registry.unmatched_notifications}")
    return script, ";".join(results)


def check_registry(rng: random.Random, count: int) -> None:
    """The Lean subscription registry model against s7commplus's SubscriptionRegistry."""
    cases = [random_registry_script(rng) for _ in range(count)]
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"subregistry {script.hex()}\n" for script, _ in cases),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    wrong = [f"{script.hex()}: lean {line} python {want}"
             for (script, want), line in zip(cases, lean) if line != f"ok {want} 0"]
    print(f"{len(cases)} subscription registry scripts run, {len(wrong)} differ")
    for line in wrong[:5]:
        print("  DIFFERENT", line)
    if len(lean) != len(cases) or wrong:
        raise SystemExit(f"{len(wrong)} registry scripts differ")


def seeds() -> list[tuple[str, bytes]]:
    out: list[tuple[str, bytes]] = []
    for value in [0, 1, 63, 64, 127, 128, 16383, 16384, 2**21, 2**28, 2**31, 2**32 - 1]:
        out.append(("u32", vlq.encode_uint32_vlq(value)))
    for value in [0, 1, 2**32, 2**49, 2**56 - 1, 2**56, 2**63, 2**64 - 1]:
        out.append(("u64", vlq.encode_uint64_vlq(value)))
    for value in [0, -1, 63, 64, -64, -65, 8191, -8192, 2**31 - 1, -(2**31)]:
        out.append(("i32", vlq.encode_int32_vlq(value)))
    for value in [0, -1, -64, 2**55 - 1, -(2**55), 2**63 - 1, -(2**63)]:
        out.append(("i64", vlq.encode_int64_vlq(value)))
    # Forms the encoders never write but both decoders accept: leading zero or sign
    # groups, and the nine-byte 64-bit form of small values (decodeUInt64_canonical,
    # decodeInt64_canonical).
    nine = bytes([0x80] * 8)
    for kind, hexed in [
        ("u32", "8005"), ("u32", "8080808005"),
        ("u64", "80808005"), ("u64", nine.hex() + "05"), ("u64", nine.hex() + "ff"),
        ("u64", "80808080808080" + "8100"),
        ("i32", "ff7f"), ("i32", "8005"),
        ("i64", "ff7f"), ("i64", nine.hex() + "05"), ("i64", "ff" * 9),
    ]:
        out.append((kind, bytes.fromhex(hexed)))
    typed = [
        (DataType.NULL, b""), (DataType.BOOL, b"\x01"), (DataType.USINT, b"\xab"), (DataType.UINT, b"\x12\x34"),
        (DataType.UDINT, struct.pack(">I", 0x12345678)), (DataType.ULINT, struct.pack(">Q", 2**60)),
        (DataType.SINT, b"\xf0"), (DataType.INT, b"\xff\xfe"), (DataType.DINT, struct.pack(">i", -100000)),
        (DataType.LINT, struct.pack(">q", -(2**60))), (DataType.BYTE, b"\x7f"), (DataType.WORD, b"\xbe\xef"),
        (DataType.DWORD, struct.pack(">I", 0xDEADBEEF)), (DataType.LWORD, struct.pack(">Q", 0x0123456789ABCDEF)),
        (DataType.REAL, struct.pack(">I", 0x3F800000)), (DataType.LREAL, struct.pack(">Q", 0x400921FB54442D18)),
        (DataType.TIMESTAMP, struct.pack(">Q", 0x0123456789ABCDEF)), (DataType.TIMESPAN, struct.pack(">q", -5)),
        (DataType.RID, struct.pack(">I", 0x8A0E0001)), (DataType.AID, struct.pack(">I", 2521)),
        (DataType.BLOB, b"\x01\x02\x03"), (DataType.WSTRING, b"hi"),
    ]
    for datatype, data in typed:
        out.append(("pvalue", encode_pvalue_typed(datatype, data)))
    # GetVarSubstreamed replies carrying a legitimation challenge: return value 0, an
    # optional zero marker, then a BLOB (flags 00, so it looks like a marker) or a
    # USINT array.
    challenge = bytes(range(1, 21)).hex()
    for hexed in ["0000001400" + "14" + challenge, "00001400" + "14" + challenge,
                  "00001402" + "14" + challenge, "00001002" + "14" + challenge,
                  "001002" + "14" + challenge]:
        out.append(("challenge", bytes.fromhex(hexed)))
    # Protection-level replies: a scalar UDInt after an optional zero marker.
    for hexed in ["00000004" + "03" + "00", "000004" + "01", "00000004" + "8100", "0000100214" + challenge]:
        out.append(("level", bytes.fromhex(hexed)))
    # ServerSessionVersions with a device string (element 319, a WString).
    for device in ["1;6ES7 512-1DK01-0AB0 ;V2.9", "1;6ES7 512-1DK01-0AB0 ;V3.1", "1;6ES7 215-1AG40-0XB0 ;V4.7",
                   "1;6ES7 212-1AE50-0XB0 ;V1.0", "1;6ES7 672-7FC01-0YA0;V21.9", "1;6ES7 SIM-01500-APLC;S4.1",
                   "1;6ES7 216-1AL51-0XB0;V4.2", "1;6AG1 214-1AH50-7XB0;V4.2", "1;6AG2 516-3FP03-4AB0;V3.0",
                   "1;6FC5 317-4AA01-0AB0;V3.1"]:
        paom = device.encode()
        out.append(("mode", bytes.fromhex("00170000013a823f0015") + bytes([len(paom)]) + paom + b"\x00"))
    # ServerSessionVersions with SystemOMS (315), ProjectOMS (316) and a device string (319)
    # between them, as real PLCs send it; one without a project, one with a bare UDInt.
    def udint(key: int, value: int) -> bytes:
        return vlq.encode_uint32_vlq(key) + b"\x00\x04" + vlq.encode_uint32_vlq(value)

    def wstring(key: int, text: str) -> bytes:
        return vlq.encode_uint32_vlq(key) + b"\x00\x15" + vlq.encode_uint32_vlq(len(text.encode())) + text.encode()

    for device, project in [("1;6ES7 512-1SK01-0AB0;V1.8", 192), ("1;6ES7 214-1AG40-0XB0 ;V4.2", 0),
                            ("1;6ES7 SIM-01500-VPLC;V3.1", 320), ("1;6ES7 999-9ZZ99-9ZZ9;V9.9", 64)]:
        out.append(("sessioninfo", b"\x00\x17" + bytes.fromhex("0000013a") + udint(315, 384) + wstring(319, device)
                    + udint(316, project) + b"\x00"))
    out.append(("sessioninfo", b"\x00\x17" + bytes.fromhex("0000013a") + udint(315, 448) + b"\x00"))
    out.append(("sessioninfo", b"\x00\x04" + vlq.encode_uint32_vlq(2)))
    # CreateObject replies from the return value on: a CPU 1214C FW V4.2.2 with a SessionKey
    # (fixtures/s7-1200-v4.2-sessionkey-session.json) and the same with a second Role and a Roles
    # attribute added to its ServerSession object.
    session = json.loads((ROOT / "fixtures" / "s7-1200-v4.2-sessionkey-session.json").read_text())
    for frame in session["frames"]:
        if frame["label"] == "CreateObject" and frame["direction"] == "plc-to-client":
            body = bytes.fromhex(frame["hex"])[4:-4][10:]
            out.append(("createobj", body))
            end = body.rindex(b"\xa2")  # the end of the ServerSession object
            out.append(("createobj", body[:end] + b"\xa3\x82\x2b\x00\x04\x81\x80\x80\x80\x02"
                        + b"\xa3\x82\x31\x00\x04\x83\x7f" + body[end:]))
    for hexed in [GT_SCRATCH_VARTYPES, GT_TIME_VARTYPES, "0000", "0014" + "00000000" + "0900000000000000018ac000" + "08000800" + "0000"]:
        out.append(("vartypes", bytes.fromhex(hexed)))
    for hexed in [GT_SCRATCH_VARNAMES, "0000", "0005034142430000"]:
        out.append(("varnames", bytes.fromhex(hexed)))
    # Subscription notifications: header (opcode, id, three reserved words, credit tick,
    # VLQ sequence number), a change counter with or without a timestamp, then items.
    head = "33" + "00000001" + "000000000000" + "01" + "8102"
    for hexed in [
        head + "05" + "00",
        head + "0000000000000005" + "07" + "92000000010003" + "0102" + "13000000099b05000a7f" + "00",
        head + "05" + "92000000020014" + "00" + "03" + "aabbcc" + "0300000003" + "00",
        head + "05" + "9b8101" + "000e3f800000" + "92000000010015" + "02" + "6869" + "00" + "ff",
        head + "05" + "9201000000" + "0010" + "02" + "02" + "0102" + "00",
        # An array of BLOBs (a plain and a type-safe one) and a sparse array of WSTRINGs.
        head + "05" + "92000000011014" + "02" + "0002aabb" + "02000000000000000103" + "01cc" + "00",
        head + "05" + "92000000024015" + "01" + "026869" + "8101" + "0141" + "00" + "00",
    ]:
        out.append(("notification", bytes.fromhex(hexed)))
    # Subscription reference lists as s7commplus `_reference_list` writes them.
    db, flags = 0x8A0E0001, 82
    for items, counter in [
        ([SubscriptionItem(db, (0xA,), reference_id=1)], 1),
        ([SubscriptionItem(db, (0xA,), reference_id=1), SubscriptionItem(flags, (3, 0x10, 2), symbol_crc=0x12345678)], 3),
        ([SubscriptionItem(80, (1, 2, 3, 4, 5, 6), reference_id=300)], 255),
    ]:
        out.append(("reflist", _reference_list(items, counter)))
    # Alarm notifications: a notification head without values, then the alarm subscription
    # id, a reserved word, return value 0x81 and the alarm objects (s7commplus's
    # tests/test_s7_alarm.py builds the same object, with and without its texts).
    alarm_head = "33" + "11223344" + "000000000000" + "05" + "0c"
    stamped_head = "33" + "00000000" + "000000000000" + "05" + "0c" + "0000000000000102" + "07"
    for hexed in [
        alarm_head + "01" + "00",
        alarm_head + "01" + "00" + "11223344" + "0000" + "81" + ALARM_OBJECT,
        alarm_head + "01" + "00" + "11223344" + "0000" + "81" + ALARM_OBJECT_WITHOUT_TEXTS + ALARM_OBJECT,
        stamped_head + "00" + "70000001" + "0000" + "81" + ALARM_OBJECT_WITHOUT_TEXTS,
    ]:
        out.append(("alarm", bytes.fromhex(hexed)))
    # The same alarm objects on their own, as an alarm EXPLORE reply carries them, and variants:
    # a going alarm without a timestamp, a NULL state and texts in a struct.
    going = ALARM_OBJECT.replace("a39471001700000a71", "a39475001700000a71")
    for hexed in [
        ALARM_OBJECT,
        ALARM_OBJECT_WITHOUT_TEXTS + ALARM_OBJECT,
        going,
        ALARM_OBJECT_WITHOUT_TEXTS[:-2] + "a3947500000000" + "a2",
        "a18a7e0001947900000000a3951b001700000001808a0014000003414243808b00150141" + "00a2",
        "a10000000194790000a2" + ALARM_OBJECT + "00000000",
    ]:
        out.append(("alarmrecords", bytes.fromhex(hexed)))
    for seed in deflate_seeds():
        out.append(("inflate", seed))
    for text in XML_SEEDS:
        out.append(("xml", text.encode()))
        for key in (b"Path", b"RefID"):
            out.append(("linecomments", bytes([len(key)]) + key + text.encode()))
    for text in INTERFACE_SEEDS:
        out.append(("interface", struct.pack(">HB", 250, 64) + text.encode()))
        for path in ("60[0]:51", "62:3", "2", "5"):
            out.append(("idpath", bytes([len(path)]) + path.encode() + struct.pack(">H", len(text.encode())) + text.encode()))
    for text in TAG_SEEDS:
        out.append(("tagxml", text.encode()))
    for k in range(6):
        out.append(("resolve", random_program(random.Random(k))))
        out.append(("commentobjects", random_comment_objects(random.Random(k))))
        out.append(("identes", random_ident_es(random.Random(k))))
        out.append(("programobjects", random_program_objects(random.Random(k))))
        out.append(("explorexml", random_explore_xml(random.Random(k))))
        out.append(("identtags", random_ident_container(random.Random(k)).encode()))
        out.append(("listedblocks", random_block_list(random.Random(k))))
        out += random_plcsim(random.Random(k))
    # ServerSessionVersion structs: PLCSIM Advanced's elements 315-318 around the PAOM
    # string, a BLOB, an element the walk cannot size, and the terminator.
    paom = b"1;6ES7 SIM-01500-VPLC ;V2.9"
    elements = [
        "823b0004" + "8240", "823c0004" + "8240", "823d0004" + "82c00140", "823e0004" + "8100",
        "823f0015" + f"{len(paom):02x}" + paom.hex(), "82400014" + "03aabbcc", "82410002" + "07",
    ]
    for order in ([0, 1, 2, 3, 4], [4, 0, 1, 5, 2, 3], [0, 6, 1, 2, 3], [3, 2, 1, 0]):
        out.append(("plcsimecho", bytes.fromhex("0017" + "0000013a" + "".join(elements[i] for i in order) + "00")))
    # SystemOMS (element 315) above, at and below the legacy 704, after other elements, twice, as an
    # array and as a string.
    system = ["823b0004" + "8701", "823b0004" + "8540", "823b0004" + "8300", "823b1004" + "018701", "823b0015" + "0187"]
    for order in ([system[0], elements[1], elements[4]], [system[1], elements[1]], [system[2]], [elements[4], elements[5], system[0], "82410004" + "05"],
                  [system[0], system[0]], [system[3], system[0]], [system[4], system[0]], [elements[6], system[0]]):
        out.append(("legacyoms", bytes.fromhex("0017" + "0000013a" + "".join(order) + "00")))
    # Preset-dictionary headers: LineComm 0x98000001 and IntfDescTag, one with a bad FCHECK, an unknown dictionary.
    out.append(("presets", bytes.fromhex("0001787d3c55436a00787dce9b821bff787e3c55436a787d12345678787d")))
    out.append(("presets", bytes.fromhex("787d5814b03b") * 3))
    # EXPLORE(theCPUexecUnit) replies of PLCSIM Advanced in RUN, RUN and STOP (s7commplus
    # tests/fixtures/plcsim_cpu_exec_unit_20261008.py).
    for hexed in CPU_EXEC_UNIT_REPLIES:
        out.append(("cpustate", bytes.fromhex(hexed)))
    # EXPLORE replies of blocks of a CPU 1512SP F-1 PN FW V1.8.4 (fixtures/s7-1500-v1.8-block-properties.json),
    # each after its relation id.
    # GetVarSubstreamed replies of a CPU 1512SP F-1 PN FW V1.8.4 to TIA Portal V21: the I&M
    # records, the module name and the clock, and a refused read of a CPU 1211C FW V4.5.2
    # (s7commplus tests/test_identification.py; the serial number is made up).
    for hexed in IDENTIFICATION_REPLIES:
        out.append(("varreply", bytes.fromhex(hexed)))
    out.append(("clock", bytes.fromhex(CLOCK_REPLY)))
    for kind, hexed in zip(("im0", "im1", "im2", "im3"), IDENTIFICATION_REPLIES[:4]):
        out.append((kind, bytes.fromhex(hexed)[6:]))
    captured = json.loads((ROOT / "fixtures" / "s7-1500-v1.8-block-properties.json").read_text())
    for reply in captured["replies"]:
        out.append(("blockprops", int(reply["relation_id"], 16).to_bytes(4, "big") + bytes.fromhex(reply["hex"])))
    # The network parameters of a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1211C FW V4.7.
    captured = json.loads((ROOT / "fixtures" / "s7-1200-1500-network-parameters.json").read_text())
    for reply in captured["replies"]:
        out.append(("network", bytes.fromhex(reply["hex"])))
    out.append(("station", explored_object(STATION_RID, 2166, [(STATION_NAME_ATTRIBUTE, b"\x00\x15\x05PLC_1")])))
    out += [("tags", random_tag_program(random.Random(k))) for k in range(12)]
    out += [("tagpaths", random_tag_program(random.Random(k))) for k in range(100, 112)]
    out += [("findblock", random_find_block(random.Random(k), system=False)) for k in range(16)]
    out += [("findblock", random_find_block(random.Random(k))) for k in range(16, 28)]
    out += [("tagflags", random_tag_program(random.Random(k))) for k in range(200, 212)]
    out += program_seeds()
    out += [("wantedblocks", random_wanted_blocks(random.Random(k))) for k in range(12)]
    for k in range(12):
        out += random_type_walk(random.Random(k))
    # GetMultiVariables replies, after an item count: return value, value list, error list, then
    # the trailing word. A missing DB answered with an empty value and an error, and a partial
    # error with values (s7commplus #129, #130: CPU 1512SP-1 PN FW V2.9), an array value, a
    # request refused as a whole and one whose every item failed.
    u32, u64 = vlq.encode_uint32_vlq, vlq.encode_uint64_vlq
    partial_read, partial_write, refused = 0x20278000009A0013, 0x202C800000E50013, 0x8000000000050011
    trailer = b"\x00\x00\x00\x00"
    uint_value = encode_pvalue_typed(DataType.UINT, b"\x12\x34")
    blob_value = encode_pvalue_typed(DataType.BLOB, b"\x01\x02\x03")
    null_value = encode_pvalue_typed(DataType.NULL, b"")
    for count, reply in [
        (2, u64(0) + u32(1) + uint_value + u32(2) + blob_value + b"\x00" + b"\x00" + trailer),
        (2, u64(partial_read) + u32(1) + uint_value + u32(2) + null_value + b"\x00" + u32(2) + u64(partial_read) + b"\x00"),
        (1, u64(0) + u32(1) + bytes.fromhex("100203aabbcc") + b"\x00" + b"\x00" + trailer),
        (1, u64(refused) + b"\x00" + b"\x00" + trailer),
        (2, u64(partial_read) + b"\x00" + u32(1) + u64(refused) + u32(2) + u64(refused) + b"\x00"),
    ]:
        out.append(("readreply", bytes([count]) + reply))
    # SetMultiVariables replies, after an item count: return value, error list, then the trailing
    # word. All written; a one-item write of the wrong type and a mixed batch (s7commplus #193:
    # CPU 1512C-1 PN FW V2.9); a request refused as a whole; a partial error without an item list.
    for count, reply in [
        (1, u64(0) + b"\x00" + trailer),
        (1, u64(partial_write) + u32(1) + u64(partial_write) + b"\x00" + trailer),
        (3, u64(partial_write) + u32(2) + u64(partial_write) + b"\x00" + trailer),
        (2, u64(refused) + b"\x00" + trailer),
        (1, u64(partial_write) + b"\x00" + trailer),
    ]:
        out.append(("writereply", bytes([count]) + reply))
    # Fragmented responses (`reassemble`): one V1 frame, one V2 frame, a V1 response in three
    # fragments, a V3 frame (s7commplus needs a session key for it) and fragments with a
    # SystemEvent between them, which s7commplus skips (its reassembly cites an S7-1200 FW V4.2).
    def fragment(version: int, data: bytes) -> bytes:
        return bytes([0x72, version]) + struct.pack(">H", len(data)) + data

    def last(version: int) -> bytes:
        return bytes([0x72, version, 0, 0])

    out.append(("reassemble", fragment(1, bytes.fromhex("3200000001020304")) + last(1)))
    out.append(("reassemble", fragment(2, bytes.fromhex("3200000005")) + last(2)))
    out.append(("reassemble", fragment(1, b"\x32\x00") + fragment(1, b"\x01\x02\x03") + fragment(1, b"\x04") + last(1)))
    out.append(("reassemble", fragment(3, bytes(40)) + last(3)))
    out.append(("reassemble", fragment(1, b"\x32\x00") + fragment(0xFE, bytes.fromhex("0000000000")) + fragment(1, b"\x05") + last(1)))
    # A non-fatal 16-byte SystemEvent between fragments, without and with its own trailer
    # (s7commplus reads that trailer as a malformed empty SystemEvent).
    event = fragment(0xFE, bytes.fromhex("00000000000004a80000000000000000"))
    out.append(("reassemble", fragment(1, b"\x32\x00") + event + fragment(1, b"\x05") + last(1)))
    out.append(("reassemble", fragment(1, b"\x32\x00") + event + last(0xFE) + fragment(1, b"\x05") + last(1)))
    # Frames that arrive while waiting for the reply with sequence number 0x0105 (`incoming`):
    # the reply, a stale reply, one from after it, a notification, a short frame, a SystemEvent,
    # a V3 frame without a key, and an unexpected opcode.
    def response(sequence: int) -> bytes:
        return bytes.fromhex("32000004f20000") + struct.pack(">H", sequence) + bytes.fromhex("340000")
    note = bytes.fromhex("33000003e80000000000000500000001010092000000010001020304") + b"\x00"
    for frame in [fragment(1, response(0x105)) + last(1), fragment(1, response(0x104)) + last(1),
                  fragment(1, response(0x106)) + last(1), fragment(2, response(0x8105)) + last(2),
                  fragment(1, note) + last(1), fragment(1, b"\x32\x00") + last(1), event + last(0xFE),
                  fragment(3, b"\x04" + bytes(4) + response(0x104)) + last(3), fragment(1, b"\x31" + bytes(12)) + last(1)]:
        out.append(("incoming", b"\x01\x05" + frame))
    return out


def mutate(rng: random.Random, data: bytes) -> bytes:
    choice = rng.randrange(4)
    buffer = bytearray(data)
    if choice == 0 and buffer:
        buffer[rng.randrange(len(buffer))] = rng.randrange(256)
    elif choice == 1 and buffer:
        del buffer[rng.randrange(len(buffer)) :]
    elif choice == 2:
        buffer.insert(rng.randrange(len(buffer) + 1), rng.randrange(256))
    elif buffer:
        buffer[rng.randrange(len(buffer))] ^= 1 << rng.randrange(8)
    return bytes(buffer)


def station(data: bytes) -> tuple[str, int]:
    """The station name as parse_station_name reads it since gijzelaerr/s7commplus-python#350: as every
    other object name. Release 0.11.0 still reads it one byte per character."""
    _class_id, _class_flags, attributes = _object_attributes(data, STATION_RID)
    found = attributes.get(STATION_NAME_ATTRIBUTE)
    if found is None:
        return "-", 0
    return decode_object_name(decode_pvalue_to_bytes(data, found[2])[0]).encode().hex(), 0


def network(data: bytes) -> tuple[str, int]:
    p = parse_network_parameters(data)
    name = "-" if p.device_name is None else p.device_name.encode().hex()
    return f"{p.ip_address}/{p.subnet_mask}/{p.router}/{name}", 0


def explored_object(rid: int, class_id: int, attributes: list[tuple[int, bytes]]) -> bytes:
    """An EXPLORE reply with one object: ReturnValue, ExploreId and IntegrityId, the object, the trailing word."""
    out = b"\x00\x00\x00\x00\x40\x0b" + b"\xa1" + struct.pack(">I", rid) + vlq.encode_uint32_vlq(class_id) + b"\x00\x00"
    for key, value in attributes:
        out += b"\xa3" + vlq.encode_uint32_vlq(key) + value
    return out + b"\xa2" + bytes(4)


def random_station(rng: random.Random) -> bytes:
    name = rng.choice(["PLC_1", "Förderband", "", "a", "Station 7", "Größe\0", "机器"])
    raw = name.encode(rng.choice(["utf-8", "utf-16-be"]))
    if rng.random() < 0.2:
        raw = rng.randbytes(rng.randrange(8))
    named = (STATION_NAME_ATTRIBUTE, bytes([0, DataType.WSTRING]) + vlq.encode_uint32_vlq(len(raw)) + raw)
    other = (7921, bytes([0, DataType.UDINT]) + vlq.encode_uint32_vlq(rng.randrange(1 << 32)))
    attributes = rng.choice([[named], [other, named], [named, other], [other]])
    return explored_object(rng.choice([STATION_RID] * 9 + [0x31]), 2166, attributes)


def random_network(rng: random.Random) -> bytes:
    """Network parameter records in any order: as a PLC sends them, some with a field changed, others unknown."""
    def address() -> str:
        return ".".join(str(rng.randrange(256)) for _ in range(4))

    name = rng.choice([None, "", "a", "plc_1", "plc-with-a-name-of-sixteen", "x" * 200])
    records = encode_network_parameter_records(NetworkParameters(address(), address(), address(), name))
    assert decode_network_parameter_records(records).device_name == name
    records += [(key, rng.randbytes(rng.randrange(20))) for key in rng.sample([4098, 4101, 4102, 1], rng.randrange(3))]
    if rng.random() < 0.4:
        i = rng.randrange(len(records))
        records[i] = (records[i][0], mutate(rng, records[i][1]) if records[i][1] else b"\x00")
    if rng.random() < 0.1:
        records.pop(rng.randrange(len(records)))
    rng.shuffle(records)
    value = bytes([0x40, DataType.BLOB]) + b"".join(
        vlq.encode_uint32_vlq(key) + b"\x00" + vlq.encode_uint32_vlq(len(record)) + record for key, record in records
    ) + b"\x00"
    key = rng.choice([NETWORK_PARAMETERS_ATTRIBUTE] * 9 + [3587])
    return explored_object(NETWORK_PARAMETERS_RID, 3589, [(key, value)])


def python_decode(kind: str, data: bytes) -> str:
    try:
        value, consumed = PYTHON[kind](data, 0)
    except PythonQuirk:
        return "quirk"
    except Exception:
        return "err"
    return f"ok {value} {consumed}"


def lean_as_python(kind: str, lean_line: str, python_line: str) -> str:
    """The Lean oracle's answer in the form s7commplus gives it, where the two print a value differently."""
    if kind == "varnames":
        return lean_varnames(lean_line)
    if kind == "blockprops":
        return lean_block_properties(lean_line, python_line)
    if kind in IM_TEXT_FIELDS:
        return lean_im_texts(kind, lean_line)
    if kind == "alarmrecords":
        return lean_alarm_records(lean_line)
    return lean_line


def main() -> None:
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    inputs: list[tuple[str, bytes]] = []
    for kind, seed in seeds():
        inputs.append((kind, seed))
        for _ in range(60):
            inputs.append((kind, mutate(rng, seed)))
    inputs += xml_inputs(rng, 1500)
    inputs += interface_inputs(rng, 1000, real_interfaces()[0])
    inputs += [("resolve", random_program(rng)) for _ in range(800)]
    inputs += [("commentobjects", random_comment_objects(rng)) for _ in range(800)]
    inputs += [("station", random_station(rng)) for _ in range(800)]
    inputs += [("network", random_network(rng)) for _ in range(1500)]
    inputs += [("identes", random_ident_es(rng)) for _ in range(800)]
    inputs += [("programobjects", random_program_objects(rng)) for _ in range(800)]
    inputs += [("explorexml", random_explore_xml(rng)) for _ in range(1500)]
    inputs += [("identtags", random_ident_container(rng).encode()) for _ in range(1500)]
    inputs += [("listedblocks", random_block_list(rng)) for _ in range(1500)]
    inputs += [random_dictionary_reply(rng) for _ in range(2000)]
    inputs += [case for _ in range(60) for case in random_plcsim(rng)]
    inputs += [("tags", random_tag_program(rng)) for _ in range(1500)]
    inputs += [("tagpaths", random_tag_program(rng)) for _ in range(1500)]
    inputs += [("tagflags", random_tag_program(rng)) for _ in range(1000)]
    inputs += [random_program_kind(rng) for _ in range(8000)]
    inputs += [("findblock", random_find_block(rng)) for _ in range(1500)]
    inputs += [("wantedblocks", random_wanted_blocks(rng)) for _ in range(1500)]
    for _ in range(1500):
        inputs += random_type_walk(rng)
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {data.hex()}\n" for kind, data in inputs),
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=300,
    ).stdout.splitlines()
    if len(lean) != len(inputs):
        raise SystemExit(f"oracle answered {len(lean)} of {len(inputs)} inputs")
    counts: Counter[tuple[str, str]] = Counter()
    different: list[str] = []
    for (kind, data), lean_line in zip(inputs, lean):
        python_line = python_decode(kind, data)
        lean_line = lean_as_python(kind, lean_line, python_line)
        if python_line == "quirk":
            outcome = "python-quirk"
        elif lean_line.startswith("ok") and python_line.startswith("ok"):
            outcome = "both-accept-equal" if lean_line == python_line else "accept-different"
            if outcome == "accept-different":
                different.append(f"{kind} {data.hex()}: lean {lean_line} python {python_line}")
        elif lean_line == "err" and python_line == "err":
            outcome = "both-reject"
        elif lean_line == "err":
            outcome = "lean-rejects"
        else:
            outcome = "python-rejects"
        counts[(kind, outcome)] += 1
    print(f"{len(inputs)} inputs")
    for kind in PYTHON:
        row = ", ".join(f"{o} {counts[(kind, o)]}" for o in
                        ("both-accept-equal", "both-reject", "lean-rejects", "python-rejects", "accept-different"))
        if counts[(kind, "python-quirk")]:
            row += f", python-quirk {counts[(kind, 'python-quirk')]}"
        print(f"  {kind:8} {row}")
    for line in different[:20]:
        print("  DIFFERENT", line)
    if different:
        raise SystemExit(f"{len(different)} inputs decode differently")
    # A comparison with a s7commplus function whose signature changed would only count as python-rejects.
    dead = [kind for kind in PYTHON if not counts[(kind, "both-accept-equal")]]
    if dead:
        raise SystemExit(f"nothing that both decode alike was compared for {', '.join(dead)}")
    check_encoders(rng, 300)
    check_tag_values(rng, 200)
    check_structures(rng, 3000)
    check_subscription_groups(rng, 1000)
    check_alarm_texts(rng, 6000)
    check_registry(rng, 300)
    check_preset_streams()
    check_block_details()
    check_real_interfaces()
    check_area_tags()


if __name__ == "__main__":
    main()
