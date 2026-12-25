"""Run the Python s7commplus emulator for the Lean client.

Prints the port on the first line, then serves until stdin closes. DB1 holds the
bytes 0..15, DB7 four zero bytes. DB7 has an English and a German title and an
English comment, and no IdentES document, so its block properties say its kind. DB1's IdentES
document says it is an instance DB of the FB Pump, with header fields. The
program carries comment documents for DB1, DB7, an FB, a UDT and the I area (`DOCUMENTS`). The
emulator refuses the I&M3 read, as a protected PLC refuses some before a login. With MAX_RESPONSE_PDU, the emulator splits every
reply after the session setup into fragments of at most that many bytes. With
`--sessionkey`, it runs in V1 SessionKey mode (integration/sessionkey_emulator.py), with
a key of family 01, or of family 00 with `--family00` as well, reporting protection level 3
until a legitimation answer and 1 after it. `--level N` reports N instead of 3, `--level none`
no level at all, and `--no-drop` keeps the level after an answer, as for a refused password.

usage: emulator.py [--sessionkey [--family00 | --blob-key-signs] [--level N|none] [--no-drop]] [MAX_RESPONSE_PDU]
"""

import sys

from s7commplus.protocol import Ids
from s7commplus.server import S7CommPlusServer
from sessionkey_emulator import FAMILY_00_FINGERPRINT, FINGERPRINT, PLCSIM_FINGERPRINT, make_server


# Comment documents for get_comments (as in s7commplus tests/test_comments.py): DB1 has a member
# of the UDT "Motor" and an inline Struct, DB7 is an instance of the FB "Pump", the I area has tags.
INTERFACE, LINE_COMMENTS, TAG_INTERFACE, TAG_COMMENTS = 0x66052B13, 0x3C55436A, 0xCE9B821B, 0xE2729EA1
PUMP, MOTOR = 0x8A120001, 0x89FD0001
MOTOR_SOURCE = (
    '<Part Kind="DataTypeSource" Block="Motor"><Payload><Root>'
    '<Member ID="51" Name="speed" RID="0x02000008" LID="1" StdO="0" />'
    '<Member ID="52" Name="current" RID="0x02000008" LID="2" StdO="4" />'
    "</Root></Payload></Part>"
)
PUMP_SOURCE = (
    '<Part Kind="BlockSource" Block="Pump"><Payload><Root>'
    '<Member ID="5" Name="Static" SubPartIndex="0" StdO="0" />'
    '</Root></Payload><SubParts><Part Kind="StaticSection"><Payload><Member>'
    '<Member ID="51" Name="running" RID="0x02000001" LID="1" StdO="0" />'
    "</Member></Payload></Part></SubParts></Part>"
)
DOCUMENTS = {
    0x8A0E0001: [
        (INTERFACE, '<BlockInterface><Part Kind="DBSource" Block="DB1"><Payload><Root>'
            '<Member ID="51" Name="level" RID="0x02000005" LID="1" StdO="0" />'
            '<Member ID="52" Name="motor" RID="0x91000001" Type=\'"Motor"\' LID="2" StdO="2" />'
            '<Member ID="53" Name="limits" RID="0x02010005" Type="Array[0..2] of Int" LID="3" StdO="6" />'
            '<Member ID="54" Name="cfg" RID="0x00000000" SubPartIndex="0" LID="4" StdO="12" />'
            '</Root></Payload><SubParts><Part Kind="Structure"><Payload><Member>'
            '<Member ID="51" Name="gain" RID="0x02000008" LID="5" StdO="12" />'
            "</Member></Payload></Part></SubParts></Part></BlockInterface>"),
        (LINE_COMMENTS, '<InterfaceLineComments><Part Kind="Comments">'
            '<Comment Path="51"><DictEntry Language="en-US">Tank level</DictEntry>'
            '<DictEntry Language="de-DE">F\u00fcllstand</DictEntry></Comment>'
            '<Comment Path="53"><DictEntry Language="en-US">Limits\ttab &amp; line\nfeed</DictEntry></Comment>'
            '<Comment Path="54:51"><DictEntry Language="en-US">Gain</DictEntry></Comment>'
            '<Comment Path="52:51"><DictEntry Language="en-US">Plant motor speed</DictEntry></Comment>'
            "</Part></InterfaceLineComments>"),
    ],
    0x8A0E0007: [(INTERFACE, f'<BlockInterface><Part Kind="Values" Block="DB7"><SubParts>{PUMP_SOURCE}</SubParts></Part></BlockInterface>')],
    PUMP: [
        (INTERFACE, f"<BlockInterface>{PUMP_SOURCE}</BlockInterface>"),
        (LINE_COMMENTS, '<InterfaceLineComments><Part Kind="Comments"><Comment Path="51">'
            '<DictEntry Language="en-US">Pump running</DictEntry></Comment></Part></InterfaceLineComments>'),
    ],
    MOTOR: [
        (INTERFACE, f"<BlockInterface>{MOTOR_SOURCE}</BlockInterface>"),
        (LINE_COMMENTS, '<InterfaceLineComments><Part Kind="Comments">'
            '<Comment Path="51"><DictEntry Language="en-US">Motor speed</DictEntry>'
            '<DictEntry Language="de-DE">Drehzahl</DictEntry></Comment>'
            '<Comment Path="52"><DictEntry Language="en-US">Motor current</DictEntry></Comment>'
            "</Part></InterfaceLineComments>"),
    ],
    Ids.NATIVE_THE_I_AREA_RID: [
        (TAG_INTERFACE, '<IdentContainer><Ident Name="Start" LID="7"><SimpleType>Bool</SimpleType></Ident>'
            '<Ident Name="Drive" LID="9"><UserDataType>Motor</UserDataType></Ident></IdentContainer>'),
        (TAG_COMMENTS, '<CommentDictionary><TagLineComments><Comment RefID="7">'
            '<DictEntry Language="en-US">Start button</DictEntry></Comment></TagLineComments></CommentDictionary>'),
    ],
}
ATTRIBUTES = {
    INTERFACE: Ids.DATA_INTERFACE_INTERFACE_DESCRIPTION,
    TAG_INTERFACE: Ids.DATA_INTERFACE_INTERFACE_DESCRIPTION,
    LINE_COMMENTS: Ids.DATA_INTERFACE_LINE_COMMENTS,
    TAG_COMMENTS: Ids.DATA_INTERFACE_LINE_COMMENTS,
}


def add_comments(server: S7CommPlusServer) -> None:
    server.register_program_object(PUMP, Ids.FB_CLASS_RID, "Pump")
    server.register_program_object(MOTOR, Ids.UDT_CLASS_RID, "Motor")
    for rid, documents in DOCUMENTS.items():
        for dictionary, xml in documents:
            server.add_explore_document(rid, ATTRIBUTES[dictionary], dictionary, xml)


def main() -> None:
    arguments = sys.argv[1:]
    level: int | None = 3
    if "--level" in arguments:
        index = arguments.index("--level")
        level = None if arguments[index + 1] == "none" else int(arguments[index + 1])
        del arguments[index : index + 2]
    sessionkey = "--sessionkey" in arguments
    fingerprint = (
        FAMILY_00_FINGERPRINT if "--family00" in arguments
        else PLCSIM_FINGERPRINT if "--plcsim" in arguments
        else FINGERPRINT
    )
    # --rst-after-read: reset the connection after every GetMultiVariables reply, as some
    # S7-1200 firmware does after a symbolic read (s7commplus rst_after_symbolic_read).
    rst = "--rst-after-read" in arguments
    # --blob-key-signs: advertise no key and verify frames with KEY2 itself, as a CPU 1215C on FW
    # V4.0 does (BlobKeyServer).
    blob_key_signs = "--blob-key-signs" in arguments
    flags = ("--sessionkey", "--family00", "--plcsim", "--rst-after-read", "--blob-key-signs", "--no-drop")
    numbers = [argument for argument in arguments if argument not in flags]
    max_response_pdu = int(numbers[0]) if numbers else None
    server = (
        make_server(max_response_pdu, fingerprint, blob_key_signs, level, "--no-drop" not in arguments)
        if sessionkey
        else S7CommPlusServer(max_response_pdu=max_response_pdu, rst_after_symbolic_read=rst)
    )
    db1 = server.register_raw_db(1, bytearray(range(16)))
    db1.ident_es = (
        '<IdentES version="1.0"><CoreSubtype>DB</CoreSubtype>'
        '<DatablockType type="IDBofFB" oftype="FB" ofname="Pump" ofnumber="60" />'
        '<HeaderData Author="Gijs" Family="Tanks" Name="T1" Version="0.2" /><IsSystem>false</IsSystem></IdentES>'
    )
    db7 = server.register_raw_db(7, bytearray(4))
    db7.titles = {1033: "Recipe data", 1031: "Rezeptdaten"}
    db7.comments = {1033: "Set by the HMI"}
    db7.ident_es = None
    server.refused_reads = {4065}  # Ids.IM3_DATA
    add_comments(server)
    server.start(port=0)  # the OS picks a free port; reserving one first races on macOS
    print(server.port, flush=True)
    try:
        sys.stdin.read()
    finally:
        server.stop()


if __name__ == "__main__":
    main()
