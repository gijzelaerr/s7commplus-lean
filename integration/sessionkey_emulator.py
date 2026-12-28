"""The s7commplus emulator in SessionKey mode, as the integration tests run it.

The emulator writes the ServerSessionVersion struct id as a VLQ (`82 3a`), where a
real CPU 1214C writes a 4-byte word (`00 00 01 3a`, s7commplus#136). Python's client
reads past that, so the order string it should strip is never reached. This subclass
writes the struct the way the real controller does (s7commplus#151).
"""

import struct

from s7commplus.codec import encode_typed_value
from s7commplus.protocol import DataType, ElementID, Ids, ProtocolVersion
from s7commplus.server import S7CommPlusServer
from s7commplus.v1_session_key.key_derivation import derive_session_key
from s7commplus.vlq import encode_uint32_vlq

FINGERPRINT = "01:BD426B091F08731A"
# A key of family 00 (S7-1500), for the family-00 pass of run.py.
FAMILY_00_FINGERPRINT = "00:0448ACCBD5A0BFD2"
# A PLCSIM key (family 03). Its session key is derived from key1 rather than key2, so the
# clients pass the emulator's key as key1 there.
PLCSIM_FINGERPRINT = "03:09013727CCBFBF3C"
CHALLENGE = bytes(range(20))
# The clients get key2 instead of drawing it; the emulator holds the session key that
# s7commplus derives from it and the challenge.
KEY2 = bytes(range(100, 124))
SESSION_KEY = derive_session_key(KEY2, CHALLENGE)


class SessionKeyServer(S7CommPlusServer):
    @staticmethod
    def _build_server_session_version_struct() -> bytes:
        paom = b"1;6ES7 215-1AG40-0XB0 ;V4.2"
        return (
            bytes([0x00, DataType.STRUCT])
            + struct.pack(">I", 314)
            + encode_uint32_vlq(315)
            + bytes([0x00, DataType.UDINT])
            + encode_uint32_vlq(ProtocolVersion.V1)
            + encode_uint32_vlq(319)
            + bytes([0x00, DataType.WSTRING])
            + encode_uint32_vlq(len(paom))
            + paom
            + bytes([0x00])
        )


class ProtectedSessionKeyServer(SessionKeyServer):
    """A SessionKey emulator with a protection level that a legitimation lowers. The emulator
    cannot check a SessionKey legitimation answer, so this test double takes any answer as
    right and lowers the level to 1, or keeps it (`drops=False`) to stand for a refused one."""

    drops = True

    def _handle_set_var_substreamed(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        if self.drops and self._protection_level is not None:
            self._session_legitimation(session_id).level = 1
        return super()._handle_set_var_substreamed(seq_num, session_id, request_data)


class BlobKeyServer(ProtectedSessionKeyServer):
    """An S7-1200 on FW V4.0 (CPU 1215C 6ES7 215-1HG40-0XB0): it sends a challenge but no public
    key id, and verifies frames with the key inside the SecurityKey blob instead of the one
    derived from it (gijzelaerr/s7commplus-python#335). It is only tested with the V2
    ObjectQualifier in the session setup, so this emulator refuses the V1 one."""

    @staticmethod
    def _build_server_session_version_struct() -> bytes:
        return SessionKeyServer._build_server_session_version_struct().replace(
            b"1;6ES7 215-1AG40-0XB0 ;V4.2", b"1;6ES7 215-1HG40-0XB0 ;V4.0"
        )

    def _handle_create_object(self, seq_num: int, request_data: bytes) -> bytes:
        reply = super()._handle_create_object(seq_num, request_data)
        assert self._public_key_fingerprint is not None
        attribute = (
            bytes([ElementID.ATTRIBUTE])
            + encode_uint32_vlq(Ids.OBJECT_VARIABLE_TYPE_NAME)
            + bytes([0x00])
            + encode_typed_value(DataType.WSTRING, self._public_key_fingerprint)
        )
        assert reply.count(attribute) == 1
        return reply.replace(attribute, b"")

    def _is_valid_session_key_setup(self, request_data: bytes) -> bool:
        v2_qualifier = bytes.fromhex("896b0004") + bytes(6)
        return request_data.endswith(v2_qualifier) and super()._is_valid_session_key_setup(request_data)


def make_server(
    max_response_pdu: int | None = None,
    fingerprint: str = FINGERPRINT,
    blob_key_signs: bool = False,
    level: int | None = 3,
    drops: bool = True,
) -> ProtectedSessionKeyServer:
    server_class = BlobKeyServer if blob_key_signs else ProtectedSessionKeyServer
    server = server_class(
        public_key_fingerprint=fingerprint,
        session_challenge=CHALLENGE,
        session_key=KEY2 if blob_key_signs else SESSION_KEY,
        max_response_pdu=max_response_pdu,
        protection_level=level,
    )
    server.drops = drops
    return server
