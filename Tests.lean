import LeanS7CommPlus

open LeanS7 LeanS7CommPlus

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Bytes of an even-length lowercase hex string. -/
def hexBytes (text : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | high :: low :: rest => UInt8.ofNat (hexDigit high * 16 + hexDigit low) :: go rest
    | _ => []
  (go text.toList).toByteArray

def toHex (data : ByteArray) : String :=
  String.join (data.toList.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length == 1 then '0' :: digits else digits))

/-- Encodings from the Python reference `s7commplus.vlq.encode_uint32_vlq`. -/
def uint32Vectors : List (UInt32 × String) := [
  (0, "00"),
  (1, "01"),
  (63, "3f"),
  (64, "40"),
  (127, "7f"),
  (128, "8100"),
  (129, "8101"),
  (255, "817f"),
  (256, "8200"),
  (16383, "ff7f"),
  (16384, "818000"),
  (2097151, "ffff7f"),
  (2097152, "81808000"),
  (268435455, "ffffff7f"),
  (268435456, "8180808000"),
  (305419896, "8191d1ac78"),
  (2147483648, "8880808000"),
  (4294967295, "8fffffff7f")
]

/-- Encodings from the Python reference `s7commplus.vlq.encode_uint64_vlq`. -/
def uint64Vectors : List (UInt64 × String) := [
  (0, "00"),
  (1, "01"),
  (127, "7f"),
  (128, "8100"),
  (4294967296, "9080808000"),
  (562949953421312, "8180808080808000"),
  (36028797018963968, "c080808080808000"),
  (72057594037927935, "ffffffffffffff7f"),
  (72057594037927936, "80c080808080808000"),
  (72057594037927937, "80c080808080808001"),
  (81985529216486895, "80c8e8d6bca6d7cdef"),
  (9223372036854775808, "c08080808080808000"),
  (18364758544493064720, "ffb797a9c3d9a8b210"),
  (18446744073709551615, "ffffffffffffffffff")
]

/-- Complete frames of the CPU 1214C V4.2.2 session (`fixtures/s7-1200-v4.2-sessionkey-session.json`),
    with the expected frame version. -/
def sessionFrames : List (String × FrameVersion × String) := [
  ("InitSSL (client-to-plc)", .v1,
    "7201001231000005b30000000000000000300000000072010000"),
  ("InitSSL (plc-to-client)", .v1,
    "7201001732000005a90000000034d180b3a08086b9ff890000000072010000"),
  ("CreateObject (client-to-plc)", .v1,
    "720100b031000004ca0000000100000120360000011d00040000000000a1000000d3821f0000a3816900150a7337636f6d6d706c7573a38221001513313a3a3a362e303a3a7337636f6d6d706c7573a3822800150a7337636f6d6d706c7573a38229001500a3822a00150a7337636f6d6d706c7573a3822b000401a3822c001280c3c901a3822d001500a1000000d3817f0000a38169001515537562736372697074696f6e436f6e7461696e6572a2a20000000072010000"),
  ("CreateObject (plc-to-client)", .v1,
    "720100c732000004ca00000001360002871b8742a100000120821f0000a3816900151330313a42443432364230393146303837333141a3822b00048280808002a3822d0015104f4d53502e52454c2e383038392e3231a3822f10021480a3f56a13349870b925847c376e602ae19f7f12a3823200170000013a823b00048400823c00048400823d00048480c200823e00048480c200823f00151b313b36455337203231342d31414734302d30584230203b56342e328240001505323b38323682410003000300a20000000072010000"),
  ("SetupSession (client-to-plc)", .v2,
    "7202017f3100000542000000020000039b340000039b02028e268232010017000007088e090004008e0a0002008e0b0017000007218e220005ded0cdb0c8fc90f31a8e23000482108e24000400008e0c0017000007218e220005f7c7d7c6a1dcf59a008e2300048482018e24000400008e0d0014008134addee1feb4000000010000000100000093f3af24b124dccb01010000000000001a73081f096b42bd100100000000000014aadf58e307658515a5dcca1cd066661b08ec98325959f4ad49113faed52c77b04b4e01fecee84826940d155f6b9223cad160c8b10e0859c73007bfb91096a178dcc66c32aabe93ebab9614f964a1694d1bda0ce3fcb8991f24badc75f96388a61e1656f8b723519b17051423d652aa9c883523be7eefc70e2d372106076e9da11b113f000200170000013a823b00048400823c00048400823d00048480c200823e00048480c200823f0015008240001505323b3832368241000300030000000004e88969001200000000896a001300896b0004000000000000000072020000"),
  ("SetupSession (plc-to-client)", .v2,
    "72020011320000054200000002340000000000000072020000"),
  ("request function 0x04F2 (client-to-plc)", .v3,
    "72030056206486002b9ebffacd6d57a9cdbfd8e35c148939e57da0d5a004f8cafabd99489c31000004f2000000030000039b340000039b018243000205000004e88969001200000000896a001300896b0004000000030000000072030000"),
  ("response function 0x04F2 (plc-to-client)", .v3,
    "7203003120350cd1c2eaada6250012bd211fbfb2bb259145af48af6cbb92e5038f6ba8fd2132000004f2000000033400060000000072030000"),
  ("request function 0x0586 (client-to-plc)", .v3,
    "7203005620cb140b58ff689c428ea20251eb24c981c29703abd1ac1a0de05511af2d288fa83100000586000000040000039b340000039b2004018e32000004e88969001200000000896a001300896b000400000001010000000072030000"),
  ("response function 0x0586 (plc-to-client)", .v3,
    "720300352066574bb4b605d94632cb8833889dbd625be28aabaed59fcff2fa00a655d74002320000058600000004340000000401050000000072030000"),
  ("request function 0x054C (client-to-plc)", .v3,
    "7203005d20dda029837a70713baf396bcb66f08f47ace0f3f4a73867c69981b9fa90969454310000054c000000050000039b340000000001070088d0b88001049376030001000004e88969001200000000896a001300896b00040000020000000072030000"),
  ("response function 0x054C (plc-to-client)", .v3,
    "7203003920430cfd040e13810b65eaa526dbdcd8c5f906f39c1563d080a2fbbb916fe3417a320000054c00000005340001001400012a0000070000000072030000"),
  ("request function 0x0542 (client-to-plc)", .v3,
    "7203006420bb06e260137ba55be658ec89a7a9a8c714e37a57aea3cea018d93fb74a6f73fa3100000542000000060000039b340000000001070088d0b8800104937603000101001400012a00000004e88969001200000000896a001300896b00040000020000000072030000")
]

/-- Encodings from the Python reference `s7commplus.vlq.encode_int32_vlq`. -/
def int32Vectors : List (Int × String) := [
  ((-2147483648), "f880808000"),
  ((-305419896), "feeeaed308"),
  ((-1048576), "c08000"),
  ((-8193), "ffbf7f"),
  ((-8192), "c000"),
  ((-65), "ff3f"),
  ((-64), "40"),
  ((-1), "7f"),
  (0, "00"),
  (1, "01"),
  (63, "3f"),
  (64, "8040"),
  (8191, "bf7f"),
  (8192, "80c000"),
  (1048576, "80c08000"),
  (305419896, "8191d1ac78"),
  (2147483647, "87ffffff7f")
]

/-- Encodings from the Python reference `s7commplus.vlq.encode_int64_vlq`. -/
def int64Vectors : List (Int × String) := [
  ((-9223372036854775808), "c08080808080808000"),
  ((-4611686018427387904), "e08080808080808000"),
  ((-81985529216486895), "ffb797a9c3d9a8b211"),
  ((-36028797018963969), "ffdfffffffffffffff"),
  ((-36028797018963968), "c080808080808000"),
  ((-2147483648), "f880808000"),
  ((-65), "ff3f"),
  ((-64), "40"),
  ((-1), "7f"),
  (0, "00"),
  (1, "01"),
  (63, "3f"),
  (64, "8040"),
  (2147483648, "8880808000"),
  (36028797018963967, "bfffffffffffff7f"),
  (36028797018963968, "80a080808080808000"),
  (72057594037927936, "80c080808080808000"),
  (81985529216486895, "80c8e8d6bca6d7cdef"),
  (4611686018427387904, "a08080808080808000"),
  (9223372036854775807, "bfffffffffffffffff")
]

/-- Encodings from the Python reference `s7commplus.codec.encode_pvalue_typed`. -/
def pvalueVectors : List (PValue × String) := [
  (.null, "0000"),
  (.bool 1, "000101"),
  (.usint 0xab, "0002ab"),
  (.uint 0x1234, "00031234"),
  (.udint 0x12345678, "00048191d1ac78"),
  (.ulint 0x1000000000000000, "0005888080808080808000"),
  (.sint 0xf0, "0006f0"),
  (.int 0xfffe, "0007fffe"),
  (.dint (Int32.ofInt (-100000)), "0008f9f260"),
  (.lint (Int64.ofInt (-1152921504606846976)), "0009f88080808080808000"),
  (.byte 0x7f, "000a7f"),
  (.word 0xbeef, "000bbeef"),
  (.dword 0xdeadbeef, "000cdeadbeef"),
  (.lword 0x0123456789abcdef, "000d0123456789abcdef"),
  (.real 0x3f800000, "000e3f800000"),
  (.lreal 0x400921fb54442d18, "000f400921fb54442d18"),
  (.timestamp 0x0123456789abcdef, "00100123456789abcdef"),
  (.timespan (Int64.ofInt (-5)), "00117b"),
  (.rid 0x8a0e0001, "00128a0e0001"),
  (.aid 2521, "00139359"),
  (.blob 0 (hexBytes "010203"), "00140003010203"),
  (.wstring (hexBytes "6869"), "0015026869")
]

/-- GetMultiVariables replies of a CPU 1512SP-1 FW V2.9 with failing items
    (`fixtures/s7-1500-v2.9-multiread-partial-failure.json`). -/
def partialFailureReplies : List (String × String) := [
  ("missing DB in the middle", "9089f0808082b480130100140002000a020000030014000442f6e6660002c08895b080e6a5fff4000a00000000"),
  ("offset past end", "9089f0808082b480130100140002000a030014000442f6e6660002c181d1d0808ba3ffc3000c00000000"),
  ("only failing", "9089f0808082b480130100000001c08895b080e6a5fff402c181d1d0808ba3ffc3000e00000000"),
  ("failing first", "9089f0808082b480130100000200140002000a0001c08895b080e6a5fff4001000000000")
]

/-- The s7-lean dependency is usable: its cursor reads an S7CommPlus frame header. -/
def testFrameHeaderBytes : IO Unit := do
  let header := bytes #[protocolId, FrameVersion.v1.toByte, 0x00, 0x12]
  match Cursor.readUInt8 { data := header } with
  | .ok (id, cursor) =>
    check (id == 0x72) "protocol id"
    match cursor.readUInt8 with
    | .ok (version, cursor) =>
      check (FrameVersion.ofByte? version == some .v1) "frame version"
      match cursor.readUInt16BE with
      | .ok (length, _) => check (length == 0x12) "frame length"
      | .error _ => throw <| IO.userError "frame length read failed"
    | .error _ => throw <| IO.userError "frame version read failed"
  | .error _ => throw <| IO.userError "protocol id read failed"

def testFrameVersionBytes : IO Unit := do
  for version in [FrameVersion.v1, .v2, .v3, .systemEvent] do
    check (FrameVersion.ofByte? version.toByte == some version) s!"frame version {repr version}"
  check (FrameVersion.ofByte? 0x04 == none) "unknown frame version"

def decodesUInt32To (hex : String) (expected : UInt32) : Bool :=
  match Vlq.decodeUInt32 { data := hexBytes hex } with
  | .ok (value, next) => value == expected && next.offset == (hexBytes hex).size
  | .error _ => false

def rejectsUInt32 (hex : String) : Bool :=
  match Vlq.decodeUInt32 { data := hexBytes hex } with
  | .ok _ => false
  | .error _ => true

def testUInt32Vectors : IO Unit := do
  for (value, hex) in uint32Vectors do
    check (toHex (Vlq.encodeUInt32 value) == hex) s!"uint32 encoding of {value}: {toHex (Vlq.encodeUInt32 value)} != {hex}"
    check (decodesUInt32To hex value) s!"uint32 decoding of {hex}"

def testUInt32Leniency : IO Unit := do
  -- Overlong encodings: leading zero groups are accepted, as in the Python decoder.
  check (decodesUInt32To "8000" 0) "80 00 decodes to 0"
  check (decodesUInt32To "80807f" 127) "80 80 7f decodes to 127"
  check (decodesUInt32To "8fffffff7f" 0xffffffff) "five-byte maximum"
  -- Divergences from Python: out-of-range values and a final continuation flag.
  check (rejectsUInt32 "ffffffff7f") "2^35 - 1 is rejected (Python returns it)"
  check (rejectsUInt32 "8080808080") "continuation on the fifth byte is rejected (Python returns 0)"
  check (rejectsUInt32 "80") "truncated VLQ is rejected"
  check (rejectsUInt32 "") "empty input is rejected"

def testUInt64Vectors : IO Unit := do
  for (value, hex) in uint64Vectors do
    check (toHex (Vlq.encodeUInt64 value) == hex) s!"uint64 encoding of {value}: {toHex (Vlq.encodeUInt64 value)} != {hex}"
    match Vlq.decodeUInt64 { data := hexBytes hex } with
    | .ok (decoded, next) =>
      check (decoded == value && next.offset == (hexBytes hex).size) s!"uint64 decoding of {hex}"
    | .error _ => throw <| IO.userError s!"uint64 decoding of {hex} failed"

def testInt32Vectors : IO Unit := do
  for (value, hex) in int32Vectors do
    let typed := Int32.ofInt value
    check (toHex (Vlq.encodeInt32 typed) == hex) s!"int32 encoding of {value}: {toHex (Vlq.encodeInt32 typed)} != {hex}"
    match Vlq.decodeInt32 { data := hexBytes hex } with
    | .ok (decoded, next) =>
      check (decoded.toInt == value && next.offset == (hexBytes hex).size) s!"int32 decoding of {hex}"
    | .error _ => throw <| IO.userError s!"int32 decoding of {hex} failed"

def decodesInt32To (hex : String) (expected : Int) : Bool :=
  match Vlq.decodeInt32 { data := hexBytes hex } with
  | .ok (value, next) => value.toInt == expected && next.offset == (hexBytes hex).size
  | .error _ => false

def testInt32Leniency : IO Unit := do
  -- -64 is the single byte 40; the longer ff 40 that s7commplus sent before #272 decodes to it too.
  check (decodesInt32To "40" (-64)) "40 decodes to -64"
  check (decodesInt32To "ff40" (-64)) "ff 40 decodes to -64"
  check (decodesInt32To "803f" 63) "sign extension of a positive value"
  -- Divergence from Python: decode_int32_vlq returns 4294967295 for this input.
  check (Vlq.decodeInt32 { data := hexBytes "8fffffff7f" } matches .error _) "out-of-range int32"
  check (Vlq.decodeInt32 { data := hexBytes "8080808080" } matches .error _) "continuation on the fifth byte"

def testInt64Vectors : IO Unit := do
  for (value, hex) in int64Vectors do
    let typed := Int64.ofInt value
    check (toHex (Vlq.encodeInt64 typed) == hex) s!"int64 encoding of {value}: {toHex (Vlq.encodeInt64 typed)} != {hex}"
    match Vlq.decodeInt64 { data := hexBytes hex } with
    | .ok (decoded, next) =>
      check (decoded.toInt == value && next.offset == (hexBytes hex).size) s!"int64 decoding of {hex}"
    | .error _ => throw <| IO.userError s!"int64 decoding of {hex} failed"

def testPValueVectors : IO Unit := do
  for (value, hex) in pvalueVectors do
    check (toHex value.encode == hex) s!"PValue encoding {toHex value.encode} != {hex}"
    match decodePValue { data := hexBytes hex } with
    | .ok (decoded, next) =>
      check (decoded == value && next.offset == (hexBytes hex).size) s!"PValue decoding of {hex}"
    | .error _ => throw <| IO.userError s!"PValue decoding of {hex} failed"

def testPValueRejections : IO Unit := do
  -- Arrays (flags 0x10) are not accepted yet.
  check (decodePValue { data := hexBytes "100201ab" } matches .error _) "array flags"
  -- A CPU 1512SP F-1 PN FW V1.8.4 sets flag 0x80 on the BLOB of a read reply.
  match decodePValue { data := hexBytes "8014000800" ++ hexBytes "0a00ff42f6e666" } with
  | .ok (.blob 0 data, next) =>
    check (toHex data == "000a00ff42f6e666" && next.offset == 12) "flags 0x80 on a scalar (FW V1.8)"
  | _ => throw <| IO.userError "flags 0x80 on a scalar (FW V1.8)"
  check (decodePValue { data := hexBytes "400201ab" } matches .error _) "sparse flags"
  check (decodePValue { data := hexBytes "900201ab" } matches .error _) "0x80 with array flags"
  -- VARIANT, STRUCT and S7STRING are not scalar values here.
  check (decodePValue { data := hexBytes "0016" } matches .error _) "VARIANT"
  check (decodePValue { data := hexBytes "0017" } matches .error _) "STRUCT"
  check (decodePValue { data := hexBytes "0019" } matches .error _) "S7STRING"
  -- Truncated fixed-width and length-prefixed values.
  check (decodePValue { data := hexBytes "000c0102" } matches .error _) "truncated DWORD"
  check (decodePValue { data := hexBytes "0015056869" } matches .error _) "truncated WSTRING"

/-- A data-subscription notification (opcode `0x33`) with a timestamp, a value with a
    `UInt32` reference, one with a VLQ reference and a failed item; s7commplus
    `parse_subscription_notification` reads the same bytes as subscription 7, credit
    tick 5, sequence number 10, change counter 9, values {1: 7f, 5: beef}, errors {3: 0x13}. -/
def testNotifications : IO Unit := do
  let hex := "3300000007000100020003050a000102030405060709" ++ "9200000001000a7f" ++
    "9b05000bbeef" ++ "1300000003" ++ "00"
  let expected : Notification :=
    { subscriptionId := 7, reserved := (1, 2, 3), creditTick := 5, sequenceNumber := 10,
      timestamp := some 0x0001020304050607, changeCounter := 9,
      items := [.value 1 (.scalar (.byte 0x7f)), .valueVlq 5 (.scalar (.word 0xbeef)),
        .error 0x13 3] }
  match decodeNotification { data := hexBytes hex } with
  | .ok (decoded, next) =>
    check (decoded == expected && next.offset == (hexBytes hex).size) "notification decodes"
    check (toHex decoded.encode == hex) "notification re-encodes byte for byte"
  | .error _ => throw <| IO.userError "notification decoding failed"
  -- Without a timestamp the byte after the sequence number is the change counter.
  match decodeNotification { data := hexBytes ("3300000001" ++ "000000000000" ++ "010101" ++ "00") } with
  | .ok (decoded, _) =>
    check (decoded.timestamp == none && decoded.changeCounter == 1 && decoded.items.isEmpty)
      "notification without a timestamp"
  | .error _ => throw <| IO.userError "notification without a timestamp failed"
  -- No terminator, an unknown status and another opcode are rejected.
  check (decodeNotification { data := hexBytes ("3300000001" ++ "000000000000" ++ "010101" ++ "9200000001000a7f") }
    matches .error _) "notification without a terminator"
  check (decodeNotification { data := hexBytes ("3300000001" ++ "000000000000" ++ "010101" ++ "4200") }
    matches .error _) "notification item with an unknown status"
  check (decodeNotification { data := hexBytes ("3200000001" ++ "000000000000" ++ "010101" ++ "00") }
    matches .error _) "not a notification opcode"

/-- A data subscription's CreateObject and DeleteObject payloads, byte for byte as
    s7commplus `build_subscription_request` and `build_delete_subscription_request` build
    them (container 0x3A8, two items, cycle 250 ms, credit limit -1, change counter 3), and
    its reference list read back. -/
def testSubscriptionRequests : IO Unit := do
  let items : List Subscription.RefItem :=
    [{ referenceId := 1, accessArea := 0x8A0E0001, symbolCrc := 0, accessSubArea := 2550, lids := [0xA] },
     { referenceId := 7, accessArea := 82, symbolCrc := 0x12345678, accessSubArea := 3736,
       lids := [3, 0x10, 2] }]
  let request : Subscription.Request :=
    { containerId := 0x3A8, relationId := 0x7FFFC001, items, cycleMs := 250, creditLimit := 0xFFFF,
      changeCounter := 3, routeMode := 0x14 }
  let referenceList := "20041388808c800000028880908002010088d0b880010093760a8880908004070052" ++
    "8191d1ac789d18031002"
  check (toHex (Subscription.encodeReferenceList 3 items) == referenceList) "subscription reference list"
  check (toHex (Subscription.encodeSubscriptionRequest request) ==
    "000003a800040000000000a17fffc00187690000a38169001517537562736372697074696f6e5f32313437343637323635" ++
    "a3883a000200a3876a00030000a3876b000900a38810000214a38811000101a38818" ++ referenceList ++
    "a388190004817aa3881b000200a3881c000200a3881d0007ffffa3881e0003ffffa3881f000200a200000000")
    "subscription CreateObject payload"
  check (toHex (Subscription.encodeDeleteSubscription 0x70000003 .fixed) ==
    "7000000300000004e88969001200000000896a001300896b00040000000000000000") "V1 subscription DeleteObject"
  check (toHex (Subscription.encodeDeleteSubscription 0x70000003 .vlq) ==
    "7000000300000004e88969001200000000896a001300896b0004000000000000") "subscription DeleteObject"
  match Subscription.decodeReferenceList { data := hexBytes referenceList } with
  | .ok ((changeCounter, decoded), next) =>
    check (changeCounter == 3 && decoded == items && next.offset == (hexBytes referenceList).size)
      "subscription reference list decodes"
  | .error _ => throw <| IO.userError "subscription reference list decoding failed"
  -- Flags 0x10, a nonzero reserved word, an item header without 0x8004, too few LIDs and a
  -- value left over are rejected; the emulator's parser accepts all five.
  let values := Subscription.referenceValues 3 items
  let encoded := Subscription.encodeReferenceList 3 items
  for (bad, what) in [(bytes #[0x10] ++ encoded.extract 1 encoded.size, "flags"),
      (Subscription.encodeUDIntArray (values.set 1 1), "reserved word"),
      (Subscription.encodeUDIntArray (values.set 3 0x80050002), "item header"),
      (Subscription.encodeUDIntArray values.dropLast, "LID count"),
      (Subscription.encodeUDIntArray (values ++ [5]), "value left over")] do
    check (Subscription.decodeReferenceList { data := bad } matches .error _)
      s!"subscription reference list with a bad {what}"

/-- A type-safe BLOB (root id 2 or more): an eight-byte header and VLQ flags before the
    data, as s7commplus `codec.decode_blob` reads it; it returns the data `aabbcc`. -/
def testTypedBlobs : IO Unit := do
  let hex := "00140200000000000000010203aabbcc"
  match decodePValue { data := hexBytes hex } with
  | .ok (decoded, next) =>
    check (decoded == .typedBlob 2 1 2 (hexBytes "aabbcc") && next.offset == (hexBytes hex).size)
      "type-safe BLOB decodes"
    check (toHex (decoded.encode) == hex) "type-safe BLOB re-encodes"
  | .error _ => throw <| IO.userError "type-safe BLOB decoding failed"
  for flags in ["03", "8103"] do
    check (decodePValue { data := hexBytes ("0014020000000000000001" ++ flags ++ "00") } matches .ok _)
      s!"type-safe BLOB flags {flags}"
  check (decodePValue { data := hexBytes "0014020000000000000001040100" } matches .error _)
    "type-safe BLOB with flags 0x04"
  check (decodePValue { data := hexBytes "00140200000000" } matches .error _)
    "truncated type-safe BLOB header"
  -- Flags 0: members up to the key 0. Attribute 7921 (root id 1848) of a CPU 1511-1 PN
  -- FW V2.9.9, with its 84-byte member 1850 cut to 4 bytes: members 1849 (empty BLOB) and 1850.
  let members := "8e3900140000" ++ "8e3a00140004deadbeef"
  let flags0 := "00148e38" ++ "0000000000000000" ++ "00" ++ members ++ "00"
  match decodePValue { data := hexBytes (flags0 ++ "ff") } with
  | .ok (decoded, next) =>
    check (decoded == .typedBlobMembers 1848 0 (hexBytes members) && next.offset == (hexBytes flags0).size)
      "type-safe BLOB with flags 0 decodes"
    check (toHex decoded.encode == flags0) "type-safe BLOB with flags 0 re-encodes"
  | .error _ => throw <| IO.userError "type-safe BLOB with flags 0 failed"
  match decodePValue { data := hexBytes "00148e38000000000000000000" ++ hexBytes "00" } with
  | .ok (decoded, _) => check (decoded == .typedBlobMembers 1848 0 ByteArray.empty) "no members"
  | .error _ => throw <| IO.userError "type-safe BLOB with no members failed"
  for (bad, what) in [
      ("00148e3800000000000000000" ++ "0" ++ members, "no ending key"),
      ("00148e3800000000000000000" ++ "0" ++ "8e39", "a key without a value"),
      ("00148e3800000000000000000" ++ "0" ++ "8e39800000" ++ "00", "member flags 0x80"),
      ("00148e3800000000000000000" ++ "0" ++ "8e3900040000" ++ "00", "a UDINT member"),
      ("00148e3800000000000000000" ++ "0" ++ "8e390014020000" ++ "00", "a type-safe member"),
      ("00148e3800000000000000000" ++ "0" ++ "8e3a00140004dead" ++ "00", "a member cut short")] do
    check (decodePValue { data := hexBytes bad } matches .error _) s!"type-safe BLOB with flags 0: {what}"

/-- An alarm object (class 2681) as s7commplus's `tests/test_s7_alarm.py` builds it, with
    an array of plain and type-safe BLOBs (its associated values) and a sparse BLOB array
    (its texts). -/
def alarmObjectHex : String :=
  "a18a7e000194790000a3946e000d8a7e0001002a0000a3946f000203a3947000030100a39f6f000801a3bd6d000411a381690015064d6f746f7231a3bd0500140003686d69a39471001700000a719b13001000000000075bcd159b141014060109747970652d696e666f9080800500000000000000000302000401000100010090a8817e0000000000000000030bfe093d46362b53322d473100a3951b4014a09c80010004496e666fa09c80020011416c61726d204031256440204035257340a0a480020005416c65727400a2"

/-- Alarm notifications: s7commplus `parse_alarm_notification` reads the first as
    subscription 0x11223344, credit tick 5, sequence number 12, change counter 1 and one
    alarm with CpuAlarmId 0x8A7E0001002A0000 and SequenceCounter 17. -/
def testAlarmNotifications : IO Unit := do
  let head := "33" ++ "11223344" ++ "000000000000" ++ "05" ++ "0c" ++ "01" ++ "00"
  let hex := head ++ "11223344" ++ "0000" ++ "81" ++ alarmObjectHex
  match decodeAlarmNotification { data := hexBytes hex } with
  | .ok (n, next) =>
    check (next.offset == (hexBytes hex).size) "alarm notification consumed"
    check (toHex n.encode == hex) "alarm notification re-encodes byte for byte"
    match n.alarms with
    | some s =>
      check (s.subscriptionId == 0x11223344 && s.objects.length == 1) "alarm part"
      match s.objects with
      | [items] =>
        check (items.contains (.attribute 2670 (.scalar (.lword 0x8A7E0001002A0000)))) "CpuAlarmId"
        check (items.contains (.attribute 7917 (.scalar (.udint 17)))) "SequenceCounter"
        check (items.any fun item => match item with
          | .member 3476 (.blobArray values) => values.length == 6
          | _ => false) "associated values as an array of BLOBs"
        check (items.any fun item => match item with
          | .attribute 2715 (.sparse 0x14 entries) => entries.map (·.1) == [0x04070001, 0x04070002, 0x04090002]
          | _ => false) "texts as a sparse BLOB array"
      | _ => throw <| IO.userError "one alarm object"
    | none => throw <| IO.userError "alarm part missing"
  | .error _ => throw <| IO.userError "alarm notification decoding failed"
  -- Without an alarm part the head ends the notification.
  match decodeAlarmNotification { data := hexBytes head } with
  | .ok (n, next) => check (n.alarms.isNone && next.offset == (hexBytes head).size) "no alarm part"
  | .error _ => throw <| IO.userError "alarm notification without alarms failed"
  -- Another return value, data-change values and a truncated object are rejected.
  check (decodeAlarmNotification { data := hexBytes (head ++ "11223344" ++ "0000" ++ "82" ++ alarmObjectHex) }
    matches .error _) "alarm return value other than 0x81"
  check (decodeAlarmNotification { data := hexBytes ("33" ++ "11223344" ++ "000000000000" ++ "05" ++ "0c" ++ "01" ++
    "92000000010003000100" ++ "11223344" ++ "0000" ++ "81" ++ alarmObjectHex) } matches .error _)
    "alarm notification with data-change values"
  let whole := hexBytes (head ++ "11223344" ++ "0000" ++ "81" ++ alarmObjectHex)
  check (decodeAlarmNotification { data := whole.extract 0 (whole.size - 1) } matches .error _)
    "unterminated alarm object"
  -- Sparse arrays of other datatypes are not accepted.
  check (decodeValue { data := hexBytes "4004010500" } matches .error _) "sparse UDINT array"

/-- EXPLORE(theCPUexecUnit) replies of PLCSIM Advanced (CPU 1511, 6ES7 511-1AK02-0AB0,
    FW V2.9, S7CommPlus V2 over TLS), captured 2026-10-08: s7commplus
    `tests/fixtures/plcsim_cpu_exec_unit_20261008.py` (commit 7fc04af), where
    `_parse_cpu_state` reads them as RUN, RUN and STOP. -/
def cpuExecUnitReplies : List (String × CpuState × String) := [
  ("explore_cpu_exec_unit_run", .run,
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a3931600" ++
    "0400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008" ++
    "089b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157" ++
    "000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a3" ++
    "9c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d000300" ++
    "0600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3" ++
    "be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c005" ++
    "00030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400" ++
    "a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f60001400" ++
    "00a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c" ++
    "0011bd8440a3907d001183c3ef47a3907e0011bd9d6aa3907f001180c89023a3a3660003000aa3bf0000030000a3bf01" ++
    "0003000aa3be5400030000a3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e" ++
    "30222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a14040" ++
    "1500a3a452401400a3bc5100140000a4915d00000031a200000000"),
  ("explore_cpu_exec_unit_run_after_restart", .run,
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a3931600" ++
    "0400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008" ++
    "089b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157" ++
    "000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a3" ++
    "9c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d000300" ++
    "0600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3" ++
    "be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c005" ++
    "00030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400" ++
    "a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f60001400" ++
    "00a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c" ++
    "0011bd8440a3907d001180f09f12a3907e0011bda408a3907f001180c5db57a3a3660003000aa3bf0000030000a3bf01" ++
    "00030008a3be5400030000a3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e" ++
    "30222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a14040" ++
    "1500a3a452401400a3bc5100140000a4915d00000031a200000000"),
  ("explore_cpu_exec_unit_stop", .stop,
    "000000003005a100000034910330925906a3816900150f435055206578656320756e69745f31a39315000500a3931600" ++
    "0400a39313000400a3913d001700000d999b1a0008009b1b000c000000009b1c000b00019b1d000c000080009b1e0008" ++
    "049b1f0014000000a3914c000800a39152000100a39153000805a3915400030000a39155000200a39156000208a39157" ++
    "000202a39158000400a391590014000400010022a3915a00030034a3915b00030000a3915c000a00a39c67000b0000a3" ++
    "9c68000800a39f2e001700000fd79f58000300009f59000300009f5a000300009f5b000300019f5c0004009f5d000300" ++
    "0600a391500014000d435055206578656320756e6974a3a419000b0001a3a41a00087fa3a41b00087fa3bb0e000100a3" ++
    "be65001200000000a3c007001700001fffc00000030000c00100030000c00200030000c00300030001c004000400c005" ++
    "00030006c00600010100a3bf6500030000a3bf6c000b0000a39112000802a39243401400a39245401400a39242401400" ++
    "a39244401400a39f7c000400a3a00a000c00000000a39d2900140000a39f5f00140000a3a01200140000a39f60001400" ++
    "00a39f6100140000a39f6200140000a3bc3a00140000a3bd10000b0000a39078000803a3907b001180c7c3a300a3907c" ++
    "0011bd8440a3907d001183c3ef47a3907e0011bd9d6aa3907f0011bdb43ca3a3660003000aa3bf0000030000a3bf0100" ++
    "030000a3be540003ffffa3a0480014004a323b233134343131353138383037353835353837333d2231342e302e302e30" ++
    "222332373d2241514141414a63414141414141414141436b787659324673666b56345a574d434e54493d22a3a1404015" ++
    "00a3a452401400a3bc5100140000a4915d00000031a200000000")
]

def testCpuState : IO Unit := do
  for (label, expected, hex) in cpuExecUnitReplies do
    match exploreItems (hexBytes hex) true true with
    | .ok items => check (match readCpuState items with | .ok state => state == expected | .error _ => false) s!"CPU state of {label}"
    | .error message => throw <| IO.userError s!"{label}: {message}"
  -- The state struct decides; without it the cycle-load attributes do, and only when both agree.
  let stateStruct (code : Int32) : List Item :=
    [.objectStart 52 0 0 0 0, .attributeStruct operatingStateAttribute operatingStateStructId,
      .member 0xD9A (.scalar (.dint 0)), .member operatingStateMember (.scalar (.dint code)), .structEnd]
  let cycleLoad (executing mode : UInt16) : List Item :=
    [.attribute executingAttribute (.scalar (.uint executing)),
      .attribute operatingModeAttribute (.scalar (.uint mode))]
  check (cpuState (stateStruct 8 ++ cycleLoad 0 0 ++ [.objectEnd]) == .run) "state struct over cycle load"
  check (cpuState (stateStruct 4 ++ [.objectEnd]) == .stop) "state struct STOP"
  check (cpuState (stateStruct 6 ++ [.objectEnd]) == .unknown) "state code 6"
  check (cpuState (stateStruct 8 ++ stateStruct 4 ++ [.objectEnd, .objectEnd]) == .unknown) "conflicting codes"
  check (cpuState ([.objectStart 52 0 0 0 0] ++ cycleLoad 1 7 ++ [.objectEnd]) == .run) "cycle load RUN"
  check (cpuState ([.objectStart 52 0 0 0 0] ++ cycleLoad 0 0 ++ [.objectEnd]) == .stop) "cycle load STOP"
  check (cpuState ([.objectStart 52 0 0 0 0] ++ cycleLoad 1 0 ++ [.objectEnd]) == .unknown) "cycle load disagrees"
  check (cpuState [.objectStart 52 0 0 0 0, .attribute executingAttribute (.scalar (.uint 0)), .objectEnd] ==
    .unknown) "one cycle-load attribute missing"
  -- A reply without the execution unit is refused, not read as UNKNOWN.
  check (readCpuState [] matches .error _) "no objects"
  check (readCpuState [.objectStart 53 0 0 0 0, .objectEnd] matches .error _) "another object"

/-- EXPLORE replies of the network parameters of a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1211C
    FW V4.7 (`fixtures/s7-1200-1500-network-parameters.json`). -/
def networkReplies : List (String × String) := [
  ("plc2-1500-v18", "00000000400ba10000004d9c053800a381690015124e6574776f726b20506172616d6574657273a39315000500a393160004" ++
    "00a39c034014a00100143000001001000000c0a80001ffffff00c0a800fea002000c300600080101000000000000a004001c" ++
    "a201001801000000000d0000706c63322d313530302d763138000000a005000c30090008010100000000000000a39c044014" ++
    "a00100143000001001000000c0a80001ffffff00c0a800fea004001ca201001801000000000d0000706c63322d313530302d" ++
    "76313800000000a39c024014a00100143000001001000000c0a80001ffffff00c0a800fea002000c30060008010100000000" ++
    "0000a004001ca201001801000000000d0000706c63322d313530302d763138000000a005000c300900080101000000000000" ++
    "00a200000000"),
  ("plc1-1200-v47", "000000004010a10000004d9c053000a381690015124e6574776f726b20506172616d6574657273a39315000500a393160004" ++
    "00a39c034014a00100143000001001000000c0a80001ffffff00c0a800fea002000a30060006010000000000a004001ca201" ++
    "001801000000000d0000706c63312d313230302d763437000000a005000a30090006010000000000a0060018800000140100" ++
    "00001001000c01000000020100000000000a00a39c044014a00100143000001001000000c0a80001ffffff00c0a800fea004" ++
    "001ca201001801000000000d0000706c63312d313230302d76343700000000a39c024014a00100143000001001000000c0a8" ++
    "0001ffffff00c0a800fea002000c300600080101000000000000a004001ca201001801000000000d0000706c63312d313230" ++
    "302d763437000000a005000c300900080101000000000000a006001880000014010000001001000c01000000020100000000" ++
    "000a00a200000000")]

def testNetwork : IO Unit := do
  let name (text : String) : List UInt8 := text.toList.map fun c => UInt8.ofNat c.toNat
  for (device, hex) in networkReplies do
    let expected : Network.Parameters :=
      { address := ⟨192, 168, 0, 1⟩, mask := ⟨255, 255, 255, 0⟩, router := ⟨192, 168, 0, 254⟩, deviceName := some (name device) }
    match exploreItems (hexBytes hex) true true with
    | .ok items =>
      check (match Network.networkParameters items with | .ok p => p == expected | .error _ => false) s!"network parameters of {device}"
      check (Network.stationName items matches .error _) s!"{device}: no CPU object in the interface's reply"
    | .error message => throw <| IO.userError s!"{device}: {message}"
  let ip := Network.encodeIpRecord ⟨10, 0, 0, 5⟩ ⟨255, 0, 0, 0⟩ ⟨10, 0, 0, 1⟩
  let refused (entries : List (UInt32 × List UInt8)) (label : String) :=
    check (Network.parametersOf entries matches .error _) s!"network records refused: {label}"
  refused [] "none"
  refused [(4100, Network.encodeNameRecord (name "a"))] "no IP record"
  refused [(4097, ip.dropLast)] "IP record cut short"
  refused [(4097, ip ++ [0])] "IP record too long"
  refused [(4097, ip), (4100, Network.encodeNameRecord (name "abc") ++ [0])] "name record longer than it says"
  refused [(4097, ip), (4100, Network.encodeNameRecord [200])] "name not ASCII"
  check (Network.encodeNameRecord (name "abc") ==
    [0xA2, 1, 0, 12, 1, 0, 0, 0, 0, 3, 0, 0, 0x61, 0x62, 0x63, 0]) "name record bytes"
  let station (value : List UInt8) := Network.stationName
    [.objectStart 48 2166 0 0 0, .attribute 233 (.scalar (.wstring ⟨value.toArray⟩)), .objectEnd]
  let reads (value : List UInt8) (text : String) (label : String) :=
    check (match station value with | .ok (some name) => name == text | _ => false) s!"station name {label}"
  reads (name "PLC3-1500-V29") "PLC3-1500-V29" "ASCII"
  reads [0x46, 0xC3, 0xB6] "Fö" "UTF-8"
  reads [0x46, 0xF6] "Fö" "Latin-1"
  reads [0, 0x46, 0, 0xF6, 0, 0] "Fö" "UTF-16"
  check (Network.stationName [.objectStart 48 2166 0 0 0, .objectEnd] matches .ok none) "no station name"

/-- EXPLORE replies of DB10 (global) and FC60 of a CPU 1512SP F-1 PN FW V1.8.4
    (`fixtures/s7-1500-v1.8-block-properties.json`, from s7commplus
    `tests/fixtures/block_properties_1512sp_v184.py`, commit 2a10ffc). -/
def blockPropertiesDb10 : String :=
    "000000000305a18a0e000a940e2800a3816900151147545f456c656d656e746172795f4f7074a3931500058cbbc387a5" ++
    "aaeec934a393160004a173a3931300048210a3bf03001018f0968b1ca86370a3936f00058cbbc387a5a7c3bcd8a39359" ++
    "0003000aa3935b00030005a3936100058cbbc387a5a7c3bcd8a39311001400881c98000002787d5814b03bad966b73aa" ++
    "481086ff4acaafa734335c14ea986c192f89e70851c45bbea406181144cc2adef8f5db4c83a56edcdadada2f893cc3f4" ++
    "74bf6fd3f077212421446397ac4dd122c5d917e4a61c5da6ba5e235456b3bae8ed2ccbfe0e13b6fa1239dae4a9946fa9" ++
    "ea3aa949558d6a90ad4def70e99a5349936468185bbec3953b5cbdc36b77b8f63d7ffcff07d4bfea72907fb18628aff6" ++
    "673be22b308d6d4e9fef5fc927ae941e3a6c1544a7efeec095d283291e730a899c3b85920ab96e95ceed4363f188b32d" ++
    "6fae7771f2ac92fae315a8b7d687385a33ef2dd826ebcd09261e25e55c394da3354527b242e59f97bc069343d334a24a" ++
    "14f81f65f2b3fe781ba72e1ea71e8bfd1df3798fef79f40cadf50daddb6ce3f304ab7c1ed6a84a20cb2b586f0f3bbbd8" ++
    "4da0661605c909374a10efdb05b8fdfa08bcf3e6d886e705b8b10779434bf0972006cd855f1932f80a2ae9f1d84f164f" ++
    "254596752175fb98f038935f0c7fe683d1f07cc41edb783979f88a767e1077617cea9ece99ceab65c9f1d4b2e2cdb532" ++
    "f3e6a4accc61a656a56acdad4197397cc1f641d61ff0c8e06634fbfc7e6943ae5997e0629fb94b28e462bdf4b0157e67" ++
    "674afa7cceab8e52965de29415a7aa979943e5325175c7f3a8c208e7d98c48924de0ec123ee4c903be428641d678dbca" ++
    "3058b124702b99621503666354298aad746f8acdfe5d46cb4321aed5768ffd96ae389383efadc627578af64e480263a8" ++
    "1cbac14be4acccfdc76bb4fb4849e04dad55cff6837eaa98cdf0d8e16f2f0b6765edfb3ef9dd6d3634db1e1dfb4b6a0c" ++
    "a87e1a8487bdb886b57e9b502354e1bd67cecd8ef5bbdfd44dd3eefe103c453e9eb85a8f64d74a1687601c2db59686e0" ++
    "664b705a70be22c86dc1a59c137b3c421e0a2ee7f990514be423f7c3239cedff80d45ad3d490c7c815e4cb9c0f523715" ++
    "5c153c6ce4dc5c8c059f1d90b70b3eb4459cd91179b7e02f393f2137726e2d461827453e28f801759b11e4a382c7791c" ++
    "8a7c56c49f0c318e84dc2df8db0c39d61bfa676e22c77ac3bc5efaeb4fe1095c8327b2d1cabd7a8b4cc1d306721bb96b" ++
    "77338de13ad3d83d159e30ba442eb477d382bbaf04b9f0d63d7bebc51807bd75cfde8ede300e7aeb16de52137b41466f" ++
    "5db9e0ef6d1739c657ce71a499e0ef185fcd7b211c0a8d5de1ed7babf0d68a3e84c6fe01f9d95b8af7fb47e4b9b77257" ++
    "c9b4c9ae411ba5e863838e63e486e066a165c7b3900f90e75a8ea7ed2c4725ab75947af3c1eab89f4949cb9168f23151" ++
    "0bade86cdad07ad490a7e4d7d691cccd40d2136732de79adab7d2336b5b61f796c73d2d9c399b649f5a6f3aa878c5a5f" ++
    "deeb31ea433dd67471984dd4a5932a4ff0ed51cc86e78bdf3075fefb0cca7f35d7308861ecc5eee9ce18eab16d029b83" ++
    "79c0bdd2f3e517017ea1fc53728f37930ec837b3fffc2df6177a870f72a3a140401588082347545f456c656d656e7461" ++
    "72795f4f7074202d20436f6d6d656e74205b64652d44455d00a3a13f401588082147545f456c656d656e746172795f4f" ++
    "7074202d205469746c65205b64652d44455d00a3bd1900129200000aa200000000"

def blockPropertiesFc60 : String :=
    "00000000031fa18a13003c94132800a3816900150947545f4379636c6963a3931500058cbbc39f8fc69fa1fca3931600" ++
    "049c35a3931300048103a3bf03001018f0968b1ca86370a3936f00058cbbc3879fd0de8b20a393590003003ca3935b00" ++
    "030004a3936100058cbbc39f8fc69fa1fca39311001400864b98000002787d5814b03b9d565d73da3a10fd2b1ebf764c" ++
    "2cf94b9a0277c0044a0b940492b479e9c8b6304afcc1d83289f3ebbbb6033534dc997b5f401c69b5daddb367f93b11b8" ++
    "4ec4a090e9a2a6c8c1770b390b871a8852626382a9434d74decfd5e74ab27857bf71adf7d4bf4d54658d2ee0f888db94" ++
    "38b66d9a860d84591b17ce9b17ce5b1770e7024e3ec6ff2b51a7dc77b7dc7f3ea4f1f8bb5d38c8ed3685669cac7f555c" ++
    "13feaf065195318b4554b6771a44551675cf564f3a96ddd63bfa69ddc7e71d70cb23ce72eea64522fb96debd3a01baa3" ++
    "f4258952167c11b94cb312669ead6b873413e49854374c647c6ee30ec8002144b73002fc1f4dffdcbd3abfa75bf7c68c" ++
    "2561c1423ee37b1ef541be3e40bb6b96855c3651f6570eb27478e509d8bd5e8d8bc49710338b842c1b430c33f4c30d38" ++
    "7eeaa23979e6763e70fb048fb13318d2916d116a9826c5361a620b8db03dc20e863ead4e750741201a1f33081124970f" ++
    "45c2b2b22ee54c7819acdd14fa3e8b59e24391b065abca9283812c87a5e4792dbb77094ffcacdc491ed4ea51df31e349" ++
    "28b73dd5a0aa5267a72af3f7cd26e7b2a76aa8228488566cc3ddccaface072a80b0119b1ac93cdef3b296013d4973830" ++
    "6861d38dd29c07d338e68160b23a03aaa72a550c731ea72ddfb6e1d434ba7e953ca9a8554f2916029da191938065c13b" ++
    "a2eca22214c914749e70040d887c6d4374ae990cd91a451ba4393ae39463cb723c4f553cbe657b51711d5c37c60d918f" ++
    "027a0dc9ad98df6c2e99ff0c456aedab4a5e73b9f2c919c6c8f47c0d6286d962db1b8dc1e335dff7896331ddb1995589" ++
    "999499f00ac9575c2acdac5b091e436c9d958899147ea76243670e3ea2ce21d8cef42cd8eaab7ddbfb550dec38c5d572" ++
    "444defe1250ce2fbd2c7d1de7bd2c57c65be4cc530f2e2c5fe7112158f6fba087edcc6b37528966fe6c27d7a1df32fc3" ++
    "ad17dfee97a1fe6dea0ec8dd5bb0b9895ff73fb11c7918c9c7074b5f3ea3f90d22e8e7434866686efcd0bfe61e5e6437" ++
    "984aefe1be0846f55deb05a2ae37a14f0cddee82c96bf4c7ce3fb1bb9f44ba37b9fbb47469cb7faf07427f88afdf5a43" ++
    "e6fe7f1edf57d01339e801b0bebc90ca19cb25188b8de081daff23bfd42008c13f9e7f7bdcd559b500f980bfc7c1f71b" ++
    "85793971a3a140401588081b47545f4379636c6963202d20436f6d6d656e74205b64652d44455d00a3a13f4015880819" ++
    "47545f4379636c6963202d205469746c65205b64652d44455d00a200000000"

-- GetVarSubstreamed replies of a CPU 1512SP F-1 PN FW V1.8.4 to TIA Portal V21 (s7commplus
-- tests/test_identification.py; the serial number is made up) and a refusal of a CPU 1211C FW V4.5.2.
def im0Reply : String :=
  "00000014003c002000380100002a" ++ "36455337203531322d31534b30312d3041423020" ++
  "5320432d414243313233343536373839" ++ "0003560108040000000000000101000e"

def testIdentification : IO Unit := do
  let ascii (s : String) : ByteArray := s.toUTF8
  let pad (s : String) (n : Nat) : ByteArray := ascii (s.pushn ' ' (n - s.length))
  let reply (hex : String) : IO (UInt8 × ByteArray) := match decodeVariableReply (hexBytes hex) with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"variable reply: {repr e}"
  let (dt0, im0) ← reply im0Reply
  check (dt0 == DataType.blob && im0.size == 60) "I&M0 reply is a 60-byte BLOB"
  match decodeIm0 im0 with
  | .ok v =>
    check (v.orderNumber == ascii "6ES7 512-1SK01-0AB0 " && v.serialNumber == ascii "S C-ABC123456789") "I&M0 texts"
    check (v.hardwareRevision == 3 && v.firmwarePrefix == 0x56 && v.firmware == (1, 8, 4)) "I&M0 V1.8.4, HW 3"
  | .error e => throw <| IO.userError s!"I&M0: {repr e}"
  check ((decodeIm0 (im0.extract 0 59)) matches .error _) "a short I&M0 record"
  check ((decodeImText im1BlockType im1Widths im0) matches .error _) "I&M0 is not an I&M1 record"
  let bad := (im0.extract 0 46).push 0x41 ++ im0.extract 47 60
  check ((decodeIm0 bad) matches .error _) "firmware prefix A is refused"
  let (_, im1) ← reply ("00000014003c00210038010043505532202d205044202020202020202020202020202020202020202020202043505532" ++
    "202d204c4920202020202020202020202020")
  check ((decodeImText im1BlockType im1Widths im1).toOption == some [pad "CPU2 - PD" 32, pad "CPU2 - LI" 22]) "I&M1"
  let (_, im2) ← reply "000000140016002200120100323032362d31312d32362031323a3331"
  check ((decodeImText im2BlockType im2Widths im2).toOption == some [ascii "2026-11-26 12:31"]) "I&M2"
  let (dt, name) ← reply ("000000150d" ++ "504c43322d313530302d563138")
  check (dt == DataType.wstring && name == ascii "PLC2-1500-V18") "module name"
  -- a CPU 1214C FW V4.7.3 with no project loaded (gijzelaerr/s7commplus-python#352)
  for (address, hex) in [(im1Address, "0000001400000900000000"), (im2Address, "0000001400000b00000000"),
      (im3Address, "0000001400000d00000000")] do
    check ((imRecordOf address (some (← reply hex))) matches .ok none) s!"empty I&M record {address}"
  check ((imRecordOf im0Address (some (← reply "0000001400000900000000"))) matches .ok (some _)) "an empty I&M0 record is kept"
  check ((identificationOf (some ByteArray.empty) none none none none) matches .error _) "an empty I&M0 record is an error"
  check ((decodeVariableReply (hexBytes "d7fd90b08089d3ff9c00")) matches .error (.remoteFailure ..)) "refused read"
  -- the clock: 2026-11-30 23:00:00 UTC
  check ((decodeClockReply (hexBytes "00001018ecf4e152536000")).toOption == some 1796079600000000000) "clock"
  check ((decodeClockReply (hexBytes "000000150d504c43322d313530302d563138")) matches .error _) "a WString is no clock"
  -- round trip of an I&M0 record built from its fields
  let fields := [hexBytes "002a", pad "6ES7 517-3AP00-0AB0" 20, pad "S V-X" 16, hexBytes "0002",
      hexBytes "56030100", ByteArray.mk (Array.replicate 10 0)]
  let record := ImRecord.encode im0BlockType { blockLength := 56, blockVersion := 0x0100, fields }
  check ((decodeIm0 record).toOption.map (·.firmware) == some (3, 1, 0)) "encoded I&M0 decodes"
  -- the CLI's lines, with texts as s7commplus reads them
  check (Cli.imText (pad "CPU2 - PD" 32) == "CPU2 - PD" && Cli.imText (ByteArray.mk #[0, 0x41, 0x80, 0x20]) == "A?") "I&M text"
  match decodeIm0 im0 with
  | .ok v =>
    let identification : Identification :=
      { im0 := some v, im1 := none, im2 := some [ascii "2026-11-26 12:31"], im3 := none, moduleName := some "PLC2-1500-V18" }
    let lines := Cli.identificationLines identification
    check (lines == ["order-number 6ES7 512-1SK01-0AB0", "serial-number S C-ABC123456789",
      "hardware-revision 3", "firmware V1.8.4", "installation-date 2026-11-26 12:31",
      "module-name PLC2-1500-V18"]) s!"identification lines {lines}"
  | .error _ => throw <| IO.userError "I&M0"

def testBlockProperties : IO Unit := do
  let read (rid : UInt32) (hex : String) : IO BlockProperties := do
    match exploreItems (hexBytes hex) true true with
    | .error message => throw <| IO.userError s!"block properties 0x{rid.toNat}: {message}"
    | .ok items => match blockProperties rid items with
      | .ok p => pure p
      | .error message => throw <| IO.userError message
  let text (b : Option ByteArray) := b.bind String.fromUTF8?
  let texts (entries : List (UInt32 × ByteArray)) := entries.map fun (lcid, t) => (lcid, String.fromUTF8? t)
  -- the values s7commplus parse_block_properties reads from the same replies
  let db10 ← read 0x8A0E000A blockPropertiesDb10
  check (db10.blockType == some "DB" && text db10.name == some "GT_Elementary_Opt") "DB10 type and name"
  check (db10.number == some 10 && db10.language == some 5) "DB10 number and language"
  check (db10.loadMemory == some 4339 && db10.workMemory == some 272) "DB10 memory"
  check (db10.codeModified == some 1796400190726818100 && db10.interfaceModified == some 1796400190712823000 &&
    db10.dataModified == some 1796400190712823000 && db10.lastLoaded == some 1797101775546246000) "DB10 times"
  check (texts db10.title == [(1031, some "GT_Elementary_Opt - Title [de-DE]")]) "DB10 title"
  check (texts db10.comment == [(1031, some "GT_Elementary_Opt - Comment [de-DE]")]) "DB10 comment"
  check (db10.typeInfoRid == some 0x9200000A && db10.hasIdentEs) "DB10 type info and IdentES"
  -- its kind comes from the IdentES document, which is not modelled
  check (db10.dataBlockKind == none) "DB10 kind left to IdentES"
  let fc60 ← read 0x8A13003C blockPropertiesFc60
  check (fc60.blockType == some "FC" && text fc60.name == some "GT_Cyclic" && fc60.number == some 60) "FC60"
  check (fc60.loadMemory == some 3637 && fc60.workMemory == some 131 && fc60.typeInfoRid == none) "FC60 memory"
  check (fc60.dataBlockKind == none) "FC60 has no data block kind"
  let fcItems ← match exploreItems (hexBytes blockPropertiesFc60) true true with
    | .ok items => pure items
    | .error message => throw <| IO.userError message
  check ((blockProperties 0x8A0E000A fcItems) matches .error _) "another block is not in FC60's reply"
  -- Without an IdentES document a data block's type info decides its kind.
  let db (typeInfo : UInt32) (number : UInt16) : List Item :=
    [.objectStart 0x8A0E0034 2574 0 0 0, .attribute BlockAttribute.number (.scalar (.uint number)),
      .attribute BlockAttribute.typeInfoRid (.scalar (.rid typeInfo)), .objectEnd]
  let kind (items : List Item) := match blockProperties 0x8A0E0034 items with
    | .ok p => p.dataBlockKind
    | .error _ => none
  check (kind (db 0x92000034 52) == some .global) "own type info: global"
  check (kind (db 0x92000035 52) == some .unknown) "another DB's type info"
  check (kind (db 0x93000003 52) == some .instance) "instance DB"
  check (kind (db 0x91FD0003 52) == some .udt && kind (db 0x91FF0003 52) == some .udt) "UDT DBs"
  check (kind (db 0x02050087 52) == some .instance) "instance DB of a system FB (F-runtime)"
  check (kind (db 0x02040035 52) == some .technologyObject) "technology object's DB"
  -- The SpeedAxis of a CPU 1512SP F-1 PN FW V4.1.6: DB 333, ClassId 4600 (lab, 2026-12-17)
  let axis : List Item :=
    [.objectStart 0x8A0E014D 4600 0 0 0, .attribute BlockAttribute.typeInfoRid (.scalar (.rid 0x02040035)), .objectEnd]
  check (match blockProperties 0x8A0E014D axis with
    | .ok p => p.blockType == some "DB" && p.dataBlockKind == some .technologyObject
    | .error _ => false) "a technology object is a DB"
  check (collectDataBlocks [.objectStart 3 0 0 0 0, .objectStart 0x8A0E014D 4600 0 0 0,
      .attribute 2521 (.scalar (.uint 333)), .objectEnd, .objectEnd] 0 none == [(0x8A0E014D, "", 333)])
    "collectDataBlocks lists a technology object's DB"
  -- s7commplus typeinfo.SUPPORTED_SOFTDATATYPES
  let browsed : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 19, 20, 22, 40, 48, 49, 50, 51, 52, 53, 54,
    55, 61, 62, 64, 65, 66, 128, 129, 130, 134, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 160,
    161, 162, 163, 164, 168, 169, 170, 171, 173, 174, 175, 192, 193, 195, 196, 197, 200, 201, 208, 209, 210]
  check ((List.range 256).all fun c => isBrowsedType (UInt8.ofNat c) == browsed.contains c) "browsed software datatypes"
  check (processAreaRoots.map (·.1) == ["IArea", "QArea", "MArea", "S7Timers", "S7Counters"] &&
    processAreaRoots.map (·.2.2) == [0x90010000, 0x90020000, 0x90030000, 0x90050000, 0x90060000]) "process areas"
  -- Only the block's own attributes count, the first of two, and only in an accepted form.
  let items : List Item :=
    [.objectStart 0x8A0E0034 2574 0 0 0, .objectStart 1 2 0 0 0,
      .attribute BlockAttribute.number (.scalar (.uint 99)), .objectEnd,
      .attributeStruct 5 6, .memberStruct 7 8, .structEnd, .structEnd,
      .attribute BlockAttribute.number (.scalar (.uint 52)),
      .attribute BlockAttribute.number (.scalar (.uint 53)),
      .attribute BlockAttribute.loadMemory (.scalar (.dint 7)),
      .attribute BlockAttribute.title (.sparse DataType.wstring [(1034, .wstring "Title".toUTF8), (1032, .wstring ByteArray.empty)]),
      .objectEnd, .attribute BlockAttribute.workMemory (.scalar (.udint 1))]
  match blockProperties 0x8A0E0034 items with
  | .ok p =>
    check (p.number == some 52 && p.loadMemory == none && p.workMemory == none) "own, first, accepted attributes"
    check (texts p.title == [(1033, some "Title")]) "empty texts left out"
  | .error message => throw <| IO.userError message

/-- The object trees of the CPU 1214C CreateObject request and reply decode, and
    re-encode to exactly the bytes they were read from. -/
def testCreateObjectTrees : IO Unit := do
  for (label, start, expected) in [("CreateObject (client-to-plc)", 25, 13),
      ("CreateObject (plc-to-client)", 16, 15)] do
    let some (_, _, hex) := sessionFrames.find? (fun (l, _, _) => l == label)
      | throw <| IO.userError s!"{label}: missing fixture"
    match decodeFrame (hexBytes hex) with
    | .error error => throw <| IO.userError s!"{label}: {repr error}"
    | .ok (_, data) =>
      match decodeTree { data, offset := start } with
      | .error error => throw <| IO.userError s!"{label}: tree: {repr error}"
      | .ok (items, next) =>
        check (items.length == expected) s!"{label}: {items.length} items"
        check (encodeItems items == data.extract start next.offset) s!"{label}: re-encoding differs"
        check (data.extract next.offset data.size == bytes #[0, 0, 0, 0]) s!"{label}: trailing bytes"

/-- The message under each fixture frame: the integrity envelope comes off V3 frames,
    then the header decodes with the function and sequence number of the capture. -/
def testSessionHeaders : IO Unit := do
  -- (function, sequence) in capture order; requests and responses alternate. The PLC
  -- answers InitSSL with the ERROR2 function 0x05a9: this session runs without TLS.
  let expected : List (UInt16 × UInt16) := [(0x05b3, 0), (0x05a9, 0), (0x04ca, 1), (0x04ca, 1),
    (0x0542, 2), (0x0542, 2), (0x04f2, 3), (0x04f2, 3), (0x0586, 4), (0x0586, 4),
    (0x054c, 5), (0x054c, 5), (0x0542, 6)]
  for ((label, version, hex), (function, sequence)) in sessionFrames.zip expected do
    match decodeFrame (hexBytes hex) with
    | .error error => throw <| IO.userError s!"{label}: {repr error}"
    | .ok (_, data) =>
      let message ← if version == .v3 then
          match decodeIntegrityEnvelope data with
          | .ok (digest, message) =>
            check (digest.size == 32) s!"{label}: digest size"
            check (encodeIntegrityEnvelope digest message == data) s!"{label}: envelope re-encoding"
            pure message
          | .error error => throw <| IO.userError s!"{label}: envelope: {repr error}"
        else pure data
      if label.endsWith "(client-to-plc)" then
        match decodeRequestHeader { data := message } with
        | .ok (header, next) =>
          check (header.function == function && header.sequence == sequence && next.offset == 14)
            s!"{label}: request header {repr header}"
        | .error error => throw <| IO.userError s!"{label}: {repr error}"
      else
        match decodeResponseHeader { data := message } with
        | .ok (header, next) =>
          check (header.function == function && header.sequence == sequence && next.offset == 10)
            s!"{label}: response header {repr header}"
        | .error error => throw <| IO.userError s!"{label}: {repr error}"

/-- The message of a fixture frame, after the integrity envelope of V3 frames. -/
def fixtureMessage (label : String) : IO ByteArray := do
  let some (_, version, hex) := sessionFrames.find? (fun (l, _, _) => l == label)
    | throw <| IO.userError s!"{label}: missing fixture"
  match decodeFrame (hexBytes hex) with
  | .error error => throw <| IO.userError s!"{label}: {repr error}"
  | .ok (_, data) =>
    if version == .v3 then
      match decodeIntegrityEnvelope data with
      | .ok (_, message) => pure message
      | .error error => throw <| IO.userError s!"{label}: {repr error}"
    else pure data

/-- The CPU 1214C read of one byte of DB1: the request payload decodes to that address
    with IntegrityId 2 and re-encodes exactly; the reply decodes to the value 42. -/
def testFixtureRead : IO Unit := do
  let request ← fixtureMessage "request function 0x054C (client-to-plc)"
  let payload := request.extract 14 request.size
  match decodeReadRequest .vlq true payload with
  | .error error => throw <| IO.userError s!"read request: {repr error}"
  | .ok (decoded, integrityId) =>
    check (decoded.addresses == [ItemAddress.db 1 0 1]) s!"read request addresses {repr decoded.addresses}"
    check (integrityId == some 2) "read request IntegrityId"
    check (decoded.encode integrityId == payload) "read request re-encoding"
  let reply ← fixtureMessage "response function 0x054C (plc-to-client)"
  let replyPayload := reply.extract 10 reply.size
  match decodeReadReply { data := replyPayload } with
  | .error error => throw <| IO.userError s!"read reply: {repr error}"
  | .ok (decoded, next) =>
    check (decoded.returnValue == 0) "read reply return value"
    check (decoded.values == [(1, .scalar (.blob 0 (bytes #[42])))]) "read reply value"
    check (decoded.errors.isEmpty) "read reply errors"
    check (decoded.encode == replyPayload.extract 0 next.offset) "read reply re-encoding"
    check (replyPayload.extract next.offset replyPayload.size == hexBytes "0700000000")
      "IntegrityId and fill after the reply"

/-- The S7-1500 partial-failure replies decode with their nonzero return value, the
    values of the good items and the errors of the failing ones, and re-encode to
    exactly the bytes read. -/
def testPartialFailureReplies : IO Unit := do
  -- (value item numbers, error item numbers) per reply, in fixture order. A missing DB
  -- is answered twice, with a NULL value and an error (gijzelaerr/s7commplus-python#130).
  let expected : List (List UInt32 × List UInt32) :=
    [([1, 2, 3], [2]), ([1, 3], [2]), ([1], [1, 2]), ([1, 2], [1])]
  for ((label, hex), (valueItems, errorItems)) in partialFailureReplies.zip expected do
    let payload := hexBytes hex
    match decodeReadReply { data := payload } with
    | .error error => throw <| IO.userError s!"{label}: {repr error}"
    | .ok (decoded, next) =>
      check (decoded.returnValue == 0x20278000009A0013) s!"{label}: return value"
      check (decoded.values.map Prod.fst == valueItems) s!"{label}: value items {decoded.values.map Prod.fst}"
      check (decoded.errors.map Prod.fst == errorItems) s!"{label}: error items {decoded.errors.map Prod.fst}"
      check (decoded.encode == payload.extract 0 next.offset) s!"{label}: re-encoding"

/-- The CPU 1214C write of one byte to DB1 (the one the PLC rejected): the request
    payload decodes to that address and value with IntegrityId 2, and re-encodes. -/
def testFixtureWrite : IO Unit := do
  let request ← fixtureMessage "request function 0x0542 (client-to-plc)"
  let payload := request.extract 14 request.size
  match decodeWriteRequest .vlq true payload with
  | .error error => throw <| IO.userError s!"write request: {repr error}"
  | .ok (decoded, integrityId) =>
    check (decoded.addresses == [ItemAddress.db 1 0 1]) "write request addresses"
    check (decoded.values == [.scalar (.blob 0 (bytes #[42]))]) "write request value"
    check (integrityId == some 2) "write request IntegrityId"
    check (decoded.encode integrityId == payload) "write request re-encoding"

def resultShape (results : List ItemResult) : List Bool :=
  results.map fun result => match result with
    | .ok _ => true
    | .error _ => false

/-- Per-item results of the S7-1500 partial-failure replies: the good items keep their
    values despite the nonzero return value (#129), and a missing DB is one error (#130). -/
def testPartialFailureResults : IO Unit := do
  let expected : List (Nat × List Bool) :=
    [(3, [true, false, true]), (3, [true, false, true]), (2, [false, false]), (2, [false, true])]
  for ((label, hex), (count, shape)) in partialFailureReplies.zip expected do
    match decodeReadReply { data := hexBytes hex } with
    | .error error => throw <| IO.userError s!"{label}: {repr error}"
    | .ok (reply, _) =>
      match reply.results count with
      | .ok results => check (resultShape results == shape) s!"{label}: results {resultShape results}"
      | .error error => throw <| IO.userError s!"{label}: results: {repr error}"
  -- The same reply checked against the wrong item count is refused.
  match partialFailureReplies.head? with
  | none => pure ()
  | some (_, hex) =>
    match decodeReadReply { data := hexBytes hex } with
    | .ok (reply, _) => check (reply.results 2 matches .error _) "item outside the request"
    | .error _ => throw <| IO.userError "decode"
  -- A value and an error for the same item, with a non-NULL value, is refused.
  let both : ReadReply := { returnValue := 0, values := [(1, .scalar (.usint 1))], errors := [(1, 5)] }
  check (both.results 1 matches .error _) "value and error for one item"
  -- An unanswered item is refused.
  let unanswered : ReadReply := { returnValue := 0, values := [(1, .scalar (.usint 1))], errors := [] }
  check (unanswered.results 2 matches .error _) "unanswered item"

/-- The session's request frames are byte for byte those of the Python client: the
    CreateObject of the CPU 1214C capture, and the plain V1 conversation with the Python
    emulator (session id 1). -/
def testSessionRequests : IO Unit := do
  let frameOf (session : Session) (request : Request) : IO ByteArray :=
    match session.send request with
    | some (frame, _, _) => pure frame
    | none => throw <| IO.userError "request not allowed in this phase"
  check (toHex (← frameOf Session.initial .initSsl) ==
    "72010012310000 05b300000000000000003000000000720100 00".replace " " "") "InitSSL frame"
  let some (_, _, createHex) := sessionFrames.find? (fun (l, _, _) => l == "CreateObject (client-to-plc)")
    | throw <| IO.userError "missing CreateObject fixture"
  -- The capture's client sent InitSSL first, so its CreateObject is sequence 1.
  let afterInitSsl : Session := { Session.initial with sequence := 1 }
  -- It also asked for ServerSession.Role 1 (`a3822b000401`), which this client leaves out.
  let withoutRole := (createHex.replace "a3822b000401" "").replace "720100b0" "720100aa"
  check (toHex (← frameOf afterInitSsl .createObject) == withoutRole) "CreateObject frame"
  check (toHex (← frameOf { afterInitSsl with role := some 1 } .createObject) == createHex) "CreateObject frame asking for role 1"
  check (Session.initial.send .createObject).isSome "CreateObject without InitSSL"
  let created : Session := { phase := .created, sessionId := 1, sequence := 2 }
  check (toHex (← frameOf created (.setupSession (hexBytes "000401"))) ==
    "72020038310000054200000002000000013400000001010182320100040100000004e88969001200000000896a0013" ++
    "00896b000400000000000000007202" ++ "0000") "SetupSession frame"
  let ready (sequence : UInt16) : Session := { phase := .ready, sessionId := 1, sequence }
  let readRequest : ReadRequest := { addresses := [ItemAddress.db 1 2 4], form := .fixed, keyQualifier := 0 }
  check (toHex (← frameOf (ready 4) (.read readRequest)) ==
    "7201003d310000054c00000004000000013400000000010700 88d0b88001049376030204000004e88969001200000000896a001300896b000400000000000000007201 0000".replace " " "")
    "read frame"
  let writeRequest : WriteRequest :=
    { addresses := [ItemAddress.db 1 0 2], values := [.scalar (.blob 0 (hexBytes "aabb"))], form := .fixed, keyQualifier := 0 }
  check (toHex (← frameOf (ready 5) (.write writeRequest)) ==
    "72010045310000054200000005000000013400000000010700 88d0b88001049376030002010014000 2aabb00000004e88969001200000000896a001300896b000400000000000000007201 0000".replace " " "")
    "write frame"
  check (toHex (← frameOf (ready 7) (.explore ObjectId.thePlcProgram
      [AttributeId.objectVariableTypeName, AttributeId.blockNumber])) ==
    "72010021310000 04bb000000070000000134000000030001010000028169935900000000007201 0000".replace " " "")
    "explore frame"
  -- Requests out of phase are refused.
  check (created.send .initSsl).isNone "InitSSL after CreateObject"
  check (created.send .createObject).isNone "a second CreateObject"
  check (created.send (.read { addresses := [], form := .fixed, keyQualifier := 0 })).isNone
    "read before SetupSession"
  -- The emulator's CreateObject reply: session id 1 and the last attribute 306.
  match decodeFrame (hexBytes "7201002c32000004ca0000000100000101a100000001000000a38231000401a38232000201a38232000401a20000000072010000") with
  | .error error => throw <| IO.userError s!"emulator CreateObject frame: {repr error}"
  | .ok (_, data) =>
    match decodeCreateObjectReply (data.extract 10 data.size) with
    | .error error => throw <| IO.userError s!"emulator CreateObject reply: {repr error}"
    | .ok reply =>
      check (reply.sessionId == 1) "emulator session id"
      check (toHex reply.serverSessionVersion == "000401") "emulator ServerSessionVersion"

def testSessionFrames : IO Unit := do
  for (label, version, hex) in sessionFrames do
    let frame := hexBytes hex
    match decodeFrame frame with
    | .ok (decodedVersion, data) =>
      check (decodedVersion == version) s!"{label}: frame version"
      check (encodeFrame decodedVersion data == frame) s!"{label}: re-encoding differs"
    | .error error => throw <| IO.userError s!"{label}: {repr error}"

def testFrameRejections : IO Unit := do
  let good := hexBytes "720100043100000072010000"
  check (decodeFrame good matches .ok _) "minimal frame"
  check (decodeFrame (hexBytes "730100043100000072010000") matches .error _) "wrong protocol id"
  check (decodeFrame (hexBytes "720400043100000072040000") matches .error _) "unknown version"
  check (decodeFrame (hexBytes "720100043100000072020000") matches .error _) "trailer version differs"
  check (decodeFrame (hexBytes "720100043100000072010001") matches .error _) "nonzero trailer word"
  check (decodeFrame (hexBytes "72010004310000007201000000") matches .error _) "trailing byte"
  check (decodeFrame (hexBytes "7201000431000000720100") matches .error _) "truncated trailer"

/-- The Python emulator's split of the bytes 0..19 with `max_response_pdu=8`
    (`send_app_frame`): three fragments, the trailer after the last. -/
def emulatorSplit : String :=
  "7201000800010203040506077201000808090a0b0c0d0e0f720100041011121372010000"

def testFragments : IO Unit := do
  let data := (List.range 20).map UInt8.ofNat |>.toByteArray
  match reassemble (hexBytes emulatorSplit) with
  | .ok (version, joined) =>
    check (version == .v1 && joined == data) "reassembled emulator split"
  | .error error => throw <| IO.userError s!"emulator split rejected: {reprStr error}"
  check (fragmentsComplete (hexBytes emulatorSplit)) "complete split"
  check (encodeFragments .v1 (splitData 8 data) == hexBytes emulatorSplit) "splitData matches the emulator"
  match decodeFragments (hexBytes emulatorSplit) with
  | .ok (_, pieces) => check (pieces.map ByteArray.size == [8, 8, 4]) "fragment sizes"
  | .error _ => throw <| IO.userError "fragments rejected"
  -- Every proper prefix is incomplete, so a receiver waits for more data.
  for cut in [0, 3, 4, 12, 13, 24, 32, 35] do
    let head := (hexBytes emulatorSplit).extract 0 cut
    check (!fragmentsComplete head) s!"prefix of {cut} bytes is incomplete"
    check (reassemble head).toBool.not s!"prefix of {cut} bytes rejected"
  let rejected : List (String × String) := [
    ("trailing bytes", emulatorSplit ++ "00"),
    ("second fragment changes version",
      "72010008000102030405060772020008" ++ "08090a0b0c0d0e0f720100041011121372010000"),
    ("empty fragment before the last", "72010000" ++ "7201000400010203" ++ "72010000"),
    ("trailer with the wrong version", "720100040001020372020000"),
    ("no protocol id on the second fragment",
      "72010008000102030405060773010008" ++ "08090a0b0c0d0e0f72010000")]
  for (label, hex) in rejected do
    check (reassemble (hexBytes hex)).toBool.not s!"{label} rejected"
  -- A complete frame is a message of one fragment.
  for (label, _, hex) in sessionFrames do
    match decodeFrame (hexBytes hex), reassemble (hexBytes hex) with
    | .ok frame, .ok message => check (frame == message) s!"{label}: frame and reassembly agree"
    | _, _ => throw <| IO.userError s!"{label}: frame or reassembly rejected"

/-- A toy MAC for the framing tests: a 64-bit polynomial hash spread over 32 bytes.
    It is order-sensitive but not secure; the real MAC is HMAC-SHA256 (decision 3). -/
def toyMac : Mac where
  tag message :=
    let hash := message.foldl (fun (acc : UInt64) byte => acc * 1099511628211 + byte.toUInt64) 14695981039346656037
    ((List.range 32).map fun i => (hash >>> (UInt64.ofNat ((i % 8) * 8))).toUInt8 + UInt8.ofNat i).toByteArray
  tag_size message := by simp

def flipByte (data : ByteArray) (position : Nat) : ByteArray :=
  data.set! position (data.get! position ^^^ 0x01)

def testIntegrity : IO Unit := do
  let message := hexBytes "31000004f2000000050000000134000000"
  let sealed := sealV3 toyMac message
  check (match openV3 toyMac sealed with | .ok m => m == message | .error _ => false) "V3 round trip"
  check (sealed.extract 0 2 == bytes #[0x72, 0x03] && sealed[4]! == 0x20) "V3 frame and envelope header"
  -- Any changed byte of the digest or message is refused.
  for position in [5, 20, 36, 37, 40, sealed.size - 5] do
    check (openV3 toyMac (flipByte sealed position)).toBool.not s!"V3 frame with byte {position} changed refused"
  check (openV3 toyMac (encodeFrame .v1 (encodeIntegrityEnvelope (toyMac.tag message) message))).toBool.not
    "V1 frame refused"
  -- Fragmented responses under both chains.
  let pieces := splitData 8 ((List.range 20).map UInt8.ofNat |>.toByteArray)
  let whole := joinFragments pieces
  for (label, sealedPieces, opened, reordered) in [
      ("independent", sealFragments (.independent toyMac) pieces,
        openFragments (.independent toyMac), sealFragments (.independent toyMac) pieces.reverse),
      ("feed-forward", sealFragments (.feedForward toyMac) pieces,
        openFragments (.feedForward toyMac), sealFragments (.feedForward toyMac) pieces.reverse)] do
    check (match opened sealedPieces with | .ok d => d == whole | .error _ => false) s!"{label}: round trip"
    check (opened (flipByte sealedPieces 50)).toBool.not s!"{label}: changed fragment refused"
    check (match opened reordered with | .ok d => d != whole | .error _ => true) s!"{label}: reordering changes the data"
  -- Under feed-forward, a fragment taken out of its chain is refused.
  let ffSealed := sealFragments (.feedForward toyMac) pieces
  match decodeFragments ffSealed with
  | .ok (_, envelopes) =>
    let spliced := encodeFragments .v3 [envelopes[0]!, envelopes[2]!]
    check (openFragments (.feedForward toyMac) spliced).toBool.not "feed-forward: dropped fragment refused"
    let swapped := encodeFragments .v3 [envelopes[0]!, envelopes[2]!, envelopes[1]!]
    check (openFragments (.feedForward toyMac) swapped).toBool.not "feed-forward: swapped fragments refused"
  | .error _ => throw <| IO.userError "feed-forward fragments rejected"

def testIntegrityIds : IO Unit := do
  -- Reads and writes step separate counters.
  let functions : List UInt16 := [0x054c, 0x0542, 0x054c, 0x04bb, 0x04f2, 0x0586]
  let (ids, counters) := ({} : IntegrityCounters).run functions
  check (ids.map (·.2) == [0, 0, 1, 2, 1, 3]) s!"IntegrityIds {ids.map (·.2)}"
  check (counters == { read := 4, write := 2 }) "counters after the run"
  -- The counters wrap modulo 2^32.
  let (id, wrapped) := ({ read := 0xffffffff } : IntegrityCounters).next 0x054c
  check (id == 0xffffffff && wrapped.read == 0) "read counter wraps"
  -- The read and write requests of the CPU 1214C session carry their id before the fill.
  let request ← fixtureMessage "request function 0x054C (client-to-plc)"
  let payload := request.extract 14 request.size
  match decodeReadRequest .vlq true payload with
  | .ok (decoded, some id) =>
    check (insertIntegrityId (decoded.encode none) 4 id == payload) "read request IntegrityId placement"
  | _ => throw <| IO.userError "read request"
  -- Its GetMultiVariables reply carries IntegrityId 7 after the body, before four fill bytes.
  let reply ← fixtureMessage "response function 0x054C (plc-to-client)"
  let replyPayload := reply.extract 10 reply.size
  match decodeReadReply { data := replyPayload } with
  | .ok (_, next) =>
    check (match decodeTrailingIntegrityId 4 next with | .ok id => id == 7 | .error _ => false)
      "trailing IntegrityId of the read reply"
    check (decodeTrailingIntegrityId 3 next).toBool.not "wrong fill length refused"
  | .error _ => throw <| IO.userError "read reply"
  match decodeLeadingIntegrityId (hexBytes "8100aa") with
  | .ok (id, rest) => check (id == 128 && rest == bytes #[0xaa]) "leading IntegrityId"
  | .error _ => throw <| IO.userError "leading IntegrityId"

/-- `hashlib.sha256` of the bytes `(7i + 3) mod 256` for each length. -/
def sha256Vectors : List (Nat × String) := [
  (0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  (1, "084fed08b978af4d7d196a7446a86b58009e636b611db16211b65a9aadff29c5"),
  (3, "6ab0dba1f4f1dfbb37b4f9eeb092c09fca4900ad32bdcd147d8dde35d6c87c35"),
  (55, "e7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b"),
  (56, "4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27"),
  (57, "35df609437dcfea3279283ab79fd554e2bf78f8f7ae2de532d8ee300b09e8f73"),
  (63, "81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055"),
  (64, "39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241"),
  (65, "aacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e"),
  (119, "9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e"),
  (120, "7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5"),
  (127, "a8d23e75d936f303d248888d9b165ee543f4cbafcad3c9dd2a79bd84faa11d07"),
  (128, "d2742f1f4ac6bb7ca2b239ee18402ba8b3f9f8e652d2a72973c2b9ba11c08cf6"),
  (129, "307f8fc2c1622b92762e818d39a185d4d667ad49a4b07ceae1f4afa008a93ec4"),
  (1000, "1e9bc38cbf860b9ec31918b065f9b52476c549a782e0e7990bed8ce3868d2371"),
  (4097, "225270fa091dc75bf959a0e3bbcb897fc3ae8e7fa128ae1394cf5614e15505f5")]

/-- `hmac.new(key, data, hashlib.sha256)` with key bytes `(13i + 1) mod 256`: key
    length, data length, tag. -/
def hmacVectors : List (Nat × Nat × String) := [
  (0, 0, "b613679a0814d9ec772f95d778c35fc5ff1697c493715653c6c712144292c5ad"),
  (0, 9, "e124f55f3d07e04717ad7b7db675dbb35ea4fa501b48e9880d6239c0a6899199"),
  (0, 50, "509fa3ceb425b0a43e4e4605364b37201bffc0df9db6af17d8a688bfd31232b9"),
  (0, 200, "bac72a73f232035f31901655f8a5d717056c6e6f02be452ebd700bc1efc44e2f"),
  (1, 0, "2f8738164025afdddbc18665c6e8f37de9498db7fd194873c61ee30c22192a9a"),
  (1, 9, "e2463d8ae37d307f71448a9269ea15f673253aa32343fcc426f544fde86aef9f"),
  (1, 50, "b2347d2d14e0db92428e2603f1eb2daaf4fe46e30152fbe7596bb94dcea81830"),
  (1, 200, "8219a0e1d0344387feb84030c33120d4b547b4b4b933f25b578419b5f691af9b"),
  (20, 0, "758f010fedfb3115e9fc9874376a84d2934c45c3063f4c3fab08d314d01928f7"),
  (20, 9, "9d1f59d932f10f44dd58c2f286ef94c23c4c7c4cf04127c6b72e4121080cc5a5"),
  (20, 50, "2d3b1fbb64e96bcb880ea373bee4676db84986feb6e6f8c4c14964807c001317"),
  (20, 200, "bd4ce02f47c48ccb088224ace8a7188366da31e3639994a1fb1f503601c42b67"),
  (24, 0, "5129bd5a8224b15de4b2a36505f392c21e37e9ffbfa3a229d20c46f0b0bf3938"),
  (24, 9, "c078ec0681ae35a4f4e53e425474d0b236dbc9a2ef94f04316e3ed343f370e2a"),
  (24, 50, "05bdbb71c5aff04aa9889c85e56b3252d8f335e2bb6441e3ce96e29cc478b5c3"),
  (24, 200, "7e84eedbefb78445e4b92b5a581d0f2fbcf7283103fc814ac6757d05a162f8b2"),
  (32, 0, "cdb708c9bfa0038fba5a6852bbadf0371841c2671f7099d522774b649e2b76b5"),
  (32, 9, "b8b7113ca0c88958f8ced4ab4a0317eb991697a8e12e61d37a7c1c3ffbed656c"),
  (32, 50, "599500521c6072a46642a8584848122da0fd505edc05b58f19df6685b8785d8e"),
  (32, 200, "7a50539e45ce1eb34422f27845e35168c8bcabf4b37c5c64c560a9d44d2ae2a9"),
  (64, 0, "0efe5d996e675745a5070d8bb99b04f6746651c3a5e576e8d208ef599ea07c8a"),
  (64, 9, "2685546ea9be0030a5228b7916ab8c43b4058abf795332b8688bd8a303640c9d"),
  (64, 50, "2bb74f06e144e3d005e80db06f249e0a6dff0ae0afb0f50d9bf4a1763566d4a1"),
  (64, 200, "d232dd37f1941d67ade5c2262346bfe9f1962506ad64ce786f4782d96defebe2"),
  (65, 0, "0dc2b3e7b71039add7054f550b7815587ce8097d308e7922c4cbdb90d8d9ab8e"),
  (65, 9, "e6fe26157f83986877fd67659c5d00d1980f42cc4610bbf73477ae1b21ed5402"),
  (65, 50, "b7bfb090e4bb5ca0fa577759b79b96fdffe081739971bbcc0da2ee585ea9340e"),
  (65, 200, "ded968ce3da7484c9efc09be99e613a14ca5c161dd93db054364dcfaf8b6d585"),
  (131, 0, "66382efb3e4e2275d30239770268cff75aa1d9dc6ac2ba77912d2cb51eece9fe"),
  (131, 9, "22294edf0980125a56995add842fffe78e74a0fc66fddfd27cafd448b179a06d"),
  (131, 50, "ace5f8657a3b02599a5d4a2330f587a480bfba2331ea1db9216329a7bb51ac11"),
  (131, 200, "2e2ea52836d230540424956442be701b2a3ebae941052195ad19e6dcf36080fb")]

def vectorData (length : Nat) : ByteArray :=
  ((List.range length).map fun i => UInt8.ofNat ((i * 7 + 3) % 256)).toByteArray

def vectorKey (length : Nat) : ByteArray :=
  ((List.range length).map fun i => UInt8.ofNat ((i * 13 + 1) % 256)).toByteArray

def testSha256 : IO Unit := do
  for (length, hex) in sha256Vectors do
    check (toHex (Sha256.hash (vectorData length)) == hex) s!"SHA-256 of {length} bytes"
  for (keyLength, length, hex) in hmacVectors do
    check (toHex (Hmac.sha256 (vectorKey keyLength) (vectorData length)) == hex)
      s!"HMAC-SHA256 with a {keyLength}-byte key over {length} bytes"
  -- RFC 4231 test case 2.
  check (toHex (Hmac.sha256 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8) ==
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843") "RFC 4231 case 2"

/-- A 40-byte response split into 16-byte fragments under one session key, sealed in
    each dialect: state-resume by the emulator's `_protect_v3_fragments`, the others
    as the Python `FragmentHMACVerifier` checks them. The verifier accepts all three. -/
def dialectVectors : List (String × String) := [
  ("state-resume", "72030031200e321eca8a29d4e737788060959a94d26632a19c5ab0ea2a5e6e13d63b9cb572030a11181f262d343b424950575e656c7203003120c87325f19a252abef1d116f544ae6a8a86ddc4c02f01b8e014b4109ee0adf6e5737a81888f969da4abb2b9c0c7ced5dc72030029208e145dac1e40106573e55d4d4aa5f65457f5891ba6637575692f8ef876fda855e3eaf1f8ff060d1472030000"),
  ("independent", "72030031200e321eca8a29d4e737788060959a94d26632a19c5ab0ea2a5e6e13d63b9cb572030a11181f262d343b424950575e656c72030031203b8655580e14316c5619e0fc190c36d3f6fc6843610c901768567cbca41daa25737a81888f969da4abb2b9c0c7ced5dc720300292025b061a9cc376479ce1c3db251f7dd473f5b5103cdee0cf8828fd688b15dcbcee3eaf1f8ff060d1472030000"),
  ("feed-forward", "72030031200e321eca8a29d4e737788060959a94d26632a19c5ab0ea2a5e6e13d63b9cb572030a11181f262d343b424950575e656c7203003120279f34b2ca8ae57f27d3bc3f23360af16728952637caba6e8759ae95aaf0faee737a81888f969da4abb2b9c0c7ced5dc7203002920f8d2c9ab9fffa45de31742ef2a91f564b1d614d1d8eca8ff00376a2a16ac0d26e3eaf1f8ff060d1472030000")]

def testHmacDialects : IO Unit := do
  let key := ((List.range 32).map fun i => UInt8.ofNat ((i * 5 + 11) % 256)).toByteArray
  let data := vectorData 40
  let pieces := splitData 16 data
  let sealed : List (String × ByteArray × (ByteArray → Bool)) := [
    ("state-resume", sealFragments (.stateResume key) pieces,
      fun m => match openFragments (.stateResume key) m with | .ok d => d == data | .error _ => false),
    ("independent", sealFragments (.independent (.hmacSha256 key)) pieces,
      fun m => match openFragments (.independent (.hmacSha256 key)) m with | .ok d => d == data | .error _ => false),
    ("feed-forward", sealFragments (.feedForward (.hmacSha256 key)) pieces,
      fun m => match openFragments (.feedForward (.hmacSha256 key)) m with | .ok d => d == data | .error _ => false)]
  for ((label, mine, opens), (label', hex)) in sealed.zip dialectVectors do
    check (label == label') "dialect order"
    check (toHex mine == hex) s!"{label}: sealed like the Python implementation"
    check (opens (hexBytes hex)) s!"{label}: Python's frames open"
    check (!opens (flipByte (hexBytes hex) 60)) s!"{label}: changed byte refused"
  -- The state-resume frames are not valid in another dialect.
  check (openFragments (.independent (.hmacSha256 key)) (hexBytes dialectVectors[0]!.2)).toBool.not
    "state-resume frames refused as independent"
  -- A single V3 frame with HMAC-SHA256.
  let message := hexBytes "31000004f2000000050000000134000000"
  check (openV3 (.hmacSha256 key) (sealV3 (.hmacSha256 key) message) |>.toBool) "HMAC-SHA256 V3 frame"

/-- The ISO data units of the s7commplus client's SessionKey session against its
    emulator (`fixtures/emulator-sessionkey-session.json`). -/
def emulatorKeyFrames : List (String × String) := [
  ("client-to-plc", "7201001231000005b30000000000000000300000000072010000"),
  ("plc-to-client", "7201000f32000005b30000000000000000000072010000"),
  ("client-to-plc", "720100b031000004ca0000000100000120360000011d00040000000000a1000000d3821f0000a3816900150a7337636f6d6d706c7573a38221001513313a3a3a362e303a3a7337636f6d6d706c7573a3822800150a7337636f6d6d706c7573a38229001500a3822a00150a7337636f6d6d706c7573a3822b000401a3822c001280c3c901a3822d001500a1000000d3817f0000a38169001515537562736372697074696f6e436f6e7461696e6572a2a20000000072010000"),
  ("plc-to-client", "7201008232000004ca0000000100000101a100000001000000a38231000401a3816900151330313a42443432364230393146303837333141a3822f100214000102030405060708090a0b0c0d0e0f10111213a3823200170000013a823b000401823f00151b313b36455337203231352d31414734302d30584230203b56342e3200a20000000072010000"),
  ("client-to-plc", "7202015831000005420000000200000001340000000102028e268232010017000007088e090004008e0a0002008e0b0017000007218e220005ded0cdb0c8fc90f31a8e23000482108e24000400008e0c0017000007218e220005cbe68592e2ccf08dad8e2300048482018e24000400008e0d0014008134000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200170000013a823b000401823f0015000000000004e88969001200000000896a001300896b0004000000000000000072020000"),
  ("plc-to-client", "7201000d3200000542000000020000000072010000"),
  ("client-to-plc", "72030056209d36c6f3524b8d30e69d56ec312ed3356a85a5f4809e54d4f6daf3f080c5bfaf31000004f200000003000000013400000001018243000205000004e88969001200000000896a001300896b0004000000030000000072030000"),
  ("plc-to-client", "72030029204bef12ab55f513a46ce43b67acfedeaa138b029f6b11199fc1e6f03dc48575e832000004b1000000"),
  ("plc-to-client", "7203002920daf460cdf0e619921f55c3dcf20e355c84e221d620c12192385698cc6aee91e00300008931000000"),
  ("plc-to-client", "7203002220bd87dfc96e19825e7d334e28cab2375b2fd5676f59a0d9a5fb69a36d77a2f1110072030000"),
  ("client-to-plc", "720300562045c55863d45b4f8e92c8a24b1df7ec81485ec44702d72cfeb014f2d3eff69f173100000586000000040000000134000000012004018e32000004e88969001200000000896a001300896b000400000001010000000072030000"),
  ("plc-to-client", "720300292088ed70b270a3bd625bae7017780e7347d2aa7175e15f2085ea1f86250c226e5f3200000586000000"),
  ("plc-to-client", "7203002920b1f1c881d236352e29fa6639373c1fe2c5926d529d5a60ff80e01f661a43d77e0400000010021400"),
  ("plc-to-client", "72030029206ba53c3e817584c453bd2c6113f2a28bfc03e1ba8e1c18cb18e35ce8d137c2ba0102030405060708"),
  ("plc-to-client", "7203002920d47e1043b3ad48866bff4035f6fefbb285ccb68973849a318c93ac75ee5db32c090a0b0c0d0e0f10"),
  ("plc-to-client", "72030025208c4e15464e89da80dc87abb37a161e18006675cc59fe8f6a80d7802658a96f0e1112130072030000"),
  ("client-to-plc", "7203005d20c537cae5a4dab27e6af6b419789210bb978fa6feb3baea76abcaa7d96757931d310000054c0000000500000001340000000001070088d0b88001049376030204000004e88969001200000000896a001300896b00040000020000000072030000"),
  ("plc-to-client", "7203002920a602838a7f2d8ab17a3244475508523d397792dd4296f4b994e38c7a76b0b25f320000054c000000"),
  ("plc-to-client", "72030029209d92bf3ba34a6b93c913ef95baba858382ee8adadb79eb443a87b3446c54ebbc0500000100140004"),
  ("plc-to-client", "720300282092c22c904f04be9784dee3a8e6cc49c14e180f706479d05c2ebfda302cd8441a0203040500000172030000"),
  ("client-to-plc", "7203006520c4f6ef1647dc648d9d2988870d9b1b7cb956df980cbcb66c3b445be1d4114dca31000005420000000600000001340000000001070088d0b880010493760300020100140002aabb00000004e88969001200000000896a001300896b00040000020000000072030000"),
  ("plc-to-client", "72030029201f9bc0e0a6ac1aa8d1152d26d38ac87b4828d7a1b934ed9ccc3935f6316e221b3200000542000000"),
  ("plc-to-client", "7203002720032d3101ef3ce0d85ab395cd96812b10bfa6f58078654cddabe7fb53782c3bf306000100000072030000"),
  ("client-to-plc", "7203005d20bb2280eb432b3ca51a0dbcfebf3e6832ff9837dc3619a24cd352b02e6f604fd8310000054c0000000700000001340000000001070088d0b88001049376030004000004e88969001200000000896a001300896b00040000030000000072030000"),
  ("plc-to-client", "7203002920a602838a7f2d8ab17a3244475508523d397792dd4296f4b994e38c7a76b0b25f320000054c000000"),
  ("plc-to-client", "7203002920861a0ff7120a4bd8240d34b435a7d04fe98502d18c7323d28452d940773a58c40700000100140004"),
  ("plc-to-client", "720300282082b49dcc69345cb1b58a64c56b58b716d117235d9c367e8e3eb32c6e4bec39ecaabb020300000272030000"),
  ("client-to-plc", "7201001231000004d40000000800000001340000000072010000"),
  ("plc-to-client", "7201000832000004d4000000")]

def emulatorFrame (index : Nat) : ByteArray := hexBytes emulatorKeyFrames[index]!.2

/-- The plaintext message of a V3 frame from a fixture, without checking its tag. -/
def v3Message (frame : ByteArray) : IO ByteArray :=
  match decodeFrame frame with
  | .ok (.v3, data) =>
    match decodeIntegrityEnvelope data with
    | .ok (_, message) => pure message
    | .error error => throw <| IO.userError s!"envelope: {repr error}"
  | _ => throw <| IO.userError "not a V3 frame"

def testSessionKeyWire : IO Unit := do
  let testKey := ((List.range 24).map UInt8.ofNat).toByteArray
  let some publicKey := publicKey? "01:BD426B091F08731A" | throw <| IO.userError "public key"
  check (publicKey.size == 40) "public key size"
  check (parseFingerprint "01:bd426b091f08731a" == some (.s71200, "BD426B091F08731A")) "fingerprint"
  -- A controller that advertises no key: the S7-1500 candidates, and the device test.
  check ((familyFingerprints .s71500).length == 13) "thirteen bundled S7-1500 keys"
  check ((familyFingerprints .s71500).contains "00:181B7B0847D11694") "the key TIA uses for FW V1.8"
  check ((familyFingerprints .s71500).all (·.startsWith "00:")) "only S7-1500 keys"
  -- The device strings of a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1215C FW V4.1.
  check (namesS71500 ("1;6ES7 512-1SK01-0AB0;V1.8".toUTF8)) "an S7-1500 device string"
  check (namesS71500 ("2;6AG1 511-1AK02-2AB0;V2.9".toUTF8)) "a SIPLUS S7-1500 device string"
  check (!namesS71500 ("1;6ES7 215-1AG40-0XB0 ;V4.1".toUTF8)) "an S7-1200 device string"
  check (!namesS71500 ("6ES7 51".toUTF8)) "a truncated order number"
  -- A CPU 1215C (6ES7 215-1HG40-0XB0) on FW V4.0 advertises no key: the S7-1200 candidates,
  -- key2 as the session key, and TIA Portal V21's end of the setup (capture of 2026-12-22,
  -- supplied by a user; s7commplus tests/test_s7_1200_v40_session_key.py).
  check ((familyFingerprints .s71200).contains "01:BD426B091F08731A") "the key TIA uses for FW V4.0"
  let some v40Frame := hexToBytes? (
    "720100b532000004ca0000000236000287518709a100000120821f0000a38169001500a3822b00048280808000a3822d0015104f4d53502e" ++
    "52454c2e363035382e3130a3822f1002140b44a835cbb2f75e26f8d6d4f7d85029e30c0a47a3823200170000013a823b00048300823c0004" ++
    "8300823d00048480c100823e00048480c100823f00151b313b36455337203231352d31484734302d30584230203b56342e30824000150632" ++
    "3b3130373382410003000300a20000000072010000")
    | throw <| IO.userError "V4.0 CreateObject hex"
  match decodeCreateObjectReply (v40Frame.extract 14 (v40Frame.size - 4)) with
  | .error error => throw <| IO.userError s!"V4.0 CreateObject: {repr error}"
  | .ok reply =>
    check (reply.fingerprint.isNone && reply.challenge.any (·.size == 20)) "a challenge and no key id"
    check (blobKeySigns reply && setupQualifierForm reply == .vlq) "the blob's key signs"
    check (!blobKeySigns { reply with fingerprint := some "01:BD426B091F08731A" }) "not when a key is advertised"
    let challenge := reply.challenge.getD ByteArray.empty
    let (blob, sessionKey) ← drawBlob .s71200 publicKey challenge none (blobKeySigns reply)
    let securityKey := SecurityKey.ofKeys .s71200 publicKey sessionKey blob
    check (leNat (blob.extract 16 24) == securityKey.symmetricKey.id.toNat) "the setup announces the blob key's id"
    let payload := setupSessionKeyPayload reply.sessionId securityKey.encode reply.serverSessionVersion
      (setupQualifierForm reply)
    let tiaEnd := (hexToBytes? "8241000300030000000004e88969001200000000896a001300896b0004000000000000").getD ByteArray.empty
    check (payload.extract (payload.size - tiaEnd.size) payload.size == tiaEnd) "TIA Portal's end of the setup"
  -- The real CPU 1214C setup: its SecurityKey decodes, and its public key id is ours.
  let realSetup ← fixtureMessage "SetupSession (client-to-plc)"
  let realPayload := realSetup.extract 14 realSetup.size
  match decodeSecurityKey { data := realPayload, offset := 4 + 1 + 1 + 2 + 2 + 1 } with
  | .error error => throw <| IO.userError s!"real SecurityKey: {repr error}"
  | .ok (key, after) =>
    check (key.publicKey == ⟨keyId publicKey, 0x110⟩) "real public key id and flags"
    check (key.symmetricKey.flags == 0x10101) "real symmetric key flags"
    check (key.blob.size == 180) "real blob size"
    check (realPayload.extract 11 after.offset == key.encode) "real SecurityKey re-encodes"
    let realCreate ← fixtureMessage "CreateObject (plc-to-client)"
    match decodeCreateObjectReply (realCreate.extract 10 realCreate.size) with
    | .ok reply =>
      check (setupSessionKeyPayload reply.sessionId key.encode reply.serverSessionVersion == realPayload)
        "real SessionKey setup payload"
    | .error error => throw <| IO.userError s!"real CreateObject: {repr error}"
  -- The real activation, protection-level read, read and write messages carry the
  -- IntegrityIds of the keyed counters.
  let realSession : Session := { phase := .ready, sessionId := 0x39b, sequence := 3 }
  let keyed := Keyed.install testKey .s71500
  let activation ← fixtureMessage "request function 0x04F2 (client-to-plc)"
  check (realSession.keyedMessage .activate 0 == activation) "real activation message"
  let protection ← fixtureMessage "request function 0x0586 (client-to-plc)"
  check ({ realSession with sequence := 4 }.keyedMessage (.getVarSubstreamed 1842) 1 == protection)
    "real protection-level message"
  -- The emulator session, frame by frame.
  match decodeCreateObjectReply ((emulatorFrame 3).extract 14 ((emulatorFrame 3).size - 4)) with
  | .error error => throw <| IO.userError s!"emulator CreateObject: {repr error}"
  | .ok reply =>
    let securityKey := SecurityKey.ofKeys .s71200 publicKey testKey (ByteArray.mk (Array.replicate 180 0))
    let created : Session := { phase := .created, sessionId := reply.sessionId, sequence := 2 }
    let some (setupFrame, _, _) := created.send (.setupSessionKey reply.serverSessionVersion securityKey.encode)
      | throw <| IO.userError "setup not sendable"
    check (setupFrame == emulatorFrame 4) "emulator SessionKey setup frame"
    let ready : Session := { phase := .ready, sessionId := reply.sessionId, sequence := 3 }
    let some (activationFrame, _, ready, keyed) := ready.sendKeyed keyed .activate
      | throw <| IO.userError "activation"
    check (activationFrame == emulatorFrame 6) "emulator activation frame"
    let afterPassword := keyed.skipAfterLegitimation .s71200 true
    check (afterPassword.counters.read == keyed.counters.read + 1 &&
        afterPassword.counters.write == keyed.counters.write)
      "after a password legitimation the S7-1200 skips only the read IntegrityId"
    let keyed := keyed.skipAfterLegitimation .s71200
    let some (protectionFrame, _, ready, keyed) := ready.sendKeyed keyed (.getVarSubstreamed 1842)
      | throw <| IO.userError "protection level"
    check (protectionFrame == emulatorFrame 10) "emulator protection-level frame"
    let read : ReadRequest := { addresses := [ItemAddress.db 1 2 4], form := .vlq, keyQualifier := 0 }
    let some (readFrame, _, ready, keyed) := ready.sendKeyed keyed (.read read)
      | throw <| IO.userError "read"
    check (readFrame == emulatorFrame 16) "emulator read frame"
    let write : WriteRequest :=
      { addresses := [ItemAddress.db 1 0 2], values := [.scalar (.blob 0 (bytes #[0xaa, 0xbb]))],
        form := .vlq, keyQualifier := 0 }
    let some (writeFrame, _, ready, keyed) := ready.sendKeyed keyed (.write write)
      | throw <| IO.userError "write"
    check (writeFrame == emulatorFrame 20) "emulator write frame"
    let some (readFrame2, _, _, keyed) := ready.sendKeyed keyed
        (.read { read with addresses := [ItemAddress.db 1 0 4] })
      | throw <| IO.userError "read 2"
    check (readFrame2 == emulatorFrame 23) "emulator second read frame"
    check (keyed.counters == { read := 4, write := 3 }) "counters after the session"
    -- Replies: the data units after each request reassemble and open under the key.
    for (first, last, function) in [(7, 9, errorFunction), (11, 15, FunctionCode.getVarSubstreamed),
        (17, 19, FunctionCode.getMultiVariables), (21, 22, FunctionCode.setMultiVariables),
        (24, 26, FunctionCode.getMultiVariables)] do
      let units := (List.range (last + 1 - first)).foldl (fun acc i => acc ++ emulatorFrame (first + i)) ByteArray.empty
      match keyed.openReply units with
      | .ok message =>
        match decodeResponseHeader { data := message } with
        | .ok (header, _) => check (header.function == function) s!"reply {first}: function"
        | .error _ => throw <| IO.userError s!"reply {first}: header"
      | .error error => throw <| IO.userError s!"reply {first}: {repr error}"
      check (keyed.openReply (flipByte units 40)).toBool.not s!"reply {first}: changed byte refused"

/-- s7commplus `fingerprint_challenge` of 20-byte challenges `(a·i + c) mod 256`: a, c, fingerprint. -/
def fingerprintVectors : List (Nat × Nat × String) := [
  (1, 0, "e2116ffb5d62d807"),
  (0, 0, "5843c81129fe37c7"),
  (0, 255, "e899de63dec873c3"),
  (7, 3, "122d636fd2f000b2"),
  (13, 1, "cb5103022ea35b7d"),
  (31, 200, "2a434083f66f94a0"),
  (97, 17, "f963152377763ce0"),
  (255, 128, "7c2ab9995a0a6efd")]

/-- s7commplus `derive_session_key(key2, challenge)` with key2 `(a·i + c) mod 256` (24 bytes) and challenge `(5i + 2) mod 256`. -/
def sessionKeyVectors : List (Nat × Nat × String) := [
  (1, 0, "3a3a42d2130ef21798e54315c102096703deeed881ce40f7"),
  (3, 7, "eba06813f8ca7c35af6910c3ac3b8578b60fc66f76ac0a25"),
  (11, 99, "2c3ad8249f064439cbd4484e137ccdf538fd3604a26612cf"),
  (0, 0, "6ca3931445434b274ba5030b5415fb140d3f6f3d510e6ec6")]

/-- The other KDFs on the inputs of `kdfInput`. -/
def challengeKeyVector : String := "9742fc36cfd0f91aa87619220c882964"
def seedKeyIvVector : String := "0664fd07b866e69a2b119f5e62b6c781db63dae7f720a0edf5f708af441eab7282347c5bc43bf9a8b1324f84308b2f6a"
def legitimationKeyVector : String := "1a15d5191f0eca23fe0d86a4387ba07d70064f2c841d5477"

/-- s7commplus `derive_key_id` of every bundled public key, as a little-endian number. -/
def publicKeyIdVectors : List (String × UInt64) := [
  ("00:0448ACCBD5A0BFD2", 308686565937299410),
  ("00:181B7B0847D11694", 1737117356776298132),
  ("00:1B580465BB0551B2", 1970329671950487986),
  ("00:2C1DD211E529278D", 3178927886294394765),
  ("00:580B8A122D42D1C0", 6344316310754873792),
  ("00:60CDAAA33E0B5D20", 6975419015964089632),
  ("00:65227E2580029B7F", 7287525846565428095),
  ("00:6BA412F7F1D965AA", 7756345314362615210),
  ("00:99E4632334CC7993", 11089097185353824659),
  ("00:ACD68E9BF9901F8B", 12454298620097732491),
  ("00:C4F47B876DA76D52", 14192104147341765970),
  ("00:D3F9CD55A57FE4EB", 15274465378936284395),
  ("00:E69E7A996524AFAC", 16617854474289196972),
  ("01:A95850575DF7B3DE", 12202591526529250270),
  ("01:AC9BE476CB324E65", 12437785994780102245),
  ("01:BD426B091F08731A", 13637580308550808346),
  ("03:09013727CCBFBF3C", 648860465396432700),
  ("03:4964E2F77A386F64", 5288601414975123300),
  ("03:5A9B6B015F48D284", 6528929738441413252),
  ("03:950840E428F7C7FA", 10738904660148996090),
  ("03:AE5147B429BBA96C", 12560899674832873836),
  ("03:B07654AC9CAA4ACA", 12715443698266688202),
  ("03:CE331E08538A26B9", 14858252616735532729),
  ("03:D61B355B59D711A9", 15427983614953329065),
  ("03:E90B455D3CC46013", 16792591902334803987)]


def seqBytes (count a c : Nat) : ByteArray :=
  ((List.range count).map fun i => UInt8.ofNat ((a * i + c) % 256)).toByteArray

def testKeyDerivation : IO Unit := do
  for (a, c, hex) in fingerprintVectors do
    check (toHex (fingerprintChallenge (seqBytes 20 a c)) == hex) s!"fingerprint of challenge {a}i+{c}"
  for (a, c, hex) in sessionKeyVectors do
    check (toHex (deriveSessionKey (seqBytes 24 a c) (seqBytes 20 5 2)) == hex) s!"session key from key2 {a}i+{c}"
  check (toHex (deriveChallengeEncryptionKey (seqBytes 24 3 1)) == challengeKeyVector) "challenge encryption key"
  check (toHex (deriveSeedEncryptionKeyAndIv (seqBytes 32 5 9) (seqBytes 64 7 4)) == seedKeyIvVector)
    "seed encryption key and IV"
  check (toHex (deriveLegitimationChallengeKey (seqBytes 24 11 6)) == legitimationKeyVector) "legitimation key"
  check (publicKeyIdVectors.length == 25) "every bundled key has a vector"
  for (fingerprint, id) in publicKeyIdVectors do
    let some key := publicKey? fingerprint | throw <| IO.userError s!"{fingerprint}: no key"
    check (keyId key == id) s!"{fingerprint}: key id"

/-- AES-128 (key, plaintext, ciphertext) from Python's `cryptography`; the first is FIPS-197 C.1. -/

def aesVectors : List (String × String × String) := [
  ("000102030405060708090a0b0c0d0e0f", "00112233445566778899aabbccddeeff", "69c4e0d86a7b0430d8cdb78070b4c55a"),
  ("030a11181f262d343b424950575e656c", "05121f2c394653606d7a8794a1aebbc8", "84d256b78088813c27392464829b7081"),
  ("ffffffffffffffffffffffffffffffff", "00000000000000000000000000000000", "a1f6258c877d5fcd8964484538bfc92c"),
  ("116cc7227dd8338ee9449ffa55b00b66", "c8e70625446382a1c0dffe1d3c5b7a99", "ba6c7c7c436137a2d8c27619a6f030a3")]

/-- s7commplus `present.encrypt(block, key)`. -/

def presentVectors : List (Nat × Nat × Nat) := [
  (0x0, 0x0, 0x9ba9d5bf4e8fd5d8),
  (0xffffffffffffffff, 0xffffffffffffffffffff, 0xd6414c64d22f19dc),
  (0x123456789abcdef, 0x1122334455667788aabb, 0x61e70af14a4979f6),
  (0xf5ea1e69cbdf8ef1, 0xa98de7c5164ad032538f, 0xb746c01e6d468034)]

/-- s7commplus `curve.x_multiply(scalar, x)`. -/

def curveVectors : List (Nat × Nat × Nat) := [
  (0x1, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e),
  (0x2, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e, 0x4f6183b684c872fb6b49509f4798a9bd7f7ce96e),
  (0x3039, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e, 0xb6114803b6330063ea41fbc472506fb301e671d8),
  (0x5445b417fbc8eac913fa812a7386eefb70636e49, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e, 0x3659aa1d84a552f930f766e035f791f6d3490d97),
  (0x5445b417fbc8eac913fa812a7386eefb70636e49, 0x7b86dbb90a930cbd8986174801f9a35c4af0e1e0, 0xa0fb5384f81f06a5e2a5527eae8029a87e70afdb),
  (0x0, 0x5, 0x0),
  (0x100000000000000000000f368cda5cdb2ebfc69c7, 0x7d2ed8e2846e58d74a7a613285471707a39d0c8e, 0x0)]

/-- s7commplus `checksum.multiply(a, b)`. -/

def checksumVectors : List (Nat × Nat × Nat) := [
  (0x0, 0x5, 0x0),
  (0x1, 0x1, 0x1),
  (0x80000000000000000000000000000000, 0x2, 0x100008005),
  (0x2e2b2825221f1c191613100d0a070401, 0x524d48433e39342f2a25201b16110c07, 0xc7deef78c9be7c60634076070ea4b35c),
  (0xffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffff, 0xaaaaaaaaaaaaaaaaffffffff40005552)]

def preSeedVector : Nat := 0xa05b7f83e3209ad631fc45e4318e66616fc46e04

def blobKeysVector : String × String × Nat := ("2a5aac14ae18fe52e2560222d0bed2ee", "2530fa6fc7c95677040956779b66398b", 0xa94ddd9af2f02e6fce3462b8735b2769)

/-- s7commplus `authenticate_real_plc` with recorded random draws: fingerprint, challenge,
    key1, key2, IV, blinding, ladder input, blob, session key. -/

def blobVectors : List (String × String × String × String × String × String × String × String × String) := [
  ("01:BD426B091F08731A", "000102030405060708090a0b0c0d0e0f10111213", "06080a0c0e10121416181a1c1e20222426282a2c2e303234", "030405060708090a0b0c0d0e0f101112131415161718191a", "090c0f1215181b1e2124272a2d303336", "0c1014181c2024282c3034383c4044484c505458", "0f14191e23282d32373c41464b50555a5f64696e",
    "addee1feb4000000010000000100000012d7a72762e5c78601010000000000001a73081f096b42bd1001000000000000c8eb6aff5fe8e4e23e1b8c0bba9f81b2c092330d99865208595b8f49f213d9e1c7c8b6d4b76c4c810c1014181c2024282c3034383c4044484c505458090c0f1215181b1e2124272a2d30333673d6f22a80df26037a6fcec89d908f04a9178112dc1d26091ba47e6171d2b8375346a220c7e201cdb9440c7f3fa044fc9b8c195bdc807943", "9b9bf35fae6d7a1645bcc144a1e599a91915913a2ccf1ca9"),
  ("00:0448ACCBD5A0BFD2", "052a4f7499bee3082d52779cc1e60b30557a9fc4", "7ea8d2fc26507aa4cef8224c76a0caf41e48729cc6f01a44", "7ba4cdf61f48719ac3ec153e6790b9e20b345d86afd8012a", "81acd7022d5883aed9042f5a85b0db06", "84b0dc0834608cb8e4103c6894c0ec1844709cc8", "87b4e10e3b6895c2ef1c4976a3d0fd2a5784b1de",
    "addee1feb400000001000000010000005246235b52f5b99b0100000000000000d2bfa0d5cbac480410000000000000009ff8ff0b6b6b92f2b6fc1b87026a28ad17f07e8bb17bcddfea11e9c6ed8b8b92f110bfec60e529e984b0dc0834608cb8e4103c6894c0ec1844709cc881acd7022d5883aed9042f5a85b0db0664389caf9c29e1c87cd63ab9f0199ab8de08312583f58db2ba0ec1b60f211b73d891c482c14401e325629e0573cb7354a61191e8cbda4b6f", "936525c66040017dee3884c690de72284a30124837268be9"),
  ("01:A95850575DF7B3DE", "09080706050403020100fffefdfcfbfaf9f8f7f6", "f6489aec3e90e23486d82a7cce2072c41668ba0c5eb00254", "f34495e63788d92a7bcc1d6ebf1061b20354a5f64798e93a", "f94c9ff24598eb3e91e4378add3083d6", "fc50a4f84ca0f4489cf04498ec4094e83c90e438", "ff54a9fe53a8fd52a7fc51a6fb50a5fa4fa4f94e",
    "addee1feb4000000010000000100000069eac649bbc5ab190101000000000000deb3f75d575058a9100100000000000051f06a19648c9a189d9db73f415f3fc2cf82815f2ea5c7a7e4ee4d764464e06557a6ae57abb47f9cfc50a4f84ca0f4489cf04498ec4094e83c90e438f94c9ff24598eb3e91e4378add3083d68e93fcedeb7ed26a4ba11e58beec979d216ee7f07117da567b2e8a0eb0c609ca5c8229ce74df4d667963f0dc9ee3ce7c7799b6ca53c278fb", "1f6c291e179a616fe96270d9d068d01c1df66b1d7029685e")]

def testBlob : IO Unit := do
  for (key, plaintext, ciphertext) in aesVectors do
    check (toHex (Aes.encryptBlock (hexBytes key) (hexBytes plaintext)) == ciphertext) s!"AES-128 under {key}"
    check (toHex (Aes.decryptBlock (hexBytes key) (hexBytes ciphertext)) == plaintext) s!"AES-128 inverse under {key}"
  for (block, key, expected) in presentVectors do
    check (Present.encrypt block key == expected) s!"PRESENT {block} under {key}"
  for (scalar, x, expected) in curveVectors do
    check (Curve.xMultiply scalar x == expected) s!"curve {scalar} times {x}"
  for (a, b, expected) in checksumVectors do
    check (Checksum.multiply a b == expected) s!"checksum {a} times {b}"
  check (Seed.preSeed (seqBytes 24 11 4) == preSeedVector) "pre-seed"
  let (challengeKey, checksumKey, hashKey) := Seed.deriveKeys preSeedVector
  check ((toHex challengeKey, toHex checksumKey, hashKey) == blobKeysVector) "blob keys"
  for (fingerprint, challenge, key1, key2, iv, blinding, prng2, blob, sessionKey) in blobVectors do
    let some (family, _) := parseFingerprint fingerprint | throw <| IO.userError s!"{fingerprint}"
    let some publicKey := publicKey? fingerprint | throw <| IO.userError s!"{fingerprint}: no key"
    match buildRealPlcBlob family publicKey (hexBytes challenge) (hexBytes key1) (hexBytes key2) (hexBytes iv)
        (hexBytes blinding) (hexBytes prng2) with
    | some (built, key) =>
      check (built.size == 180) s!"{fingerprint}: blob size"
      check (toHex built == blob) s!"{fingerprint}: blob"
      check (toHex key == sessionKey) s!"{fingerprint}: session key"
    | none => throw <| IO.userError s!"{fingerprint}: no blob"
  -- The real CPU 1214C blob: its header is ours except the key id of key2, which was not
  -- recorded; the IV follows the 48-byte header and the 60-byte seed.
  let realSetup ← fixtureMessage "SetupSession (client-to-plc)"
  let realPayload := realSetup.extract 14 realSetup.size
  match decodeSecurityKey { data := realPayload, offset := 11 } with
  | .ok (key, _) =>
    let some publicKey := publicKey? "01:BD426B091F08731A" | throw <| IO.userError "public key"
    let ours := blobMetadata .s71200 publicKey (ByteArray.mk (Array.replicate 24 0))
    check (key.blob.size == 180) "real blob size"
    check (key.blob.extract 0 16 == ours.extract 0 16) "real blob magic, length and constants"
    check (key.blob.extract 24 48 == ours.extract 24 48) "real blob flags and public key id"
  | .error error => throw <| IO.userError s!"real SecurityKey: {repr error}"

/-- The s7commplus client's SessionKey session with the password `secret` against the
    emulator (`integration/sessionkey_emulator.py`, whole replies), with key2 given and
    every other random draw recorded: InitSSL, CreateObject, setup, activation, the
    legitimation challenge and answer, the protection level, a read, DeleteObject. -/
def legitimationFrames : List String := [
  "7201001231000005b30000000000000000300000000072010000",
  "7201000f32000005b30000000000000000000072010000",
  "720100b031000004ca0000000100000120360000011d00040000000000a1000000d3821f0000a3816900150a7337636f6d6d706c7573a38221001513313a3a3a362e303a3a7337636f6d6d706c7573a3822800150a7337636f6d6d706c7573a38229001500a3822a00150a7337636f6d6d706c7573a3822b000401a3822c001280c3c901a3822d001500a1000000d3817f0000a38169001515537562736372697074696f6e436f6e7461696e6572a2a20000000072010000",
  "7201008232000004ca0000000100000101a100000001000000a38231000401a3816900151330313a42443432364230393146303837333141a3822f100214000102030405060708090a0b0c0d0e0f10111213a3823200170000013a823b000401823f00151b313b36455337203231352d31414734302d30584230203b56342e3200a20000000072010000",
  "7202015831000005420000000200000001340000000102028e268232010017000007088e090004008e0a0002008e0b0017000007218e220005ded0cdb0c8fc90f31a8e23000482108e24000400008e0c0017000007218e220005f0baaebcac9db791ab8e2300048482018e24000400008e0d0014008134addee1feb40000000100000001000000134b030d49a98ea401010000000000001a73081f096b42bd10010000000000003ebac4c6d3d7e1b043a3629f40772a78f190acb4873f70e964a89bc82a284626808f8938a25cb8b415181b1e2124272a2d303336393c3f4245484b4e0e10121416181a1c1e20222426282a2cb4b8823be823a4a5322d132ffbc2f1174b12ff803ee5fdadc656e20f0db4fccd5a9a2cfcac6f95d9a6a9115414e2098c5c41e1fa3c2b4fe9000200170000013a823b000401823f0015000000000004e88969001200000000896a001300896b0004000000000000000072020000",
  "7201000d3200000542000000020000000072010000",
  "720300562041517a17cda67f888fa16e86ffdcac7c090763c7c9bb6d1a7c7f69a2f1bb69f231000004f200000003000000013400000001018243000205000004e88969001200000000896a001300896b0004000000030000000072030000",
  "7203003220badd795174cd44c78777ed1b19e25b1aa5a32514af9c4788d6acc87d0b12d13732000004b100000003000089310000000072030000",
  "72030056203cd907324a6e96d686b4389602535b081facf121685aa488e5c3e1ea65b54521310000058600000004000000013400000001200401822f000004e88969001200000000896a001300896b000400000004010000000072030000",
  "72030045200286b44a40e9a0feb35df297e3bf66c850c4321811c6744050c885982fdcf884320000058600000004000000100214000102030405060708090a0b0c0d0e0f101112130072030000",
  "7203015420af7974cdf56119db3af42b82a7f4a88669d8a50c27a9794c24598f0376de261f310000057c000000050000000134000000012004018e36000004e88969001200000000896a001300896b000400000005010014008178efbeadde7c00000001000000020000000000000000040000000000001a73081f096b42bd10010000000000007d2d430bcb1fdbcc01000000000000003c000000f92f94c5af2ce2a460914744e0a90696adb6b03a5ec3028ebdb7a59c552f56f241dc2a53512a60c32a30363c42484e545a60666c72787e848a90969cefbeadde000000004000000023282d32373c41464b50555a5f64696e0b7f8c75064bfb40bedbb1177f585332c42a0efe850db4315dc2eba71c12ad8ed34b5c6ec49d9a0b1b52024f6904d02fefbeadde0100000018000000c8718f26fc18bda93762d5890ca0dd1761210e992e4ff8b6efbeadde0200000000000000050100000072030000",
  "7203003120750bfe2e797136f558c58fd70804f9ee7196b275558259a82b05099e384ef83c320000057c000000050000010000000072030000",
  "7203005620b78eaa240044b24c1185f3edff15143773fda9c0a82a503b5499f2a1875c559d3100000586000000060000000134000000012004018e32000004e88969001200000000896a001300896b000400000001020000000072030000",
  "7203004520f246d35bcea7ffec80a919dc81841903e6aaf525b32f98f4faae3de26d5af2f1320000058600000006000000100214000102030405060708090a0b0c0d0e0f101112130172030000",
  "7203005d206ae32a24acfcec05e7e7aa0f6df8d76ebd78f71fba1e1650a665a3da95ab4a7c310000054c0000000700000001340000000001070088d0b88001049376030004000004e88969001200000000896a001300896b00040000030000000072030000",
  "720300382029694c8b3a5eac533c16b9878fb3fff1db075b4fecaae8a8cb43ad21e44ea6ca320000054c00000007000001001400040001020300000272030000",
  "7201001231000004d40000000800000001340000000072010000",
  "7201000f32000004d40000000800000000000072010000"]

/-- The random draws of that session, in order: key1, IV, blinding and ladder input for
    the setup blob, then IV, blinding and ladder input for the legitimation answer. -/
def legitimationDraws : List String := ["0708090a0b0c0d0e0f101112131415161718191a1b1c1d1e", "0e10121416181a1c1e20222426282a2c", "15181b1e2124272a2d303336393c3f4245484b4e", "1c2024282c3034383c4044484c5054585c606468", "23282d32373c41464b50555a5f64696e", "2a30363c42484e545a60666c72787e848a90969c", "31383f464d545b626970777e858c939aa1a8afb6"]

/-- `hashlib.sha1` of the bytes `(7i + 3) mod 256`, 1000 of them. -/
def sha1Vector : String := "4231a8a50a10fa9758db8ec71fdef855b751048a"

/-- The challenge value of a GetVarSubstreamed reply, with and without the zero marker.
    A BLOB's flags byte is itself 00, so the header is checked before a marker is
    skipped, as in s7commplus `_response_pvalue_offset`. -/
def testChallengeMarker : IO Unit := do
  let challenge := hexBytes "0102030405060708090a0b0c0d0e0f1011121314"
  let decode (hex : String) := (decodeLegitimationChallenge (hexBytes hex)).toOption
  -- return value 0, marker, BLOB (flags 00, datatype 14, root 00, length 20)
  check (decode ("0000" ++ "0014" ++ "00" ++ "14" ++ toHex challenge) == some challenge)
    "BLOB challenge after a zero marker"
  -- the same BLOB without the marker: refused before, the flags byte was taken as the marker
  check (decode ("00" ++ "0014" ++ "00" ++ "14" ++ toHex challenge) == some challenge)
    "BLOB challenge without a zero marker"
  -- a BLOB whose root id is 02: misread as a USINT array before
  check (decode ("00" ++ "0014" ++ "02" ++ "14" ++ toHex challenge) == some challenge)
    "BLOB challenge with root id 2 and no marker"
  -- USINT arrays, with and without the marker
  check (decode ("0000" ++ "1002" ++ "14" ++ toHex challenge) == some challenge)
    "USINT array challenge after a zero marker"
  check (decode ("00" ++ "1002" ++ "14" ++ toHex challenge) == some challenge)
    "USINT array challenge without a zero marker"
  -- refused: a non-zero return value, an unsupported value, a short payload
  check (decode ("01" ++ "0014" ++ "00" ++ "14" ++ toHex challenge) == none) "non-zero return value"
  check (decode ("00" ++ "0004" ++ "14") == none) "a UDINT is not a challenge"
  check (decode "00" == none) "no value"
  check (decode "0000" == none) "a marker and no value"

/-- Where keyed replies carry their IntegrityId, per peer (`responseIntegrity`), and
    `decodeWithIntegrity` on the emulator's probed replies and a CPU 1214C's layout. -/
def testResponseIntegrity : IO Unit := do
  -- the table
  check (responseIntegrity .controller .s71200 FunctionCode.setMultiVariables == .afterBody)
    "an S7-1200's write reply carries its IntegrityId after the body"
  check (responseIntegrity .emulator .s71200 FunctionCode.setMultiVariables == .trailing 4)
    "the emulator's family-01 write reply: IntegrityId after the body, four zero bytes (s7commplus#286)"
  check (responseIntegrity .controller .s71200 FunctionCode.getMultiVariables == .trailing 4)
    "a CPU 1214C's read reply: IntegrityId, then four fill bytes"
  check (responseIntegrity .emulator .s71200 FunctionCode.getMultiVariables == .trailing 0)
    "the emulator's read reply: IntegrityId, no fill"
  check (responseIntegrity .controller .s71500 FunctionCode.setMultiVariables == .afterBody)
    "an S7-1500's write reply carries its IntegrityId after the body (s7commplus#248)"
  check (responseIntegrity .controller .s71500 FunctionCode.setVariable == .afterBody)
    "an S7-1500's SetVariable reply carries its IntegrityId after the body"
  check (responseIntegrity .controller .s71500 FunctionCode.getVarSubstreamed == .afterBody)
    "an S7-1500's GetVarSubstreamed reply carries its IntegrityId after the body"
  check (responseIntegrity .controller .s71200 FunctionCode.setVariable == .afterBody)
    "an S7-1200's SetVariable reply carries its IntegrityId after the body"
  check (responseIntegrity .controller .s71200 FunctionCode.getVarSubstreamed == .afterBody)
    "an S7-1200's GetVarSubstreamed reply carries its IntegrityId after the body"
  check (responseIntegrity .emulator .s71200 FunctionCode.setVariable == .afterBody)
    "the emulator's family-01 SetVariable reply reads its return value first"
  check (responseIntegrity .emulator .s71500 FunctionCode.setMultiVariables == .afterBody)
    "the emulator's family-00 write reply reads its return value first (s7commplus#292)"
  check (responseIntegrity .emulator .s71200 FunctionCode.getVarSubstreamed == .afterBody)
    "the emulator's family-01 GetVarSubstreamed reply reads its return value first (s7commplus#293)"
  check (responseIntegrity .emulator .s71200 FunctionCode.createObject == .afterBody)
    "the emulator's family-01 subscription CreateObject reply reads its return value first (s7commplus#294)"
  check (responseIntegrity .emulator .s71500 FunctionCode.createObject == .afterBody)
    "the emulator's family-00 subscription CreateObject reply reads its return value first (s7commplus#294)"
  for function in [FunctionCode.getMultiVariables, FunctionCode.setMultiVariables,
      FunctionCode.setVariable, FunctionCode.getVarSubstreamed, FunctionCode.createObject] do
    check (responseIntegrity .emulator .s71500 function == responseIntegrity .controller .s71500 function)
      s!"the emulator's family-00 row for function {function} is an S7-1500's"
  for function in [FunctionCode.setVariable, FunctionCode.getVarSubstreamed, FunctionCode.createObject] do
    check (responseIntegrity .emulator .s71200 function == responseIntegrity .controller .s71200 function)
      s!"the emulator's family-01 row for function {function} is an S7-1200's"
  check (responseIntegrity .emulator .s71500 FunctionCode.deleteObject == .leading)
    "the emulator's family-00 DeleteObject reply still leads with its IntegrityId"
  check (responseIntegrity .controller .plcsim FunctionCode.setMultiVariables == .afterBody)
    "PLCSIM's replies carry their IntegrityId after the body"
  check (responseIntegrity .controller .s71500 FunctionCode.getMultiVariables == .trailing 4)
    "an S7-1500's read reply: IntegrityId, then four fill bytes"
  check (responseIntegrity .controller .plcsim FunctionCode.getMultiVariables == .afterBody)
    "PLCSIM's read reply keeps the unchecked layout"
  let readBody := "000100140002aabb0000"
  let readOk (integrity : ResponseIntegrity) (hex : String) : Bool :=
    match decodeWithIntegrity integrity decodeReadReply (hexBytes hex) with
    | .ok reply => reply.values.length == 1 && reply.errors.isEmpty
    | .error _ => false
  -- the emulator's read reply, probed 2026-11-11
  check (readOk (.trailing 0) (readBody ++ "02")) "the emulator's read reply"
  check (!readOk (.trailing 4) (readBody ++ "02")) "the emulator's read reply has no fill"
  -- a CPU 1214C's read reply: the id and four fill bytes
  check (readOk (.trailing 4) (readBody ++ "02" ++ "00000000")) "a CPU 1214C read reply"
  check (!readOk (.trailing 4) (readBody ++ "02" ++ "00000001")) "the fill must be zero"
  check (!readOk (.trailing 0) (readBody ++ "02" ++ "00000000")) "nothing may follow the id"
  -- the emulator's family-01 write reply: return value, error-list end, id, and since
  -- s7commplus#286 four zero bytes (s7commplus 0.9.0 sent none)
  let writeOk (integrity : ResponseIntegrity) (hex : String) : Bool :=
    match decodeWithIntegrity integrity decodeWriteReply (hexBytes hex) with
    | .ok reply => reply.returnValue == 0 && reply.errors.isEmpty
    | .error _ => false
  check (writeOk (responseIntegrity .emulator .s71200 FunctionCode.setMultiVariables) "00000200000000")
    "the emulator's family-01 write reply"
  check (!writeOk (responseIntegrity .emulator .s71200 FunctionCode.setMultiVariables) "000002")
    "the emulator's family-01 write reply without its fill is refused"
  check (!writeOk .leading "00000200000000") "the emulator's family-01 write reply does not lead with its id"
  -- the emulator's family-00 replies (s7commplus#292): an S7-1500's layout
  check (writeOk (responseIntegrity .emulator .s71500 FunctionCode.setMultiVariables) "00000700000000")
    "the emulator's family-00 write reply decodes as accepted"
  check (readOk (responseIntegrity .emulator .s71500 FunctionCode.getMultiVariables) (readBody ++ "08" ++ "00000000"))
    "the emulator's family-00 read reply decodes"
  check (!readOk (responseIntegrity .emulator .s71500 FunctionCode.getMultiVariables) (readBody ++ "08"))
    "the emulator's family-00 read reply must have its fill"
  -- Read replies captured on 2026-12-06 (payload after the response header). A CPU
  -- 1511-1 PN FW V2.9.9 reading 4 bytes of a standard DB: one BLOB value, the id 05,
  -- four fill bytes.
  let s71500Read := responseIntegrity .controller .s71500 FunctionCode.getMultiVariables
  check (readOk s71500Read ("000100140004020000000000" ++ "05" ++ "00000000"))
    "a CPU 1511-1 PN read reply"
  check (!readOk s71500Read ("000100140004020000000000" ++ "05"))
    "an S7-1500 read reply without its fill is refused"
  -- The same CPU refusing an absolute read of an optimized DB: a non-zero return value,
  -- no values, an error for item 1, then the id and four fill bytes. A CPU 1211C FW
  -- V4.5.2 and a CPU 1512SP F-1 PN FW V1.8.4 answer the same way.
  let refused := "9089f0808082b48013" ++ "00" ++ "01c181d1d0808ba3ffc3" ++ "00" ++ "05" ++ "00000000"
  check (match decodeWithIntegrity s71500Read decodeReadReply (hexBytes refused) with
    | .ok reply => reply.returnValue != 0 && reply.values.isEmpty && reply.errors.length == 1
    | .error _ => false) "a refused S7-1500 read reply decodes, with its item error"
  let s71200Read := responseIntegrity .controller .s71200 FunctionCode.getMultiVariables
  check (match decodeWithIntegrity s71200Read decodeReadReply (hexBytes refused) with
    | .ok reply => reply.errors.map (·.1) == [1]
    | .error _ => false) "a refused CPU 1211C read reply has the same layout"
  let writeOk (integrity : ResponseIntegrity) (hex : String) : Bool :=
    match decodeWithIntegrity integrity decodeWriteReply (hexBytes hex) with
    | .ok reply => reply.returnValue == 0 && reply.errors.isEmpty
    | .error _ => false
  -- the emulator's write reply, probed 2026-11-11: IntegrityId 02 first
  check (writeOk .leading "02000000") "the emulator's write reply"
  -- an S7-1200's write reply: the return value first, the id after the body
  check (writeOk .afterBody "000005") "a CPU 1214C write reply"
  check (!writeOk .leading "000005") "stripping a leading id misreads it"
  -- Renewal replies captured on 2026-12-06 (SetVariable, response header then payload):
  -- the return value, the id (the request's id plus the sequence number), four fill bytes.
  let setVar (payload : String) := hexBytes ("32000004f20000000400" ++ payload)
  let renewal (family : KeyFamily) := responseIntegrity .controller family FunctionCode.setVariable
  check (setVariableAcceptedFor (renewal .s71200) (setVar "000500000000")) "a CPU 1211C renewal reply"
  check (setVariableAcceptedFor (renewal .s71500) (setVar "000800000000"))
    "a CPU 1512SP F-1 PN FW V1.8.4 renewal reply"
  -- A short error code with the 16-bit sign set, then the id: read as a leading id it
  -- would look like success, read return value first it is refused.
  check (setVariableAcceptedFor .leading (setVar "8282040500000000")) "the leading reading misreads an error"
  check (!setVariableAcceptedFor (renewal .s71200) (setVar "8282040500000000"))
    "an S7-1200 renewal error is refused"
  -- GetVarSubstreamed of the protection level (CPU 1211C, level 3): return value, a USInt,
  -- then the id and four fill bytes.
  check (match decodeReturnValue (hexBytes "00000004030300000000") with | .ok 0 => true | _ => false)
    "a protection-level reply starts with its return value"

/-- The value of a controller's reply IntegrityId: the request's id plus its sequence
    number (`replyIntegrityId`), on the CPU 1214C fixture and on replies of Lean keyed
    sessions captured on 2026-12-06 (s7-testlab `lean-h3`), and a wrong id refused. -/
def testReplyIntegrityIds : IO Unit := do
  let read : Request := .read { addresses := [ItemAddress.db 1 0 1], form := .vlq, keyQualifier := 0 }
  let write : Request := .write
    { addresses := [ItemAddress.db 1 0 1], values := [.scalar (.blob 0 (bytes #[42]))], form := .vlq,
      keyQualifier := 0 }
  let accepts (request : Request) (expected : UInt32) (payload : ByteArray) : Bool :=
    (checkReplyIntegrityId request.function expected payload).toBool
  -- The CPU 1214C FW V4.2 fixture (s7commplus, key family 01): the activation at
  -- sequence 3 (key qualifier 3), the protection-level read with read id 1 at sequence 4,
  -- and the DB read with read id 2 at sequence 5.
  for (label, request, requestId, sequence, expected) in
      [("response function 0x04F2 (plc-to-client)", Request.activate, (0 : UInt32), (3 : UInt16), (6 : UInt32)),
       ("response function 0x0586 (plc-to-client)", .getVarSubstreamed 1842, 1, 4, 5),
       ("response function 0x054C (plc-to-client)", read, 2, 5, 7)] do
    let message ← fixtureMessage label
    let payload := message.extract 10 message.size
    check (replyIntegrityId .s71200 request requestId sequence == some expected) s!"{label}: rule gives {expected}"
    check (accepts request expected payload) s!"{label}: carries IntegrityId {expected}"
    check (!accepts request (expected + 1) payload) s!"{label}: a wrong IntegrityId is refused"
    check (!accepts request requestId payload) s!"{label}: the request's own id is refused"
  -- Lean keyed sessions of 2026-12-06: (label, family, request, request id, sequence, reply payload).
  let captured : List (String × KeyFamily × Request × UInt32 × UInt16 × String) := [
    ("CPU 1211C read", .s71200, read, 2, 3, "0001001400040200000000000500000000"),
    ("CPU 1211C challenge read", .s71200, .getVarSubstreamedV1 303, 0, 2,
      "00001002142624ca79f831c10315161da129e382509eaafbaa0300000000"),
    ("CPU 1211C legitimation", .s71200, .legitimate (bytes #[0]), 0, 3, "9381b08080998c80210300000000"),
    ("CPU 1211C EXPLORE", .s71200, .explore 3 [], 2, 3, "000000000105a10000000393583000a38169"),
    ("CPU 1512SP F-1 PN FW V1.8.4 activation", .s71500, .activate, 0, 2, "d08bb1808083e7ffe00400000000"),
    ("CPU 1512SP F-1 PN FW V1.8.4 write", .s71500, write, 3, 4, "00000700000000"),
    ("CPU 1512SP F-1 PN FW V1.8.4 renewal", .s71500, .renewSessionKey (bytes #[0]), 3, 5, "000800000000"),
    ("CPU 1512SP F-1 PN FW V1.8.4 read", .s71500, read, 2, 6, "0001801400040200000000000800000000"),
    ("CPU 1511-1 PN FW V2.9.9 read", .s71500, read, 1, 4, "0001001400040200000000000500000000")]
  for (label, family, request, requestId, sequence, hex) in captured do
    match replyIntegrityId family request requestId sequence with
    | none => throw <| IO.userError s!"{label}: no rule"
    | some expected =>
      check (accepts request expected (hexBytes hex)) s!"{label}: carries IntegrityId {expected}"
      check (!accepts request (expected + 1) (hexBytes hex)) s!"{label}: a wrong IntegrityId is refused"
  -- Two-byte ids, and the arithmetic modulo 2³².
  check (replyIntegrityId .s71500 read 63 66 == some 129) "id 63 at sequence 66 gives 129"
  check (accepts read 129 (hexBytes "000100080000810100000000")) "a two-byte reply id (81 01)"
  check (!accepts read 130 (hexBytes "000100080000810100000000")) "a two-byte id one off is refused"
  -- The check reads the id backwards from the fill, in its shortest form, so it cannot
  -- tell a body ending in 81 followed by id 01 from id 129 (`checkReplyIntegrityId_ends`).
  check (accepts read 1 (hexBytes "000100080000810100000000")) "the shortest form of 1 also ends it"
  check (replyIntegrityId .s71200 read 0xffffffff 2 == some 1) "the sum wraps modulo 2³²"
  -- Not covered: PLCSIM, an S7-1500's legitimation and S7-1200-layout read, TLS writes.
  check (replyIntegrityId .plcsim read 1 4 == none) "PLCSIM replies are not checked"
  check (replyIntegrityId .s71500 (.legitimate (bytes #[0])) 0 3 == none) "an S7-1500 legitimation reply is not checked"
  check (replyIntegrityId .s71500 (.getVarSubstreamedV1 303) 0 2 == none) "only an S7-1200 gets the V1 challenge read"
  check (tlsReplyIntegrityId read 1 4 == some 5) "a TLS read reply (CPU 1511-1 PN FW V2.9.9: 05)"
  check (tlsReplyIntegrityId write 0 6 == none) "a TLS write reply is not checked"
  -- EXPLORE: the id after the return value and the ExploreId, also in a refusal (TIA Portal
  -- and a CPU 1512SP F-1 PN FW V1.8.4: request id 23 at sequence 28).
  check (!accepts (.explore 3 []) 6 (hexBytes "000000000105a1")) "a wrong EXPLORE IntegrityId is refused"
  let refusal := hexBytes "c08895b080e6dffff4000000003300000000"
  check (replyIntegrityId .s71500 (.explore 3 []) 23 28 == some 51) "the refused EXPLORE's id"
  check (accepts (.explore 3 []) 51 refusal) "an EXPLORE refusal carries its IntegrityId"
  check (!accepts (.explore 3 []) 50 refusal) "and a wrong one is refused"
  check (!accepts (.explore 3 []) 5 (hexBytes "8104")) "an EXPLORE reply cut before its id is refused"
  -- A generic error reply is not checked.
  let errorReply : ResponseHeader := { opcode := 0x32, function := errorFunction, sequence := 3, transportFlags := 0x34 }
  check (checkReplyTo read (some 5) errorReply (hexBytes "8104")).toBool "a generic error reply is not checked"
  -- Opening a keyed reply: the HMAC, then the id.
  let keyed := Keyed.install (seqBytes 24 3 1) .s71200
  let reply := sealV3 keyed.mac (hexBytes "320000054c0000000334" ++ hexBytes "0001001400040200000000000500000000")
  check (keyed.openReplyTo read (some 5) reply).toBool "a keyed read reply with IntegrityId 5 opens"
  match keyed.openReplyTo read (some 4) reply with
  | .ok _ => throw <| IO.userError "a keyed reply with the wrong IntegrityId was accepted"
  | .error message =>
    check (message.startsWith "reply does not end with IntegrityId 4") s!"a clear error: {message}"
  check (keyed.openReplyTo read none reply).toBool "with nothing expected the id is not read"
  check (keyed.openReplyTo read (some 5) (flipByte reply 40)).toBool.not "a changed byte is refused first"
  -- The s7commplus emulator (gijzelaerr/s7commplus-python#288) sends the same
  -- values in its own places (`emulatorReplyIdFill`): family-01 replies of its keyed run.
  let emulatorAccepts (function : UInt16) (expected : UInt32) (hex : String) : Bool :=
    (checkPeerReplyIntegrityId .emulator .s71200 function expected (hexBytes hex)).toBool
  for (label, function, expected, hex) in [
      ("read, the id last", FunctionCode.getMultiVariables, (5 : UInt32), "000100140004000102030005"),
      ("challenge read, the id last", FunctionCode.getVarSubstreamed, 3, "0000100014000102030303"),
      ("legitimation, the id and four zero bytes", FunctionCode.setVarSubstreamed, 3, "000300000000"),
      ("write, the id and four zero bytes", FunctionCode.setMultiVariables, 8, "00000800000000"),
      ("SetVariable, the id and four zero bytes", FunctionCode.setVariable, 7, "000700000000"),
      ("EXPLORE, the id last", FunctionCode.explore, 6, "00a1000006"),
      ("DeleteObject, the id first", FunctionCode.deleteObject, 9, "0900000000"),
      ("subscription CreateObject, the id and four zero bytes", FunctionCode.createObject, 10,
        "000187808080010a00000000")] do
    check (emulatorAccepts function expected hex) s!"emulator {label}: carries IntegrityId {expected}"
    check (!emulatorAccepts function (expected + 1) hex) s!"emulator {label}: a wrong IntegrityId is refused"
  check (emulatorAccepts FunctionCode.getMultiVariables 129 "00018101")
    "an emulator reply with a two-byte id (81 01)"
  -- With a key of family 00 (s7commplus#292) the emulator ends these replies with the id
  -- and four zero bytes, as a CPU 1512SP F-1 PN FW V1.8.4 does; the bytes are the
  -- emulator's (s7commplus tests/test_emulator_reply_integrity_id.py), the ids that
  -- CPU's captured pairs. A controller-profile check accepts them too.
  for (label, function, expected, hex) in [
      ("read", FunctionCode.getMultiVariables, (8 : UInt32), "0001001400040203040500000800000000"),
      ("write", FunctionCode.setMultiVariables, 7, "00000700000000"),
      ("write, a two-byte id", FunctionCode.setMultiVariables, 129, "0000810100000000"),
      ("session activation", FunctionCode.setVariable, 4, "000400000000"),
      ("GetVarSubstreamed", FunctionCode.getVarSubstreamed, 5, "00001002000500000000")] do
    for peer in [PeerProfile.emulator, PeerProfile.controller] do
      check (checkPeerReplyIntegrityId peer .s71500 function expected (hexBytes hex)).toBool
        s!"emulator family-00 {label}: carries IntegrityId {expected} ({repr peer})"
      check (!(checkPeerReplyIntegrityId peer .s71500 function (expected + 1) (hexBytes hex)).toBool)
        s!"emulator family-00 {label}: a wrong IntegrityId is refused ({repr peer})"
  -- and a subscription CreateObject reply the same way (s7commplus#294): return value,
  -- one object id (0x70000001), the id, four zero bytes
  check (checkPeerReplyIntegrityId .emulator .s71500 FunctionCode.createObject 10
      (hexBytes "000187808080010a00000000")).toBool
    "emulator family-00 subscription CreateObject: carries IntegrityId 10"
  check (!(checkPeerReplyIntegrityId .emulator .s71500 FunctionCode.createObject 11
      (hexBytes "000187808080010a00000000")).toBool)
    "emulator family-00 subscription CreateObject: a wrong IntegrityId is refused"
  check (!(checkPeerReplyIntegrityId .emulator .s71500 FunctionCode.setMultiVariables 7 (hexBytes "07000000")).toBool)
    "the emulator's earlier family-00 write reply, led by its id, is refused"
  check (!(checkPeerReplyIntegrityId .emulator .s71500 FunctionCode.getMultiVariables 8
      (hexBytes "00010014000402030405000008")).toBool)
    "the emulator's earlier family-00 read reply, without its fill, is refused"
  let emulatorRead := sealV3 keyed.mac (hexBytes "320000054c0000000334" ++ hexBytes "000100140004000102030005")
  check (keyed.openReplyTo read (some 5) emulatorRead .emulator .s71200).toBool
    "an emulator read reply opens with IntegrityId 5"
  check (keyed.openReplyTo read (some 4) emulatorRead .emulator .s71200).toBool.not
    "and is refused with IntegrityId 4"
  check (keyed.openReplyTo read (some 5) emulatorRead).toBool.not
    "a controller profile refuses the emulator's read layout"

/-- The expected reply ids along the request sequences of the Lean keyed sessions captured
    on 2026-12-06 (s7-testlab `lean-h3`), with the counters as `Client.openSessionKey` and
    `Client.renewSessionKey` move them: each must equal the captured reply id. -/
def testReplyIntegrityIdSessions : IO Unit := do
  let read : Request := .read { addresses := [ItemAddress.db 91 0 4], form := .vlq, keyQualifier := 0 }
  let write : Request := .write
    { addresses := [ItemAddress.db 91 0 1], values := [.scalar (.blob 0 (bytes #[0]))], form := .vlq,
      keyQualifier := 0 }
  -- After CreateObject (sequence 0) and the SessionKey setup (sequence 1).
  let start : Session := { phase := .ready, sessionId := 0x70400000, sequence := 2 }
  let keyed := Keyed.install (seqBytes 24 3 1) .s71200
  let run (family : KeyFamily) (label : String) (session : Session) (keyed : Keyed)
      (steps : List (Request × UInt32)) : IO (Session × Keyed) := do
    let mut state := (session, keyed)
    for (request, captured) in steps do
      let (session, keyed) := state
      let some (_, header, next, keyed') := session.sendKeyed keyed request
        | throw <| IO.userError s!"{label}: request not allowed"
      let expected := replyIntegrityId family request (keyed.counters.next request.function).1 header.sequence
      check (expected == some captured) s!"{label}: sequence {header.sequence} expects {expected}, captured {captured}"
      state := (next, keyed')
    pure state
  -- CPU 1211C FW V4.5.2 (family 01), no password: no activation, both counters skip one.
  let plain := keyed.skipAfterLegitimation .s71200 false
  let _ ← run .s71200 "CPU 1211C read" start plain [(.getVarSubstreamed 1842, 3), (read, 5)]
  let _ ← run .s71200 "CPU 1211C write" start plain [(.getVarSubstreamed 1842, 3), (write, 4)]
  -- With a password: the challenge read and the answer, then only the read counter skips.
  let (session, legitimated) ← run .s71200 "CPU 1211C legitimation" start keyed
    [(.getVarSubstreamedV1 303, 3), (.legitimate (bytes #[0]), 3)]
  let _ ← run .s71200 "CPU 1211C after legitimation" session (legitimated.skipAfterLegitimation .s71200 true)
    [(.getVarSubstreamed 1842, 6), (read, 8)]
  -- CPU 1512SP F-1 PN FW V1.8.4 (family 00): the activation, then the write counter
  -- continues from the next sequence number; a renewal, then a read.
  let (session, activated) ← run .s71500 "CPU 1512SP activation" start keyed [(.activate, 4)]
  let activated := activated.continueAfterActivation .s71500 session.sequence
  let _ ← run .s71500 "CPU 1512SP read" session activated [(.getVarSubstreamed 1842, 3), (read, 5)]
  let _ ← run .s71500 "CPU 1512SP write" session activated [(.getVarSubstreamed 1842, 3), (write, 7)]
  let _ ← run .s71500 "CPU 1512SP renewal" session activated
    [(.getVarSubstreamed 1842, 3), (.getVarSubstreamed 303, 5), (.renewSessionKey (bytes #[0]), 8), (read, 8)]

/-- A V2 session over TLS: the request frames s7commplus sent a CPU 1511-1 PN FW V2.9.9
    (its debug log of 2026-11-29), session 0x70000C88. -/
def testV2Session : IO Unit := do
  let session : Session := { phase := .ready, sessionId := 0x70000c88, sequence := 3 }
  let some (protection, header, session, counters) :=
      session.sendV2 {} (.getVarSubstreamed AttributeId.effectiveProtectionLevel)
    | throw <| IO.userError "protection-level read"
  check (toHex protection == "7202003531000005860000000370000c883470000c8820040" ++
    "18e32000004e88969001200000000896a001300896b00040000000100000000007202" ++ "0000")
    "the V2 protection-level read is s7commplus's frame"
  check (header.sequence == 3 && counters.read == 1 && counters.write == 0)
    "it used read id 0"
  let read : ReadRequest := { addresses := [ItemAddress.db 1 0 8], form := .vlq, keyQualifier := 0 }
  let some (frame, _, _, counters) := session.sendV2 counters (.read read)
    | throw <| IO.userError "DB read"
  check (toHex frame == "7202003c310000054c0000000470000c88340000000001070088d0b88001049376030008" ++
    "000004e88969001200000000896a001300896b0004000001000000007202" ++ "0000")
    "the V2 DB read is s7commplus's frame"
  check (counters.read == 2) "the next read id is 2"
  let early : Session := { phase := .created, sessionId := 1, sequence := 1 }
  check (early.sendV2 {} (.read read)).isNone "no data request before the session is ready"

/-- The data-block list of an EXPLORE reply, with and without a controller's header. -/
def testDataBlockList : IO Unit := do
  let tree := encodeItems [.objectStart 0x8a0e0001 2574 0 0 0,
    .attribute 233 (.scalar (.wstring "Read_only".toUTF8)), .attribute 2521 (.scalar (.uint 1)), .objectEnd,
    .objectStart 0x8a0e0002 2574 0 0 0,
    .attribute 233 (.scalar (.wstring "Data_block_2".toUTF8)), .attribute 2521 (.scalar (.udint 2)), .objectEnd]
  let expected := [(0x8a0e0001, "Read_only", 1), (0x8a0e0002, "Data_block_2", 2)]
  check ((dataBlockList (hexBytes "00" ++ tree) false false).toOption == some expected) "the emulator's layout"
  check ((dataBlockList (hexBytes "00" ++ hexBytes "00000001" ++ tree) true false).toOption == some expected)
    "a controller's layout without IntegrityId"
  check ((dataBlockList (hexBytes "00" ++ hexBytes "00000001" ++ hexBytes "06" ++ tree) true true).toOption == some expected)
    "a controller's layout with an IntegrityId (TLS or keyed)"
  check (dataBlockList (hexBytes "8104") true true).toBool.not "an error return value"
  -- inside thePLCProgram, an instance data block whose nested object has a name of its own
  let nested := encodeItems [.objectStart 3 3 0 0 0,
    .objectStart 0x8a0e0007 2574 0 0 0,
    .attribute 233 (.scalar (.wstring "Instance_DB".toUTF8)), .attribute 2521 (.scalar (.udint 7)),
    .objectStart 0x00010001 1234 0 0 0, .attribute 233 (.scalar (.wstring "Inner".toUTF8)),
    .attribute 2521 (.scalar (.udint 99)), .objectEnd,
    .objectEnd, .objectEnd]
  check ((dataBlockList (hexBytes "00" ++ nested) false false).toOption ==
    some [(0x8a0e0007, "Instance_DB", 7)]) "a nested object's name is not the block's"

/-- Facts from the run against a CPU 1211C FW V4.5.2 configured as V4.2 (key family 01,
    V1 SessionKey, no TLS), on 2026-11-29. -/
def testS71200Controller : IO Unit := do
  check (!sendsActivation .s71200) "an S7-1200 session is not activated"
  check (sendsActivation .s71500) "an S7-1500 session is"
  -- A two-fragment reply opens under each chain s7commplus accepts, and not when changed.
  let keyed := Keyed.install (seqBytes 24 3 1) .s71200
  let pieces := [hexBytes "320000004bb0000000534000000000106a1", hexBytes "a3816900150a504c4350726f6772616d"]
  for (label, sealed) in [("state-resume", sealFragments (.stateResume keyed.sessionKey) pieces),
      ("per-fragment", sealFragments (.independent keyed.mac) pieces),
      ("feed-forward", sealFragments (.feedForward keyed.mac) pieces)] do
    match keyed.openReply sealed with
    | .ok message => check (message == joinFragments pieces) s!"{label} reply opens to its message"
    | .error _ => throw <| IO.userError s!"{label} reply refused"
    check (keyed.openReply (flipByte sealed 40)).toBool.not s!"{label} reply with a changed byte refused"
    -- Only an S7-1200 may tag each fragment on its own.
    for family in [KeyFamily.s71500, .plcsim] do
      check ((({ keyed with family } : Keyed).openReply sealed).toBool == (label != "per-fragment"))
        s!"{label} reply of another family"

/-- Facts from the first run against a real controller, a CPU 1512SP F-1 PN FW V2.6.1
    (key family 00, V1 SessionKey, no TLS), on 2026-11-29. -/
def testS71500Controller : IO Unit := do
  -- EXPLORE carries its IntegrityId before five fill bytes, as s7commplus sends it.
  check ((Request.explore 3 [233, 2521]).integrityTail == 5) "EXPLORE IntegrityId before five bytes"
  check ((Request.read { addresses := [], form := .vlq, keyQualifier := 0 }).integrityTail == 4)
    "other requests keep four"
  -- The write counter continues from the activation: activation 3, first write 4.
  let keyed : Keyed := { sessionKey := ByteArray.empty, counters := { read := 1, write := 1 }, family := .s71500 }
  let after := keyed.continueAfterActivation .s71500 4
  check (after.counters.write == 4 && after.counters.read == 1) "S7-1500: writes continue at 4"
  check ((keyed.continueAfterActivation .s71200 4).counters == keyed.counters)
    "S7-1200: counters unchanged"
  -- The controller's reply to the renewal's SetVariable: header, then return value 0,
  -- IntegrityId 0x0a and four zero bytes.
  let renewalReply := hexBytes "32000004f2000000063400" ++ hexBytes "0a00000000"
  check (setVariableAcceptedAfterBody renewalReply) "the S7-1500 renewal reply is accepted"
  check (setVariableAcceptedFor .afterBody renewalReply) "and through the per-peer check"
  let refused := hexBytes "32000004f20000000634" ++ hexBytes "828000" ++ hexBytes "0a00000000"
  check (!setVariableAcceptedAfterBody refused) "a return value with the sign bit is refused"
  -- The 16-byte SystemEvent before the renewal reply is skippable; one with a Struct is not.
  check (systemEventSkippable (hexBytes "00000000000004a80000000000000000"))
    "the 16-byte SystemEvent is skipped"
  check (!systemEventSkippable (hexBytes "0000000000000334000000000000000000000017000000009d6c"))
    "a SystemEvent with a Struct is not skipped"
  check (systemEventSkippable (hexBytes "000000000000033400000000000000000000000501"))
    "a SystemEvent without a Struct is an informational message"
  -- A SystemEvent and the start of the reply in one data unit: the reply is kept.
  let unit := hexBytes "72fe001000000000000004a8000000000000000072fe0000" ++ hexBytes "7203"
  check (systemEventPayload? unit == some (hexBytes "00000000000004a80000000000000000"))
    "the SystemEvent's payload"
  check (afterSystemEvent unit == hexBytes "7203") "what follows the SystemEvent and its trailer"
  check (systemEventPayload? (hexBytes "72030004") == none) "a V3 frame is not a SystemEvent"
  -- SystemEvents between the fragments of a response are dropped, with or without their trailer.
  let event := hexBytes "72fe001000000000000004a80000000000000000"
  let first := hexBytes "720100023200"
  let tail := hexBytes "7201000105" ++ hexBytes "72010000"
  check ((dropSystemEvents (first ++ event ++ tail)).toOption == some (first ++ tail)) "a SystemEvent between fragments"
  check ((dropSystemEvents (first ++ event ++ hexBytes "72fe0000" ++ tail)).toOption == some (first ++ tail))
    "a SystemEvent and its trailer between fragments"
  check ((dropSystemEvents (first ++ event ++ tail) >>= reassemble).toOption ==
      some (.v1, hexBytes "320005")) "the reassembled response"
  let fatal := hexBytes "72fe001a0000000000000334000000000000000000000017000000009d6c"
  check (dropSystemEvents (first ++ fatal ++ tail)).toOption.isNone
    "a SystemEvent with a Struct between fragments ends the exchange"

def testLegitimation : IO Unit := do
  check (toHex (Sha1.hash ByteArray.empty) == "da39a3ee5e6b4b0d3255bfef95601890afd80709") "SHA-1 of nothing"
  check (toHex (Sha1.hash "abc".toUTF8) == "a9993e364706816aba3e25717850c26c9cd0d89d") "SHA-1 of abc"
  check (toHex (Sha1.hash (seqBytes 1000 7 3)) == sha1Vector) "SHA-1 of 1000 bytes"
  let frame (i : Nat) := hexBytes legitimationFrames[i]!
  let draw (i : Nat) := hexBytes legitimationDraws[i]!
  let key2 := seqBytes 24 1 100
  let challenge := seqBytes 20 1 0
  let some publicKey := publicKey? "01:BD426B091F08731A" | throw <| IO.userError "public key"
  let some (blob, sessionKey) := buildRealPlcBlob .s71200 publicKey challenge (draw 0) key2 (draw 1) (draw 2) (draw 3)
    | throw <| IO.userError "blob"
  match decodeCreateObjectReply ((frame 3).extract 14 ((frame 3).size - 4)) with
  | .error error => throw <| IO.userError s!"CreateObject: {repr error}"
  | .ok reply =>
    let securityKey := SecurityKey.ofKeys .s71200 publicKey sessionKey blob
    let created : Session := { phase := .created, sessionId := reply.sessionId, sequence := 2 }
    let some (setupFrame, _, _) := created.send (.setupSessionKey reply.serverSessionVersion securityKey.encode)
      | throw <| IO.userError "setup"
    check (setupFrame == frame 4) "setup frame with a Lean-built blob"
    let ready : Session := { phase := .ready, sessionId := reply.sessionId, sequence := 3 }
    let some (activation, _, ready, keyed) := ready.sendKeyed (Keyed.install sessionKey .s71500) .activate
      | throw <| IO.userError "activation"
    check (activation == frame 6) "activation frame"
    let some (challengeRead, _, ready, keyed) := ready.sendKeyed keyed (.getVarSubstreamedV1 303)
      | throw <| IO.userError "challenge read"
    check (challengeRead == frame 8) "legitimation challenge read frame"
    let some legitimationChallenge := (do
        let message ← (keyed.openReply (frame 9)).toOption
        (decodeLegitimationChallenge (message.extract 10 message.size)).toOption)
      | throw <| IO.userError "legitimation challenge"
    check (legitimationChallenge == challenge) "the emulator's legitimation challenge"
    let some answer := legitimationAnswer .s71200 publicKey sessionKey "secret" legitimationChallenge
        (draw 4) (draw 5) (draw 6)
      | throw <| IO.userError "answer"
    check (answer.size == 248) "answer size"
    -- The recorded answer frame is the layout s7commplus sent before #34; the answer in
    -- it, after the BLOB header `00 14 00 81 78`, is the Lean-built one.
    let recorded := frame 10
    let some start := (List.range recorded.size).find? fun i =>
        recorded.extract i (i + 5) == hexBytes "0014008178"
      | throw <| IO.userError "recorded answer"
    check (recorded.extract (start + 5) (start + 5 + 248) == answer) "the recorded legitimation answer"
    let some (_, answerHeader, _, keyed) := ready.sendKeyed keyed (.legitimate answer)
      | throw <| IO.userError "answer frame"
    check (answerHeader.function == 0x057c) "legitimation answer function"
    check (Request.integrityTail (.legitimate answer) == 4) "legitimation IntegrityId before four bytes"
    -- The layout s7commplus sends since #34 (`test_v1_legitimation_payload_layout`).
    check (toHex (legitimatePayload 0x70000F8F (ByteArray.mk (Array.replicate 8 0xaa))) ==
      "70000f8f" ++ "200401" ++ "8e36" ++ "000004e88969001200000000896a001300896b000400000001" ++
        "001400" ++ "08" ++ "aaaaaaaaaaaaaaaa" ++ "00000000") "legitimation answer layout"
    match keyed.openReply (frame 11) with
    | .ok message => check (!legitimationRefused (message.extract 10 message.size)) "legitimation accepted"
    | .error _ => throw <| IO.userError "legitimation reply"
    -- An S7-1500 (family 00) answer, with a non-ASCII password, from s7commplus
    -- `solve_legitimate_challenge_real_plc` with recorded draws.
    let some publicKey1500 := publicKey? "00:0448ACCBD5A0BFD2" | throw <| IO.userError "1500 key"
    let some answer1500 := legitimationAnswer .s71500 publicKey1500 (seqBytes 24 5 1) "pässwörd" (seqBytes 20 9 4)
        (hexBytes "03356799cbfd2f6193c5f7295b8dbff1") (hexBytes "0336699ccf0235689bce0134679acd00336699cc") (hexBytes "03376b9fd3073b6fa3d70b3f73a7db0f4377abdf")
      | throw <| IO.userError "1500 answer"
    check (toHex answer1500 == "efbeadde7c0000000100000002000000000000000004000000000000d2bfa0d5cbac480410000000000000001593e5e3adf0d98b01000000000000003c000000b847bbe3698ed0073f40e3c3ec560b1e585e58749b556100b146b29ea386bf89ac57513636ba343d0336699ccf0235689bce0134679acd00336699ccefbeadde000000004000000003356799cbfd2f6193c5f7295b8dbff1ed5f2196266ac8a4fdc69078be3ed2b8ffaca58cd93b36da7204005485f220d76eb47aee6d2c78f87210f74816fe8922efbeadde01000000180000004f2b431713416e4eac428a8215c3dfadfff7fc49cca1e4e4efbeadde0200000000000000") "S7-1500 legitimation answer"
    check (legitimationRefused (natLe 9 0) == false) "zero return value accepted"
    check (legitimationRefused (hexBytes "ffffffffffffffffff") == true) "negative return value refused"
    -- A CPU 1211C (FW V4.5.2, key family 01) refused a wrong password with a positive
    -- composite (2026-12-06); a CPU 1512C-1 PN FW V2.9 refuses and accepts with the
    -- values s7commplus #34 cites.
    check (legitimationRefused (Vlq.encodeUInt64 0x2605990006990016) == true) "CPU 1211C wrong password refused"
    check (legitimationRefused (Vlq.encodeUInt64 0x2605990006A50016) == true) "CPU 1512C wrong password refused"
    check (legitimationRefused (Vlq.encodeUInt64 0x2605800006530019) == false) "CPU 1512C right password accepted"

/-- An s7commplus SessionKey renewal against the emulator (`integration/sessionkey_emulator.py`)
    with key2 given and the other draws recorded: the challenge read and its reply, the
    SecurityKey write and the emulator's reply, a generic error frame. -/
def renewalFrames : List String := [
  "72030056206c6c6f5c765134cdcb18f39b884ae59aa22c9a7a1e25df66a119f7f33bff180e310000058600000005000000013400000001200401822f000004e88969001200000000896a001300896b000400000005010200000072030000",
  "72030045201154e66093f56da8f80a6113f2a963da7950edd1880b2bcbd3f34780a6b37b07320000058600000005000000100214000102030405060708090a0b0c0d0e0f101112130172030000",
  "7203016220d3f8d0afe61de7abccd66bbfe3d03a297a1f655626817a6de46b0e54d13a5c9231000004f200000006000000013400000001018e260017000007088e090004008e0a0002008e0b0017000007218e220005ded0cdb0c8fc90f31a8e23000482108e24000400008e0c0017000007218e220005f0baaebcac9db791ab8e2300048482018e24000400008e0d0014008134addee1feb40000000100000001000000134b030d49a98ea401010000000000001a73081f096b42bd10010000000000004c42d117f903374014b285794c71def4c7e31916c9a1e9c8c4a553f708254e815d3087cb46d8fd9b5566778899aabbccddeeff1021324354657687985060708090a0b0c0d0e0f00010203040ca5341c7a11fc3fe90b6483a69443a816d0bc438c9698011d98e822cb3c39878a4bfe4388d0f221054bedd3754e546cb243a6c5318df89b700000004e88969001200000000896a001300896b0004000000020000000072030000",
  "7203003220904cd539bf1d54f72150916715a0a08fe8f02187fa0e12f47d9bcf3dc83e2e5232000004b100000006000189310000000072030000"]

/-- The draws of that session: key1, IV, blinding, ladder input for the setup blob, then
    the same four for the renewal blob. -/
def renewalDraws : List String := ["37424d58636e79848f9aa5b0bbc6d1dce7f2fd08131e2934", "3c4854606c7884909ca8b4c0ccd8e4f0", "414e5b6875828f9ca9b6c3d0ddeaf704111e2b38", "465462707e8c9aa8b6c4d2e0eefc0a1826344250", "4b5a69788796a5b4c3d2e1f0ff0e1d2c3b4a5968778695a4", "5060708090a0b0c0d0e0f00010203040", "5566778899aabbccddeeff102132435465768798", "5a6c7e90a2b4c6d8eafc0e20324456687a8c9eb0"]

def testRenewal : IO Unit := do
  let frame (i : Nat) := hexBytes renewalFrames[i]!
  let draw (i : Nat) := hexBytes renewalDraws[i]!
  let key2 := seqBytes 24 1 100
  let challenge := seqBytes 20 1 0
  let some publicKey := publicKey? "01:BD426B091F08731A" | throw <| IO.userError "public key"
  let oldKey := deriveSessionKey key2 challenge
  let keyed : Keyed := { sessionKey := oldKey, counters := { read := 2, write := 2 }, family := .s71500 }
  let session : Session := { phase := .ready, sessionId := 1, sequence := 5 }
  let some (challengeRead, _, session, keyed) := session.sendKeyed keyed (.getVarSubstreamedV1 303)
    | throw <| IO.userError "challenge read"
  check (challengeRead == frame 0) "renewal challenge read frame"
  let some renewalChallenge := (do
      let message ← (keyed.openReply (frame 1)).toOption
      (decodeLegitimationChallenge (message.extract 10 message.size)).toOption)
    | throw <| IO.userError "renewal challenge"
  let some (blob, newKey) := buildRealPlcBlob .s71200 publicKey renewalChallenge (draw 4) key2 (draw 5) (draw 6) (draw 7)
    | throw <| IO.userError "renewal blob"
  let securityKey := SecurityKey.ofKeys .s71200 publicKey newKey blob
  let some (renewalFrame, _, _, keyed) := session.sendKeyed keyed (.renewSessionKey securityKey.encode)
    | throw <| IO.userError "renewal frame"
  check (renewalFrame == frame 2) "renewal SecurityKey write frame"
  check (keyed.counters == { read := 3, write := 3 }) "counters carry on through the renewal"
  -- The emulator answers SetVariable with the generic error frame; s7commplus accepts it
  -- as a renewal, the Lean client does not.
  check ((keyed.openReply (frame 3)).toBool) "the error reply opens under the old key"
  check (keyed.finishRenewal newKey (frame 3)).isNone "a generic error does not install the new key"
  -- A SetVariable reply that accepts the write does; a refusing one and an altered one do not.
  let reply (payload : ByteArray) : ByteArray :=
    sealV3 keyed.mac (bytes #[0x32, 0, 0, 0x04, 0xf2, 0, 0, 0, 6, 0x34] ++ payload)
  let some renewed := keyed.finishRenewal newKey (reply (hexBytes "03" ++ hexBytes "00" ++ natLe 4 0))
    | throw <| IO.userError "accepted renewal"
  check (renewed.sessionKey == newKey && renewed.counters == keyed.counters) "accepted renewal installs the key"
  check (keyed.finishRenewal newKey (reply (hexBytes "03" ++ hexBytes "ffffffffffffffff7f"))).isNone
    "refused renewal keeps the old key"
  check (keyed.finishRenewal newKey (flipByte (reply (hexBytes "0300" ++ natLe 4 0)) 40)).isNone
    "altered renewal reply keeps the old key"

/-! ## Legitimation over TLS

Requests and outcomes from s7commplus `tests/fixtures/legitimation_golden.json` (commit
8c530f8, recorded from `authenticate()` with scripted replies); the user-name responses
and the firmware table from s7commplus `legitimation.py` at the same commit, with
`cryptography` for AES. -/

/-- s7commplus `tests/test_legitimation_pinning.py`: a ServerSessionVersion with a
    device string. -/
def goldenVersion (device : String) : ByteArray :=
  hexBytes "170000013a823f0015" ++ bytes #[UInt8.ofNat device.utf8ByteSize] ++ device.toUTF8 ++ bytes #[0]

def goldenChallenge : ByteArray := seqBytes 20 1 0x30
def goldenChallengeReply : ByteArray := hexBytes "0000100214" ++ goldenChallenge ++ bytes #[0]
def goldenShortChallengeReply : ByteArray := hexBytes "0000100205" ++ goldenChallenge.extract 0 5 ++ bytes #[0]
def goldenSetOk : ByteArray := hexBytes "0000"
def goldenSetRefused : ByteArray := hexBytes "c082b19080c5edfffe00"
/-- How a CPU 1211C FW V4.7 refuses a wrong new-mode answer: the security subsystem's ACCESS_DENIED. -/
def goldenNewAccessDenied : ByteArray := hexBytes "c08090b1c7ffffff9c00"
def goldenLevelReply (level : UInt8) : ByteArray := bytes #[0, 0, 0, 4, level, 0]
def goldenOmsSecret : ByteArray := seqBytes 32 1 0x50

def goldenChallengeRead : String :=
  "70000123200401822f000004e88969001200000000896a001300896b00040000000100000000"
def goldenLegacySet : String :=
  "700001230182301002142aa0e41c489345ae5a6379539a9663757beb2230000004e88969001200000000896a001300896b000400000000000000"
def goldenNewSet : String :=
  "70000123018e36001400309684b6c8432d6fa5d5a57c46e4936167049ef5e04514e35111d7f7f467ef3ce49caf1089bb5a2c8864d033e266c2bbf4000004e88969001200000000896a001300896b000400000000000000"
def goldenLevelRead : String :=
  "700001232004018e32000004e88969001200000000896a001300896b00040000000100000000"

structure Script where
  sent : List (UInt16 × String × Nat) := []
  replies : List ByteArray

/-- Answer each request with the next scripted reply, recording its function, payload
    and IntegrityId tail as s7commplus's recording does. -/
def scriptedSend (request : Request) : StateM Script (UInt16 × ByteArray) := do
  let script ← get
  let session : Session := { phase := .ready, sessionId := 0x70000123, sequence := 9 }
  set { script with
    sent := script.sent ++ [(request.function, toHex (request.payload session), request.integrityTail)],
    replies := script.replies.drop 1 }
  pure (request.function, script.replies.headD ByteArray.empty)

def resultText : Except LegitimationError (Option LegitimationMode) → String
  | .ok none => "nothing to do"
  | .ok (some mode) => mode.name
  | .error (.wrongPassword message) => s!"wrong password: {message}"
  | .error (.failed message) => s!"failed: {message}"

/-- One recorded `authenticate()` call: its inputs and what s7commplus sent and ended
    with. An unreadable level reply stands for s7commplus's failed read. -/
structure GoldenAuth where
  name : String
  level : Option UInt32
  password : String := "pw"
  version : ByteArray
  omsSecret : Option ByteArray := none
  replies : List ByteArray := []
  sent : List String := []
  result : String
  levelAfter : Option UInt32
  omsAfter : Option String := none

def goldenAuthCases : List GoldenAuth :=
  let legacy := goldenVersion "1;6ES7 512-1DK01-0AB0 ;V2.9"
  let new := goldenVersion "1;6ES7 512-1DK01-0AB0 ;V3.1"
  let gvs := goldenChallengeRead
  [{ name := "no_level", level := none, version := legacy, levelAfter := none,
      result := "failed: PLC does not report a protection level, so legitimation cannot be verified" },
    { name := "full_access", level := some 1, version := legacy, result := "nothing to do", levelAfter := some 1 },
    { name := "no_password", level := some 3, password := "", version := legacy, result := "nothing to do",
      levelAfter := some 3 },
    { name := "no_version", level := some 3, version := ByteArray.empty, levelAfter := some 3,
      result := "failed: PLC firmware version does not support legitimation" },
    { name := "legacy-accepted", level := some 3, version := legacy,
      replies := [goldenChallengeReply, goldenSetOk, goldenLevelReply 1],
      sent := [gvs, goldenLegacySet, goldenLevelRead], result := "legacy", levelAfter := some 1 },
    { name := "legacy-refused", level := some 3, version := legacy,
      replies := [goldenChallengeReply, goldenSetOk, goldenLevelReply 3],
      sent := [gvs, goldenLegacySet, goldenLevelRead], levelAfter := some 3,
      result := "wrong password: Legitimation failed, protection level unchanged at 3: the password was refused" },
    { name := "legacy-short_challenge", level := some 3, version := legacy, replies := [goldenShortChallengeReply],
      sent := [gvs], result := "failed: Unexpected legacy challenge length: 5", levelAfter := some 3 },
    { name := "legacy-set_refused", level := some 3, version := legacy,
      replies := [goldenChallengeReply, goldenSetRefused], sent := [gvs, goldenLegacySet], levelAfter := some 3,
      result := "failed: Legitimation rejected by PLC: return_value=0x800989001176FFFE" },
    { name := "legacy-level_unreadable", level := some 3, version := legacy,
      replies := [goldenChallengeReply, goldenSetOk, ByteArray.empty],
      sent := [gvs, goldenLegacySet, goldenLevelRead], levelAfter := none,
      result := "failed: Legitimation outcome is unverifiable: the PLC stopped reporting its protection level" },
    { name := "new-no_oms_secret", level := some 3, version := new, replies := [goldenChallengeReply],
      sent := [gvs], levelAfter := some 3,
      result := "failed: New legitimation requires the TLS OMS exporter secret, which could not be derived from this TLS session." },
    { name := "new-accepted", level := some 3, version := new, omsSecret := some goldenOmsSecret,
      replies := [goldenChallengeReply, goldenSetOk, goldenLevelReply 1],
      sent := [gvs, goldenNewSet, goldenLevelRead], result := "new", levelAfter := some 1,
      omsAfter := some "eb8a50f5e24c1bafa487cf73ac0a798a294f1f40db099138c53904d483bfe9fc" },
    -- The PLC rolls its key for a refused answer too, so the secret rolls here as well
    -- (s7commplus-python #308): the right password on the same session then matches.
    { name := "new-wrong_password", level := some 3, version := new, omsSecret := some goldenOmsSecret,
      replies := [goldenChallengeReply, goldenNewAccessDenied], sent := [gvs, goldenNewSet], levelAfter := some 3,
      result := "wrong password: Legitimation rejected by PLC (wrong password): return_value=0x80008318FFFFFF9C",
      omsAfter := some "eb8a50f5e24c1bafa487cf73ac0a798a294f1f40db099138c53904d483bfe9fc" },
    { name := "new-set_refused", level := some 3, version := new, omsSecret := some goldenOmsSecret,
      replies := [goldenChallengeReply, goldenSetRefused], sent := [gvs, goldenNewSet], levelAfter := some 3,
      result := "failed: Legitimation rejected by PLC: return_value=0x800989001176FFFE",
      omsAfter := some "eb8a50f5e24c1bafa487cf73ac0a798a294f1f40db099138c53904d483bfe9fc" }]

/-- s7commplus `decide_legitimation_mode` on device strings. -/
def legitimationModeVectors : List (String × Option LegitimationMode) := [
  ("1;6ES7 512-1DK01-0AB0 ;V2.9", some .legacy), ("1;6ES7 512-1DK01-0AB0 ;V3.0", some .legacy),
  ("1;6ES7 512-1DK01-0AB0 ;V3.1", some .new), ("1;6ES7 512-1CK01-0AB0;V2.8", none),
  ("1;6ES7 SIM-01500-APLC;S4.1", some .new), ("1;6ES7 215-1AG40-0XB0 ;V4.2", none),
  ("1;6ES7 215-1AG40-0XB0 ;V4.3", some .legacy), ("1;6ES7 215-1AG40-0XB0 ;V4.6", some .legacy),
  ("1;6ES7 215-1AG40-0XB0 ;V4.7", some .new), ("1;6ES7 212-1AE50-0XB0 ;V1.0", some .new),
  ("1;6ES7 672-7FC01-0YA0;V21.9", some .legacy), ("1;6ES7 672-7FC01-0YA0;V21.8", none),
  ("1;6ES7 512-1DK01-0AB0 ;v3.1", some .new), ("1;6ES7 512-1DK01-0AB0\n;V3.1", none),
  ("1;6ES7  512-1DK01-0AB0 ;V3.1", some .new), ("1;6ES7 1712;V3.1", none), ("garbage", none),
  ("1;6ES7 512;V3.12345", none), ("1;6ES7 512;V3.1x", none), ("1;6ES7 315-2EH14-0AB0;V3.2", none),
  ("1;6es7 212-1ae50-0xb0;v1.0", some .new), ("1;6ES7 512-1DK01-0AB0;X;V3.1", some .new),
  ("1;6ES7 512-1DK01-0AB0;V03.1", some .new), ("1;6ES7 512-1DK01-0AB0;V123.1", none),
  ("1;6ES7 512\t-1DK01;V3.1", some .new), ("1;6ES7 1\t512;V3.1", some .new), ("1;6ES7 512;V3.", none),
  ("1;;V3.1", none), ("1;6ES7 515-2FM02-0AB0;S4.1", some .new),
  -- S7-1200 G2 numbers without "50-0XB0", and SIPLUS RAIL (TIA Portal V21.1 catalog)
  ("1;6ES7 216-1AL51-0XB0;V4.2", some .new), ("1;6ES7 217-1AM51-0XB0 ;V4.2", some .new),
  ("1;6AG1 214-1AH50-7XB0;V4.2", some .new), ("1;6AG1 214-1AF50-2XB0;V4.2", some .new),
  ("1;6AG2 214-1HH50-4XB0;V4.1", some .new), ("1;6AG2 212-1AE40-1XB0;V4.2", none),
  ("1;6AG2 214-1AG40-1XB0;V4.7", some .new), ("1;6AG2 516-3FP03-4AB0;V3.0", some .legacy),
  ("1;6AG2 516-3FP03-4AB0;V4.2", some .new), ("1;6AG1 214-1AG40-2XB0;V4.2", none),
  ("1; 6ag1 214-1ah50-7xb0;V4.2", some .new), ("1;6ES7 214-1AH5-0XB0;V4.2", none),
  -- SINUMERIK ONE counts as an S7-1500 (gijzelaerr/s7commplus-python#266)
  ("1;6FC5 518-4FP00-5AB1;V2.8", none), ("1;6FC5 518-4FP00-5AB1;V3.0", some .legacy),
  ("1;6FC5 317-4AA01-0AB0;V3.1", some .new), ("1;6fc5  317-4AA01-0AB0;V3.0", some .legacy)]

def longPassword : String := "pässwört-long-enough-to-span-blocks"
def longUser : String := "Ünïcode user"

def testTlsLegitimation : IO Unit := do
  -- AES-256: FIPS-197 C.3, and SP 800-38A F.2.5 (CBC-AES256.Encrypt)
  check (toHex (Aes.encryptBlock256 (seqBytes 32 1 0) (hexBytes "00112233445566778899aabbccddeeff")) ==
    "8ea2b7ca516745bfeafc49904b496089") "AES-256 FIPS-197 C.3"
  let cbcKey := hexBytes "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4"
  let cbcPlain := hexBytes ("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51" ++
    "30c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710")
  check (toHex (Aes.cbcEncrypt256 cbcKey (seqBytes 16 1 0) cbcPlain) ==
    "f58c4c04d6e5f1ba779eabfb5f7bfbd69cfc4e967edb808d679f777bc6702c7d" ++
    "39f23369a9d9bacfa530e26304231461b2eb05e2c39be9fcda6c19078c6a9d1b") "AES-256-CBC SP 800-38A F.2.5"
  -- SP 800-38A F.2.6 (CBC-AES256.Decrypt) and FIPS-197 C.3 inverse cipher
  check (Aes.cbcDecrypt256 cbcKey (seqBytes 16 1 0) (hexBytes ("f58c4c04d6e5f1ba779eabfb5f7bfbd69cfc4e967edb808d679f777bc6702c7d" ++
    "39f23369a9d9bacfa530e26304231461b2eb05e2c39be9fcda6c19078c6a9d1b")) == cbcPlain) "AES-256-CBC SP 800-38A F.2.6"
  check (toHex (Aes.decryptBlock256 (seqBytes 32 1 0) (hexBytes "8ea2b7ca516745bfeafc49904b496089")) ==
    "00112233445566778899aabbccddeeff") "AES-256 FIPS-197 C.3 inverse cipher"
  check (Aes.pkcs7Unpad (hexBytes ("0102" ++ String.join (List.replicate 14 "0e"))) == some (hexBytes "0102")) "PKCS#7 unpad"
  check (Aes.pkcs7Unpad (hexBytes ("0102" ++ String.join (List.replicate 13 "0e") ++ "0d")) == none) "PKCS#7 unpad refuses a bad pad"
  check (toHex (Aes.pkcs7Pad (hexBytes "0102")) == "0102" ++ String.join (List.replicate 14 "0e")) "PKCS#7 of 2 bytes"
  check ((Aes.pkcs7Pad (seqBytes 16 1 0)).size == 32) "PKCS#7 of a whole block adds one"
  -- the payloads and responses
  check (toHex (legitimationPayload "pw" "") ==
    "001700009dd082bb5100040182bb520014000082bb53001400141a91d62f7ca67399625a4368a6ab5d4a3baa607300")
    "payload without a user"
  check (toHex (legitimationPayload "pw" "admin") ==
    "001700009dd082bb5100040282bb520014000561646d696e82bb5300140002707700") "payload with a user"
  check (toHex (legitimationPayload longPassword longUser) ==
    "001700009dd082bb5100040282bb520014000ec39c6ec3af636f6465207573657282bb530014002570c3a4737377c3b672742d6c6f6e672d656e6f7567682d746f2d7370616e2d626c6f636b7300")
    "payload with a UTF-8 user and password"
  check (toHex (legacyLegitimationResponse "pw" goldenChallenge) == "2aa0e41c489345ae5a6379539a9663757beb2230")
    "legacy response"
  check (toHex (legitimationKey goldenOmsSecret) == "eb8a50f5e24c1bafa487cf73ac0a798a294f1f40db099138c53904d483bfe9fc")
    "legitimation key"
  check (toHex (newLegitimationResponse "pw" "" goldenChallenge goldenOmsSecret) ==
    "9684b6c8432d6fa5d5a57c46e4936167049ef5e04514e35111d7f7f467ef3ce49caf1089bb5a2c8864d033e266c2bbf4")
    "new response without a user"
  check (toHex (newLegitimationResponse "pw" "admin" goldenChallenge goldenOmsSecret) ==
    "8a3144ae056f85108b9df1a67d7bf59ba04ac20ab20228677e19a09d1c414ef4ddd1e75751a1911650a16c7d9b6b7a87")
    "new response with a user"
  check (toHex (newLegitimationResponse longPassword longUser goldenChallenge goldenOmsSecret) ==
    "8a3144ae056f85108b9df1a67d7bf59b8cba80107c214a3b3eec1fa75956f9a491dc51ea288d6f9324acb756081a09997b2271cdbfbfe4251186accb6577287b88e640b4c89ef4b2581d3f8269c9b0fe")
    "new response with a UTF-8 user and password"
  check (match legitimationResponse .new (goldenChallenge.extract 0 15) "pw" "" (some goldenOmsSecret) with
    | .error _ => true | .ok _ => false) "a new-mode challenge shorter than the IV is refused"
  -- the device string and the mode
  for (device, expected) in legitimationModeVectors do
    check (decideLegitimationMode device == expected) s!"legitimation mode of {repr device}"
  check (sessionVersionString (goldenVersion "1;6ES7 512-1DK01-0AB0 ;V2.9") == some "1;6ES7 512-1DK01-0AB0 ;V2.9")
    "device string of a ServerSessionVersion"
  check (sessionVersionString (hexBytes "823f0015") == none) "a truncated device string"
  check (sessionVersionString (hexBytes "823f00150282ff") == none) "a device string that is not UTF-8"
  check (sessionVersionString (hexBytes "823f0004" ++ hexBytes "823f001501" ++ "V".toUTF8) == some "V")
    "the search goes on past an element that is not a WString"
  -- the protection level
  check ((decodeProtectionLevel (goldenLevelReply 3)).toOption == some 3) "protection level after a zero marker"
  check ((decodeProtectionLevel (hexBytes "00000401")).toOption == some 1) "protection level without a marker"
  check ((decodeProtectionLevel (hexBytes "0000100214" ++ goldenChallenge)).toBool == false)
    "a USINT array is not a protection level"
  check ((decodeProtectionLevel (hexBytes "0100000401")).toBool == false) "a failed read has no protection level"
  check ((decodeProtectionLevel (hexBytes "00001004")).toBool == false) "an array flag is not a scalar UDInt"
  -- the verdict on the response's reply
  check (legitimationVerdict FunctionCode.setVariable goldenSetOk == .accepted) "accepted response"
  check (legitimationVerdict errorFunction goldenSetOk ==
    .refused "SetVariable answered with the generic error function") "generic error reply"
  check (legitimationVerdict FunctionCode.setVariable ByteArray.empty == .refused "SetVariable response is empty")
    "empty reply"
  check (legitimationVerdict FunctionCode.setVariable (Vlq.encodeUInt64 0x80008318FFFFFF9C) ==
    .wrongPassword 0x80008318FFFFFF9C) "access denied by the security subsystem"
  check (legitimationVerdict FunctionCode.setVariable (Vlq.encodeUInt64 0x800000000000FF8A) ==
    .wrongPassword 0x800000000000FF8A) "session delegitimated, legacy code"
  check (legitimationVerdict FunctionCode.setVariable (Vlq.encodeUInt64 0x8000000000000016) ==
    .wrongPassword 0x8000000000000016) "session delegitimated"
  -- the whole exchange against s7commplus's recording
  for case in goldenAuthCases do
    let ((state, outcome), script) :=
      (legitimate scriptedSend case.version case.password "" { level := case.level, omsSecret := case.omsSecret }).run
        { replies := case.replies }
    check (script.sent.map (·.2.1) == case.sent) s!"{case.name}: requests sent"
    check (script.sent.all fun (function, payload, tail) =>
      tail == 4 && function == (if payload == goldenLegacySet || payload == goldenNewSet then 1266 else 1414))
      s!"{case.name}: functions and IntegrityId tails"
    check (resultText outcome == case.result) s!"{case.name}: result {resultText outcome}"
    check (state.level == case.levelAfter) s!"{case.name}: level after"
    check (state.omsSecret.map toHex == (case.omsAfter <|> case.omsSecret.map toHex)) s!"{case.name}: OMS secret after"

/-! ## VLQ vectors from `vlq.py`

Vectors from s7-lean's S7CommPlus VLQ module (s7-lean PR 93), checked here against this
library's own codec. The values come from s7commplus's `tests/test_s7_vlq.py` (and VLQ
values used in `tests/test_s7_codec.py`), plus the boundary of every encoded length and
a fixed-seed sample of each bit width; the decode tables hold rejections, over-long
forms, truncations and nine-byte forms. The expected bytes and decode results were
produced by running `s7commplus/vlq.py` at commit `f332eca`. -/

namespace VlqPython

/-- `encode_uint32_vlq` outputs (value, bytes). -/
def uint32Vectors : List (Int × List UInt8) := [
  (0, [0x00]),
  (1, [0x01]),
  (127, [0x7F]),
  (128, [0x81, 0x00]),
  (129, [0x81, 0x01]),
  (16383, [0xFF, 0x7F]),
  (16384, [0x81, 0x80, 0x00]),
  (16385, [0x81, 0x80, 0x01]),
  (2097151, [0xFF, 0xFF, 0x7F]),
  (2097152, [0x81, 0x80, 0x80, 0x00]),
  (2097153, [0x81, 0x80, 0x80, 0x01]),
  (268435455, [0xFF, 0xFF, 0xFF, 0x7F]),
  (268435456, [0x81, 0x80, 0x80, 0x80, 0x00]),
  (268435457, [0x81, 0x80, 0x80, 0x80, 0x01]),
  (255, [0x81, 0x7F]),
  (256, [0x82, 0x00]),
  (65535, [0x83, 0xFF, 0x7F]),
  (16777215, [0x87, 0xFF, 0xFF, 0x7F]),
  (4294967295, [0x8F, 0xFF, 0xFF, 0xFF, 0x7F]),
  (12345, [0xE0, 0x39]),
  (3736, [0x9D, 0x18]),
  (2551, [0x93, 0x77]),
  (100000, [0x86, 0x8D, 0x20]),
  (4294967294, [0x8F, 0xFF, 0xFF, 0xFF, 0x7E]),
  (90, [0x5A]),
  (169, [0x81, 0x29]),
  (3344, [0x9A, 0x10]),
  (22595, [0x81, 0xB0, 0x43]),
  (104966, [0x86, 0xB4, 0x06]),
  (1708823, [0xE8, 0xA6, 0x17]),
  (24968808, [0x8B, 0xF3, 0xFC, 0x68]),
  (94429348, [0xAD, 0x83, 0xC1, 0x24]),
  (1440489201, [0x85, 0xAE, 0xF0, 0xBD, 0x71])
]

/-- `encode_int32_vlq` outputs (value, bytes). -/
def int32Vectors : List (Int × List UInt8) := [
  (0, [0x00]),
  (1, [0x01]),
  (-1, [0x7F]),
  (63, [0x3F]),
  (-65, [0xFF, 0x3F]),
  (64, [0x80, 0x40]),
  (-64, [0x40]),
  (65, [0x80, 0x41]),
  (-63, [0x41]),
  (8191, [0xBF, 0x7F]),
  (-8193, [0xFF, 0xBF, 0x7F]),
  (8192, [0x80, 0xC0, 0x00]),
  (-8192, [0xC0, 0x00]),
  (8193, [0x80, 0xC0, 0x01]),
  (-8191, [0xC0, 0x01]),
  (1048575, [0xBF, 0xFF, 0x7F]),
  (-1048577, [0xFF, 0xBF, 0xFF, 0x7F]),
  (1048576, [0x80, 0xC0, 0x80, 0x00]),
  (-1048576, [0xC0, 0x80, 0x00]),
  (1048577, [0x80, 0xC0, 0x80, 0x01]),
  (-1048575, [0xC0, 0x80, 0x01]),
  (134217727, [0xBF, 0xFF, 0xFF, 0x7F]),
  (-134217729, [0xFF, 0xBF, 0xFF, 0xFF, 0x7F]),
  (134217728, [0x80, 0xC0, 0x80, 0x80, 0x00]),
  (-134217728, [0xC0, 0x80, 0x80, 0x00]),
  (134217729, [0x80, 0xC0, 0x80, 0x80, 0x01]),
  (-134217727, [0xC0, 0x80, 0x80, 0x01]),
  (127, [0x80, 0x7F]),
  (-128, [0xFF, 0x00]),
  (2147483647, [0x87, 0xFF, 0xFF, 0xFF, 0x7F]),
  (-2147483648, [0xF8, 0x80, 0x80, 0x80, 0x00]),
  (1234567, [0x80, 0xCB, 0xAD, 0x07]),
  (-1234567, [0xFF, 0xB4, 0xD2, 0x79]),
  (12345, [0x80, 0xE0, 0x39]),
  (-100000, [0xF9, 0xF2, 0x60]),
  (424242, [0x99, 0xF2, 0x32]),
  (-2147483647, [0xF8, 0x80, 0x80, 0x80, 0x01]),
  (2147483646, [0x87, 0xFF, 0xFF, 0xFF, 0x7E]),
  (-2, [0x7E]),
  (7, [0x07]),
  (-90, [0xFF, 0x26]),
  (499, [0x83, 0x73]),
  (-2256, [0xEE, 0x30]),
  (33316, [0x82, 0x84, 0x24]),
  (-507012, [0xE1, 0x86, 0x7C]),
  (3646300, [0x81, 0xDE, 0xC6, 0x5C]),
  (19998740, [0x89, 0xC4, 0xD0, 0x14]),
  (-57752642, [0xE4, 0xBB, 0x87, 0x3E]),
  (-1448412751, [0xFA, 0xCD, 0xAB, 0xF3, 0x31])
]

/-- `encode_uint64_vlq` outputs (value, bytes). -/
def uint64Vectors : List (Int × List UInt8) := [
  (0, [0x00]),
  (1, [0x01]),
  (127, [0x7F]),
  (128, [0x81, 0x00]),
  (129, [0x81, 0x01]),
  (16383, [0xFF, 0x7F]),
  (16384, [0x81, 0x80, 0x00]),
  (16385, [0x81, 0x80, 0x01]),
  (2097151, [0xFF, 0xFF, 0x7F]),
  (2097152, [0x81, 0x80, 0x80, 0x00]),
  (2097153, [0x81, 0x80, 0x80, 0x01]),
  (268435455, [0xFF, 0xFF, 0xFF, 0x7F]),
  (268435456, [0x81, 0x80, 0x80, 0x80, 0x00]),
  (268435457, [0x81, 0x80, 0x80, 0x80, 0x01]),
  (34359738367, [0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (34359738368, [0x81, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (34359738369, [0x81, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (4398046511103, [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (4398046511104, [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (4398046511105, [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (562949953421311, [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (562949953421312, [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (562949953421313, [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (72057594037927935, [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (72057594037927936, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (72057594037927937, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (9223372036854775807, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (9223372036854775808, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (9223372036854775809, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (65535, [0x83, 0xFF, 0x7F]),
  (4294967295, [0x8F, 0xFF, 0xFF, 0xFF, 0x7F]),
  (1099511627775, [0x9F, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (18446744073709551615, [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (1099511627776, [0xA0, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (144115188075855871, [0x80, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (144115188075855872, [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (18446744073709551614, [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE]),
  (6, [0x06]),
  (20, [0x14]),
  (35, [0x23]),
  (4308, [0xA1, 0x54]),
  (24586, [0x81, 0xC0, 0x0A]),
  (405825, [0x98, 0xE2, 0x41]),
  (1697648, [0xE7, 0xCE, 0x70]),
  (14822831, [0x87, 0x88, 0xDB, 0x2F]),
  (71153140, [0xA1, 0xF6, 0xEB, 0x74]),
  (65457176, [0x9F, 0x9B, 0x98, 0x18]),
  (293328102, [0x81, 0x8B, 0xEF, 0xA9, 0x66]),
  (66356021375, [0x81, 0xF7, 0x99, 0x82, 0x90, 0x7F]),
  (1057549934131, [0x9E, 0xE3, 0xD7, 0x8D, 0xBC, 0x33]),
  (4924806793399, [0x81, 0x8F, 0xAA, 0xAA, 0xF0, 0x91, 0x37]),
  (68503069850588, [0x8F, 0xC9, 0xD9, 0xE9, 0x93, 0xF7, 0x5C]),
  (1175817128792, [0xA2, 0x9C, 0xA1, 0xA6, 0x96, 0x58]),
  (1626316657400248, [0x82, 0xF1, 0xE4, 0x85, 0xD5, 0xA0, 0xB3, 0x38]),
  (17282811757639474, [0x9E, 0xD9, 0xD4, 0x82, 0xFC, 0xA2, 0xEE, 0x32]),
  (70742096368556367, [0xFD, 0xD4, 0xF1, 0xFD, 0xA5, 0xDB, 0xB2, 0x4F]),
  (452962380449358889, [0x83, 0x92, 0xA7, 0xEE, 0x94, 0xDD, 0x99, 0xA4, 0x29]),
  (12597853830132645178, [0xD7, 0xB5, 0x92, 0x94, 0xFF, 0xB5, 0xB3, 0xBD, 0x3A])
]

/-- `encode_int64_vlq` outputs (value, bytes). -/
def int64Vectors : List (Int × List UInt8) := [
  (0, [0x00]),
  (1, [0x01]),
  (-1, [0x7F]),
  (63, [0x3F]),
  (-65, [0xFF, 0x3F]),
  (64, [0x80, 0x40]),
  (-64, [0x40]),
  (65, [0x80, 0x41]),
  (-63, [0x41]),
  (8191, [0xBF, 0x7F]),
  (-8193, [0xFF, 0xBF, 0x7F]),
  (8192, [0x80, 0xC0, 0x00]),
  (-8192, [0xC0, 0x00]),
  (8193, [0x80, 0xC0, 0x01]),
  (-8191, [0xC0, 0x01]),
  (1048575, [0xBF, 0xFF, 0x7F]),
  (-1048577, [0xFF, 0xBF, 0xFF, 0x7F]),
  (1048576, [0x80, 0xC0, 0x80, 0x00]),
  (-1048576, [0xC0, 0x80, 0x00]),
  (1048577, [0x80, 0xC0, 0x80, 0x01]),
  (-1048575, [0xC0, 0x80, 0x01]),
  (134217727, [0xBF, 0xFF, 0xFF, 0x7F]),
  (-134217729, [0xFF, 0xBF, 0xFF, 0xFF, 0x7F]),
  (134217728, [0x80, 0xC0, 0x80, 0x80, 0x00]),
  (-134217728, [0xC0, 0x80, 0x80, 0x00]),
  (134217729, [0x80, 0xC0, 0x80, 0x80, 0x01]),
  (-134217727, [0xC0, 0x80, 0x80, 0x01]),
  (17179869183, [0xBF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (-17179869185, [0xFF, 0xBF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (17179869184, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x00]),
  (-17179869184, [0xC0, 0x80, 0x80, 0x80, 0x00]),
  (17179869185, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x01]),
  (-17179869183, [0xC0, 0x80, 0x80, 0x80, 0x01]),
  (2199023255551, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (-2199023255553, [0xFF, 0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (2199023255552, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-2199023255552, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (2199023255553, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (-2199023255551, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (281474976710655, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (-281474976710657, [0xFF, 0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (281474976710656, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-281474976710656, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (281474976710657, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (-281474976710655, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (36028797018963967, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]),
  (-36028797018963969, [0xFF, 0xDF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (36028797018963968, [0x80, 0xA0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-36028797018963968, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (36028797018963969, [0x80, 0xA0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (-36028797018963967, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (4611686018427387903, [0x9F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (-4611686018427387905, [0xDF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (4611686018427387904, [0xA0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-4611686018427387904, [0xE0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (4611686018427387905, [0xA0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (-4611686018427387903, [0xE0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (127, [0x80, 0x7F]),
  (-128, [0xFF, 0x00]),
  (9223372036854775807, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
  (-9223372036854775808, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (123456789012345, [0x9C, 0x89, 0x88, 0xB0, 0xB7, 0xBE, 0x79]),
  (-123456789012345, [0xE3, 0xF6, 0xF7, 0xCF, 0xC8, 0xC1, 0x07]),
  (1125899906842624, [0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-1099511627776, [0xE0, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (5000000, [0x82, 0xB1, 0x96, 0x40]),
  (72057594037927936, [0x80, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-72057594037927936, [0xFF, 0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
  (-9223372036854775807, [0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
  (9223372036854775806, [0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE]),
  (-2, [0x7E]),
  (14, [0x0E]),
  (30, [0x1E]),
  (-56, [0x48]),
  (-7407, [0xC6, 0x11]),
  (7002, [0xB6, 0x5A]),
  (-46883, [0xFD, 0x91, 0x5D]),
  (-697184, [0xD5, 0xB9, 0x20]),
  (21758389, [0x8A, 0xB0, 0x83, 0x35]),
  (22445445, [0x8A, 0xD9, 0xFB, 0x05]),
  (-1104948195, [0xFB, 0xF1, 0x8F, 0xA8, 0x1D]),
  (-3094911140, [0xF4, 0xBC, 0x9D, 0xCE, 0x5C]),
  (-110871206657, [0xFC, 0xE2, 0xFC, 0xBE, 0xC9, 0x7F]),
  (-603800713986, [0xEE, 0xB6, 0xD5, 0xB1, 0x89, 0x7E]),
  (4722363999401, [0x81, 0x89, 0xB8, 0x96, 0xD0, 0xC9, 0x29]),
  (17125504819186, [0x83, 0xF2, 0xB5, 0xBD, 0x86, 0xBF, 0x72]),
  (464111107823128, [0x80, 0xE9, 0xC3, 0xB4, 0xCD, 0xDF, 0xAC, 0x18]),
  (-3143806015506883, [0xFA, 0xB5, 0x97, 0x99, 0xF9, 0xCF, 0xEC, 0x3D]),
  (19094099227755055, [0xA1, 0xF5, 0xBF, 0xB6, 0xCE, 0x9B, 0x84, 0x2F]),
  (124484192764854015, [0x80, 0xEE, 0xC8, 0x9B, 0xB5, 0xE7, 0xCC, 0xFE, 0xFF]),
  (24121899688427433, [0xAA, 0xEC, 0xD7, 0xD6, 0xF1, 0xF1, 0xFF, 0x29])
]

/-- `decode_uint32_vlq` on `bytes ++ [0xAA]`: value and bytes consumed, or `none` for a rejection. -/
def uint32DecodeVectors : List (List UInt8 × Option (Int × Nat)) := [
  ([0x00], some (0, 1)),
  ([0x80, 0x00], some (0, 2)),
  ([0xFF, 0xFF, 0xFF, 0xFF, 0x7F], none),
  ([0x90, 0x80, 0x80, 0x80, 0x00], none),
  ([0x80, 0x80, 0x80, 0x80, 0x80], none),
  ([0x80], none),
  ([], none),
  ([0x8F, 0xFF, 0xFF, 0xFF, 0x7F], some (4294967295, 5)),
  ([0x80, 0x80, 0x80, 0x80, 0x0F], some (15, 5)),
  ([0x81, 0x80, 0x80, 0x80, 0x00], some (268435456, 5))
]

/-- `decode_int32_vlq` on `bytes ++ [0xAA]`: value and bytes consumed, or `none` for a rejection. -/
def int32DecodeVectors : List (List UInt8 × Option (Int × Nat)) := [
  ([0x8F, 0xFF, 0xFF, 0xFF, 0x7F], none),
  ([0x88, 0x80, 0x80, 0x80, 0x00], none),
  ([0xF7, 0x80, 0x80, 0x80, 0x00], none),
  ([0x80, 0x80, 0x80, 0x80, 0x80], none),
  ([0x40], some (-64, 1)),
  ([0xFF, 0x40], some (-64, 2)),
  ([0x7F], some (-1, 1)),
  ([0xFF, 0x7F], some (-1, 2)),
  ([0xC0], none),
  ([0xF8, 0x80, 0x80, 0x80, 0x00], some (-2147483648, 5)),
  ([0x87, 0xFF, 0xFF, 0xFF, 0x7F], some (2147483647, 5)),
  ([0x80, 0x3F], some (63, 2)),
  ([0xFF, 0x80, 0x00], some (-16384, 3))
]

/-- `decode_uint64_vlq` on `bytes ++ [0xAA]`: value and bytes consumed, or `none` for a rejection. -/
def uint64DecodeVectors : List (List UInt8 × Option (Int × Nat)) := [
  ([0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01], some (1, 9)),
  ([0x80], none),
  ([0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80], some (170, 9)),
  ([0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], some (18446744073709551615, 9)),
  ([0x80, 0x00], some (0, 2)),
  ([0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00], some (144115188075855872, 9)),
  ([0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F], some (72057594037927935, 8))
]

/-- `decode_int64_vlq` on `bytes ++ [0xAA]`: value and bytes consumed, or `none` for a rejection. -/
def int64DecodeVectors : List (List UInt8 × Option (Int × Nat)) := [
  ([0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01], some (1, 9)),
  ([0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], some (-1, 9)),
  ([0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00], some (-9223372036854775808, 9)),
  ([0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], some (9223372036854775807, 9)),
  ([0x40], some (-64, 1)),
  ([0xFF, 0x40], some (-64, 2)),
  ([0xC0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00], some (-36028797018963968, 8)),
  ([0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], some (-86, 9)),
  ([0xFF, 0x7F], some (-1, 2))
]

/-- Every encode vector: the encoder's bytes, the decode of `bytes ++ aa 55` at offset 0,
    and the decode at offset 2 after `01 02` with a trailing `aa`. -/
def checkEncoded (name : String) (vectors : List (Int × List UInt8))
    (encode : Int → ByteArray) (decode : Cursor → Option (Int × Nat)) : IO Unit := do
  for (value, bytes) in vectors do
    check ((encode value).toList == bytes) s!"{name}: encoding of {value} differs from vlq.py"
    check (decode { data := (bytes ++ [0xAA, 0x55]).toByteArray } == some (value, bytes.length))
      s!"{name}: decoding the encoding of {value} with trailing bytes"
    check (decode { data := ([0x01, 0x02] ++ bytes ++ [0xAA]).toByteArray, offset := 2 } ==
        some (value, 2 + bytes.length))
      s!"{name}: decoding the encoding of {value} at offset 2"

/-- Every decode vector, on `bytes ++ aa`: the value and the bytes consumed, or a rejection. -/
def checkDecoded (name : String) (vectors : List (List UInt8 × Option (Int × Nat)))
    (decode : Cursor → Option (Int × Nat)) : IO Unit := do
  for (bytes, expected) in vectors do
    check (decode { data := (bytes ++ [0xAA]).toByteArray } == expected)
      s!"{name}: decoding {bytes} differs from vlq.py"

def readUInt32 (cursor : Cursor) : Option (Int × Nat) :=
  (Vlq.decodeUInt32 cursor).toOption.map fun (value, next) => ((value.toNat : Int), next.offset)
def readInt32 (cursor : Cursor) : Option (Int × Nat) :=
  (Vlq.decodeInt32 cursor).toOption.map fun (value, next) => (value.toInt, next.offset)
def readUInt64 (cursor : Cursor) : Option (Int × Nat) :=
  (Vlq.decodeUInt64 cursor).toOption.map fun (value, next) => ((value.toNat : Int), next.offset)
def readInt64 (cursor : Cursor) : Option (Int × Nat) :=
  (Vlq.decodeInt64 cursor).toOption.map fun (value, next) => (value.toInt, next.offset)

def run : IO Unit := do
  checkEncoded "uint32" uint32Vectors (fun v => Vlq.encodeUInt32 (UInt32.ofNat v.toNat)) readUInt32
  checkEncoded "int32" int32Vectors (fun v => Vlq.encodeInt32 (Int32.ofInt v)) readInt32
  checkEncoded "uint64" uint64Vectors (fun v => Vlq.encodeUInt64 (UInt64.ofNat v.toNat)) readUInt64
  checkEncoded "int64" int64Vectors (fun v => Vlq.encodeInt64 (Int64.ofInt v)) readInt64
  checkDecoded "uint32" uint32DecodeVectors readUInt32
  checkDecoded "int32" int32DecodeVectors readInt32
  checkDecoded "uint64" uint64DecodeVectors readUInt64
  checkDecoded "int64" int64DecodeVectors readInt64
  -- Eight continuation bytes and nothing after them: the ninth byte is missing.
  let eight := (List.replicate 8 (0x80 : UInt8)).toByteArray
  check (readUInt64 { data := eight } == none) "uint64: eight continuation bytes without a ninth"
  check (readInt64 { data := eight } == none) "int64: eight continuation bytes without a ninth"
  -- The encoded lengths agree with the closed forms on every vector.
  for (value, bytes) in uint32Vectors do
    check (Vlq.uint32Length value.toNat == bytes.length) s!"uint32Length {value}"
  for (value, bytes) in int32Vectors do
    check (Vlq.int32Length value == bytes.length) s!"int32Length {value}"
  for (value, bytes) in uint64Vectors do
    check (Vlq.uint64Length value.toNat == bytes.length) s!"uint64Length {value}"
  for (value, bytes) in int64Vectors do
    check (Vlq.int64Length value == bytes.length) s!"int64Length {value}"

end VlqPython

/-- Reads by access area and LID path: the item address bytes equal s7commplus
    `encode_item_address` (computed with s7commplus 53f6e23), and the value bytes follow
    `decode_pvalue_to_bytes`. -/
def testSymbolicRead : IO Unit := do
  let addressHex (area : UInt32) (lids : List UInt32) := toHex (ItemAddress.symbolic area lids).encode
  check (addressHex 0x8A0E005A [1] == "0088d0b8805a02937601") "DB90, LID 1 (its type-info RID)"
  check (addressHex 0x8A0E005A [0xA, 3] == "0088d0b8805a0393760a03") "DB90, a member of a struct"
  check (addressHex 82 [3, 0, 4] == "0052049d18030004") "the M area uses the controller sub-area"
  check (ItemAddress.symbolic (0x8A0E0000 + 7) [3, 2, 4] == ItemAddress.db 7 2 4)
    "an absolute read is the LID path [3, start, size]"
  check ((ItemAddress.symbolic 82 [3, 0, 4]).fieldCount == 7) "field count, as s7commplus counts it"
  check (toHex (PValue.int 0xFFFE).rawBytes == "fffe") "INT bytes"
  check (toHex (PValue.dint (-2)).rawBytes == "fffffffe") "DINT bytes, widened from its VLQ"
  check (toHex (PValue.udint 5).rawBytes == "00000005") "UDINT bytes, widened from its VLQ"
  check (toHex (PValue.lint (-1)).rawBytes == "ffffffffffffffff") "LINT bytes"
  check (toHex (PValue.real 0x3f800000).rawBytes == "3f800000") "REAL bytes"
  check (toHex (PValue.bool 1).rawBytes == "01") "BOOL bytes"
  check (toHex (Value.array DataType.int (hexBytes "00010002")).rawBytes == "00010002") "INT array bytes"

/-- Type-information lists (`TypeInfo`). The fixtures are the vartype and varname lists of
    two s7-ground-truth types (GT_Scratch_Std and the time type whose members start with
    TimeMin) in the EXPLORE reply of the type-information container (object 537, the
    request s7commplus `browse()` sends) of a CPU 1511-1 PN FW V2.9.9, captured on
    2026-12-07. s7commplus `parse_vartype_list` and `parse_varname_list` read the same
    elements and names. -/
def testTypeInfoLists : IO Unit := do
  -- POffsetInfoType sizes, as s7commplus `struct.calcsize` gives them
  check ((List.range 17).map offsetInfoSize ==
      [104, 4, 12, 20, 68, 32, 48, 96, 4, 12, 20, 68, 32, 48, 96, 40, 0]) "offset-info sizes"
  let vartypes (hex : String) := decodeVartypeList { data := hexBytes hex, offset := 0 }
  let varnames (hex : String) := decodeVarnameList { data := hexBytes hex, offset := 0 }
  let scratchAb := "00d40200008009000000b861d3e8018ac008000000000a000000b3d89e43018ac019000000000b0000004fceac7c058ac008020002000c0000002a9e9064078ac008040004000d000000141e3c2a088ac008080008000e00000035967396308ac0080c000c000f000000a8af7114038ac008140014001000000044d5edab139ac008140016001600000016000000110000006842608b3e9ac0080a000c002c0000002c000000120000008e9569f60b8ac00844004400130000005146b3ab018ac0084800480014000000890571f9078ac0084a004a000000"
  let scratchAc := "006905466c6167300005466c6167310007436f756e7465720005546f74616c0005526174696f00075072656369736500064c657474657200054c6162656c0006574c6162656c00084475726174696f6e000c416c61726d54726967676572000a416c61726d56616c7565000000"
  let timeAb := "00d0020000800900000047aa325e0b8ac000040000000a000000d76b0b360b8ac000080004000b000000f173cb9b0b8ac0000c0008000c0000007e3a1e720b8ac00010000c000d000000f0ee8c37098ac000440010000e000000602fb55f098ac000460012000f0000002cb0b52e098ac000480014001000000042e2fec30a8ac0001400160011000000d223c7ab0a8ac00018001a0012000000485fb3a90a8ac0001c001e0013000000560997c243cac00000000000200000002200000043000002181cd03da0bbcf3d28f3cf3d00000000005814000000c6c8aeaa43cac000000000002c0000002e00000043000002181cd03dd4f2cf3d54f3cf3d00000000150000008a57aedb43cac00000000000380000003a00000043000002181cd03d28f3cf3d2cf5cf3d000000000000"
  match vartypes scratchAb with
  | .ok (list, next) =>
    check (next.offset == (hexBytes scratchAb).size) "GT_Scratch_Std vartypes: whole list consumed"
    check (list.blocks.length == 1) "GT_Scratch_Std vartypes: one block"
    check (list.elements.map (·.lid) == (List.range 12).map (fun i => UInt32.ofNat (i + 9)))
      "GT_Scratch_Std vartypes: LIDs 9 to 20"
    check (list.elements.map (·.softdatatype) == [1, 1, 5, 7, 8, 48, 3, 19, 62, 11, 1, 7])
      "GT_Scratch_Std vartypes: software datatypes"
    check (list.elements.map (·.kind) == [8, 8, 8, 8, 8, 8, 8, 9, 9, 8, 8, 8])
      "GT_Scratch_Std vartypes: offset-info kinds"
    check (toHex list.encode == scratchAb) "GT_Scratch_Std vartypes re-encode byte for byte"
  | .error e => throw <| IO.userError s!"GT_Scratch_Std vartypes: {reprStr e}"
  match varnames scratchAc with
  | .ok (list, _) =>
    check (list.names.map (fun n => String.ofList (n.toList.map fun b => Char.ofNat b.toNat)) ==
      ["Flag0", "Flag1", "Counter", "Total", "Ratio", "Precise", "Letter", "Label", "WLabel",
        "Duration", "AlarmTrigger", "AlarmValue"]) "GT_Scratch_Std names"
    check (toHex list.encode == scratchAc) "GT_Scratch_Std names re-encode byte for byte"
  | .error e => throw <| IO.userError s!"GT_Scratch_Std names: {reprStr e}"
  match vartypes timeAb with
  | .ok (list, _) =>
    check (list.blocks.map List.length == [11, 2]) "the time type's vartypes span two blocks"
    check (list.elements.map (·.kind) == [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12])
      "the time type: Std and Struct offset infos"
    check (toHex list.encode == timeAb) "the time type's vartypes re-encode byte for byte"
  | .error e => throw <| IO.userError s!"time type vartypes: {reprStr e}"
  -- an empty list, and what the strict decoders refuse
  check (match vartypes "0000" with | .ok (list, _) => list.blocks.isEmpty | .error _ => false)
    "an empty vartype list"
  check (match varnames ("0005034142430100" ++ "0000") with | .ok _ => false | .error _ => true)
    "a name must be followed by a zero byte"
  -- a block length one byte short of its element: s7commplus reads past the block end
  check (match vartypes ("0013" ++ "00000000" ++ "0900000000000000018ac000" ++ "08000800" ++ "0000") with
    | .ok _ => false | .error _ => true) "an element must end at its block's end"
  check (match vartypes ("0014" ++ "00000000" ++ "0900000000000000018ac000" ++ "08000800" ++ "0000") with
    | .ok (list, _) => list.elements.length == 1 | .error _ => false) "one element in one block"

/-- A whole type object with both lists inside the object tree: the GT_Scratch_Opt type
    object (s7-ground-truth) from the EXPLORE reply of the type-information container of a
    CPU 1511-1 PN FW V2.9.9 (2026-12-07). s7commplus `parse_object` reads relation id
    3906512275, five attributes and the twelve members Flag0 to AlarmValue. -/
def gtScratchOptTypeObject : String :=
  "a1e8d8a593daa38b5e00044ea38b5f000801a384630017000006068c070004008c080004008c090004814000a3" ++
  "831a00058cbbc387b4ececdf70a3831c000b0001a3831d000400ab00d40200008009000000b861d3e8288ac000" ++
  "3a0000000a000000b3d89e43288ac0103b0000000b0000004fceac7c058ac000200002000c0000002a9e906407" ++
  "8ac000100004000d000000141e3c2a088ac000140008000e00000035967396308ac00008000c000f000000a8af" ++
  "7114038ac0003c0014001000000044d5edab139ac000140016003d00000016000000110000006842608b3e9ac0" ++
  "000a000c00220000002c000000120000008e9569f60b8ac00018004400130000005146b3ab288ac00053004800" ++
  "14000000890571f9078ac0001c004a000000ac006905466c6167300005466c6167310007436f756e7465720005" ++
  "546f74616c0005526174696f00075072656369736500064c657474657200054c6162656c0006574c6162656c00" ++
  "084475726174696f6e000c416c61726d54726967676572000a416c61726d56616c7565000000a2"

/-- `gtScratchOptTypeObject` decodes as one object tree with both lists. -/
def testTypeInfoTree : IO Unit := do
  let hex := gtScratchOptTypeObject
  let data := hexBytes hex
  let (items, next) ← match decodeTree { data, offset := 0 } with
    | .ok result => pure result
    | .error e => throw <| IO.userError s!"GT_Scratch_Opt type object: {reprStr e}"
  check (next.offset == data.size) "GT_Scratch_Opt type object: whole object consumed"
  check (toHex (encodeItems items) == hex) "GT_Scratch_Opt type object re-encodes byte for byte"
  let relationIds := items.filterMap fun item =>
    match item with
    | .objectStart relationId _ _ _ _ => some relationId
    | _ => none
  check (relationIds == [3906512275]) "GT_Scratch_Opt type object: one object, its relation id"
  let lids := items.filterMap fun item =>
    match item with
    | .vartypes list => some (list.elements.map (·.lid))
    | _ => none
  check (lids == [(List.range 12).map fun i => UInt32.ofNat (i + 9)])
    "GT_Scratch_Opt: one vartype list, LIDs 9 to 20"
  let names := items.filterMap fun item =>
    match item with
    | .varnames list => some list.names.length
    | _ => none
  check (names == [12]) "GT_Scratch_Opt: one varname list of twelve names"
  -- an AB element outside an object, or inside a struct, is refused
  check (match decodeTree { data := hexBytes ("ab" ++ "0000"), offset := 0 } with
    | .ok _ => false | .error _ => true) "a vartype list cannot start a tree"

/-- The type objects of an EXPLORE reply of the type-information container: the
    GT_Scratch_Opt type object of `testTypeInfoTree` inside a container object, behind a
    controller's ExploreId and IntegrityId and followed by the four fill bytes, as a
    CPU 1511-1 PN FW V2.9.9 sends them (2026-12-07). -/
def testTypeObjects : IO Unit := do
  let object := hexBytes gtScratchOptTypeObject
  let payload := hexBytes ("00" ++ "000000c9" ++ "05" ++ "a1" ++ "00000219" ++ "8419" ++ "00" ++ "00") ++
    object ++ hexBytes ("a2" ++ "00000000")
  match typeObjects payload true true with
  | .ok [type] =>
    check (type.relationId == 3906512275) "type object: relation id"
    check (type.vartypes.map (·.lid) == (List.range 12).map fun i => UInt32.ofNat (i + 9))
      "type object: LIDs 9 to 20"
    check (type.varnames.map nameText == ["Flag0", "Flag1", "Counter", "Total", "Ratio",
      "Precise", "Letter", "Label", "WLabel", "Duration", "AlarmTrigger", "AlarmValue"])
      "type object: names"
    check (type.vartypes.map (·.softdatatype) == [40, 40, 5, 7, 8, 48, 3, 19, 62, 11, 40, 7])
      "type object: software datatypes (BBOOL in an optimized block)"
  | .ok objects => throw <| IO.userError s!"type objects: {objects.length}, expected 1"
  | .error e => throw <| IO.userError s!"type objects: {e}"
  check (nameText (ByteArray.mk #[0x41, 0xff, 0x42]) == "A�B") "an invalid UTF-8 byte reads as U+FFFD"
  -- a refused EXPLORE
  check (match typeObjects (hexBytes "8020ab001992fff4") true true with
    | .ok _ => false | .error _ => true) "a nonzero return value is an error"

/-- A vartype element built for a test: LID, software datatype, offset-info selector and
    offset-info bytes. -/
def testElement (lid : UInt32) (softdatatype : UInt8) (selector : Nat) (info : ByteArray) :
    VartypeElement :=
  { header := uint32LE lid ++ uint32LE 0 ++ bytes #[softdatatype, UInt8.ofNat (selector * 16), 0, 0],
    offsetInfo := info }
where
  uint32LE (value : UInt32) : ByteArray :=
    bytes #[value.toUInt8, (value >>> 8).toUInt8, (value >>> 16).toUInt8, (value >>> 24).toUInt8]

def le32 (value : Int) : ByteArray :=
  let n := (if value < 0 then value + 2 ^ 32 else value).toNat
  bytes #[UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)]

def zeros (count : Nat) : ByteArray := ByteArray.mk (Array.replicate count 0)

/-- A controller that lists two data blocks with types, for `testProgramCatalog`: the block of
    type 78 holds a struct of type 79. `modified` is the time of type 78, `alone` whether it is
    given when asked for alone, and the session is the list of objects explored. -/
def fakeProgram (blockName : String) (modified : ByteArray) (alone : Bool) :
    SessionOps (List UInt32) (Except IO.Error) :=
  let block (n : UInt32) (name : String) : List Item :=
    [.objectStart (0x8A0E0000 + n) 2574 0 0 0, .attribute 233 (.scalar (.wstring name.toUTF8)),
     .attribute 2521 (.scalar (.udint n)), .objectEnd]
  let type (id : UInt32) (elements : List VartypeElement) (names : List String) (time : Option ByteArray) : List Item :=
    [.objectStart id 511 0 0 0] ++ (time.map fun time => Item.attribute 529 (.scalar (.blob 0 time))).toList ++
      [.vartypes { firstPrefix := ByteArray.empty, blocks := [elements] }, .varnames { firstPrefix := ByteArray.empty, blocks := [names.map String.toUTF8] }, .objectEnd]
  let outer := [testElement 5 17 12 (zeros 12 ++ le32 79 ++ zeros 16), testElement 6 5 8 (zeros 4)]
  let explored (id : UInt32) (attributes : List UInt32) : Option (List Item) :=
    if id == ObjectId.thePlcProgram then some (block 1 "A" ++ block 2 blockName)
    else if id == ObjectId.typeInfoContainer then
      some (type 78 outer ["s", "n"] (some modified) ++ type 79 [testElement 9 5 8 (zeros 4)] ["x"] none)
    else if id == 78 then some (type 78 outer ["s", "n"] (if alone || attributes.isEmpty then some modified else none))
    else if id == 79 then some (type 79 [testElement 9 5 8 (zeros 4)] ["x"] none)
    else none
  { readExchange := fun session request =>
      let id : UInt32 := if request.addresses == [ItemAddress.symbolic 0x8A0E0001 [1]] then 78 else 79
      pure (session, { returnValue := 0, values := [(1, .scalar (.rid id))], errors := [] })
    writeExchange := fun _ _ => throw (IO.userError "no writes")
    explore := fun session id attributes => match explored id attributes with
      | some items => pure (session ++ [id], items)
      | none => throw (IO.userError "refused")
    tryExplore := fun session id attributes => pure (session ++ [id], explored id attributes)
    getVariable := fun _ _ _ => throw (IO.userError "none")
    setVariable := fun _ _ _ _ => throw (IO.userError "none")
    qualifierForm := fun _ => .fixed
    frameOverhead := fun _ => 0
    request := fun _ _ => throw (IO.userError "none")
    sessionObject := fun _ => 0 }

/-- Browsing some blocks, and noticing a changed program (`Browse`). -/
def testProgramCatalog : IO Unit := do
  let time (n : UInt8) := bytes #[n]
  let ops := fakeProgram "B" (time 1) true
  let names (answer : Except IO.Error (List UInt32 × List Tag)) :=
    answer.toOption.map fun (asked, tags) => (asked, tags.map (·.name))
  check (names (ops.tagsOf [] [.number 1]) == some ([ObjectId.thePlcProgram, 78, 79], ["A.s.x", "A.n"]))
    "one block: its type, then its members' types"
  check (names (ops.tagsOf [] [.name "B", .number 2]) == some ([ObjectId.thePlcProgram, 79], ["B.x"]))
    "one block by name and number"
  check (names (ops.tagsOf [] [.name "C"]) == none && names (ops.tagsOf [] [.number 0]) == none)
    "an unknown block, and a number that is none"
  let (_, catalog) ← IO.ofExcept (ops.readCatalog [])
  check (catalog.tags.map (·.name) == ["A.s.x", "A.n", "B.x"] && catalog.times == [(78, time 1)]) "the whole program"
  let refreshed (now : SessionOps (List UInt32) (Except IO.Error)) (catalog : ProgramCatalog) :=
    (now.refreshCatalog [] catalog).toOption
  check ((refreshed ops catalog).map (fun (asked, fresh) => (asked, fresh.isNone)) ==
    some ([ObjectId.thePlcProgram, 78], true)) "nothing changed: the list and one time"
  check ((refreshed (fakeProgram "C" (time 1) true) catalog).bind (·.2) |>.any fun fresh =>
    fresh.tags.map (·.name) == ["A.s.x", "A.n", "C.x"]) "a renamed block"
  check ((refreshed (fakeProgram "B" (time 2) true) catalog).bind (·.2) |>.any (·.times == [(78, time 2)]))
    "a changed type"
  match (refreshed (fakeProgram "B" (time 1) false) catalog).bind (·.2) with
  | none => check false "a type that no longer gives its time counts as changed"
  | some fresh =>
    check (fresh.times.isEmpty && fresh.silent == [78]) "a silent type is left out"
    check ((refreshed (fakeProgram "B" (time 1) false) fresh).any (·.2.isNone)) "and checked by the block list only"
  IO.println "browsing some blocks and program changes: ok"

/-- The tags of a program (`TagTree`): the members of the GT_Scratch_Opt type object, and
    arrays built to s7commplus `parse_offset_info`'s layouts. -/
def testTags : IO Unit := do
  let payload := hexBytes ("00" ++ "000000c9" ++ "05" ++ "a1" ++ "00000219" ++ "8419" ++ "00" ++ "00") ++
    hexBytes gtScratchOptTypeObject ++ hexBytes ("a2" ++ "00000000")
  let scratch ← match typeObjects payload true true with
    | .ok types => pure types
    | .error e => throw <| IO.userError e
  let gt : UInt32 := 3906512275
  let roots : List Root := [("DB", 0x8A0E0001, gt)]
  let lids (types : List TypeObject) (roots : List Root) (name : String) : Option (List UInt32) :=
    (resolveTag types roots name).toOption.map (·.lids)
  check (lids scratch roots "DB.Flag0" == some [9]) "Flag0 is LID 9"
  check (lids scratch roots "DB.Counter" == some [11]) "Counter is LID 11"
  check (lids scratch roots "DB.WLabel" == some [17]) "a WSTRING (selector 9) is a scalar"
  for bad in ["DB.Nope", "DB.Counter[1]", "DB.Counter.Bit", "DB.", "DB", "", "DC.Counter", "DB.Counter."] do
    check (lids scratch roots bad == none) s!"{bad} is no tag"
  let tags := programTags scratch roots
  check (tags.map (·.name) == ["DB.Flag0", "DB.Flag1", "DB.Counter", "DB.Total", "DB.Ratio",
    "DB.Precise", "DB.Letter", "DB.Label", "DB.WLabel", "DB.Duration", "DB.AlarmTrigger", "DB.AlarmValue"])
    "GT_Scratch_Opt has twelve tags, in order"
  -- the addresses s7commplus browse() gives: STRING[20] Label and WSTRING[10] WLabel behind the numbers
  check (tags.map (·.optimized) == [58, 59, 32, 16, 20, 8, 60, 61, 34, 24, 83, 28]) "optimized byte addresses"
  check (tags.map (·.standard) == [0, 0, 2, 4, 8, 12, 20, 22, 44, 68, 72, 74]) "standard byte addresses"
  check (tags.map (·.standardBit) == tags.map fun _ => 0) "a BBOOL has no standard bit"
  check ((tags.filter (·.stringLength != 0)).map (fun t => (t.name, t.stringLength)) == [("DB.Label", 20), ("DB.WLabel", 10)])
    "declared lengths"
  check ((programTags scratch roots).all fun tag => (resolveTag scratch roots tag.name).toOption == some tag)
    "every tag resolves to itself"
  let unnamed : TypeObject :=
    { relationId := 78
      vartypes := [testElement 5 17 12 (zeros 12 ++ le32 3906512275 ++ zeros 16)]
      varnames := [ByteArray.empty] }
  check (lids (unnamed :: scratch) [("DB", 1, 78)] "DB..Counter" == some [5, 11])
    "a member without a name, as s7commplus writes it (`..`)"
  -- arrays: a DINT[-2..2] (selector 10), a BOOL[0..2, 1..2] (selector 11), and an array
  -- of two GT_Scratch_Opt structs from index 1 (selector 13), 76 bytes each in standard access
  let dints := testElement 30 7 10 (zeros 4 ++ le32 100 ++ le32 200 ++ le32 (-2) ++ le32 5)
  let bools := testElement 31 1 11 (zeros 4 ++ le32 120 ++ le32 220 ++ le32 6 ++ le32 6 ++
    le32 0 ++ le32 1 ++ zeros 16 ++ le32 3 ++ le32 2 ++ zeros 16)
  let structs := testElement 32 17 13 (zeros 4 ++ le32 300 ++ le32 400 ++ le32 1 ++ le32 2 ++ zeros 4 ++ le32 84 ++
    le32 3906512275 ++ zeros 16)
  let holder : TypeObject :=
    { relationId := 77
      vartypes := [dints, bools, structs]
      varnames := ["Dints", "Bools", "Items"].map String.toUTF8 }
  let types := holder :: scratch.map fun type => { type with tcomSize := 76 }
  let roots : List Root := [("DB.1", 0x8A0E0001, 77)]
  check (lids types roots "DB.1.Dints[-2]" == some [30, 0]) "the first element of an array from -2"
  check (lids types roots "DB.1.Dints[2]" == some [30, 4]) "the last element of an array from -2"
  -- s7commplus labels a multi-dimensional element last dimension first: [i1, i0]
  check (lids types roots "DB.1.Bools[1,0]" == some [31, 0]) "BOOL[0,1] (first row)"
  check (lids types roots "DB.1.Bools[2,1]" == some [31, 9]) "BOOL rows start on multiples of 8"
  check (lids types roots "DB.1.Items[2].Counter" == some [32, 1, 1, 11]) "a member of a struct element"
  for bad in ["DB.1.Dints[3]", "DB.1.Dints", "DB.1.Bools[1]", "DB.1.Items[1]", "DB.1.Dints[02]", "DB.1.Dints[ 2]",
      "DB.1.Dints[2", "DB.1.Dints[2]]", "DB.1.Dints[+2]", "DB.1.Bools[2,3]"] do
    check (lids types roots bad == none) s!"{bad} is no tag"
  let tags := programTags types roots
  check ((tags.take 8).map (·.name) == ["DB.1.Dints[-2]", "DB.1.Dints[-1]", "DB.1.Dints[0]", "DB.1.Dints[1]",
    "DB.1.Dints[2]", "DB.1.Bools[1,0]", "DB.1.Bools[1,1]", "DB.1.Bools[1,2]"]) "elements are labelled as s7commplus does"
  check ((tags.take 5).map (fun t => (t.optimized, t.standard)) == [(100, 200), (104, 204), (108, 208), (112, 212), (116, 216)])
    "a DINT element every four bytes"
  let elements := (tags.drop 5).take 6
  check (elements.map (·.lids) == [[31, 0], [31, 1], [31, 2], [31, 8], [31, 9], [31, 10]])
    "BOOL access ids skip to the next row"
  check (elements.map (fun t => (t.standard, t.standardBit)) == [(220, 0), (220, 1), (220, 2), (221, 0), (221, 1), (221, 2)])
    "BOOLs of standard access are packed, each row from a new byte"
  check (elements.all (·.dimensions == [(0, 3), (1, 2)])) "the dimensions of the array"
  match resolveTag types roots "DB.1.Items[2].Counter" with
  | .ok tag => check (tag.optimized == 300 + 84 + 32 && tag.standard == 400 + 76 + 2) "a member of the second struct"
  | .error e => throw <| IO.userError e
  check (tags.length == 5 + 6 + 2 * 12 && countTags types roots == tags.length) "every element and member is a tag"
  check (tags.all fun tag => (resolveTag types roots tag.name).toOption == some tag) "every tag resolves to itself"
  check (decide (TypesRegular types)) "the test types meet the theorems' condition"
  check (accessSequence 0x8a0e005a [32, 1, 1, 11] == "8A0E005A.20.1.1.B") "access sequence in hex"
  -- structs and arrays as paths
  check ((tagsInside types roots "DB.1.Items[2]").length == 12 && (tagsInside types roots "DB.1.Items").length == 24 &&
    tagsInside types roots "DB.1" == tags && (tagsInside types roots "DB.1.Item").isEmpty &&
    (tagsInside types roots "DB.1.Items[2].Counter").isEmpty) "the tags inside a struct, an array and a block"
  let below (path : String) : Option (List (String × Bool)) :=
    (symbolChildren types roots path).toOption.map (·.map fun node => (node.name, node.hasChildren))
  check (below "" == some [("DB.1", true)] && below "DB.1" == some [("DB.1.Dints", true), ("DB.1.Bools", true), ("DB.1.Items", true)])
    "one level below a program and a block"
  check (below "DB.1.Items" == none && (below "DB.1.Items[1]").map (·.length) == some 12 && below "DB.1.Dints[-2]" == some [])
    "an array is no path, its element is one"
  check ((symbolCount types roots "DB.1.Items").toOption == some 24 && (symbolCount types roots "DB.1.Items[3]").toOption == none)
    "tags counted below a path"
  check ((symbolLeaves types roots "DB.1.Dints[1]").toOption.map (·.map (·.name)) == some ["DB.1.Dints[1]"]) "a tag is its own leaf"
  -- values by name
  let plan (name : String) : Option ValuePlan := (planValue types roots name).toOption
  check ((plan "DB.1.Nope").isNone && (plan "DB.1.Dints[3]").isNone) "no value for an unknown name"
  match plan "DB.1.Dints", plan "DB.1.Items[1].Counter" with
  | some array, some counter =>
    check (!array.leaf && array.tags.length == 5 && counter.leaf) "an array and a tag"
    let raws := (List.range 5).map fun i => [0, 0, 0, UInt8.ofNat i]
    match array.assemble raws with
    | some value =>
      check ((array.encode value).map (·.map (·.2)) == some raws) "an array is written back as it was read"
      check ((encodeValues [array] [value]).toOption.map (·.length) == some 5) "one write per element"
      check ((encodeValues [array, array] [value, value]).toOption.isNone) "no tag is written twice"
      check ((encodeValues [counter] [value]).toOption.isNone) "an array is no value of a tag"
    | none => check false "an array of five DINTs"
  | _, _ => check false "names of values"
  check (valueBlocks [(1, "DB", 1), (2, "DB.a", 2), (3, "DBx", 3)] ["DB.a.b"] == [(1, "DB", 1), (2, "DB.a", 2)] &&
    valueBlocks [(1, "DB", 1), (2, "DB.a", 2), (3, "DBx", 3)] ["DB"] == [(1, "DB", 1), (2, "DB.a", 2)])
    "the blocks that can hold a name or something inside it"
  -- names that hold a `.` or `[`: found as long as only one path gives them
  let int (lid : UInt32) := testElement lid 5 8 (zeros 4)
  let part : TypeObject := { relationId := 80, vartypes := [int 1], varnames := ["b".toUTF8] }
  let dotted (names : List String) : TypeObject :=
    { relationId := 79
      vartypes := [testElement 7 17 12 (zeros 12 ++ le32 80 ++ zeros 16), int 8]
      varnames := names.map String.toUTF8 }
  let roots : List Root := [("DB", 0x8A0E0001, 79)]
  let plain := [dotted ["s.x", "y[1]"], part]
  check (onePathPerName plain roots && lids plain roots "DB.s.x.b" == some [7, 1] && lids plain roots "DB.y[1]" == some [8])
    "member names may hold a dot or a bracket"
  let twice := [dotted ["a", "a.b"], part]
  check (!onePathPerName twice roots && lids twice roots "DB.a.b" == none) "a name with two paths is refused"
  check ((programTags twice roots).map (·.name) == ["DB.a.b", "DB.a.b"]) "both tags are listed"
  check (tagBlocks [(1, "DB", 1), (2, "DB.a", 2), (3, "D", 3)] ["DB.a.b"] == [(1, "DB", 1), (2, "DB.a", 2)])
    "the blocks that can hold a tag"

/-- An integer's text is read back; what `String.toInt?` refuses is refused. -/
def testIntText : IO Unit := do
  for text in ["0", "-7", "12", "007", "1_000", "-", "", "+1", "_1", "1_", "1__0", "a", "--1", " 1"] do
    check (parseIntChars text.toList == text.toInt?) s!"{text} is read as String.toInt? reads it"

/-- Arrays with flags `0x90`: a CPU 1512SP F-1 PN FW V1.8.4 read GT_Scratch_Opt.Label
    (STRING[20]) and .WLabel (WSTRING[10]) as USINT and UINT arrays with the `0x80` bit
    set (2026-12-06). The payloads follow the response header; s7commplus read the same
    bytes. -/
def testArrayFlag80 : IO Unit := do
  let label := "14077363726174636800000000000000000000000000"
  let wlabel := "000a00070073006300720061007400630068000000000000"
  let integrity := responseIntegrity .controller .s71500 FunctionCode.getMultiVariables
  let value (payload : String) : Option Value :=
    match decodeWithIntegrity integrity decodeReadReply (hexBytes payload) with
    | .ok reply => match reply.values with
      | [(1, value)] => if reply.errors.isEmpty then some value else none
      | _ => none
    | .error _ => none
  check (value ("00" ++ "01" ++ "900216" ++ label ++ "00" ++ "00" ++ "61" ++ "00000000") ==
      some (.array DataType.usint (hexBytes label))) "a STRING read as a 0x90 USINT array"
  check (value ("00" ++ "01" ++ "90030c" ++ wlabel ++ "00" ++ "00" ++ "63" ++ "00000000") ==
      some (.array DataType.uint (hexBytes wlabel))) "a WSTRING read as a 0x90 UINT array"
  -- the same array with flags 0x10 decodes to the same value; the encoder writes 0x10
  let decode (hex : String) := (decodeValue { data := hexBytes hex, offset := 0 }).toOption.map (·.1)
  check (decode ("900216" ++ label) == decode ("100216" ++ label)) "0x90 and 0x10 arrays agree"
  check (toHex (Value.array DataType.usint (hexBytes label)).encode == "100216" ++ label)
    "the encoder writes 0x10"
  -- an address array, as an S7-1500 sends its project languages
  check (decode ("200216" ++ label) == decode ("100216" ++ label)) "0x20 and 0x10 arrays agree"
  check (decode ("300216" ++ label)).isNone "other array kinds are refused"
  check (decode ("b00216" ++ label)).isNone "flags 0xb0 are refused"

/-- A comparable form of per-item read results. -/
def keyList (results : List ItemResult) : Option (List (Option Value × Option UInt64)) :=
  some (results.map fun | .ok value => (some value, none) | .error code => (none, some code))

def keys (results : Except DecodeError (List ItemResult)) : Option (List (Option Value × Option UInt64)) :=
  results.toOption.bind keyList

def errorOf (result : Except String α) : Option String :=
  match result with
  | .ok _ => none
  | .error message => some message

/-- Several items per request, and batches split over several requests. Every payload
    and every split equals s7commplus's (`_build_read_payload`, `_build_write_payload`,
    `_build_multi_symbolic_read_payload`, `_build_multi_symbolic_write_payload`,
    `_request_chunks` and `_request_frame_overhead`, computed with s7commplus 565329e); a
    long batch is compared through the SHA-256 of its concatenated payloads. -/
def testMultiItem : IO Unit := do
  check (requestFrameOverhead false false == 22 && requestFrameOverhead true true == 60 &&
    requestFrameOverhead true false == 27) "frame overheads: plain, SessionKey, TLS"
  let payloads (requests : List ReadRequest) := requests.map (·.encode none)
  let writePayloads (requests : List WriteRequest) := requests.map (·.encode none)
  let digest (parts : List ByteArray) := toHex (Sha256.hash (parts.foldl (· ++ ·) ByteArray.empty))
  let sizes (parts : List ByteArray) := parts.map (·.size)
  let reads (ranges : List (UInt16 × UInt32 × UInt32)) :=
    ranges.map fun (db, start, size) => ItemAddress.db db start size
  -- one request with three items, the last for a missing DB
  match planReads {} 22 .fixed (reads [(1, 0, 4), (7, 2, 2), (99, 0, 1)]) with
  | .ok [request] =>
    check (toHex (request.encode none) == "0000000003150088d0b880010493760300040088d0b8800704937603" ++
      "02020088d0b88063049376030001000004e88969001200000000896a001300896b00040000000000000000")
      "three DB reads in one request"
  | _ => throw <| IO.userError "three DB reads: one request"
  match planWrites {} 22 .fixed [(ItemAddress.db 1 0 2, .scalar (.blob 0 (hexBytes "aabb"))),
      (ItemAddress.db 7 1 3, .scalar (.blob 0 (hexBytes "010203")))] with
  | .ok [request] =>
    check (toHex (request.encode none) == "00000000020e0088d0b880010493760300020088d0b88007049376030103" ++
      "0100140002aabb020014000301020300000004e88969001200000000896a001300896b00040000000000000000")
      "two DB writes in one request"
  | _ => throw <| IO.userError "two DB writes: one request"
  match planReads {} 22 .fixed [ItemAddress.symbolic 0x8A0E005A [0xA, 3], ItemAddress.symbolic 82 [3, 0, 4]] with
  | .ok [request] =>
    check (toHex (request.encode none) == "00000000020d0088d0b8805a0393760a030052049d18030004000004e889" ++
      "69001200000000896a001300896b00040000000000000000") "two reads by LID path in one request"
  | _ => throw <| IO.userError "two reads by LID path: one request"
  match planWrites {} 22 .vlq [(ItemAddress.symbolic 0x8A0E0001 [3, 0, 2], .scalar (.blob 0 (hexBytes "aabb"))),
      (ItemAddress.symbolic 0x8A0E005A [0xA], .scalar (.int 5))] with
  | .ok [request] =>
    check (toHex (request.encode none) == "00000000020c0088d0b880010493760300020088d0b8805a0293760a01" ++
      "00140002aabb020007000500000004e88969001200000000896a001300896b0004000000000000")
      "a BLOB and an INT written by LID path in one request"
  | _ => throw <| IO.userError "two writes by LID path: one request"
  match planReads {} 22 .fixed (reads [(1, 0, 4)]) with
  | .ok [request] =>
    check (toHex (request.encode none) == "0000000001070088d0b88001049376030004000004e889690012000000" ++
      "00896a001300896b00040000000000000000") "a batch of one item is the one-item request"
  | _ => throw <| IO.userError "a batch of one item: one request"
  check ((planReads {} 22 .fixed []).toOption.map List.length == some 0) "an empty batch sends nothing"
  -- splits
  let reads120 := reads ((List.range 120).map fun i =>
    (UInt16.ofNat (1 + i % 3), UInt32.ofNat i, UInt32.ofNat (1 + i % 5)))
  let checkReads (label : String) (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
      (addresses : List ItemAddress) (counts : List Nat) (bytes : List Nat) (sha : String) : IO Unit := do
    match planReads limits overhead form addresses with
    | .ok requests =>
      check (requests.map (·.addresses.length) == counts) s!"{label}: items per request"
      check (sizes (payloads requests) == bytes) s!"{label}: payload sizes"
      check (digest (payloads requests) == sha) s!"{label}: payloads"
    | .error message => throw <| IO.userError s!"{label}: {message}"
  checkReads "120 reads, 50 items a request" {} 22 .fixed reads120 [50, 50, 20] [636, 636, 276]
    "00817d5d95c5bd19178d2736a5e7b8b1a793e6e80c035f592426e2e4a77fad5d"
  checkReads "120 reads, no limits" { maxItems := 0, maxRequestBytes := 0 } 22 .fixed reads120 [120] [1476]
    "5fa7cc0043e67914ac77a03783e960b09ff128807a5fe83c082eca94014880fd"
  checkReads "120 reads, 900 bytes" { maxItems := 0 } 22 .fixed reads120 [70, 50] [876, 636]
    "0fe2aae3124ebfdfd21deacd3b6c52c434e4ce23b5a6ae35c82db1226b583889"
  checkReads "120 reads, 7 items" { maxItems := 7, maxRequestBytes := 0 } 22 .fixed reads120
    (List.replicate 17 7 ++ [1]) (List.replicate 17 119 ++ [47])
    "511200244f0ba7e171de45bd8916584646b82817085c86c40c166841e95af631"
  -- the estimate takes 19 items, but the field count grows to two bytes: trimmed to 18
  checkReads "40 reads, 285 bytes" { maxItems := 0, maxRequestBytes := 285 } 22 .fixed
    (reads ((List.range 40).map fun i => (1, UInt32.ofNat i, 1))) [18, 18, 4] [251, 251, 83]
    "a8505fdc7387d60708ce7f0e10cca20c76ecfb3f3d2a347b9a6b12938d3d83be"
  match planReads { maxRequestBytes := 72 } 22 .fixed (reads [(1, 0, 4), (7, 2, 2)]) with
  | .ok requests => check (requests.map (·.addresses.length) == [1, 1]) "two items that fit only alone"
  | .error message => throw <| IO.userError message
  checkReads "100 reads by long LID paths" {} 22 .vlq
    ((List.range 100).map fun i => ItemAddress.symbolic (UInt32.ofNat (0x8A0E0000 + i))
      ((List.range 10).map (fun k => UInt32.ofNat (0xA + k)) ++ [UInt32.ofNat (i * 1000)]))
    [39, 38, 23] [874, 870, 540] "944811302e26ba5d1c0008bb4b8783f479991456cd58d5dbb03ecc07c573cf8d"
  let writes30 := (List.range 30).map fun i =>
    (ItemAddress.db 7 (UInt32.ofNat (40 * i)) 40,
      Value.scalar (.blob 0 ((List.range 40).map fun j => UInt8.ofNat ((i + j) % 256)).toByteArray))
  match planWrites {} 60 .vlq writes30 with
  | .ok requests =>
    check (requests.map (·.addresses.length) == [13, 13, 4]) "30 writes of 40 bytes, SessionKey: items"
    check (sizes (writePayloads requests) == [784, 788, 266]) "30 writes: payload sizes"
    check (digest (writePayloads requests) ==
      "9c087cdee81a4f1a055a87c2ed2128381cbeef5330d7d6ac4cdd18241daed786") "30 writes: payloads"
  | .error message => throw <| IO.userError message
  check (errorOf (planWrites {} 22 .fixed [(ItemAddress.db 7 0 10, .scalar (.blob 0 (ByteArray.mk (Array.replicate 10 0)))),
      (ItemAddress.db 7 0 1000, .scalar (.blob 0 (ByteArray.mk (Array.replicate 1000 0))))]) ==
    some ("item 2 alone needs a 1077-byte request, over max_request_bytes=900; " ++
      "split the value or raise max_request_bytes")) "an item too large for any request is refused"
  -- per-item results of a read
  let blob (hex : String) : Value := .scalar (.blob 0 (hexBytes hex))
  let readReply : ReadReply := { returnValue := 0, values := [(1, blob "01"), (3, blob "03")], errors := [(2, 7)] }
  check (keys (readReply.itemResults 3) == keyList [.ok (blob "01"), .error 7, .ok (blob "03")]) "read results in item order"
  let refused : ReadReply := { returnValue := 0xA027A6000054FFFC, values := [], errors := [] }
  check (keys (refused.itemResults 2) == keyList [.error 0xA027A6000054FFFC, .error 0xA027A6000054FFFC])
    "a read refused as a whole fails every item"
  check (keys (({ returnValue := 5, values := [(1, blob "01")], errors := [] } : ReadReply).itemResults 1) ==
    keyList [.error 5]) "a non-zero return value without a failed item refuses the request"
  check (keys (({ readReply with returnValue := 0x20278000009A0013 } : ReadReply).itemResults 3) ==
    keyList [.ok (blob "01"), .error 7, .ok (blob "03")]) "with a failed item, the other values stand"
  check (keys (batchReadResults [(3, readReply), (2, refused)]) ==
    keyList [.ok (blob "01"), .error 7, .ok (blob "03"), .error 0xA027A6000054FFFC, .error 0xA027A6000054FFFC])
    "a batch read's results, request by request"
  check (({ readReply with errors := [(4, 7)] } : ReadReply).itemResults 3).toOption.isNone
    "a read reply naming an item outside the request is refused"
  -- per-item errors of a write
  check ((({ returnValue := 0, errors := [(2, 7)] } : WriteReply).itemErrors 3).toOption == some [none, some 7, none])
    "write errors in item order"
  check ((({ returnValue := 0x202C800000E50013, errors := [(1, 9)] } : WriteReply).itemErrors 2).toOption == some [some 9, none])
    "a partial error lists the refused items"
  check ((({ returnValue := 0x202C800000E50013, errors := [] } : WriteReply).itemErrors 2).toOption ==
    some [some 0x202C800000E50013, some 0x202C800000E50013]) "a partial error without items refuses all"
  check ((({ returnValue := 0x8000, errors := [(1, 9)] } : WriteReply).itemErrors 2).toOption == some [some 0x8000, some 0x8000])
    "any other return value refuses every item"
  check (({ returnValue := 0, errors := [(1, 9), (1, 9)] } : WriteReply).itemErrors 2).toOption.isNone
    "a write reply naming an item twice is refused"
  check (({ returnValue := 0, errors := [(3, 9)] } : WriteReply).itemErrors 2).toOption.isNone
    "a write reply naming an item outside the request is refused"
  check (writeInterrupted 50 50 120 (IO.userError "timeout") == "Write interrupted after 50 of 120 items " ++
    "were answered: items 51-100 may or may not have been written and items 101-120 were not sent (timeout)")
    "the interrupted-write message"

/-- Return values print in upper-case hex, and a CreateObject reply without an object id
    says why when its return value does: SERVICE_TLS_ONLY from a PLC that accepts only
    TLS sessions (s7commplus tests/test_s7_v2.py, gijzelaerr/s7commplus-python#34). -/
def testReturnValues : IO Unit := do
  -- the access-denied value a real PLC returned on 2026-12-12, printed in decimal before
  check (showCode 12678902887027113884 == "0xAFF4830002ECFF9C") "a return value prints in hex"
  check (showCode 0 == "0x0") "zero prints as 0x0"
  let tlsOnly : UInt64 := 0x800000000000FDF8
  check (omsFailure tlsOnly serviceTlsOnly) "SERVICE_TLS_ONLY is a failed OMS result"
  check (!omsFailure 0x000000000000FDF8 serviceTlsOnly) "without the failure flag it is not"
  check (!omsFailure 0x800000010000FDF8 serviceTlsOnly) "from another source it is not"
  let refusal := Vlq.encodeUInt64 tlsOnly ++ bytes #[0]
  check (decodeCreateObjectReply refusal).toBool.not "the refusal carries no object id"
  check ((decodeReturnValue refusal).toOption == some tlsOnly) "the refusal's return value decodes"
  match createObjectRefusal tlsOnly with
  | some message =>
    check ((message.splitOn "0x800000000000FDF8").length == 2) s!"the refusal names the value: {message}"
    check ((message.splitOn "accepts only TLS sessions").length == 2) s!"the refusal says TLS only: {message}"
  | none => check false "SERVICE_TLS_ONLY explains the refusal"
  match createObjectRefusal 0x8000000000000001 with
  | some message => check ((message.splitOn "TLS").length == 1) s!"another refusal does not mention TLS: {message}"
  | none => check false "a failed return value explains the refusal"
  check (createObjectRefusal 0 == none) "a zero return value explains nothing"
  -- a status, not a failure (a CPU 1512SP F-1 PN FW V2.6 answers a usable CreateObject so)
  check (createObjectRefusal 0x4000800000000011 == none) "a status explains nothing"
  check ((createObjectRefusal 0x00000000FFFFFF8F).any fun message =>
    (message.splitOn "SERVICE_TOO_MANY_SESSIONS").length == 2) "too many sessions is named"

/-- The command line both CLIs share: commands and limits. -/
def testCliCommands : IO Unit := do
  let parses (args : List String) : Bool := (Cli.parseCommand args).isSome
  check (parses ["read-tag", "DB1.a"]) "read-tag"
  check (parses ["read-tags", "DB1.a", "DB1.b[2]"]) "read-tags"
  check (parses ["symbols"] && parses ["type-info"] && parses ["type-of", "0x8A0E0001"]) "browsing commands"
  check (parses ["read-lids", "0x8A0E0001", "3", "0", "4"]) "read-lids"
  check (parses ["read-lids-multi", "0x8A0E0001:3:0:4", "0x8A0E0001:10"]) "read-lids-multi"
  check (parses ["write-lids-multi", "0x8A0E0007:3:0:2=0a0b"]) "write-lids-multi"
  check (parses ["read-multi", "1:0:4", "7:0:4"] && parses ["write-multi", "7:0:0102"]) "data-block batches"
  check (!parses ["read", "65536", "0", "1"]) "a data block number past 16 bits"
  check (!parses ["read-lids", "0x100000000", "1"]) "an area past 32 bits"
  check (!parses ["write-lids-multi", "0x8A0E0007:3=0"]) "an odd hex value"
  check (!parses ["read-tags"]) "read-tags needs a tag"
  match Cli.parseLimits ["127.0.0.1", "--max-items", "2", "102", "--max-request-bytes", "0", "browse"] with
  | some (limits, rest) =>
    check (limits.maxItems == 2 && limits.maxRequestBytes == 0) "limits anywhere"
    check (rest == ["127.0.0.1", "102", "browse"]) "limits removed"
  | none => check false "limits parse"
  check ((Cli.parseLimits ["browse"]).map (fun (limits, _) => (limits.maxItems, limits.maxRequestBytes)) ==
    some (50, 900)) "default limits"
  check (Cli.parseLimits ["--max-items", "x"]).isNone "a limit that is not a number"
  check (Cli.resultLine (.error 0xAFF4830002ECFF9C) == "error 0xAFF4830002ECFF9C") "item errors print in hex"

def writeTag (lid : UInt32) (softdatatype : UInt8) (name : String) : Tag :=
  { name, area := 0x8A0E0001, lids := [lid], softdatatype, optimized := 0, optimizedBit := 0, standard := 0,
    standardBit := 0, symbolCrc := 0, dimensions := [], stringLength := 0 }

/-- Typed tag writes: the write forms of s7commplus `write_tags` and the values built from
    raw bytes (s7commplus `encode_pvalue_typed`, `encode_pvalue_array`). -/
def testTypedWrites : IO Unit := do
  let encoded (softdatatype : UInt8) (data : ByteArray) : Option ByteArray := do
    let form ← writeForm softdatatype
    (typedValue form data).toOption.map Value.encode
  check (encoded 7 (hexBytes "fffffffe") == some (hexBytes "00087e")) "a DINT goes out as a signed VLQ"
  check (encoded 5 (hexBytes "1234") == some (hexBytes "00071234")) "an INT keeps its two bytes"
  check (encoded 1 (hexBytes "01") == some (hexBytes "000101")) "a BOOL is one byte"
  check (encoded 3 (hexBytes "41") == some (hexBytes "000241")) "a CHAR goes out as a USINT"
  check (encoded 19 (hexBytes "04024142") == some (hexBytes "10020404024142"))
    "a STRING goes out as a USINT array"
  check (encoded 62 (hexBytes "00020001") == some (hexBytes "10030200020001")) "a WSTRING goes out as a UINT array"
  check (encoded 62 (hexBytes "000200") == none) "a WSTRING of an odd byte count is refused"
  check (encoded 7 (hexBytes "0102") == none) "a DINT needs four bytes"
  check (encoded 17 (hexBytes "00") == none) "a STRUCT has no write form"
  check (writeForm 67 == none) "a DTL has no write form: it is written member by member"
  check ((tagWriteValues [writeTag 1 7 "DB.x"] [hexBytes "0102"]).toOption.isNone)
    "bytes that do not fit the form stop the batch"
  check ((tagWriteValues [writeTag 1 7 "DB.x", writeTag 2 3 "DB.c"]
      [hexBytes "00000001", hexBytes "41"]).toOption ==
    some [(0x8A0E0001, [1], .scalar (.dint 1)), (0x8A0E0001, [2], .scalar (.usint 0x41))])
    "each tag gets the value of its own form"

/-- Tag values: the bytes and refusals of s7commplus `values.decode` and `values.encode`. -/
def testTagValues : IO Unit := do
  let value (softdatatype : UInt8) (hex : String) :=
    (TagValues.decodeTagValue softdatatype (hexBytes hex).data.toList).map (·.text)
  let written (softdatatype : UInt8) (declared : Nat) (v : LeanS7.TagValue.Scalar) :=
    (TagValues.encodeTagValue softdatatype declared v).map fun raw => toHex (bytes raw.toArray)
  check (value 1 "02" == some "1") "any non-zero byte is a true BOOL"
  check (value 5 "fffe" == some "-2") "an INT is signed"
  check (value 4 "fffe" == some "65534") "a WORD is not"
  check (value 5 "fe" == none) "an INT needs two bytes"
  check (value 9 "ff62" == some "65378" && value 9 "ff63" == none) "a DATE ends on 2168-12-31"
  check (value 10 "05265bff" == some "86399999" && value 10 "05265c00" == none) "a TIME_OF_DAY is within a day"
  check (value 14 "2612281641470120" == some "2026:12:28:16:41:47:12:2") "a DATE_AND_TIME gets its own weekday"
  check (value 14 "2602291641470120" == none) "2026 has no 29 February"
  check (value 19 "0a024142" == some "4142" && value 19 "ff024142" == none) "a STRING holds 254 characters at most"
  check (value 62 "00020002d83dde00" == some "d83dde00") "a WSTRING takes a surrogate pair"
  check (value 62 "00020001d83dde00" == none) "but not half of one"
  check (value 17 "00" == none) "a STRUCT has no value of its own"
  check (written 19 4 (.chars [0x41, 0x42]) == some "040241420000") "a STRING is padded with zeros to its length"
  check (written 19 1 (.chars [0x41, 0x42]) == none) "a STRING longer than declared is refused"
  check (written 19 0 (.chars []) == none) "an unknown declared length is refused"
  check (written 62 2 (.wchars [0x41]) == some "0002000100410000") "a WSTRING is padded too"
  check (written 12 0 (.nat 9990) == some "0999" && written 12 0 (.nat 9991) == none)
    "an S5TIME takes whole steps of a time base"

/-- Structs and arrays: s7commplus `values.assemble` and `values.split`. -/
def testTagStructures : IO Unit := do
  let leaves : List (String × LeanS7.TagValue.Scalar) :=
    [("DB.s.n", .nat 7), ("DB.s.a[-1].x", .nat 1), ("DB.s.a[0].x", .nat 2)]
  match TagStructures.assemble "DB.s" leaves with
  | some tree@(.dict [(.member "n", .leaf (.nat 7)), (.member "a", .list [.dict [(_, .leaf (.nat 1))], _])]) =>
    let parts := ((TagStructures.split "DB.s" tree (leaves.map (·.1))).getD []).map fun
      | (name, .leaf value) => (name, value.text)
      | (name, _) => (name, "")
    check (parts == [("DB.s.n", "7"), ("DB.s.a[-1].x", "1"), ("DB.s.a[0].x", "2")])
      "a struct is taken apart into its leaves"
    check (TagStructures.split "DB.s" tree ["DB.s.n", "DB.s.a[0].x"]).isNone "an array needs all its elements"
  | _ => check false "a struct with an array"
  check (TagStructures.assemble "DB.s" [("DB.s.a", .nat 1), ("DB.s.a.b", .nat 2)]
    (α := LeanS7.TagValue.Scalar)).isNone "no leaf below a leaf"
  let dtl := ["YEAR", "MONTH", "DAY", "WEEKDAY", "HOUR", "MINUTE", "SECOND", "NANOSECOND"].zip
    [2026, 12, 30, 4, 6, 1, 4, 5000]
  match TagStructures.assemble "DB.t" (dtl.map fun (name, n) => ("DB.t." ++ name, LeanS7.TagValue.Scalar.nat n)) with
  | some (.moment m) => check (m == ⟨2026, 12, 30, 6, 1, 4, 5⟩) "a DTL is a date and time"
  | _ => check false "a DTL is a date and time"

/-- The subscription credit frame and the frame sorting of a waiting client. -/
def testSubscriptionClient : IO Unit := do
  let session : Session := { phase := .ready, sessionId := 0x3a5, sequence := 7 }
  match session.send (.subscriptionCredit 0x70000123 15) with
  | some (frame, _, next) =>
    check (frame == hexBytes ("7201003531000004f200000007000003a5747000012301881d0007000f000004e88969" ++
      "001200000000896a001300896b00040000000000000072010000"))
      "credit frame as s7commplus _build_subscription_credit_frame"
    check (next.sequence == 8) "a credit update takes a sequence number"
  | none => check false "credit update in a ready session"
  let response (sequence : String) := hexBytes ("72010010" ++ "32000004f20000" ++ sequence ++ "340000" ++ "72010000")
  check (match sortIncoming none 0x0105 (response "0105") with | .ok .reply => true | _ => false) "the reply"
  check (match sortIncoming none 0x0105 (response "0104") with | .ok .stale => true | _ => false) "a stale reply"
  check (match sortIncoming none 0x0105 (response "8105") with | .ok .reply => true | _ => false)
    "a reply 32768 ahead is not stale"
  let items := [(0x8A0E0007, [3, 0, 4]), (0x52, [1])].map subscriptionItem
  check (items ==
    [{ referenceId := 0, accessArea := 0x8A0E0007, symbolCrc := 0, accessSubArea := 2550, lids := [3, 0, 4] },
     { referenceId := 0, accessArea := 0x52, symbolCrc := 0, accessSubArea := 3736, lids := [1] }])
    "subscription items without a reference id, DB or controller sub-area"
  let ids (items : List Subscription.RefItem) := items.map (·.referenceId)
  let named (id : UInt32) := { subscriptionItem (0x52, [1]) with referenceId := id }
  check (ids (Subscription.numberItems (items ++ [named 9] ++ items)) == [1, 2, 9, 4, 5])
    "items without a reference id get their position"
  let groups (limit : Nat) (items : List Subscription.RefItem) :=
    (Subscription.subscriptionGroups 0x70000001 100 10 limit 0 items).toOption.map (·.map ids)
  let many := (List.range 100).map fun n => subscriptionItem (0x8A0E0007, [UInt32.ofNat (n + 1)])
  check (groups 0 many == some [(List.range 100).map fun n => UInt32.ofNat (n + 1)]) "no limit: one group"
  check ((groups 900 many).map (·.map List.length) == some [47, 47, 6]) "100 items need three subscriptions"
  check (groups 900 [named 2, named 0] == none) "an explicit id that is another item's position is refused"
  check (groups 900 [] == none && groups 100 many == none) "no items, or an item too large for a request"

/-- Alarms: the CreateObject and EXPLORE payloads s7commplus builds
    (`build_alarm_subscription_request`, `build_alarm_explore_request`), the record of the alarm
    object s7commplus's tests/test_s7_alarm.py builds, and the S7-1200 order-number check. -/
def testAlarms : IO Unit := do
  check (encodeAlarmSubscription { containerId := 0x70000002 } == hexBytes (
      "7000000200040000000000a17fffc00187690000a38169001517537562736372697074696f6e5f32" ++
      "313437343637323635a3883a000202a3876a00030000a3876b000900a38810000202a38811000101" ++
      "a3881820040388808480000000a38819000400a3881a000400a3881b000200a3881c000200a3881d" ++
      "0007000aa3881e0003ffffa15101000194660000a381690015125337704472697665725f416c6172" ++
      "6d696e67a3876d000203a3946310030a0000000000000000000000000000000000000000a3bc3320" ++
      "0301ffffa3bf75200400a3bf6d000101a4946400000008a2a200000000"))
    "alarm subscription as build_alarm_subscription_request(0x70000002)"
  check (encodeAlarmSubscription { containerId := 0x70000002, creditLimit := 0xFFFF, textsAndDomainFilter := false } ==
    hexBytes (
      "7000000200040000000000a17fffc00187690000a38169001517537562736372697074696f6e5f32" ++
      "313437343637323635a3883a000202a3876a00030000a3876b000900a38810000202a38811000101" ++
      "a3881820040388808480000000a38819000400a3881a000400a3881b000200a3881c000200a3881d" ++
      "0007ffffa3881e0003ffffa15101000194660000a381690015125337704472697665725f416c6172" ++
      "6d696e67a3876d000203a3946310030a0000000000000000000000000000000000000000a4946400" ++
      "000008a2a200000000"))
    "S7-1200 alarm subscription without the filters, credit limit -1"
  check (alarmExplorePayload == hexBytes "00000008946b010100000a946e946f9470947194759f6fbd058169bd6d951b0000000000")
    "alarm EXPLORE as build_alarm_explore_request()"
  let object := hexBytes (
      "a18a7e000194790000a3946e000d8a7e0001002a0000a3946f000203a3947000030100a39f6f0008" ++
      "01a3bd6d000411a381690015064d6f746f7231a3bd0500140003686d69a39471001700000a719b13" ++
      "001000000000075bcd159b141014060109747970652d696e666f9080800500000000000000000302" ++
      "000401000100010090a8817e0000000000000000030bfe093d46362b53322d473100a3951b4014a0" ++
      "9c80010004496e666fa09c80020011416c61726d204031256440204035257340a0a480020005416c" ++
      "65727400a2")
  match decodeTrees object.size { data := object } with
  | .ok (items, _) =>
    match alarmRecords items with
    | some [r] =>
      check (r.cpuAlarmId == 0x8a7e0001002a0000 && r.allStatesInfo == 3 && r.domain == 256 &&
        r.messageType == 1 && r.sequenceCounter == 17) "alarm integer fields"
      check (r.name == some "Motor1".toUTF8 && r.state == "coming" && r.timestamp == some 123456789 &&
        r.acknowledgeTimestamp == none && r.hmiInfo == "hmi".toUTF8) "alarm name, state and timestamps"
      check (r.associatedValues.length == 6) "associated values"
      check ((r.texts.map (·.languageId)) == [1031, 1033] &&
        (r.texts.map (·.alarmText)) == ["Alarm @1%d@ @5%s@".toUTF8, "Alert".toUTF8]) "alarm texts by language, raw"
      check ((AlarmText.shownTexts r).map (·.alarmText) == ["Alarm 4 =F6+S2-G1", "Alert"]) "alarm texts with their values"
      check ((AlarmText.shownTexts r (some [1033])).map (·.languageId) == [1033]) "alarm texts in one language"
    | _ => check false "one alarm record"
  | .error _ => check false "alarm object decodes"
  check (namesS71200 "1;6ES7 214-1AG40-0XB0 ;V4.2" && namesS71200 "  6AG1 212-1BE40-0XB0" &&
    !namesS71200 "1;6ES7 512-1SK01-0AB0 ;V2.9" && !namesS71200 "1;6ES7 SIM-01200-VPLC") "S7-1200 order numbers"

/-- Alarm text tokens, as Python's `%` operator fills them. -/
def testAlarmText : IO Unit := do
  let real (bits : Nat) : UInt32 × List UInt8 := (0x02000008, (List.range 4).map fun i => UInt8.ofNat (bits / 256 ^ (3 - i)))
  let values : List (UInt32 × List UInt8) :=
    [real 0x41AC0000, (0x02000006, [0, 0, 0x12, 0x34]), (0x02000007, [0xFF, 0xFF, 0xFF, 0xFB]), real 0x7F800000,
      real 0x3DCCCCCD, (0x02000001, [1]), (0x0200003D, [0x67, 0x3A])]
  let shows (text expected : String) : IO Unit := do
    let shown := String.ofList (AlarmText.fill values text.toList)
    check (shown == expected) s!"alarm text {text}: {shown}"
  shows "@0%8.2f@ °C, code @1%08X@" "   21.50 °C, code 00001234"
  shows "@2%+d@|@2%05d@|@2%-5d@|@2%5.3d@" "-5|-0005|-5   | -005"
  shows "@0%.0f@ @0%e@ @0%g@ @0%d@ @0%s@" "22 2.150000e+01 21.5 21 21.5"
  shows "@4%s@ @4%.3g@ @4%.20f@" "0.10000000149011612 0.1 0.10000000149011611938"
  shows "@5%d@ @5%s@ @6%s@ @1%#x@ @0%.1f%%@" "1 True 机 0x1234 21.5%"
  -- What a format cannot show keeps its token, and so does a value that was not sent.
  for text in ["@3%d@", "@0%x@", "@9%d@", "@1%d%d@", "@1d@", "@1%99999d@", "@0000000001%d@", "a@b.c"] do
    shows text text
  shows "@3%f@" "inf"
  shows "@1%b@" "1001000110100"
  let bad := String.ofList (AlarmText.utf8Text ⟨#[0x61, 0xE2, 0x82, 0x62, 0xFF, 0xC3, 0xB6]⟩)
  check (bad == "a\uFFFDb\uFFFDö") "invalid UTF-8 is replaced as Python replaces it"

/-- Inflate: stored, fixed and dynamic blocks and a preset-dictionary zlib stream, as
    Python's zlib decodes them. -/
def testInflate : IO Unit := do
  let result (r : Inflate.InflateResult) : String := match r with
    | .done output consumed => s!"done {String.ofList (output.toList.map fun b => Char.ofNat b.toNat)} {consumed}"
    | .truncated => "truncated"
    | .invalid message => s!"invalid {message}"
  check (result (Inflate.inflate ByteArray.empty (hexBytes "010300fcff616263")) == "done abc 8") "stored block"
  check (result (Inflate.inflate ByteArray.empty (hexBytes "cb48cdc9c957c8409000")) == "done hello hello hello 10")
    "fixed Huffman block with a back-reference"
  check (result (Inflate.inflate ByteArray.empty (hexBytes "cb48cdc9c957c840")) == "truncated") "truncated stream"
  check (result (Inflate.inflate ByteArray.empty (hexBytes "07")) == "invalid invalid block type") "block type 3"
  check (result (Inflate.inflate ByteArray.empty (hexBytes "010300fdff616263")) == "invalid invalid stored block lengths")
    "stored lengths that do not match"
  let dictionary := "<Comment Path=\"\">".toUTF8
  let expected := String.join (List.replicate 5 "<Comment Path=\"1\"><Comment Path=\"2\">")
  match Inflate.zlibPreset [ByteArray.empty, dictionary] (hexBytes "787d351e057cb3411530c410311a7c6a00") 0 with
  | some r => check (result r == s!"done {expected} 11") s!"preset-dictionary stream: {result r}"
  | none => check false "the dictionary is found by its Adler-32"
  check (Inflate.zlibPreset [ByteArray.empty] (hexBytes "787d351e057cb3411530c410311a7c6a00") 0).isNone
    "an unknown dictionary"

/-- Routing notifications to subscriptions, as s7commplus's `SubscriptionRegistry` does. -/
def testSubscriptionRegistry : IO Unit := do
  let note (sequence tick : Nat) (counter : Nat := 0) : SubscriptionRegistry.Note :=
    { subscriptionId := 7, changeCounter := counter, sequence, creditTick := tick }
  let script : List SubscriptionRegistry.Op :=
    [.route (note 0 0), .register 7 0 10 5 2, .route (note 1 0), .route (note 2 9), .route (note 5 0),
     .route (note 6 0 1), .diagnostics 7, .pop 7, .clear, .pending, .unregister 7, .route (note 7 0)]
  check (SubscriptionRegistry.runScript script == "n;r;m;m,15;m;n;d2/3/2;p7/0/2/9;c;s7/10/5/2;u;n;x1")
    s!"registry script: {SubscriptionRegistry.runScript script}"

/-- CPU control and the clock: the SetVariable payloads s7commplus sends
    (`_build_set_operating_state_payload`, `clock_write_payload`). -/
def testControl : IO Unit := do
  check (operatingStatePayload OperatingStateRequest.stop.code ==
      hexBytes "00000034019077000801000004e88969001200000000896a001300896b000400000000000000")
    "STOP request payload"
  check (operatingStatePayload OperatingStateRequest.run.code ==
      hexBytes "00000034019077000803000004e88969001200000000896a001300896b000400000000000000")
    "RUN request payload"
  check (clockWritePayload 1797292800000000000 ==
      hexBytes "00000032019275001018f14447755e0000000004e88969001200000000896a001300896b000400000000000000")
    "clock write of 2026-12-15 00:00 UTC"
  check (OperatingStateRequest.resetRetentive.target == none) "RESET_RETENTIVE is refused"
  check (OperatingStateRequest.stop.target == some .stop) "STOP leads to STOP"

/-- Session information from the handshake: OMS versions and the device string, as
    s7commplus `extract_session_oms_version` and `parse_device_string` read them. -/
def testSessionInfo : IO Unit := do
  let element (key value : UInt32) := udintElement key value
  let device := "1;6ES7 512-1SK01-0AB0 ;V1.8".toUTF8
  let ssv := structHeader 0x13a ++ element 315 384 ++ Vlq.encodeUInt32 319 ++ bytes #[0x00, 0x15] ++
    Vlq.encodeUInt32 (UInt32.ofNat device.size) ++ device ++ element 316 192 ++ bytes #[0x00]
  check (sessionOmsVersion ssv == some (384, some 192)) "the walk steps over the device string to ProjectOMS"
  check (sessionOmsVersion (structHeader 0x13a ++ element 315 448 ++ bytes #[0x00]) == some (448, none))
    "a missing ProjectOMS is none, not 0"
  check (sessionOmsVersion (bytes #[0x00, 0x04, 0x02]) == none) "a bare UDInt has no OMS versions"
  check (sessionOmsVersion (structHeader 0x13a ++ Vlq.encodeUInt32 320 ++ bytes #[0x10, 0x04, 0x00] ++
      element 315 64 ++ bytes #[0x00]) == none) "the walk stops at an element it cannot size"
  match deviceInfo ssv with
  | some info =>
    check (info.orderNumber == "6ES7 512-1SK01-0AB0" && info.firmware == "V1.8") "the fields are stripped"
    check (info.name == some "CPU 1512SP F-1 PN" && info.family == some "s7-1500-sp") "the table names the CPU"
  | none => check false "the device string parses"
  check ((parseDeviceString "1;;V1.0").isNone) "an empty order number is refused"
  check ((parseDeviceString "1;6ES7 999-9ZZ99-9ZZ9").isNone) "two fields are refused"
  check (((parseDeviceString "1;6ES7 999-9ZZ99-9ZZ9;x;V9").map (·.firmware)) == some "V9") "the firmware is the last field"
  check (pythonStrip "\u3000 x \u00a0" == "x") "strip removes what Python's isspace accepts"

def testXml : IO Unit := do
  let view (input : String) : String := match Xml.document input with
    | .ok e => s!"{e.tag} {e.attrs} {e.text} {e.children.map (·.tag)} {e.children.map (·.tail)}"
    | .error m => s!"error {m}"
  check (view "<?xml version='1.0'?>\r\n<a x=\"1&amp;\t2\">hi<!--c--> there<b/>t&#x41;<![CDATA[<z>]]></a>" ==
    "a [(x, 1& 2)] (some (hi there)) [b] [(some tA<z>)]") "XML document"
  check (view "<a x='&#9;'/>" == "a [(x, \t)] none [] []") "a character reference keeps its tab"
  check (view "<a><b></a>" == "error mismatched end tag") "mismatched end tag"
  check (view "<a x='1' x='2'/>" == "error duplicate attribute") "duplicate attribute"
  check (view "<a>]]></a>" == "error ']]>' in character data") "]]> in text"
  check (view "<a>&foo;</a>" == "error undefined entity") "undefined entity"
  check (view "<a/>x" == "error junk after the root element") "text after the root"
  check (view "<n:a/>" == "error unbound prefix") "an unbound prefix is refused"
  check (view "<a xmlns=\"u\" xmlns:p=\"v\" p:x=\"1\" y=\"2\"><b/></a>" ==
    "{u}a [({v}x, 1), (y, 2)] none [{u}b] [none]") "namespaces"
  let doc := "<Comments><Comment Path=\"52:51\"><DictEntry Language=\"en-US\">Speed</DictEntry>" ++
    "<DictEntry Language=\"de-DE\">Drehzahl</DictEntry></Comment><Comment UId=\"7\"><DictEntry>x</DictEntry>" ++
    "</Comment><Comment Path=\"52:51\"><DictEntry Language=\"en-US\">Again</DictEntry></Comment></Comments>"
  match Xml.document doc with
  | .ok e =>
    check (Comments.lineComments [e] "Path" == [("52:51", [("en-US", "Again"), ("de-DE", "Drehzahl")])])
      "LineComm comments"
  | .error m => throw (IO.userError m)
  let bytes := ByteArray.mk #[0, 0x78, 0x7d, 0x3c, 0x55, 0x43, 0x6a, 0x78, 0x7e, 0x3c, 0x55, 0x43, 0x6a]
  check ((Comments.presetHeaders bytes).map (fun (o, p) => (o, p.kind)) == [(1, "LineComm")]) "preset headers"

def testBlockInterface : IO Unit := do
  let doc := "<BlockInterface><Part Kind=\"DBSource\" Block=\"DB1\"><Payload><Root>" ++
    "<Member Name=\"arr\" Type='Array[0..1] of \"Motor\"' RID=\"0x02010011\" ID=\"60\" LID=\"1\" StdO=\"0\" SubPartIndex=\"0\" />" ++
    "<Member Name=\"speed\" RID=\"0x02000005\" ID=\"61\" LID=\"2\" StdO=\"4\" />" ++
    "</Root></Payload><SubParts><Part Kind=\"DataTypeSource\" Block=\"Motor\"><Payload><Root>" ++
    "<Member Name=\"on\" RID=\"0x02000001\" ID=\"51\" LID=\"1\" StdO=\"0\" /></Root></Payload></Part>" ++
    "</SubParts></Part><ExternalType Name=\"Other\" /></BlockInterface>"
  match BlockInterface.fromXml doc with
  | .error m => throw (IO.userError m)
  | .ok i =>
    check (i.members.map (·.name) == ["arr", "speed"]) "interface members"
    check (i.members.map (·.dataType) == ["Array[0..1] of \"Motor\"", "Int"]) "member types"
    check (i.references == ["Motor", "Other"]) "references"
    check (BlockInterface.resolveIdPath i.members "60[0]:51" [] == some "arr[0].on") "id path"
    check (BlockInterface.resolveIdPath i.members "60[0,1]:51" [] == none) "one index per dimension"
    check (BlockInterface.resolveIdPath i.members "61" [] == some "speed") "elementary member"
  match BlockInterface.fromXml doc { maxMembers := 2 } with
  | .ok _ => throw (IO.userError "member limit not enforced")
  | .error _ => pure ()

def testPlcsim : IO Unit := do
  -- Known answers from s7commplus 565329e (integration/fuzz.py adapters `gcm24`,
  -- `plcsim_blob`, `plcsim_legitimation`) with fixed draws and the key 03:09013727CCBFBF3C.
  let publicKey := hexBytes ((publicKeyTable.lookup "03:09013727CCBFBF3C").getD "")
  let (cipher, tag) := Plcsim.Gcm24.encrypt (ByteArray.mk ((List.range 16).map (·.toUInt8)).toArray)
    (ByteArray.mk ((List.range' 16 16).map (·.toUInt8)).toArray) "S7CommPlus PLCSIM".toUTF8
  check (toHex cipher == "96a9b4d910df74e4a36be3d2ed6c7c9eb8" && toHex tag == "02885d1b261050c7985da7df791de542")
    "GCM with a 24-bit counter"
  let range (start count : Nat) := ByteArray.mk ((List.range' start count).map (·.toUInt8)).toArray
  match Plcsim.plcsimBlob publicKey (range 0 20) (range 100 24) (range 50 24) (range 200 16) 12345 with
  | some (blob, sessionKey) =>
    check (toHex blob ==
        "addee1fed80000000100000001000000134b030d49a98ea401030000000000003cbfbfcc27370109100300000000000026efcebd0ee9e34a" ++
        "669187e18b3a9122b2f733945b649cc9f9f921e9f9dad81290238bde9cc7bb330d150c67704dd25ae7055205744b6f31bf4070745872d0e6" ++
        "c3351f99def5a2fb5b5715b035f38ca8e4a262fe518a312892004af7fa733a1bc8c9cacbcccdcecfd0d1d2d3d4d5d6d76d1ca6cc3f3967f6" ++
        "7ac895eef6b6b574a2635431e57dbefddde976fbf4581de29969b9a0c83725a42ecb0bfd705a023ec1e2e004348b593f" &&
      toHex sessionKey == "d836a7eb4d5e1d1377b29e5347ecf8334e0a2b026e60aa8a") "PLCSIM blob and session key"
  | none => check false "PLCSIM blob"
  match Plcsim.plcsimLegitimation publicKey (range 100 24) "secret" (range 0 20) (range 200 16) 777 with
  | some answer =>
    check (answer.size == 284 &&
      toHex (Sha256.hash answer) == "9bbde4e662fec06aa8d07011df473a1ce8564d82efa63124ca86ecd8ffb83b68")
      "PLCSIM legitimation answer"
  | none => check false "PLCSIM legitimation"
  check (Plcsim.plcsimBlob publicKey (range 0 20) (range 100 23) (range 50 24) (range 200 16) 12345).isNone
    "a short key1 is refused"
  check (Plcsim.plcsimBlob (range 0 64) (range 0 20) (range 100 24) (range 50 24) (range 200 16) 12345).isNone
    "a public key off the curve is refused"
  -- A ServerSessionVersion struct with elements 315 (UDInt 7) and 318 (WSTRING "ab"): both rewritten.
  let echo := hexBytes ("0017" ++ "0000013a" ++ "823b" ++ "0004" ++ "07" ++ "823e" ++ "0015" ++ "02" ++ "6162" ++ "00")
  check (toHex (Plcsim.patchServerSessionVersion echo) ==
    "0017" ++ "0000013a" ++ "823b" ++ "0004" ++ "8400" ++ "823e" ++ "0015" ++ "84818240" ++ "00")
    "the echo's elements 315 and 318: the values replaced, flags and datatype kept"

/-- The echo of a SessionKey session with a password: a SystemOMS above 704 lowered to it. -/
def testLegacyOms : IO Unit := do
  let header := "0017" ++ "0000013a"
  -- SystemOMS 897 (`87 01`) as a CPU 1214C FW V4.7 reports it, the device string and ProjectOMS 897.
  let after := "823f" ++ "0015" ++ "03" ++ "613b62" ++ "823c" ++ "0004" ++ "8701" ++ "00"
  let reported := hexBytes (header ++ "823b" ++ "0004" ++ "8701" ++ after)
  let legacy := header ++ "823b" ++ "0004" ++ "8540" ++ after
  check (toHex (legacySystemOmsEcho reported) == legacy) "SystemOMS 897 is echoed as 704, all else kept"
  -- 768, as FW V4.5 and V4.6 report it, is above 704 too.
  check (toHex (legacySystemOmsEcho (hexBytes (header ++ "823b" ++ "0004" ++ "8600" ++ after))) == legacy)
    "SystemOMS 768 is echoed as 704"
  for value in ["8540", "8400", "00"] do
    let raw := hexBytes (header ++ "823b" ++ "0004" ++ value ++ after)
    check (legacySystemOmsEcho raw == raw) s!"SystemOMS {value} is echoed as it is"
  for (raw, what) in [(header ++ after, "no SystemOMS"), (header ++ "823b" ++ "1004" ++ "01" ++ "8701" ++ after, "an array"),
      (header ++ "823b" ++ "0015" ++ "02" ++ "6162" ++ after, "a string"), ("0004" ++ "8701", "a bare UDInt")] do
    check (legacySystemOmsEcho (hexBytes raw) == hexBytes raw) s!"{what} is echoed as it is"
  check (sessionKeyEcho .s71200 true reported == hexBytes legacy) "lowered with a password"
  check (sessionKeyEcho .s71200 false reported == reported) "echoed as it is without a password"
  check (sessionKeyEcho .plcsim true reported == Plcsim.patchServerSessionVersion reported) "PLCSIM keeps its own echo"

def testLifecycle : IO Unit := do
  let c : Lifecycle.DropContext := ⟨true, true, false, none⟩
  check (Lifecycle.recover c == .rebuild) "first drop rebuilds"
  check (Lifecycle.recover { c with sinceLastAttemptMs := some 999 } == .giveUp) "within a second: give up"
  check (Lifecycle.recover { c with sinceLastAttemptMs := some 1000 } == .rebuild) "a second later: rebuild"
  check (Lifecycle.recover { c with dependents := true } == .standDown) "subscriptions: stand down"
  check (Lifecycle.recover { c with hasParameters := false } == .giveUp) "no parameters: give up"
  check (Lifecycle.recover { c with sameSession := false, dependents := true } == .retry) "rebuilt elsewhere: retry"
  check ((Cli.parseCommands ["read", "1", "0", "4", ";", "reconnect", ";", "cpu-state"]).map (·.length) == some 3)
    "commands separated by ;"
  check ((Cli.parseCommands ["read", "1", "0", "4", ";"]).isNone) "an empty command is refused"
  check ((Cli.parseCommand ["read", "1", "0", "4"]).map Cli.Command.retriedOnDrop == some true &&
    (Cli.parseCommand ["write", "1", "0", "aa"]).map Cli.Command.retriedOnDrop == some false) "reads retried, writes not"
  check ((Cli.parseCommand ["set-operating-state", "STOP", "--allow-control"]).isSome &&
    (Cli.parseCommand ["set-clock", "1", "--allow-control"]).isSome &&
    (Cli.parseCommand ["set-operating-state", "STOP"]).isNone &&
    (Cli.parseCommand ["set-clock", "1"]).isNone &&
    (Cli.parseCommand ["read", "1", "0", "4", "--allow-control"]).isNone) "control commands need --allow-control, and only they take it"
  let registry := ((SubscriptionRegistry.Registry.register {} 7 1 10 5 100 [subscriptionItem (0x8A0E0001, [3])] 20).getD {}).clear
  check (registry.restorable.map (fun spec => (spec.subscriptionId, spec.items, spec.cycleMs)) ==
    [(7, [subscriptionItem (0x8A0E0001, [3])], 20)]) "clear remembers items and cycle for resubscribe"
  IO.println "lifecycle: ok"

/-- s7commplus tests/test_tag_browser.py: a process area's tags and a program's data blocks. -/
def testExploreTags : IO Unit := do
  let ident (name lid simple attributes : String) : String :=
    s!"<Ident Name=\"{name}\" Scope=\"Global\" LID=\"{lid}\"><SimpleType>{simple}</SimpleType>" ++
      s!"<Access SubClass=\"SimpleAccess\"><SimpleAccess {attributes} /></Access></Ident>"
  let container (idents : String) : String := s!"<IdentContainer>{idents}</IdentContainer>"
  let text := container (ident "input_1" "10" "Bool" "BitNumber=\"0\" ByteNumber=\"0\" Width=\"Bit\" Range=\"Input\"" ++
    ident "mtag_word" "13" "Word" "ByteNumber=\"102\" Width=\"Word\" Range=\"Memory\"" ++ "<Ident Name=\"no address\" LID=\"x\"/>")
  check ((ExploreTags.identTags text).toOption == some [⟨"input_1", "Bool", "%I0.0", 10, 0, some 0⟩,
    ⟨"mtag_word", "Word", "%MW102", 13, 102, none⟩]) "the tags of a process area"
  check (ExploreTags.identTags (container (ident "a" "x" "Bool" "ByteNumber=\"1\""))).toOption.isNone "a LID that is no number"
  check (ExploreTags.identTags "<IdentContainer>").toOption.isNone "a cut document"
  check (ExploreTags.addressParts "%QD8" == some ('Q', some 'D', 8, none) &&
    ExploreTags.addressParts "%M3.7" == some ('M', none, 3, some 7) && (ExploreTags.addressParts "I0.0").isNone) "addresses read back"
  let header := [0x78, 0x7d, 0xce, 0x9b, 0x82, 0x1b].map UInt8.ofNat
  check ((ExploreTags.areaTags [] (ByteArray.mk #[1, 2, 3])).toOption == some [] &&
    (ExploreTags.areaTags [] (ByteArray.mk header.toArray)).toOption.isNone) "no stream, and one that needs its dictionary"
  check ((ExploreTags.interfaceFromExplore [] (ByteArray.mk header.toArray)).toOption.map (·.members.length) == some 0)
    "a reply without an interface"
  let listed := "<PlcContentInfo><Entity Id=\"Block\" Rid=\"2316173337\"><Header Name=\"Data_block_1\" Number=\"25\" Type=\"DB\" />" ++
    "</Entity><Entity Id=\"Block\" Rid=\"2316435466\"><Header Name=\"FB_1\" Number=\"10\" Type=\"FB\" /></Entity></PlcContentInfo>"
  let stream := ByteArray.mk #[0, 1, 0x78, 0x20, 0x78, 0xda] ++ Inflate.storedBlock listed.toUTF8 ++ ByteArray.mk #[0xff, 0]
  check ((ExploreTags.dataBlocks stream).toOption == some [⟨"Data_block_1", 25, 2316173337⟩]) "the data blocks of a program"
  check ((ExploreTags.dataBlocks (stream.extract 0 60)).toOption.isNone && (ExploreTags.dataBlocks .empty).toOption == some [])
    "a block list cut short, and none"

/-- The CPU's limits, memory and cycle time in real replies
    (`fixtures/s7-1200-1500-cpu-and-program.json`). -/
def testCpuUsage : IO Unit := do
  let limits (hex : String) := (CpuUsage.readValues 10 false (hexBytes hex)).toOption.map (·.map (·.2))
  check (limits "9089f0808082b48013010008817a0200088f50030008a08000050008806406000880640004c182b1d0808bf9ffc3002500000000" ==
    some [250, 2000, 524288, 100, 100]) "limits of a CPU 1511-1 PN V2.9.9"
  check (limits "9089f0808082b48013010008817a0200088f50030008a080000004c182b1d0808bf9ffc305c182b1d0808bf9ffc306c182b1d0808bf9ffc3002700000000" ==
    some [250, 2000, 524288]) "limits and what is free of a CPU 1511-1 PN V2.9.9"
  check (limits "9089f0808085f0801301000828020008831003000886a00005000832060008320004c182b1d0808bf9ffc3002a00000000" ==
    some [40, 400, 102400, 50, 50]) "limits of a CPU 1211C V4.7"
  check (limits "9089f0808082b480130100" == none) "limits cut short"
  check (CpuUsage.limitsOf [(0, 100), (3, 7)] ==
    { tagsPerRead := some 100, tagsPerWrite := none, subscriptions := none, subscriptionsFree := some 7, subscribedTags := none
      subscribedTagsFree := none, subscriptionMemory := none, subscriptionMemoryFree := none }) "a limit the PLC left out"
  let memory (values card : String) := (CpuUsage.memoryUsage (hexBytes values) (hexBytes card)).toOption
  check (memory "00010005c080000200058fa247030004f0000400048c7805000484d80006000481e1010700040008000400090004000a00040000001000000000"
      "0001000400020004aeb00000001200000000" ==
    some { load := some ⟨1048576, 250183⟩, work := some ⟨76800, 28801⟩, code := none, data := none, retain := some ⟨14336, 1656⟩ })
    "memory of a CPU 1211C V4.7"
  check ((memory "00010005000200050003000485c5200400048e1c050004c9b00006000483830f07000489b000080004c0800009000482b2600a0004d02f00000b00000000"
      "000100048280d000020004d7d00000000d00000000").map (fun m => (m.load.map (·.total), m.code, m.data, m.retain)) ==
    some (some 4204544, some ⟨153600, 10287⟩, some ⟨1048576, 39264⟩, some ⟨90784, 1820⟩)) "memory of a CPU 1511-1 PN V2.9.9"
  check ((CpuUsage.cycleTime (hexBytes "0001001180c7c3a3000200110003001180fa8900040011bd8440050011bd844000001400000000")).toOption ==
    some { current := some 1000000, shortest := some 1000000, longest := some 2000000, minimum := some 0, monitoring := some 150000000 })
    "cycle time of a CPU 1211C V4.7"

/-- Text lists, alarm texts, languages and alarm classes. The libraries are what s7commplus's
    encoders write, the languages and list names are real replies. -/
def testProgramTexts : IO Unit := do
  let items (hex : String) : List Item := (exploreItems (hexBytes hex) true true).toOption.getD []
  check ((TextLibrary.languages (items "00000000010aa100000072a4403000a18a380407a4412000a18a360407845e8280802000a2a18a370407845e8280802000a2a2a18a380000a4412000a18a370000845e8280802000a2a2a189a00072bf472000a2a200000000")).toOption ==
    some [1031]) "languages of a CPU 1211C V4.7, which has no list of them"
  check ((TextLibrary.languages (items "000000000105a100000072a4403000a3951d20030204070409a18a380407a4412000a18a360407845e8280802000a2a18a370407845e8280802000a2a2a18a380409a4412000a18a360409845e8280802000a2a18a370409845e8280802000a2a2a18a380000a4412000a18a370000845e8280802000a2a2a18a350fffc1462000a2a18a350000c1472000a2a189a00072bf472000a2a200000000")).toOption ==
    some [1031, 1033]) "languages of a CPU 1511-1 PN V2.9.9"
  check ((TextLibrary.languages []).toOption == none) "no reply, no languages"
  let names := (TextLibrary.listNamesOf (hexBytes "00000006000200000006001b00ff003400fe004a00fd00640008007f53595354454d5f53446961675337505f435055546578744c69620053595354454d5f53446961675f494f546578744c696245780053595354454d5f53446961675f416c61726d4361740053595354454d5f53446961675f416c61726d4361744c6f6e670053595354454d5f53446961675f416c61726d43617453686f72740053595354454d5f53446961675337505f494f546578746c6962466c617400").toList).toOption.getD []
  check (names.length == 6 && names.contains ("SYSTEM_SDiagS7P_CPUTextLib", 2) && names.contains ("SYSTEM_SDiag_AlarmCatShort", 253))
    "names of the system's text lists"
  let object (hex : String) : List Item := items ("000000000101a1" ++ hex ++ "00000000")
  let lists := (TextLibrary.textLists 1031 (object "8a370407845e0000a38460101402001a0200000000000000100000001a000000010000000200100000000020020000000000000010000000200000000200000004000800000008000e000000a38461001400130200000013000000040053544f50030052554ea2")).toOption
  check (lists == some [{ number := 2, languageId := 1031, texts := [(4, "STOP".toUTF8), (8, "RUN".toUTF8)] }]) "a text list"
  check ((TextLibrary.textLists 1033 (object "8a370407845e0000a38460101402001a0200000000000000100000001a000000010000000200100000000020020000000000000010000000200000000200000004000800000008000e000000a38461001400130200000013000000040053544f50030052554ea2")).toOption.isNone) "a text list of another language"
  let found : TextLibrary.TextLists := { languages := [1031], lists := lists.getD [], names := [("Modes", 2)] }
  check (found.find (.name "Modes".toList) 8 1031 == some "RUN".toUTF8 && found.find (.number 2) 5 1031 == none &&
    found.find (.name "Other".toList) 8 1031 == none) "a text by its list's name"
  let alarms := (TextLibrary.configuredAlarmTexts 1031 (object "8a360407845e0000a38460101403001c0200000000000000200000001c0000000100000000007e8a10000000001a0200000000000000100000001a000000010000000d0010000000001e0200000000000000080000001e000000020000000008000000010e000000a384610014001b020000001b0000000400696e666f0b00416c61726d204031256440a2")).toOption
  check (alarms.map (·.map fun (id, t) => (id, t.infoText, t.alarmText)) ==
    some [(0x8A7E0000000D0000, "info".toUTF8, "Alarm @1%d@".toUTF8)]) "a configured alarm text"
  let values : List (UInt32 × List UInt8) := [(0, []), (0x02000006, [0, 0, 0, 8])]
  check (String.ofList (AlarmText.fill values "Mode @1%t#2K@, @1%t#Modes@, @1%t#3K@".toList (found.forAlarms.lookup 1031)) ==
    "Mode RUN, RUN, @1%t#3K@") "texts from text lists in an alarm text"
  check (AlarmClasses.hmiInfo (hexBytes "010200010000002a030000000022050100").toList ==
    some { syntaxId := 258, version := 1, clientAlarmId := 42, priority := 3, details := some ⟨34, 5, 1, 0⟩ } &&
    AlarmClasses.hmiInfo (hexBytes "010200010000002a03000000").toList == none) "HMI information"
  check ((AlarmClasses.alarmClasses [.objectStart 3 2520 0 0 0, .objectEnd]).toOption == some AlarmClasses.standardClasses)
    "the alarm classes every program has"

/-- The folders of a program (a document shaped as TIA Portal writes it, with made up names). -/
def testProgramStructure : IO Unit := do
  let doc := "<P><Entity Id=\"Target\"><TagTables><TagTable Name=\"11_M\" LoadRelevantModifiedTime=\"t\"/></TagTables>" ++
    "<GroupStructureV2><Unit Name=\"\"><ProgramBlocks><Group Name=\"Data\"><OnlineId>_x0032_316173412</OnlineId>" ++
    "<Group Name=\"In\"><OnlineId>_x0032_316173413</OnlineId></Group></Group></ProgramBlocks></Unit></GroupStructureV2></Entity>" ++
    "<Entity Id=\"Block\" Rid=\"2316173412\"><Header Name=\"A\" Number=\"100\" Type=\"DB\"/></Entity>" ++
    "<Entity Id=\"Block\" Rid=\"2316173413\"><Header Name=\"B\" Number=\"101\" Type=\"DB\"/></Entity></P>"
  let program := ((Xml.document doc).bind ProgramStructure.ofDocument).toOption
  check (program.map (·.blocks.map fun b => (b.relationId, b.name, b.number, b.folder)) ==
    some [(0x8A0E0064, "A", 100, ["Data"]), (0x8A0E0065, "B", 101, ["Data", "In"])]) "blocks with their folders"
  check (program.map (·.tagTables) == some [{ name := "11_M", modified := "t", folder := [] }]) "a tag table in no folder"
  check ((ProgramStructure.programStructure []).toOption == none) "no reply, no program"

/-- Trace jobs and block watches. -/
def testTraces : IO Unit := do
  let items (hex : String) : List Item := (exploreItems (hexBytes hex) true true).toOption.getD []
  check ((Traces.traces (items "00000000012da10000000795163000a3816900150a5469734a6f62436f6e74a200000000")).toOption.map (·.length) == some 0)
    "a CPU 1511-1 PN V2.9.9 without trace jobs"
  check ((Traces.traces []).toOption.isNone) "no reply, no traces"
  let job : Traces.TraceJob := { name := "T", request := bytes #[1], trigger := bytes #[2], interpretation := bytes #[3]
                                 bufferSize := 300, clientData := some (bytes #[4]), permanent := false }
  -- The bytes s7commplus sends (its tests/test_trace.py).
  check (Traces.traceObject job == hexBytes ("a1000000d3bf4a2000a3816900150154a395050014000101a395060014000102" ++
    "a3bb5f0004822ca3bf4c0014000103a3bb600014000104a39501000100a200000000")) "the object of a trace job"
  check (Traces.watchObject { name := "W", request := bytes #[1], trigger := bytes #[2] } ==
    hexBytes "a1000000d395150000a3816900150157a395050014000101a395060014000102a39503000100a200000000") "the object of a watch job"
  check ((Traces.checkBytes [("request", bytes #[1]), ("trigger", .empty)]).toOption.isNone) "a job without a trigger"
  let result : Traces.WatchResult := { sequenceNumber := 1, enabled := some true, data := hexBytes "800000030000000200000000" }
  check ([0, 4, 8, 9].map result.rlo == [some (some true), some (some false), some none, none] &&
    [0, 4, 8, 9].map result.executions == [some 3, some 2, some 0, none]) "watch points"

/-- Snapshots: what a load needs of the block. -/
def testSnapshot : IO Unit := do
  let block : Snapshot.DataBlock := { number := 8, typeInfoRid := 0x92000005, layoutStamp := 77, classic := bytes #[1, 2]
                                      retain := bytes #[3], volatile := .empty }
  let bodies (sizes : List Nat) : List ByteArray :=
    [Snapshot.encodeValueReply (.rid 0x92000005), Snapshot.encodeValueReply (.ulint 77)] ++
      sizes.map fun n => Snapshot.encodeValueReply (.udint (UInt32.ofNat n))
  check ((Snapshot.mayLoad block (bodies [2, 1, 0])).toOption.isSome) "the layout of the snapshot"
  check ((Snapshot.mayLoad block (bodies [2, 1, 4])).toOption.isNone && (Snapshot.mayLoad block (bodies [2, 1])).toOption.isNone)
    "another layout, and a reply too few"
  check (Snapshot.tooLarge block 900 20 == none && (Snapshot.tooLarge { block with retain := ⟨Array.replicate 900 0⟩ } 900 20).isSome)
    "a part that does not fit in one request"

/-- Blocks by name or number (s7commplus `_block_rid`). -/
def testBlockLookup : IO Unit := do
  let object (rid cls : UInt32) (name : String) (number : Option Nat) : ProgramObject :=
    { relationId := rid, classId := cls, name, language := none, knowhowProtected := false, unlinked := false, number }
  let some fb := (List.range 0x3000).find? fun i => blockTypeOf (UInt32.ofNat i) 0 == some "FB" | check false "an FB class"
  let some fc := (List.range 0x3000).find? fun i => blockTypeOf (UInt32.ofNat i) 0 == some "FC" | check false "an FC class"
  let objects := [object 1 (UInt32.ofNat fc) "Pump" (some 4), object 2 (UInt32.ofNat fb) "Pump" none, object 3 (UInt32.ofNat fb) "Fan" (some 4)]
  check ((findObject .fb (.name "Pump") objects).toOption == some 2 && (findObject .fb (.number 4) objects).toOption == some 3 &&
    (findObject .fc (.number 4) objects).toOption == some 1) "a block of its type"
  check ((findObject .ob (.number 4) objects).toOption == none && (findObject .fb (.name "Valve") objects).toOption == none)
    "a block that is not there"
  let system := [object 0x8A200004 (UInt32.ofNat fb) "TON" (some 4), object 0x8A210001 (UInt32.ofNat fc) "GET" (some 1)]
  check ((findObject .sfb (.number 4) system).toOption == some 0x8A200004 && (findObject .fc (.name "GET") system).toOption == some 0x8A210001 &&
    (findObject .sfb (.number 4) objects).toOption == none) "system blocks, also by their plain type"
  check (failsafeOf 0x40000002 && !failsafeOf 2) "a failsafe block"
  check ((findDataBlock "B" [(7, "A", 1), (8, "B", 2)]).toOption == some 8 && (findDataBlock "C" [(7, "A", 1)]).toOption == none)
    "a data block by name"

def testExploreXml : IO Unit := do
  let doc := "<a>hi</a>".toUTF8
  let stored := ByteArray.mk #[0x01, 0x09, 0x00, 0xf6, 0xff] ++ doc
  let adler := Inflate.adler32 doc
  let trailer := ByteArray.mk #[(adler >>> 24).toUInt8, (adler >>> 16).toUInt8, (adler >>> 8).toUInt8, adler.toUInt8]
  let standard := ByteArray.mk #[0x78, 0x01] ++ stored ++ trailer
  let junk := ByteArray.mk #[0x00, 0x78, 0x02, 0xa1]
  check ((ExploreXml.findAndDecompress [] (junk ++ standard)).toOption == some (some "<a>hi</a>")) "standard stream"
  let wrongAdler := ByteArray.mk #[0x78, 0x01] ++ stored ++ ByteArray.mk #[0, 0, 0, 0]
  check ((ExploreXml.findAndDecompress [] (junk ++ wrongAdler)).toOption == some none) "a wrong Adler-32 gives no document"
  let dict := "<a>".toUTF8
  let da := Inflate.adler32 dict
  let header := ByteArray.mk #[0x78, 0x7d, (da >>> 24).toUInt8, (da >>> 16).toUInt8, (da >>> 8).toUInt8, da.toUInt8]
  let preset := header ++ stored
  check ((ExploreXml.findAndDecompress [dict] (preset ++ standard)).toOption == some (some "<a>hi</a>")) "preset stream first"
  check ((ExploreXml.findAndDecompress [] (preset ++ standard)).toOption == some (some "<a>hi</a>")) "unknown dictionary: next magic"
  check ((ExploreXml.findAndDecompress [dict] (header ++ stored.extract 0 8)).toOption == none) "a preset stream cut short is refused"
  IO.println "explore XML: ok"

def testProgramObjects : IO Unit := do
  let o : ProgramObject := { relationId := 0x8A0E0001, classId := 2574, name := "", language := none, knowhowProtected := false, unlinked := false, number := none }
  let lang (array : Bool) (dt : UInt8) (b : List UInt8) := (o.apply ProgramAttribute.language array dt ⟨b.toArray⟩).language
  check (lang false DataType.usint [5] == some 5) "USInt language"
  check (lang false DataType.uint [0x01, 0x2c] == some 300) "UInt language, two bytes big-endian"
  check (lang true DataType.uint [0x01, 0x2c] == none) "an array language is left unset"
  check (lang false DataType.uint [0x01] == none) "a one-byte UInt language is left unset"
  let num := (o.apply ProgramAttribute.number false DataType.udint ⟨#[0, 0, 0, 7]⟩).number
  check (num == some 7) "UDInt number"
  check ((o.apply ProgramAttribute.knowhowProtected false 0x17 ByteArray.empty).knowhowProtected) "know-how present"
  check (!(o.apply ProgramAttribute.knowhowProtected false DataType.word ⟨#[0, 0]⟩).knowhowProtected) "know-how Word 0"
  check ((o.apply ProgramAttribute.knowhowProtected false DataType.word ⟨#[0, 1]⟩).knowhowProtected) "know-how Word 1"
  check ((o.apply ProgramAttribute.knowhowProtected true DataType.word ⟨#[0, 0]⟩).knowhowProtected) "know-how array"
  check ({ o with relationId := 0x8A0E014D, classId := 4600 }.isDataBlock) "a technology object's DB"
  let items := [Item.objectStart 3 2520 0 0 0, .objectStart 0x8A0E0001 2574 0 0 0, .objectEnd, .objectEnd]
  check ((programObjects items).map (·.relationId) == [0x8A0E0001, 3]) "children close first"
  check (!(Item.relation 1 2).programScanned && (Item.objectEnd).programScanned) "relations are not scanned like Python"

def testIdentEs : IO Unit := do
  let p (classId : UInt32) (typeInfo : Option UInt32) : BlockProperties := {
    classId, name := none, number := some 5, language := none, loadMemory := none, workMemory := none,
    codeModified := none, interfaceModified := none, dataModified := none, lastLoaded := none,
    title := [], comment := [], typeInfoRid := typeInfo, hasIdentEs := true, relationId := 0, classFlags := 0 }
  let doc := (Xml.document ("<IdentES><HeaderData Author=\"A\" Version=\"0.2\" />" ++
    "<DatablockType type=\"DBOfType\" oftype=\"UDT\" ofname=\"Motor\" ofnumber=\" 7\" /></IdentES>")).toOption
  let d := details (p 2574 (some 0x92000005)) doc
  check (d.author == some "A" && d.version == some "0.2" && d.family == none) "header fields"
  check (d.dataBlockKind == some .udt && d.typeName == some "Motor" && d.typeNumber == some 7) "UDT-typed DB"
  let axisDoc := (Xml.document "<IdentES><DatablockType type=\"IDBofFBT\" oftype=\"FBT\" /></IdentES>").toOption
  let axis := details (p 4600 (some 0x02040035)) axisDoc
  check (axis.dataBlockKind == some .technologyObject && axis.dataBlockType == some "IDBofFBT" && axis.typeName == none)
    "technology object's DB"
  let fb := details (p 2578 none) doc
  check (fb.dataBlockKind == none && fb.typeName == none && fb.author == some "A") "an FB has no data block kind"
  let bare := details (p 2574 (some 0x92000005)) none
  check (bare.dataBlockKind == some .global) "without a document the type info decides"
  -- the root element itself is not searched (`.find(".//HeaderData")`)
  let root := (Xml.document "<HeaderData Author=\"root\"><HeaderData Author=\"child\" /></HeaderData>").toOption
  check ((details (p 2574 none) root).author == some "child") "an element below the root"
  IO.println "IdentES: ok"

def testProgramComments : IO Unit := do
  -- names as add() reads them: UTF-16BE with a zero byte, else UTF-8, else one byte per character
  check (Comments.objectName (ByteArray.mk #[0x00, 0x44, 0x00, 0x42, 0x00, 0x00]) == "DB") "UTF-16 name"
  check (Comments.objectName (ByteArray.mk #[0xff, 0x41]) == "\u00ffA") "Latin-1 name"
  check (Comments.objectName "Fußbodenheizung1_DB".toUTF8 == "Fußbodenheizung1_DB") "UTF-8 name"
  check (Comments.objectName (ByteArray.mk #[0x46, 0x75, 0xdf]) == "Fu\u00df") "invalid UTF-8 name"
  check (decodeName "Mischer Fußbodenheizung1_DB".toUTF8 == "Mischer Fußbodenheizung1_DB") "UTF-8 data block name"
  check (decodeName (ByteArray.mk #[0xed, 0xa0, 0x80]) == "\u00ed\u00a0\u0080") "surrogate is not UTF-8"
  check (Comments.objectName (ByteArray.mk #[0xd8, 0x00, 0x00, 0x42]) == "\uFFFDB") "lone surrogate"
  check (Comments.objectName (ByteArray.mk #[0x00, 0x41, 0xd8, 0x00, 0x41]) == "A\uFFFD") "surrogate and odd byte"
  let name (text : String) : Item := .attribute 233 (.scalar (.wstring text.toUTF8))
  -- the program with DB1 (with an FB child), an unnamed UDT, the I area, an OB
  let items : List Item := [
    .objectStart 3 0 0 0 0,
    .objectStart 0x8A0E0001 2574 0 0 0, name "DB1",
    .objectStart 0x8A120001 2578 0 0 0, name "Pump", .objectEnd, .objectEnd,
    .objectStart 0x89FD0001 3932 0 0 0, .objectEnd,
    .objectStart 80 0 0 0 0, .objectEnd,
    .objectStart 0x8A140001 2577 0 0 0, name "Main", .objectEnd,
    .objectEnd]
  let found := (Comments.candidates items).map fun c => (c.name, c.area, c.root)
  check (found == [("DB1", false, true), ("", true, false), ("Pump", false, false)]) "objects add takes, breadth first"
  -- a sparse array with a key twice is refused
  let twice := ByteArray.mk #[0x40, 0x14, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]
  check (decodeValue { data := twice } |>.toOption |>.isNone) "repeated sparse key"
  let once := ByteArray.mk #[0x40, 0x14, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00]
  check (decodeValue { data := once } |>.toOption |>.isSome) "distinct sparse keys"
  -- a document type declaration with only a name
  check ((Xml.document "<!DOCTYPE a><a/>").toOption.map (·.tag) == some "a") "DOCTYPE name"
  check ((Xml.document "<!DOCTYPE a SYSTEM \"x\"><a/>").toOption.isNone) "DOCTYPE with an identifier"
  IO.println "program comments: ok"

def testCommentResolution : IO Unit := do
  let motor := "<BlockInterface><Part Kind=\"DataTypeSource\" Block=\"Motor\"><Payload><Root>" ++
    "<Member Name=\"speed\" RID=\"0x02000005\" ID=\"51\" /></Root></Payload></Part></BlockInterface>"
  let db := "<BlockInterface><Part Kind=\"DBSource\" Block=\"DB1\"><Payload><Root>" ++
    "<Member Name=\"arr\" Type='Array[0..1] of \"Motor\"' RID=\"0x02010011\" ID=\"61\" />" ++
    "<Member Name=\"plain\" RID=\"0x02000005\" ID=\"62\" /></Root></Payload></Part></BlockInterface>"
  let comment (path lang text : String) : String :=
    s!"<Comments><Comment Path=\"{path}\"><DictEntry Language=\"{lang}\">{text}</DictEntry></Comment></Comments>"
  let some motorBlock := (Comments.forBlock (some motor) (some (comment "51" "en-US" "Speed"))).toOption
    | throw (IO.userError "Motor")
  let some dbBlock := (Comments.forBlock (some db) (some (comment "62" "de-DE" "Wert"))).toOption
    | throw (IO.userError "DB1")
  match Comments.resolve {} [("Motor", motorBlock), ("DB1", dbBlock)] ["DB1"] [] with
  | .error m => throw (IO.userError m)
  | .ok r =>
    check (r.entries.map (·.1) == ["DB1.arr.speed", "DB1.plain"]) "resolved names"
    check (r.find "DB1.arr[1].speed" == some "Speed") "an array element falls back to the array's field"
    check (r.find "DB1.plain" (some "en-US") == none) "no text in that language"
    check (r.languages == ["en-US", "de-DE"]) "languages in the order first seen"
  match Comments.resolve { maxComments := 1 } [("Motor", motorBlock), ("DB1", dbBlock)] ["DB1"] [] with
  | .ok _ => throw (IO.userError "comment limit not enforced")
  | .error _ => pure ()

def main : IO Unit := do
  testFrameHeaderBytes
  testFrameVersionBytes
  testUInt32Vectors
  testUInt32Leniency
  testUInt64Vectors
  testInt32Vectors
  testInt32Leniency
  testInt64Vectors
  VlqPython.run
  testPValueVectors
  testPValueRejections
  testSessionFrames
  testCreateObjectTrees
  testSessionHeaders
  testFixtureRead
  testPartialFailureReplies
  testFixtureWrite
  testPartialFailureResults
  testSessionRequests
  testFrameRejections
  testFragments
  testIntegrity
  testIntegrityIds
  testSha256
  testHmacDialects
  testSessionKeyWire
  testKeyDerivation
  testBlob
  testLegitimation
  testChallengeMarker
  testResponseIntegrity
  testReplyIntegrityIds
  testReplyIntegrityIdSessions
  testSymbolicRead
  testArrayFlag80
  testTypeInfoLists
  testTypeInfoTree
  testTypeObjects
  testProgramCatalog
  testTags
  testIntText
  testRenewal
  testS71500Controller
  testV2Session
  testS71200Controller
  testDataBlockList
  testTlsLegitimation
  testMultiItem
  testReturnValues
  testCliCommands
  testNotifications
  testSubscriptionRequests
  testTypedBlobs
  testAlarmNotifications
  testCpuState
  testNetwork
  testBlockProperties
  testIdentification
  testTypedWrites
  testTagValues
  testTagStructures
  testSessionInfo
  testControl
  testSubscriptionRegistry
  testSubscriptionClient
  testAlarms
  testAlarmText
  testInflate
  testXml
  testBlockInterface
  testCommentResolution
  testProgramComments
  testIdentEs
  testProgramObjects
  testExploreXml
  testExploreTags
  testBlockLookup
  testCpuUsage
  testProgramTexts
  testProgramStructure
  testTraces
  testSnapshot
  testLifecycle
  testPlcsim
  testLegacyOms
  IO.println "All s7commplus-lean tests passed."
