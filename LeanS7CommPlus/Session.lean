import LeanS7.Binary
import LeanS7CommPlus.Protocol
import LeanS7CommPlus.Frame
import LeanS7CommPlus.Message
import LeanS7CommPlus.Tree
import LeanS7CommPlus.Access
import LeanS7CommPlus.Write
import LeanS7CommPlus.Subscription
import LeanS7CommPlus.Alarms
import LeanS7CommPlus.ObjectRequests

/-!
# Plain V1 sessions

The requests of a plain V1 session (no TLS, no SessionKey) and the state machine
that orders them, as the Python client sends them (`s7commplus/connection.py`) and
as captured against the Python emulator:

1. **InitSSL** (`0x05b3`, session 0, transport flags `0x30`), a V1 frame, only
   right before TLS. Its reply's function is not checked: real PLCs answer a session
   without TLS with ERROR2 (`0x05a9`), the emulator with `0x05b3`. A plain session
   leaves it out: a CPU 1511-1 PN FW V2.9.9 ends a session that sent InitSSL without
   starting TLS (diagnostics buffer `16#02:4427`, s7commplus#34) and serves it without
   InitSSL, and WinCC Advanced Runtime V15.1 never sends it (its capture on
   s7commplus#34). s7commplus sends it only before TLS since s7commplus#254.
2. **CreateObject** (`0x04ca`, session 288, flags `0x36`), a V1 frame
   with the ServerSession object tree. The reply carries the session id as its
   first object id and the ServerSessionVersion as attribute 306.
3. **SetupSession**: SetMultiVariables (`0x0542`, sequence 2, the session id,
   flags `0x34`) in a V2 frame, writing the ServerSessionVersion back to
   attribute 306 of the session object.
4. Data requests (GetMultiVariables, SetMultiVariables, EXPLORE) with increasing
   sequence numbers, the session id and flags `0x34`, in V1 frames.

A reply belongs to the outstanding request when its function matches (or is the
generic ERROR function `0x04b1`) and its sequence number is the request's.
-/

namespace LeanS7CommPlus

open LeanS7

namespace ObjectId
/-- The session object placeholder in requests before a session exists. -/
def nullServerSession : UInt32 := 288
def serverSessionContainer : UInt32 := 285
def getNewRidOnServer : UInt32 := 211
def classServerSession : UInt32 := 287
def classSubscriptions : UInt32 := 255
def thePlcProgram : UInt32 := 3
end ObjectId

namespace AttributeId
def objectVariableTypeName : UInt32 := 233
def serverSessionClientRid : UInt32 := 300
def serverSessionVersion : UInt32 := 306
def blockNumber : UInt32 := 2521
end AttributeId

/-- The generic error function a PLC may answer any request with. -/
def errorFunction : UInt16 := 0x04b1

/-! ## Request payloads -/

/-- The InitSSL request payload. -/
def initSslPayload : ByteArray := uint32BE 0

/-- A WSTRING of ASCII text. -/
def asciiWString (text : String) : Value :=
  .scalar (.wstring text.toUTF8)

/-- The ServerSession object tree the Python client creates. It asks for a ServerSession.Role
    (299) only when it is given one (s7commplus `session_role`): TIA Portal asks for 1, and a
    CPU 1214C FW V4.7 was reported to refuse a client with role 1 while TIA Portal is online
    (gijzelaerr/s7commplus-python#11). -/
def createObjectItems (role : Option UInt32 := none) : List Item :=
  [.objectStart ObjectId.getNewRidOnServer ObjectId.classServerSession 0 0 0,
   .attribute AttributeId.objectVariableTypeName (asciiWString "s7commplus"),
   .attribute 289 (asciiWString "1:::6.0::s7commplus"),
   .attribute 296 (asciiWString "s7commplus"),
   .attribute 297 (asciiWString ""),
   .attribute 298 (asciiWString "s7commplus")] ++
  role.toList.map (fun role => .attribute 299 (.scalar (.udint role))) ++
  [.attribute AttributeId.serverSessionClientRid (.scalar (.rid 0x80c3c901)),
   .attribute 301 (asciiWString ""),
   .objectStart ObjectId.getNewRidOnServer ObjectId.classSubscriptions 0 0 0,
   .attribute AttributeId.objectVariableTypeName (asciiWString "SubscriptionContainer"),
   .objectEnd,
   .objectEnd]

/-- The CreateObject request payload: the container id, a UDINT 0, a zero word, the
    object tree and a zero word. -/
def createObjectPayload (role : Option UInt32 := none) : ByteArray :=
  uint32BE ObjectId.serverSessionContainer ++ (PValue.udint 0).encode ++ uint32BE 0 ++
    encodeItems (createObjectItems role) ++ uint32BE 0

/-- The SetupSession payload: SetMultiVariables on the session object, writing
    `serverSessionVersion` (the bytes of the reply's attribute 306) to attribute 306. -/
def setupSessionPayload (sessionId : UInt32) (serverSessionVersion : ByteArray) : ByteArray :=
  uint32BE sessionId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 1 ++
    Vlq.encodeUInt32 AttributeId.serverSessionVersion ++ Vlq.encodeUInt32 1 ++
    serverSessionVersion ++ bytes #[0x00] ++ encodeObjectQualifier .fixed 0 ++ uint32BE 0

/-- An EXPLORE request for the attributes of an object's children. -/
def explorePayload (exploreId : UInt32) (attributes : List UInt32) : ByteArray :=
  uint32BE exploreId ++ Vlq.encodeUInt32 0 ++ bytes #[1, 1, 0, 0] ++
    Vlq.encodeUInt32 (UInt32.ofNat attributes.length) ++ encodeVlqList attributes ++
    uint32BE 0 ++ bytes #[0x00]

/-! ## SessionKey setup, activation and protection level -/

def AttributeId.sessionSetupLegitimation : UInt32 := 1830

/-- s7commplus's `_strip_paom_string_in_session_version`: empty the WString of element
    319 (the device's order string), which V1 SessionKey controllers refuse to get back. -/
def stripPaomString (version : ByteArray) : ByteArray :=
  let needle := bytes #[0x82, 0x3f, 0x00, 0x15]
  let found := (List.range version.size).find? fun i => version.extract i (i + 4) == needle
  match found with
  | none => version
  | some index =>
    let afterType := index + 4
    match Vlq.decodeUInt32 { data := version, offset := afterType } with
    | .error _ => version
    | .ok (length, cursor) =>
      version.extract 0 afterType ++ bytes #[0x00] ++
        version.extract (cursor.offset + length.toNat) version.size

/-- The SessionKey setup payload: SetMultiVariables of the encoded SecurityKey
    (`LeanS7CommPlus.SessionKey`) to address 1830 and of the ServerSessionVersion echo,
    without the order string, to address 306. The object qualifier is the fixed form, except
    for a controller whose blob key signs (`blobKeySigns`), where it is the V2 form. -/
def setupSessionKeyPayload (sessionId : UInt32) (securityKey : ByteArray) (serverSessionVersion : ByteArray)
    (form : QualifierForm := .fixed) : ByteArray :=
  uint32BE sessionId ++ Vlq.encodeUInt32 2 ++ Vlq.encodeUInt32 2 ++
    Vlq.encodeUInt32 AttributeId.sessionSetupLegitimation ++
    Vlq.encodeUInt32 AttributeId.serverSessionVersion ++
    Vlq.encodeUInt32 1 ++ securityKey ++ Vlq.encodeUInt32 2 ++ stripPaomString serverSessionVersion ++
    bytes #[0x00] ++ encodeObjectQualifier form 0 ++ uint32BE 0

/-- The session activation: SetVariable of USINT 5 to address 323, with the request's
    sequence number as key qualifier and three fill bytes. -/
def activationPayload (sessionId : UInt32) (sequence : UInt16) : ByteArray :=
  uint32BE sessionId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 323 ++ bytes #[0x00, 0x02] ++
    Vlq.encodeUInt32 5 ++ encodeObjectQualifier .fixed sequence.toUInt32 ++ bytes #[0, 0, 0]

def AttributeId.effectiveProtectionLevel : UInt32 := 1842
/-- ServerSession.Role and ServerSession.Roles (s7commplus `SERVER_SESSION_ROLE_ID`,
    `SERVER_SESSION_ROLES_ID`). -/
def AttributeId.serverSessionRole : UInt32 := 299
def AttributeId.serverSessionRoles : UInt32 := 305

/-- GetVarSubstreamed of one address of an object, with a request field and four
    fill bytes. -/
def getVarSubstreamedPayload (objectId address : UInt32) : ByteArray :=
  uint32BE objectId ++ bytes #[0x20, 0x04, 0x01] ++ Vlq.encodeUInt32 address ++
    encodeObjectQualifier .vlq 0 ++ uint16BE 1 ++ uint32BE 0

def AttributeId.legitimate : UInt32 := 1846
def AttributeId.serverSessionRequest : UInt32 := 303
def FunctionCode.setVarSubstreamed : UInt16 := 0x057c

/-- GetVarSubstreamed of an address in the S7-1200 SessionKey layout: the sequence
    number as a fixed-width key qualifier, a VLQ request field and three fill bytes. -/
def getVarSubstreamedV1Payload (objectId address : UInt32) (sequence : UInt16) : ByteArray :=
  uint32BE objectId ++ bytes #[0x20, 0x04] ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 address ++
    encodeObjectQualifier .fixed sequence.toUInt32 ++ Vlq.encodeUInt32 1 ++ bytes #[0, 0, 0]

/-- SetVarSubstreamed of the legitimation answer to address 1846: the item intro
    without an item-number byte, the object qualifier with key qualifier 1, the answer as
    a BLOB and four fill bytes, which the IntegrityId goes before. Every key family takes
    this layout (s7commplus `_build_v1_legitimation_payload`, gijzelaerr/s7commplus-python#34): a
    CPU 1512C-1 PN FW V2.9 and a CPU 1511-1 PN FW V2.9.9 (key family 00) and a CPU 1211C
    FW V4.5.2 configured as V4.2 (key family 01) accept a password with it. All three
    refused the layout sent before, with the sequence number as key qualifier, an
    item-number byte before the value and the sequence number after it, with ReturnValue
    `0x8318890001E1FFFE`. -/
def legitimatePayload (objectId : UInt32) (answer : ByteArray) : ByteArray :=
  uint32BE objectId ++ bytes #[0x20, 0x04, 0x01] ++ Vlq.encodeUInt32 AttributeId.legitimate ++
    encodeObjectQualifier .fixed 1 ++ bytes #[0x00, 0x14, 0x00] ++
    Vlq.encodeUInt32 (UInt32.ofNat answer.size) ++ answer ++ uint32BE 0

/-- SetVariable of an encoded value to an address of an object, with the VLQ object
    qualifier, a zero byte and four fill bytes (s7commplus `_build_set_variable_payload`). -/
def setVariablePayload (objectId address : UInt32) (value : ByteArray) : ByteArray :=
  uint32BE objectId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 address ++ value ++
    encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0

/-! ## CreateObject reply -/

/-- The bytes of the last value of an attribute in a decoded tree: a value, or a
    struct up to its terminator. The emulator sends attribute 306 twice; like the
    Python client, the last one counts. -/
def attributeBytes (id : UInt32) : List Item → Option ByteArray
  | [] => none
  | .attribute attributeId value :: rest =>
    match attributeBytes id rest with
    | some later => some later
    | none => if attributeId = id then some value.encode else none
  | .attributeStruct attributeId structId :: rest =>
    match attributeBytes id rest with
    | some later => some later
    | none => if attributeId = id then some (structHeader structId ++ structBody 1 rest) else none
  | _ :: rest => attributeBytes id rest
where
  /-- The encoding of the struct's members up to its terminator, at nesting `depth`. -/
  structBody : Nat → List Item → ByteArray
    | _, [] => ByteArray.empty
    | depth, item :: rest =>
      match item with
      | .structEnd => if depth ≤ 1 then item.encode else item.encode ++ structBody (depth - 1) rest
      | .memberStruct .. => item.encode ++ structBody (depth + 1) rest
      | _ => item.encode ++ structBody depth rest

structure CreateObjectReply where
  returnValue : UInt64
  sessionId : UInt32
  serverSessionVersion : ByteArray
  /-- The public-key fingerprint a SessionKey controller advertises in attribute 233
      of its ServerSession object, such as `01:BD426B091F08731A`. -/
  fingerprint : Option String
  /-- The 20-byte session challenge a SessionKey controller sends in attribute 303. -/
  challenge : Option ByteArray
  /-- ServerSession.Role (attribute 299), a UDInt: the role of this session. -/
  role : Option UInt32 := none
  /-- ServerSession.Roles (attribute 305), a UDInt: every role the session may take. -/
  roles : Option UInt32 := none
  /-- The session's subscription container: the second object id, 0 when there is none
      (s7commplus `subscription_container_id`). -/
  subscriptionContainer : UInt32 := 0

/-- The last text value of attribute 233 that looks like a key fingerprint: s7commplus
    `parse_create_object_attributes` keeps the last one. -/
def findFingerprint : List Item → Option String
  | [] => none
  | .attribute 233 (.scalar (.wstring text)) :: rest =>
    match findFingerprint rest with
    | some later => some later
    | none =>
      match String.fromUTF8? text with
      | some value => if value.length = 19 ∧ value.toList[2]? = some ':' then some value else none
      | none => none
  | _ :: rest => findFingerprint rest

/-- The last scalar UDInt of attribute `id`, as s7commplus keeps ServerSession.Role and
    Roles. -/
def findUDInt (id : UInt32) : List Item → Option UInt32
  | [] => none
  | .attribute attributeId (.scalar (.udint value)) :: rest =>
    match findUDInt id rest with
    | some later => some later
    | none => if attributeId = id then some value else none
  | _ :: rest => findUDInt id rest

/-- The first USINT array of attribute 303: the session challenge. -/
def findChallenge : List Item → Option ByteArray
  | [] => none
  | .attribute 303 (.array 0x02 elements) :: _ => some elements
  | _ :: rest => findChallenge rest

/-- Whether `needle` occurs in `haystack` as contiguous bytes. -/
def containsBytes (haystack needle : ByteArray) : Bool :=
  (List.range (haystack.size + 1)).any fun start => haystack.extract start (start + needle.size) == needle

/-- Decode a CreateObject reply payload: return value, object ids, then the tree. The
    session echoes the ServerSessionVersion in SetupSession as s7commplus does, as the
    bytes the PLC sent; the decoder re-encodes the value, so a reply whose attribute 306
    is not in canonical form (leading zero VLQ groups, flags `0x90`) is refused rather
    than echoed differently. -/
def decodeCreateObjectReply (payload : ByteArray) : Except DecodeError CreateObjectReply := do
  let cursor : Cursor := { data := payload }
  let (returnValue, cursor) ← Vlq.decodeUInt64 cursor
  let (count, cursor) ← cursor.readUInt8
  if count = 0 then
    throw (.invalidField cursor.offset "CreateObject reply carries no object id")
  let (ids, cursor) ← decodeVlqList count.toNat cursor
  let (items, _) ← decodeTree cursor
  let some sessionId := ids.head? | throw (.invalidField 0 "no object id")
  let some version := attributeBytes AttributeId.serverSessionVersion items
    | throw (.invalidField 0 "CreateObject reply has no ServerSessionVersion")
  unless containsBytes payload (Vlq.encodeUInt32 AttributeId.serverSessionVersion ++ version) do
    throw (.invalidField 0 "the ServerSessionVersion is not in canonical form")
  pure
    { returnValue, sessionId, serverSessionVersion := version, fingerprint := findFingerprint items,
      challenge := findChallenge items, role := findUDInt AttributeId.serverSessionRole items,
      roles := findUDInt AttributeId.serverSessionRoles items,
      subscriptionContainer := (ids.drop 1).head?.getD 0 }

/-! ## The session state machine -/

inductive Phase where
  | connected
  | created
  | ready
  deriving BEq, DecidableEq, Repr

structure Session where
  phase : Phase
  sessionId : UInt32
  sequence : UInt16
  /-- The ServerSession.Role CreateObject asks for, if any. -/
  role : Option UInt32 := none
  deriving BEq, Repr

def Session.initial : Session := { phase := .connected, sessionId := 0, sequence := 0 }

/-- Subscription.CreditLimit (s7commplus `Ids.SUBSCRIPTION_CREDIT_LIMIT`). -/
def subscriptionCreditLimitAddress : UInt32 := 1053

/-- A request the session can send. -/
inductive Request where
  | initSsl
  | createObject
  | setupSession (serverSessionVersion : ByteArray)
  | read (request : ReadRequest)
  | write (request : WriteRequest)
  | explore (exploreId : UInt32) (attributes : List UInt32)
  /-- The SessionKey setup, with the encoded SecurityKey and the object qualifier's form. -/
  | setupSessionKey (serverSessionVersion securityKey : ByteArray) (form : QualifierForm := .fixed)
  /-- The session activation after a SessionKey setup. -/
  | activate
  /-- GetVarSubstreamed of an address of the session object. -/
  | getVarSubstreamed (address : UInt32)
  /-- GetVarSubstreamed in the S7-1200 SessionKey layout, for the legitimation challenge. -/
  | getVarSubstreamedV1 (address : UInt32)
  /-- GetVarSubstreamed of an address of another object, such as the I&M records of
      object 49 (`LeanS7CommPlus.Identification`). -/
  | getVariableOf (objectId address : UInt32)
  /-- SetVariable of an encoded value to an address of another object, such as the
      operating-state request and the clock (`LeanS7CommPlus.Control`). -/
  | setVariableOf (objectId address : UInt32) (value : ByteArray)
  /-- SetVarSubstreamed of the legitimation answer. -/
  | legitimate (answer : ByteArray)
  /-- SetVariable of a new encoded SecurityKey to address 1830: the key renewal. -/
  | renewSessionKey (securityKey : ByteArray)
  /-- SetVariable of an encoded value to an address of the session object: the
      legitimation response over TLS (`LeanS7CommPlus.TlsLegitimation`). -/
  | setVariable (address : UInt32) (value : ByteArray)
  /-- CreateObject of a data subscription in the session's subscription container
      (`Subscription.encodeSubscriptionRequest`). -/
  | createSubscription (request : Subscription.Request)
  /-- DeleteObject of a subscription (`Subscription.encodeDeleteSubscription`). -/
  | deleteSubscription (subscriptionId : UInt32) (form : QualifierForm)
  /-- SetVariable of a subscription's credit limit, which the controller does not answer
      (s7commplus `_build_subscription_credit_frame`). -/
  | subscriptionCredit (subscriptionId : UInt32) (creditLimit : UInt16)
  /-- CreateObject of an alarm subscription (`encodeAlarmSubscription`). -/
  | createAlarmSubscription (subscription : AlarmSubscription)
  /-- EXPLORE of the alarm subsystem's active alarms (`alarmExplorePayload`). -/
  | exploreAlarms
  /-- GetMultiVariables of several variables of one object (`variablesPayload`). -/
  | readVariables (objectId : UInt32) (variables : List UInt32) (form : QualifierForm)
  /-- GetVarSubstreamed of what a path of ids below an object names (`pathPayload`). -/
  | readPath (objectId : UInt32) (path : List UInt32)
  /-- SetVarSubstreamed of an encoded value to such a path (`pathWritePayload`). -/
  | writePath (objectId : UInt32) (path : List UInt32) (value : ByteArray)
  /-- CreateObject of an encoded object in another, such as a trace job (`Traces`). -/
  | createIn (parent : UInt32) (object : ByteArray)

def Request.function : Request → UInt16
  | .initSsl => FunctionCode.initSsl
  | .createObject => FunctionCode.createObject
  | .setupSession _ => FunctionCode.setMultiVariables
  | .read _ => FunctionCode.getMultiVariables
  | .write _ => FunctionCode.setMultiVariables
  | .explore .. => FunctionCode.explore
  | .setupSessionKey .. => FunctionCode.setMultiVariables
  | .activate => FunctionCode.setVariable
  | .getVarSubstreamed _ => FunctionCode.getVarSubstreamed
  | .getVarSubstreamedV1 _ => FunctionCode.getVarSubstreamed
  | .getVariableOf .. => FunctionCode.getVarSubstreamed
  | .setVariableOf .. => FunctionCode.setVariable
  | .legitimate _ => FunctionCode.setVarSubstreamed
  | .renewSessionKey _ => FunctionCode.setVariable
  | .setVariable .. => FunctionCode.setVariable
  | .createSubscription _ => FunctionCode.createObject
  | .deleteSubscription .. => FunctionCode.deleteObject
  | .subscriptionCredit .. => FunctionCode.setVariable
  | .createAlarmSubscription _ => FunctionCode.createObject
  | .exploreAlarms => FunctionCode.explore
  | .readVariables .. => FunctionCode.getMultiVariables
  | .readPath .. => FunctionCode.getVarSubstreamed
  | .writePath .. => FunctionCode.setVarSubstreamed
  | .createIn .. => FunctionCode.createObject

/-- The phase a request may be sent in. -/
def Request.phase : Request → Phase
  | .initSsl => .connected
  | .createObject => .connected
  | .setupSession _ => .created
  | .setupSessionKey .. => .created
  | _ => .ready

/-- The frame version and request header of a request in a session. -/
def Session.frameFor (session : Session) (request : Request) : FrameVersion × RequestHeader :=
  let header (sessionId : UInt32) (flags : UInt8) : RequestHeader :=
    { function := request.function, sequence := session.sequence, session := sessionId,
      transportFlags := flags }
  match request with
  | .initSsl => (.v1, header 0 0x30)
  | .createObject => (.v1, header ObjectId.nullServerSession 0x36)
  | .setupSession _ => (.v2, header session.sessionId 0x34)
  | .setupSessionKey .. => (.v2, header session.sessionId 0x34)
  | .subscriptionCredit .. => (.v1, header session.sessionId 0x74)
  | _ => (.v1, header session.sessionId 0x34)

def Request.payload (session : Session) : Request → ByteArray
  | .initSsl => initSslPayload
  | .createObject => createObjectPayload session.role
  | .setupSession version => setupSessionPayload session.sessionId version
  | .read request => request.encode none
  | .write request => request.encode none
  | .explore exploreId attributes => explorePayload exploreId attributes
  | .setupSessionKey version securityKey form => setupSessionKeyPayload session.sessionId securityKey version form
  | .activate => activationPayload session.sessionId session.sequence
  | .getVarSubstreamed address => getVarSubstreamedPayload session.sessionId address
  | .getVarSubstreamedV1 address => getVarSubstreamedV1Payload session.sessionId address session.sequence
  | .getVariableOf objectId address => getVarSubstreamedPayload objectId address
  | .setVariableOf objectId address value => setVariablePayload objectId address value
  | .legitimate answer => legitimatePayload session.sessionId answer
  | .renewSessionKey securityKey =>
    setVariablePayload session.sessionId AttributeId.sessionSetupLegitimation securityKey
  | .setVariable address value => setVariablePayload session.sessionId address value
  | .createSubscription request => Subscription.encodeSubscriptionRequest request
  | .deleteSubscription subscriptionId form => Subscription.encodeDeleteSubscription subscriptionId form
  | .subscriptionCredit subscriptionId creditLimit =>
    setVariablePayload subscriptionId subscriptionCreditLimitAddress (PValue.int creditLimit).encode
  | .createAlarmSubscription subscription => encodeAlarmSubscription subscription
  | .exploreAlarms => alarmExplorePayload
  | .readVariables objectId variables form => variablesPayload objectId variables form
  | .readPath objectId path => pathPayload objectId path
  | .writePath objectId path value => pathWritePayload objectId path value
  | .createIn parent object => alarmRequestSet parent ++ object

/-- Send `request`: the frame to put on the wire and the session after it, or `none`
    when the request is not allowed in the session's phase. -/
def Session.send (session : Session) (request : Request) : Option (ByteArray × RequestHeader × Session) :=
  if request.phase = session.phase then
    let (version, header) := session.frameFor request
    let frame := encodeFrame version (encodeRequestHeader header ++ request.payload session)
    some (frame, header, { session with sequence := session.sequence + 1 })
  else none

/-- Whether a reply header answers the outstanding request. -/
def answers (request : RequestHeader) (reply : ResponseHeader) : Bool :=
  isResponseOpcode reply.opcode && reply.sequence == request.sequence &&
    (reply.function == request.function || reply.function == errorFunction)

/-- The phase after a successful reply to a request of the given kind. -/
def Phase.after (phase : Phase) (request : Request) : Phase :=
  match request with
  | .initSsl => .connected
  | .createObject => .created
  | .setupSession _ => .ready
  | .setupSessionKey .. => .ready
  | _ => phase

/-- Whether a reply's function is checked: every request but InitSSL. -/
def Request.checksFunction : Request → Bool
  | .initSsl => false
  | _ => true

/-- The session id after a request's reply: CreateObject sets it. -/
def Request.nextSessionId : Request → UInt32 → Option UInt32 → UInt32
  | .createObject, _, some id => id
  | _, current, _ => current

/-- Accept a reply to the outstanding request. InitSSL is the only request whose reply
    function is not checked; CreateObject also sets the session id. -/
def Session.receive (session : Session) (request : Request) (pending : RequestHeader)
    (reply : ResponseHeader) (sessionId : Option UInt32) : Option Session :=
  if isResponseOpcode reply.opcode && reply.sequence == pending.sequence &&
      (!request.checksFunction || reply.function == pending.function ||
        reply.function == errorFunction) then
    some { session with
      phase := session.phase.after request
      sessionId := request.nextSessionId session.sessionId sessionId }
  else none

/-! ## Properties -/

/-- Sending is only possible in the request's phase, stamps the request with the
    session's sequence number and the request's function, keeps the phase, and
    advances the sequence number. -/
theorem Session.send_spec (session : Session) (request : Request) (frame : ByteArray)
    (header : RequestHeader) (next : Session)
    (h : session.send request = some (frame, header, next)) :
    request.phase = session.phase ∧ header.sequence = session.sequence ∧
      header.function = request.function ∧ next.phase = session.phase ∧
      next.sessionId = session.sessionId ∧ next.sequence = session.sequence + 1 := by
  unfold Session.send at h
  split at h
  · rename_i hphase
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hheader, hnext⟩ := h
    subst hheader hnext
    refine ⟨hphase, ?_, ?_, rfl, rfl, rfl⟩ <;>
      (unfold Session.frameFor; cases request <;> rfl)
  · contradiction

/-- A reply is accepted only if it carries the outstanding request's sequence number
    and, except for InitSSL, its function or the generic error function. -/
theorem Session.receive_spec (session : Session) (request : Request) (pending : RequestHeader)
    (reply : ResponseHeader) (sessionId : Option UInt32) (next : Session)
    (h : session.receive request pending reply sessionId = some next) :
    reply.sequence = pending.sequence ∧ isResponseOpcode reply.opcode ∧
      (request.checksFunction → reply.function = pending.function ∨ reply.function = errorFunction) ∧
      next.phase = session.phase.after request ∧ next.sequence = session.sequence := by
  simp only [Session.receive, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hc, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨hopcode, hsequence⟩, hfunction⟩ := hc
  refine ⟨hsequence, hopcode, fun hchecks => ?_, rfl, rfl⟩
  rcases hfunction with (hno | hsame) | herror
  · simp [hchecks] at hno
  · exact Or.inl hsame
  · exact Or.inr herror

/-- The phase after a request sent in its own phase: InitSSL, sent before TLS, leaves
    the session where it was; otherwise one step along CreateObject and SetupSession,
    and then ready for data requests. -/
theorem Phase.after_spec (request : Request) :
    request.phase.after request =
      match request with
      | .initSsl => Phase.connected
      | _ =>
        match request.phase with
        | .connected => Phase.created
        | .created => .ready
        | .ready => .ready := by
  cases request <;> rfl

/-- CreateObject asks for the role it is given, and for none otherwise. -/
theorem createObjectItems_role (role : Option UInt32) :
    findUDInt AttributeId.serverSessionRole (createObjectItems role) = role := by
  cases role <;> rfl

/-- InitSSL can only be sent before CreateObject. -/
theorem Session.initSsl_only_before_createObject (session : Session) :
    (session.send .initSsl).isSome → session.phase = .connected := by
  unfold Session.send
  split
  · rename_i hphase
    intro
    exact hphase.symm
  · simp

/-- Data requests (reads, writes, EXPLORE) can only be sent once the session is ready,
    and the only requests that make a session ready are the two SetupSessions. -/
theorem Session.ready_only_after_setup (session : Session) (request : Request) :
    session.phase.after request = .ready → session.phase = .ready ∨
      (∃ version, request = .setupSession version) ∨
      ∃ version securityKey form, request = .setupSessionKey version securityKey form := by
  cases request <;> simp [Phase.after]

/-! ## What the CreateObject reply decoder accepts

`decodeCreateObjectReply` is lossy: it keeps the first object id, three attributes of
the tree and the return value, and it ignores the bytes after the tree. So its theorem
characterises the payload instead of re-encoding the reply. -/

/-- An accepted CreateObject reply payload starts with a return value in any 64-bit
    VLQ form, a nonzero count, that many object ids in any 32-bit form, the first being
    the session id, and a well-nested object tree in an accepted form. The tree carries
    the ServerSessionVersion, fingerprint and challenge the reply reports. Whatever
    follows the tree (`payload` from `consumed` on) is not read. -/
theorem decodeCreateObjectReply_canonical (payload : ByteArray) (reply : CreateObjectReply)
    (h : decodeCreateObjectReply payload = .ok reply) :
    ∃ consumed returnBytes count ids idsBytes items treeBytes,
      payload.extract 0 consumed = returnBytes ++ bytes #[count] ++ idsBytes ++ treeBytes ∧
      Vlq.UInt64Form reply.returnValue returnBytes ∧ count ≠ 0 ∧ ids.length = count.toNat ∧
      VlqListForm ids idsBytes ∧ ids.head? = some reply.sessionId ∧
      Closes [] items ∧ ItemsForm items treeBytes ∧
      attributeBytes AttributeId.serverSessionVersion items = some reply.serverSessionVersion ∧
      reply.fingerprint = findFingerprint items ∧ reply.challenge = findChallenge items ∧
      reply.role = findUDInt AttributeId.serverSessionRole items ∧
      reply.roles = findUDInt AttributeId.serverSessionRoles items ∧
      containsBytes payload (Vlq.encodeUInt32 AttributeId.serverSessionVersion ++ reply.serverSessionVersion) := by
  simp only [decodeCreateObjectReply, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt64_form _ _ _ h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
      rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hcount, h⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · split at h
        · contradiction
        · rename_i _ r3 h3
          rw [hn2] at h3
          obtain ⟨hd3, hle3, hlen3, hf3⟩ := decodeVlqList_canonical _ _ _ _ h3
          simp only at hd3 hle3 hf3
          split at h
          · contradiction
          · rename_i _ r4 h4
            obtain ⟨hd4, hle4, hc4, hf4⟩ := decodeTree_canonical _ _ _ h4
            rw [hd3, hd1] at hf4
            split at h
            · rename_i sessionId hsession
              split at h
              · rename_i version hversion
                cases hc : containsBytes payload (Vlq.encodeUInt32 AttributeId.serverSessionVersion ++ version)
                · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
                simp only [hc, pure, Except.pure] at h
                simp only [↓reduceIte, Except.ok.injEq] at h
                subst h
                rw [hd1] at hx2 hd3 hf3
                refine ⟨r4.snd.offset, _, r2.fst, r3.fst, _, r4.fst, _, ?_, hf1, hcount, hlen3, hf3,
                  hsession, hc4, hf4, hversion, rfl, rfl, rfl, rfl, hc⟩
                rw [hx2, ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                  ByteArray.extract_append_extract_of_le _ (by omega) hle3,
                  ByteArray.extract_append_extract_of_le _ (by omega) hle4]
              · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Return values and EXPLORE trees

Pure decoders for what the client reads inline (phase 9a). -/

/-- The leading return value of a reply payload. -/
def decodeReturnValue (payload : ByteArray) : Except DecodeError UInt64 :=
  (Vlq.decodeUInt64 { data := payload }).map Prod.fst

/-- An accepted return value is a 64-bit VLQ in any accepted form at the start of the
    payload; the rest of the payload is not read. -/
theorem decodeReturnValue_canonical (payload : ByteArray) (value : UInt64)
    (h : decodeReturnValue payload = .ok value) :
    ∃ consumed, Vlq.UInt64Form value (payload.extract 0 consumed) := by
  obtain ⟨⟨decoded, cursor⟩, he, hf⟩ := Except.map_eq_ok h
  simp only at hf
  subst hf
  obtain ⟨-, -, hform⟩ := Vlq.decodeUInt64_form _ _ _ he
  exact ⟨cursor.offset, hform⟩

/-- A return value in upper-case hex, as Python's `{value:X}` prints it. -/
def hexUpper (value : UInt64) : String :=
  String.ofList ((Nat.toDigits 16 value.toNat).map Char.toUpper)

/-- A return value or PLC error code as the clients print it: `0x` and upper-case hex. -/
def showCode (value : UInt64) : String := s!"0x{hexUpper value}"

/-- SERVICE_TLS_ONLY (-520) in the low 16 bits of a return value from source 0 (OMS):
    the PLC refuses a session without TLS (s7commplus `ServiceResult.SERVICE_TLS_ONLY`). -/
def serviceTlsOnly : UInt64 := 0xFDF8

/-- SERVICE_TOO_MANY_SESSIONS (-113) in the low 16 bits of a return value from source 0. -/
def serviceTooManySessions : UInt64 := 0xFF8F

/-- An OMS return value with service result `code` (s7commplus `ReturnValue.from_int`):
    source byte (bits 39..32) zero and `code` in the low 16 bits. -/
def omsResult (value code : UInt64) : Bool :=
  (value >>> 32) &&& 0xFF == 0 && value &&& 0xFFFF == code

/-- `omsResult` with the failure flag (bit 63) set. -/
def omsFailure (value code : UInt64) : Bool :=
  value >>> 63 == 1 && omsResult value code

/-- Why a CreateObject reply that `decodeCreateObjectReply` refuses opened no session,
    when its return value says so (s7commplus `_create_object_without_session_message`
    and `_refused_session_message`). An S7-1500 (CPU 1512C-1 PN, FW V2.9) set to allow
    only secure PG/PC and HMI communication answers a non-TLS CreateObject with
    SERVICE_TLS_ONLY and no object id (gijzelaerr/s7commplus-python#34). -/
def createObjectRefusal (returnValue : UInt64) : Option String :=
  let base := s!"the PLC opened no session: CreateObject returned {showCode returnValue}"
  if omsFailure returnValue serviceTlsOnly then
    some s!"{base} (SERVICE_TLS_ONLY): the PLC accepts only TLS sessions; use s7commplus-lean-tls-cli"
  else if omsResult returnValue serviceTooManySessions then
    some s!"{base} (SERVICE_TOO_MANY_SESSIONS): it has no free connection resources; close other sessions and retry"
  else if returnValue >>> 63 == 1 then some base
  else none

/-- Consecutive object trees, each starting with `A1`, until the next byte is not `A1`.
    `fuel` bounds their number. s7commplus 0.3.0 sends the data blocks of an EXPLORE
    reply as consecutive top-level objects. Returns their items and the cursor after them. -/
def decodeTrees : Nat → Cursor → Except DecodeError (List Item × Cursor)
  | 0, cursor => .ok ([], cursor)
  | fuel + 1, cursor =>
    match cursor.readUInt8 with
    | .ok (0xa1, _) => do
      let (items, cursor) ← decodeTree cursor
      let (rest, cursor) ← decodeTrees fuel cursor
      pure (items ++ rest, cursor)
    | _ => .ok ([], cursor)

/-- `decodeTrees` returns the items of consecutive well-nested trees, each in an
    accepted form, back to back from the cursor. It does not read what follows them. -/
theorem decodeTrees_canonical (fuel : Nat) (cursor next : Cursor) (items : List Item)
    (h : decodeTrees fuel cursor = .ok (items, next)) :
    ∃ trees, items = trees.flatten ∧ cursor.offset ≤ next.offset ∧ next.data = cursor.data ∧
      JoinForm (fun tree input => Closes [] tree ∧ ItemsForm tree input) trees
        (cursor.data.extract cursor.offset next.offset) := by
  induction fuel generalizing cursor items next with
  | zero =>
    simp only [decodeTrees, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, Nat.le_refl _, rfl, extract_self _ _⟩
  | succ fuel ih =>
    unfold decodeTrees at h
    split at h
    · simp only [bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i _ r1 h1
        obtain ⟨hd1, hle1, hc1, hf1⟩ := decodeTree_canonical _ _ _ h1
        split at h
        · contradiction
        · rename_i _ r2 h2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨trees, hflat, hstop, hdata, hform⟩ := ih _ _ _ h2
          rw [hd1] at hform hdata
          exact ⟨r1.fst :: trees, by simp [hflat], by omega, hdata, _, _,
            (ByteArray.extract_append_extract_of_le _ hle1 hstop).symm, ⟨hc1, hf1⟩, hform⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, Nat.le_refl _, rfl, extract_self _ _⟩

end LeanS7CommPlus
