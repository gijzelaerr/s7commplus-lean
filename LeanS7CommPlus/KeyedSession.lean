import LeanS7CommPlus.Session
import LeanS7CommPlus.Integrity
import LeanS7CommPlus.IntegrityId
import LeanS7CommPlus.SessionKey

/-!
# Sessions with a SessionKey

After an accepted SessionKey setup, every request travels in a V3 frame sealed with
HMAC-SHA256 under the session key, and carries the next IntegrityId of its counter
before its trailing fill bytes. Replies are V3 too; a reply split over fragments is
checked with the state-resume chain of real S7-1200/1500 firmware, which starts with
the standard HMAC, so a single-fragment reply is a plain sealed frame.

`Session.sendKeyed_spec` states exactly what goes on the wire, and
`Session.sendKeyed_opens` that it opens under the session key to the request message.
-/

namespace LeanS7CommPlus

open LeanS7

/-- The fill bytes after a keyed request's IntegrityId: three for the activation and the
    S7-1200 challenge read, five for EXPLORE, four for the other requests, the
    legitimation answer included (see `legitimatePayload`).

    EXPLORE has five, as s7commplus sends it (`integrity_tail=5`): a CPU 1512SP F-1 PN
    FW V2.6 answers an EXPLORE with the id before four bytes with a fatal SystemEvent,
    and accepts s7commplus's (s7commplus-lean run of 2026-11-29). -/
def Request.integrityTail : Request → Nat
  | .activate => 3
  | .getVarSubstreamedV1 _ => 3
  | .explore _ _ => 5
  | .createSubscription request => (Subscription.encodeSubscriptionRequest request).size - request.requestSet.size
  | .createAlarmSubscription s => (encodeAlarmSubscription s).size - 11
  | .exploreAlarms => 5
  | _ => 4

/-- The session key, the IntegrityId counters and the PLC's key family of a keyed session. -/
structure Keyed where
  sessionKey : ByteArray
  counters : IntegrityCounters
  family : KeyFamily

/-- The state right after an accepted SessionKey setup: both counters at zero. -/
def Keyed.install (sessionKey : ByteArray) (family : KeyFamily) : Keyed :=
  { sessionKey, counters := {}, family }

def Keyed.mac (keyed : Keyed) : Mac := .hmacSha256 keyed.sessionKey

/-- The request message under a keyed session: header, then the payload with the
    IntegrityId before its fill. -/
def Session.keyedMessage (session : Session) (request : Request) (id : UInt32) : ByteArray :=
  encodeRequestHeader (session.frameFor request).2 ++
    insertIntegrityId (request.payload session) request.integrityTail id

/-- Send `request` in a keyed session: the sealed V3 frame, its header, and the session
    and counters after it; `none` outside the request's phase. -/
def Session.sendKeyed (session : Session) (keyed : Keyed) (request : Request) :
    Option (ByteArray × RequestHeader × Session × Keyed) :=
  if request.phase = session.phase then
    let (id, counters) := keyed.counters.next request.function
    some (sealV3 keyed.mac (session.keyedMessage request id), (session.frameFor request).2,
      { session with sequence := session.sequence + 1 }, { keyed with counters })
  else none

/-- Whether a SessionKey session is activated with the address-323 SetVariable. An
    S7-1200 (key family 01) is not: s7commplus `_sends_session_activation` leaves it out,
    because a CPU 1215C FW V4.2 resets the connection on the next CreateObject after it
    (s7commplus#136), and a CPU 1211C FW V4.5.2 configured as V4.2 refused the first write
    of a session that sent it, its write id one too high (s7commplus-lean run of
    2026-11-29). Nor is PLCSIM (key family 03): PLCSIM Advanced V8 resets the connection on
    the next CreateObject after it (s7commplus#66). -/
def sendsActivation (family : KeyFamily) : Bool := family == .s71500

/-- An S7-1500 (key family 00) expects the write counter to continue from the session
    activation: the activation's ObjectQualifier carries its sequence number as
    KEY_QUALIFIER, and the next write-class IntegrityId is that number plus one, which is
    the session's sequence number right after the activation (`nextSequence`). TIA Portal
    and a WinCC panel activate with 4 and write with 5; a CPU 1512SP F-1 PN FW V2.6
    answers a lower id with a fatal SystemEvent (s7commplus#248, and the s7commplus-lean
    run of 2026-11-29: activation 3, s7commplus writes with 4, the counter from 0 is
    refused). Other families keep their counters. -/
def Keyed.continueAfterActivation (keyed : Keyed) (family : KeyFamily) (nextSequence : UInt16) : Keyed :=
  if family = .s71500 then
    { keyed with counters := { keyed.counters with write := nextSequence.toUInt32 } }
  else keyed

/-- An S7-1200 (key family 01) takes 1 as the first read IntegrityId of a session, and every
    read after it counts on from there: a CPU 1215C FW V4.0 (run of 2026-12-23) also takes a
    first read with id 0, but then wants 1 and resets the connection on 2, and an S7-1215C
    on FW V4.2 resets on a first data read one id too low (s7commplus#136). s7commplus gets
    the same ids from a skip after the setup or the legitimation
    (`_skip_integrity_ids_after_legitimation`): its challenge read already carries id 1 (see
    `replyIntegrityId`). -/
def Keyed.skipFirstRead (keyed : Keyed) (family : KeyFamily) : Keyed :=
  if family = .s71200 then { keyed with counters := { keyed.counters with read := keyed.counters.read + 1 } }
  else keyed

/-- Without a password legitimation, an S7-1200's first write carries id 1 as well (the
    #136 capture shows the ids). After one it carries the next id, also 1, since the answer
    took id 0: a CPU 1211C FW V4.5.2 configured as V4.2 refuses the first write with a
    fatal SystemEvent when the counter skips then too (s7commplus run of 2026-11-30). -/
def Keyed.skipFirstWrite (keyed : Keyed) (family : KeyFamily) : Keyed :=
  if family = .s71200 then { keyed with counters := { keyed.counters with write := keyed.counters.write + 1 } }
  else keyed

/-- Check a keyed reply, possibly fragmented, and return its message. A multi-fragment
    reply chains its fragments' tags in one of three ways, fixed for the whole reply, as
    s7commplus `_fragment_hmac` detects them: the state-resume chain of real firmware,
    PLCSIM's feed-forward chain, or, from an S7-1200 only, tags of their own on each
    fragment. A CPU 1215C FW V4.0 (key family 01) and a CPU 1512SP F-1 PN FW V1.8 (00) use
    the state-resume chain (s7commplus runs of 2026-12-25); a CPU 1211C FW V4.5.2 (01) did
    not for an EXPLORE reply in two fragments (s7commplus-lean run of 2026-11-29), and
    which of the other two it used was not recorded. Every chain is keyed with the session
    key, and a single fragment opens the same way in all three. -/
def Keyed.openReply (keyed : Keyed) (reply : ByteArray) : Except OpenError ByteArray :=
  match openFragments (.stateResume keyed.sessionKey) reply with
  | .ok message => .ok message
  | .error error =>
    match openFragments (.feedForward keyed.mac) reply with
    | .ok message => .ok message
    | .error _ =>
      if keyed.family = .s71200 then
        match openFragments (.independent keyed.mac) reply with
        | .ok message => .ok message
        | .error _ => .error error
      else .error error

/-! ## Where a keyed reply carries its IntegrityId

A peer fact the session cannot detect: the emulator and a CPU 1214C share key family 01
but end the SetMultiVariables reply differently (the controller sends four fill bytes
after the IntegrityId). -/

/-- The kind of peer, for the facts the session cannot detect. -/
inductive PeerProfile where
  /-- A real controller (or PLCSIM), following s7commplus's hardware rules. -/
  | controller
  /-- The s7commplus emulator (`SessionKeyServer`), as `integration/run.py` runs it. -/
  | emulator
  deriving Repr, BEq, DecidableEq

/-- Where a keyed reply carries its IntegrityId, per peer, key family and function.

    - **Controllers** follow s7commplus's V1 SessionKey profile, which its hardware runs
      validated (s7commplus#136: `_strip_response_integrity_id`,
      `_integrity_id_follows_body`). GetMultiVariables replies carry the id after the
      body, then four fill bytes: on a CPU 1214C FW V4.2 (`fixtures/`), and in captures
      of 2026-12-06 of a CPU 1211C FW V4.5.2, a CPU 1512SP F-1 PN FW V1.8.4 and a CPU
      1511-1 PN FW V2.9.9, for reads the controller answered and for reads of an
      optimized DB it refused. PLCSIM's read replies keep the unchecked layout. EXPLORE
      replies carry the id after the body too. So do every PLCSIM reply, an S7-1200's
      CreateObject and SetMultiVariables replies, and an S7-1500's write-class replies
      (SetMultiVariables, SetVariable, CreateObject, DeleteObject): a CPU 1512SP F-1 PN
      FW V2.6 answers a write with the return value first (s7commplus#248). Captures of
      2026-12-06 add SetVariable and GetVarSubstreamed on both key families: a CPU 1211C
      FW V4.5.2 (family 01), a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1511-1 PN FW V2.9.9
      (family 00) answer both with the return value first and the id after the body. The
      id's value settles the layout: on every captured reply it is the request's id plus
      the sequence number, so in a CPU 1211C renewal reply `00 05 00000000` the `00` is
      the return value and `05` the id. Every other reply leads with it.
    - **The emulator** (`server.py`, the V1 branch of `_handle_client`): a
      GetMultiVariables reply carries the id after the body with no fill (`… 00 00 02`),
      and an EXPLORE reply starts with its return value. With a key of family 01 its
      SetMultiVariables reply carries the id after the body and four zero bytes
      (`00 00 02 00000000`, s7commplus#286; with no fill up to s7commplus 0.9.0,
      s7commplus#136) and its SetVariable reply the return value, the id and four fill
      bytes (s7commplus#265). With a key of family 00 (s7commplus#292) its
      GetMultiVariables, SetMultiVariables, SetVariable and GetVarSubstreamed replies
      end like the 2026-12-06 captures of that family: the body, which starts with the
      return value, then the id and four zero bytes; there its rows are the controller's
      (`responseIntegrity_emulator_s71500`). With a key of family 01 its GetVarSubstreamed
      reply carries the id after the body with no fill, in place of the legacy zero id,
      and the clients read its return value first (s7commplus#293). On both families a
      keyed CreateObject (a subscription) is answered with the return value, the object
      ids, the id and four zero bytes (s7commplus#294). On family 01 the SetVariable,
      GetVarSubstreamed and CreateObject rows are the controller's
      (`responseIntegrity_emulator_s71200`). Other replies lead with the id. In 0.3.0
      (probed 2026-11-11) every write reply led with it. -/
def responseIntegrity (peer : PeerProfile) (family : KeyFamily) (function : UInt16) :
    ResponseIntegrity :=
  match peer with
  | .emulator =>
    if function = FunctionCode.getMultiVariables then
      if family = .s71500 then .trailing 4 else .trailing 0
    else if function = FunctionCode.explore then .afterBody
    else if family = .s71200 ∧ function = FunctionCode.setMultiVariables then .trailing 4
    else if family = .s71200 ∧
        (function = FunctionCode.setVariable ∨ function = FunctionCode.getVarSubstreamed ∨
          function = FunctionCode.createObject) then
      .afterBody
    else if family = .s71500 ∧
        (function = FunctionCode.setMultiVariables ∨ function = FunctionCode.setVariable ∨
          function = FunctionCode.getVarSubstreamed ∨ function = FunctionCode.createObject) then
      .afterBody
    else .leading
  | .controller =>
    if function = FunctionCode.getMultiVariables then
      if family = .plcsim then .afterBody else .trailing 4
    else if function = FunctionCode.explore then .afterBody
    else if family = .plcsim then .afterBody
    else if family = .s71200 ∧
        (function = FunctionCode.createObject ∨ function = FunctionCode.setMultiVariables ∨
          function = FunctionCode.setVariable ∨ function = FunctionCode.getVarSubstreamed) then
      .afterBody
    else if family = .s71500 ∧
        (function = FunctionCode.setMultiVariables ∨ function = FunctionCode.setVariable ∨
          function = FunctionCode.createObject ∨ function = FunctionCode.deleteObject ∨
          function = FunctionCode.getVarSubstreamed) then
      .afterBody
    else .leading

/-- With a key of family 00 the emulator places the IntegrityId of a GetMultiVariables,
    SetMultiVariables, SetVariable or GetVarSubstreamed reply where an S7-1500 does
    (s7commplus#292), and that of a CreateObject reply after the body too (s7commplus#294).
    Its EXPLORE replies still lack the ExploreId, and its DeleteObject replies still lead
    with the id. -/
theorem responseIntegrity_emulator_s71500 (function : UInt16)
    (h : function = FunctionCode.getMultiVariables ∨ function = FunctionCode.setMultiVariables ∨
      function = FunctionCode.setVariable ∨ function = FunctionCode.getVarSubstreamed ∨
      function = FunctionCode.createObject) :
    responseIntegrity .emulator .s71500 function = responseIntegrity .controller .s71500 function := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- With a key of family 01 the emulator carries the IntegrityId of a SetVariable,
    GetVarSubstreamed or CreateObject reply after the body, as an S7-1200 does
    (s7commplus#265, #293, #294). Its GetMultiVariables and SetMultiVariables rows still
    differ from a controller's (`.trailing 0` and `.trailing 4` against `.trailing 4` and
    `.afterBody`). -/
theorem responseIntegrity_emulator_s71200 (function : UInt16)
    (h : function = FunctionCode.setVariable ∨ function = FunctionCode.getVarSubstreamed ∨
      function = FunctionCode.createObject) :
    responseIntegrity .emulator .s71200 function = responseIntegrity .controller .s71200 function := by
  rcases h with rfl | rfl | rfl <;> rfl

/-! ## The value of a reply's IntegrityId

Captures fix what a controller's reply id is worth, not only where it sits. -/

/-- The IntegrityId a controller's keyed reply to `request` carries, given the id the
    request used (its counter's value, `IntegrityCounters.next`) and the request's
    sequence number; `none` where no capture fixes it, and the reply is not checked.

    The rule: the request's id plus its sequence number. It holds on about 1,500 keyed
    replies in the lab captures (s7-testlab, 2026-11-28 to 2026-12-07): Lean, s7commplus
    and TIA Portal sessions with a CPU 1211C FW V4.5.2
    configured as V4.2 (key family 01) and a CPU 1512SP F-1 PN on FW V2.6.1 and V1.8.4
    and a CPU 1511-1 PN FW V2.9.9 (key family 00), and the CPU 1214C FW V4.2 fixture. They cover
    GetMultiVariables, SetMultiVariables, SetVariable, GetVarSubstreamed and EXPLORE on
    both families, and the legitimation (SetVarSubstreamed) on family 01 only; the
    largest pair is id 63 at sequence 66, reply id 129. Two requests do not carry their
    counter's id where the controller reads it, and the reply follows what it reads:

    - the session activation: its key qualifier is the sequence number, and the reply
      id is twice the sequence number (S7-1500 FW V1.8.4 and V2.9.9 in Lean sessions,
      reply id 4 at sequence 2; the CPU 1214C fixture, 6 at sequence 3);
    - the S7-1200 challenge read (`getVarSubstreamedV1`), which s7commplus sends as the
      first keyed read, with id 0: the reply id is one plus the sequence number (CPU 1211C
      FW V4.5.2, reply id 3 at sequence 2). The constant `01` before the id is what the
      controller reads as the id, and the id 0 with the three bytes after it as the fill.
      So the layout holds only for id 0: a CPU 1215C FW V4.0 resets the connection when it
      follows a level read and carries id 1, and answers it when the counter's id replaces
      the constant, with that id plus the sequence number (run of 2026-12-23). The client
      therefore reads the challenge in the generic layout (`legitimationChallengeRequest`),
      which that CPU answers by the rule too.

    PLCSIM (key family 03), the legitimation on an S7-1500, and the requests Lean never
    sends keyed are not covered. Of those, TIA Portal's GetLink and DeleteObject replies
    follow the rule, except the DeleteObject that closes the session (return value, the
    session id, four zero bytes: no id) and two refused ones.

    No capture comes near the ends of the counters: the sum is taken modulo 2³² as a
    choice of the model, and the 16-bit sequence number wraps after 65,536 requests
    without a capture of what the controller adds then. -/
def replyIntegrityId (family : KeyFamily) (request : Request) (requestId : UInt32)
    (sequence : UInt16) : Option UInt32 :=
  if family = .plcsim then none
  else
    match request with
    | .read _ | .write _ | .explore .. | .getVarSubstreamed _ | .getVariableOf .. | .renewSessionKey _ =>
      some (requestId + sequence.toUInt32)
    | .activate => some (sequence.toUInt32 + sequence.toUInt32)
    | .getVarSubstreamedV1 _ =>
      if family = .s71200 && requestId = 0 then some (1 + sequence.toUInt32) else none
    | .legitimate _ => if family = .s71200 then some (requestId + sequence.toUInt32) else none
    | _ => none

/-- The IntegrityId of a reply over TLS (V2 frames with IntegrityIds, no SessionKey), as
    for `replyIntegrityId`; only read replies are covered. The one capture is s7commplus's
    debug log of a CPU 1511-1 PN FW V2.9.9 (2026-11-29): the DB read with read id 1 at
    sequence 4 is answered `… 00 00 05 00000000`. Its write reply ends `00 06 00000000`,
    but the log does not record that request's sequence number. -/
def tlsReplyIntegrityId (request : Request) (requestId : UInt32) (sequence : UInt16) :
    Option UInt32 :=
  match request with
  | .read _ => some (requestId + sequence.toUInt32)
  | _ => none

/-- Where the s7commplus emulator puts the IntegrityId of a keyed reply, for checking its
    value: `some fill` when the payload ends with the id in its shortest form and `fill`
    zero bytes, `none` when the id leads the payload. The emulator's V1 SessionKey branch
    (`server.py`, `_keyed_response`, from gijzelaerr/s7commplus-python#288)
    ends GetMultiVariables, GetVarSubstreamed and EXPLORE replies with the id, the
    legitimation reply with the id and four zero bytes, and with a key of family 01 its
    SetMultiVariables and SetVariable replies with the id and four zero bytes. With a key
    of family 00 (s7commplus#292) it ends GetMultiVariables, SetMultiVariables,
    SetVariable and GetVarSubstreamed replies with the id and four zero bytes, as the
    2026-12-06 captures of that family do. With a key of family 00 or 01 it ends a keyed
    CreateObject reply (a subscription) with the id and four zero bytes (s7commplus#294).
    Every other reply leads with it. Its values follow `replyIntegrityId`.

    This differs from `responseIntegrity .emulator` for the legitimation reply, and for
    GetVarSubstreamed with a key of family 03, which that table reads as leading: it says
    where the body decoders start, and those replies start with a return value of 0, which
    reads as a leading id. Their id's value is at the end, which is what this table
    gives. -/
def emulatorReplyIdFill (family : KeyFamily) (function : UInt16) : Option Nat :=
  if family = .s71500 ∧
      (function = FunctionCode.getMultiVariables ∨ function = FunctionCode.setMultiVariables ∨
        function = FunctionCode.setVariable ∨ function = FunctionCode.getVarSubstreamed) then some 4
  else if (family = .s71500 ∨ family = .s71200) ∧ function = FunctionCode.createObject then some 4
  else if function = FunctionCode.getMultiVariables ∨ function = FunctionCode.getVarSubstreamed ∨
      function = FunctionCode.explore then some 0
  else if function = FunctionCode.setVarSubstreamed then some 4
  else if family = .s71200 ∧
      (function = FunctionCode.setMultiVariables ∨ function = FunctionCode.setVariable) then some 4
  else none

/-- Check that an emulator reply payload carries `expected` as its IntegrityId where
    `emulatorReplyIdFill` puts it. -/
def checkEmulatorReplyIntegrityId (family : KeyFamily) (function : UInt16) (expected : UInt32)
    (payload : ByteArray) : Except String Unit :=
  match emulatorReplyIdFill family function with
  | some fill =>
    let tail := Vlq.encodeUInt32 expected ++ ByteArray.mk (Array.replicate fill 0)
    if tail.size ≤ payload.size ∧ payload.extract (payload.size - tail.size) payload.size = tail then .ok ()
    else .error s!"emulator reply does not end with IntegrityId {expected} and {fill} zero bytes"
  | none =>
    match decodeLeadingIntegrityId payload with
    | .error error => .error s!"emulator reply IntegrityId: {reprStr error}"
    | .ok (id, _) =>
      if id = expected then .ok ()
      else .error s!"emulator reply IntegrityId {id}, expected {expected} (the request's id plus its sequence number)"

/-- An emulator reply accepted where `emulatorReplyIdFill` says `some fill` ends with
    exactly the expected IntegrityId, in its shortest form, and `fill` zero bytes. -/
theorem checkEmulatorReplyIntegrityId_ends (family : KeyFamily) (function : UInt16) (expected : UInt32)
    (payload : ByteArray) (fill : Nat) (hfill : emulatorReplyIdFill family function = some fill)
    (h : checkEmulatorReplyIntegrityId family function expected payload = .ok ()) :
    ∃ body, payload = body ++ (Vlq.encodeUInt32 expected ++ ByteArray.mk (Array.replicate fill 0)) := by
  unfold checkEmulatorReplyIntegrityId at h
  rw [hfill] at h
  simp only at h
  split at h
  · rename_i hcheck
    obtain ⟨-, htail⟩ := hcheck
    have hsplit := ByteArray.eq_extract_append_extract payload
      (payload.size - (Vlq.encodeUInt32 expected ++ ByteArray.mk (Array.replicate fill 0)).size) (Nat.sub_le _ _)
    rw [htail] at hsplit
    exact ⟨_, hsplit⟩
  · contradiction

/-- An emulator reply accepted where the id leads the payload starts with the expected
    IntegrityId in some 32-bit VLQ form. -/
theorem checkEmulatorReplyIntegrityId_leading (family : KeyFamily) (function : UInt16) (expected : UInt32)
    (payload : ByteArray) (hfill : emulatorReplyIdFill family function = none)
    (h : checkEmulatorReplyIntegrityId family function expected payload = .ok ()) :
    ∃ rest, decodeLeadingIntegrityId payload = .ok (expected, rest) := by
  unfold checkEmulatorReplyIntegrityId at h
  rw [hfill] at h
  simp only at h
  split at h
  · contradiction
  · rename_i id rest hdecode
    split at h
    · rename_i hid
      exact ⟨rest, hid ▸ hdecode⟩
    · contradiction

/-- Check a reply's IntegrityId value where `peer` puts it: a controller's as
    `checkReplyIntegrityId` reads it, the emulator's as `checkEmulatorReplyIntegrityId`. -/
def checkPeerReplyIntegrityId (peer : PeerProfile) (family : KeyFamily) (function : UInt16)
    (expected : UInt32) (payload : ByteArray) : Except String Unit :=
  match peer with
  | .controller => checkReplyIntegrityId function expected payload
  | .emulator => checkEmulatorReplyIntegrityId family function expected payload

/-- Check the IntegrityId of the reply to `request` when one is `expected`, where `peer`
    puts it (`checkPeerReplyIntegrityId`; `family` only matters for the emulator). A reply
    with the generic error function is not checked: no capture shows one in a session
    with IntegrityIds. -/
def checkReplyTo (request : Request) (expected : Option UInt32) (reply : ResponseHeader)
    (payload : ByteArray) (peer : PeerProfile := .controller) (family : KeyFamily := .s71200) :
    Except String Unit :=
  match expected with
  | none => .ok ()
  | some expected =>
    if reply.function = request.function then
      checkPeerReplyIntegrityId peer family request.function expected payload
    else .ok ()

/-- Open a keyed reply to `request`, split it into header and payload, and check its
    IntegrityId against `expected` (`checkReplyTo`). -/
def Keyed.openReplyTo (keyed : Keyed) (request : Request) (expected : Option UInt32)
    (reply : ByteArray) (peer : PeerProfile := .controller) (family : KeyFamily := .s71200) :
    Except String (ResponseHeader × ByteArray) :=
  match keyed.openReply reply with
  | .error error => .error s!"keyed reply: {reprStr error}"
  | .ok message =>
    match splitResponse message with
    | .error error => .error s!"reply header: {reprStr error}"
    | .ok (header, payload) =>
      match checkReplyTo request expected header payload peer family with
      | .error message => .error message
      | .ok () => .ok (header, payload)

/-- A keyed reply accepted with an expected IntegrityId opens under the session key to a
    response message, and unless it is a generic error or an EXPLORE reply, its payload
    ends with exactly the expected id and the four zero bytes. -/
theorem Keyed.openReplyTo_spec (keyed : Keyed) (request : Request) (expected : UInt32)
    (reply : ByteArray) (header : ResponseHeader) (payload : ByteArray)
    (h : keyed.openReplyTo request (some expected) reply = .ok (header, payload))
    (hfunction : header.function = request.function)
    (hexplore : request.function ≠ FunctionCode.explore) :
    ∃ message, keyed.openReply reply = .ok message ∧
      splitResponse message = .ok (header, payload) ∧
      ∃ body, payload = body ++ (Vlq.encodeUInt32 expected ++ replyFill) := by
  unfold Keyed.openReplyTo at h
  split at h
  · contradiction
  · rename_i message hopen
    split at h
    · contradiction
    · rename_i header' payload' hsplit
      split at h
      · contradiction
      · rename_i hcheck
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨message, hopen, hsplit, ?_⟩
        unfold checkReplyTo at hcheck
        simp only [hfunction, ite_true, checkPeerReplyIntegrityId] at hcheck
        exact checkReplyIntegrityId_ends _ _ _ hexplore hcheck

/-- With nothing expected, `openReplyTo` is `openReply` and `splitResponse`. -/
theorem Keyed.openReplyTo_none (keyed : Keyed) (request : Request) (reply : ByteArray)
    (header : ResponseHeader) (payload : ByteArray)
    (h : keyed.openReplyTo request none reply = .ok (header, payload)) :
    ∃ message, keyed.openReply reply = .ok message ∧ splitResponse message = .ok (header, payload) := by
  unfold Keyed.openReplyTo at h
  split at h
  · contradiction
  · rename_i message hopen
    split at h
    · contradiction
    · rename_i header' payload' hsplit
      split at h
      · contradiction
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨message, hopen, hsplit⟩

/-! ## Key renewal

A SessionKey expires, so the client renews it: it reads a fresh challenge, builds a new
SecurityKey, and writes it with SetVariable to address 1830, all under the old key.
The new key is installed only once the reply opens under the old key and accepts the
write; otherwise the session is closed. s7commplus renews every 25 minutes. -/

/-- A SetVariable reply message accepts the write: it carries the SetVariable function
    (not the generic error), and after its leading IntegrityId, the low 16 bits of the
    return value have no sign bit (s7commplus `_check_set_variable_response`). -/
def setVariableAccepted (message : ByteArray) : Bool :=
  match splitResponse message with
  | .error _ => false
  | .ok (header, payload) =>
    header.function == FunctionCode.setVariable &&
      match decodeLeadingIntegrityId payload with
      | .error _ => false
      | .ok (_, rest) =>
        match decodeReturnValue rest with
        | .ok returnValue => returnValue &&& 0x8000 == 0
        | .error _ => false

/-- An accepted SetVariable reply is a response header with the SetVariable function,
    a leading IntegrityId in any 32-bit VLQ form, and a return value whose low 16 bits
    have no sign bit. -/
theorem setVariableAccepted_spec (message : ByteArray) (h : setVariableAccepted message = true) :
    ∃ header reserved1 reserved2 idBytes id rest returnValue,
      message = encodeResponseHeaderWith reserved1 reserved2 header ++ (idBytes ++ rest) ∧
      header.function = FunctionCode.setVariable ∧ Vlq.UInt32Form id idBytes ∧
      decodeReturnValue rest = .ok returnValue ∧ returnValue &&& 0x8000 = 0 := by
  unfold setVariableAccepted at h
  split at h
  · contradiction
  · rename_i header payload hsplit
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hfunction, h⟩ := h
    split at h
    · contradiction
    · rename_i id rest hleading
      split at h
      · rename_i returnValue hreturn
        obtain ⟨-, reserved1, reserved2, hmessage⟩ := splitResponse_canonical _ _ _ hsplit
        obtain ⟨idBytes, hpayload, hform⟩ := decodeLeadingIntegrityId_canonical _ _ _ hleading
        refine ⟨header, reserved1, reserved2, idBytes, id, rest, returnValue, ?_, hfunction, hform,
          hreturn, by simpa using h⟩
        rw [hmessage, hpayload]
      · contradiction

/-- A SetVariable reply message accepts the write, for a peer whose reply carries its
    IntegrityId after the body (an S7-1500, `responseIntegrity`): the SetVariable function,
    and a return value at the start of the payload whose low 16 bits have no sign bit.
    Lossy like `setVariableAccepted`: the id after the return value is not read. -/
def setVariableAcceptedAfterBody (message : ByteArray) : Bool :=
  match splitResponse message with
  | .error _ => false
  | .ok (header, payload) =>
    header.function == FunctionCode.setVariable &&
      match decodeReturnValue payload with
      | .ok returnValue => returnValue &&& 0x8000 == 0
      | .error _ => false

/-- An accepted after-body SetVariable reply is a response header with the SetVariable
    function, then a payload whose return value has no sign bit in its low 16 bits. -/
theorem setVariableAcceptedAfterBody_spec (message : ByteArray)
    (h : setVariableAcceptedAfterBody message = true) :
    ∃ header reserved1 reserved2 payload returnValue,
      message = encodeResponseHeaderWith reserved1 reserved2 header ++ payload ∧
      header.function = FunctionCode.setVariable ∧
      decodeReturnValue payload = .ok returnValue ∧ returnValue &&& 0x8000 = 0 := by
  unfold setVariableAcceptedAfterBody at h
  split at h
  · contradiction
  · rename_i header payload hsplit
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hfunction, h⟩ := h
    split at h
    · rename_i returnValue hreturn
      obtain ⟨-, reserved1, reserved2, hmessage⟩ := splitResponse_canonical _ _ _ hsplit
      exact ⟨header, reserved1, reserved2, payload, returnValue, hmessage, hfunction, hreturn,
        by simpa using h⟩
    · contradiction

/-- Whether a SetVariable reply accepts the write, where the peer puts its IntegrityId. -/
def setVariableAcceptedFor (integrity : ResponseIntegrity) (message : ByteArray) : Bool :=
  match integrity with
  | .afterBody => setVariableAcceptedAfterBody message
  | _ => setVariableAccepted message

/-- Finish a renewal with the reply to the SecurityKey write: the session with the new
    key, or `none` when the session must be closed. `integrity` is where the peer puts
    the reply's IntegrityId (`responseIntegrity` for SetVariable). -/
def Keyed.finishRenewal (keyed : Keyed) (newKey reply : ByteArray)
    (integrity : ResponseIntegrity := .leading) : Option Keyed :=
  match keyed.openReply reply with
  | .error _ => none
  | .ok message =>
    if setVariableAcceptedFor integrity message then some { keyed with sessionKey := newKey } else none

/-! ## Properties -/

/-- What a keyed send puts on the wire: the request message, with the IntegrityId the
    request's own counter holds, sealed under the session key. Only that counter steps;
    the phase, header and sequence number are those of a plain send. -/
theorem Session.sendKeyed_spec (session : Session) (keyed : Keyed) (request : Request)
    (frame : ByteArray) (header : RequestHeader) (next : Session) (keyed' : Keyed)
    (h : session.sendKeyed keyed request = some (frame, header, next, keyed')) :
    request.phase = session.phase ∧ header = (session.frameFor request).2 ∧
      frame = sealV3 keyed.mac (session.keyedMessage request (keyed.counters.next request.function).1) ∧
      keyed'.counters = (keyed.counters.next request.function).2 ∧
      keyed'.sessionKey = keyed.sessionKey ∧
      next.phase = session.phase ∧ next.sequence = session.sequence + 1 := by
  unfold Session.sendKeyed at h
  split at h
  · rename_i hphase
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hframe, hheader, hnext, hkeyed⟩ := h
    subst hframe hheader hnext hkeyed
    exact ⟨hphase, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

/-! ## Sessions with IntegrityIds and no SessionKey (TLS)

A V2 session over TLS (an S7-1200 from FW V4.3, an S7-1500 from FW V2.9) carries the same
request messages as a keyed session, header then payload with the IntegrityId before
its fill, in a plain V2 frame: TLS protects the bytes, so there is no HMAC. s7commplus
sends a CPU 1511-1 PN FW V2.9.9 exactly these frames (its debug log of 2026-11-29). -/

/-- Send `request` in a V2 session with IntegrityIds: the V2 frame, its header, and the
    session and counters after it; `none` outside the request's phase. -/
def Session.sendV2 (session : Session) (counters : IntegrityCounters) (request : Request) :
    Option (ByteArray × RequestHeader × Session × IntegrityCounters) :=
  if request.phase = session.phase then
    let (id, next) := counters.next request.function
    some (encodeFrame .v2 (session.keyedMessage request id), (session.frameFor request).2,
      { session with sequence := session.sequence + 1 }, next)
  else none

/-- What a V2 send puts on the wire: the keyed request message with the IntegrityId its
    own counter holds, in a V2 frame. Only that counter steps; the phase, header and
    sequence number are those of a plain send. -/
theorem Session.sendV2_spec (session : Session) (counters : IntegrityCounters) (request : Request)
    (frame : ByteArray) (header : RequestHeader) (next : Session) (counters' : IntegrityCounters)
    (h : session.sendV2 counters request = some (frame, header, next, counters')) :
    request.phase = session.phase ∧ header = (session.frameFor request).2 ∧
      frame = encodeFrame .v2 (session.keyedMessage request (counters.next request.function).1) ∧
      counters' = (counters.next request.function).2 ∧
      next.phase = session.phase ∧ next.sequence = session.sequence + 1 := by
  unfold Session.sendV2 at h
  split at h
  · rename_i hphase
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hframe, hheader, hnext, hcounters⟩ := h
    subst hframe hheader hnext hcounters
    exact ⟨hphase, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

/-- A keyed frame opens under the session key to the request message, provided the
    message fits a frame with its envelope. -/
theorem Session.sendKeyed_opens (session : Session) (keyed : Keyed) (request : Request)
    (frame : ByteArray) (header : RequestHeader) (next : Session) (keyed' : Keyed)
    (h : session.sendKeyed keyed request = some (frame, header, next, keyed'))
    (hsize : (session.keyedMessage request (keyed.counters.next request.function).1).size + 33 < 65536) :
    openV3 keyed.mac frame = .ok (session.keyedMessage request (keyed.counters.next request.function).1) := by
  obtain ⟨_, _, hframe, _⟩ := session.sendKeyed_spec keyed request frame header next keyed' h
  rw [hframe]
  exact openV3_sealV3 _ _ hsize

/-- Reads use and step the read counter, every other request the write counter. -/
theorem Session.sendKeyed_counter (session : Session) (keyed : Keyed) (request : Request)
    (frame : ByteArray) (header : RequestHeader) (next : Session) (keyed' : Keyed)
    (h : session.sendKeyed keyed request = some (frame, header, next, keyed')) :
    (isReadFunction request.function = true →
      keyed'.counters = { keyed.counters with read := keyed.counters.read + 1 }) ∧
    (isReadFunction request.function = false →
      keyed'.counters = { keyed.counters with write := keyed.counters.write + 1 }) := by
  obtain ⟨_, _, _, hcounters, _⟩ := session.sendKeyed_spec keyed request frame header next keyed' h
  refine ⟨fun hr => ?_, fun hw => ?_⟩
  · rw [hcounters, keyed.counters.next_read _ hr]
  · rw [hcounters, keyed.counters.next_write _ hw]

/-- The new key is installed only after the renewal reply opens under the old key and
    accepts the write; the IntegrityId counters carry on. -/
theorem Keyed.finishRenewal_spec (keyed keyed' : Keyed) (newKey reply : ByteArray)
    (h : keyed.finishRenewal newKey reply = some keyed') :
    ∃ message, keyed.openReply reply = .ok message ∧ setVariableAccepted message = true ∧
      keyed'.sessionKey = newKey ∧ keyed'.counters = keyed.counters := by
  unfold Keyed.finishRenewal at h
  split at h
  · contradiction
  · rename_i message hopen
    split at h
    · rename_i haccepted
      injection h with h
      subst h
      exact ⟨message, hopen, haccepted, rfl, rfl⟩
    · contradiction

/-- A reply that does not open under the old key never installs a key. -/
theorem Keyed.finishRenewal_unopened (keyed : Keyed) (newKey reply : ByteArray) (error : OpenError)
    (h : keyed.openReply reply = .error error) : keyed.finishRenewal newKey reply = none := by
  simp [Keyed.finishRenewal, h]

/-- A keyed reply is accepted only if it is exactly the sealing of the message it yields
    under one of the three chains, each keyed with the session key; tags of their own on
    each fragment only from an S7-1200. -/
theorem Keyed.openReply_sound (keyed : Keyed) (reply message : ByteArray)
    (h : keyed.openReply reply = .ok message) :
    ∃ pieces, message = joinFragments pieces ∧
      (reply = sealFragments (.stateResume keyed.sessionKey) pieces ∨
        reply = sealFragments (.feedForward keyed.mac) pieces ∨
        keyed.family = .s71200 ∧ reply = sealFragments (.independent keyed.mac) pieces) := by
  unfold Keyed.openReply at h
  split at h
  · rename_i hstate
    injection h with h
    subst h
    obtain ⟨pieces, hmessage, hreply⟩ := openFragments_sound _ _ _ hstate
    exact ⟨pieces, hmessage, .inl hreply⟩
  · split at h
    · rename_i hforward
      injection h with h
      subst h
      obtain ⟨pieces, hmessage, hreply⟩ := openFragments_sound _ _ _ hforward
      exact ⟨pieces, hmessage, .inr (.inl hreply)⟩
    · split at h
      · rename_i hfamily
        split at h
        · rename_i hindependent
          injection h with h
          subst h
          obtain ⟨pieces, hmessage, hreply⟩ := openFragments_sound _ _ _ hindependent
          exact ⟨pieces, hmessage, .inr (.inr ⟨hfamily, hreply⟩)⟩
        · contradiction
      · contradiction

/-- An S7-1500 or PLCSIM reply is accepted only under one of the two chains that bind a
    fragment to the one before it. -/
theorem Keyed.openReply_chained (keyed : Keyed) (reply message : ByteArray)
    (hfamily : keyed.family ≠ .s71200) (h : keyed.openReply reply = .ok message) :
    ∃ pieces, message = joinFragments pieces ∧
      (reply = sealFragments (.stateResume keyed.sessionKey) pieces ∨
        reply = sealFragments (.feedForward keyed.mac) pieces) := by
  obtain ⟨pieces, hmessage, hreply | hreply | ⟨hs71200, _⟩⟩ := keyed.openReply_sound reply message h
  · exact ⟨pieces, hmessage, .inl hreply⟩
  · exact ⟨pieces, hmessage, .inr hreply⟩
  · exact absurd hs71200 hfamily

end LeanS7CommPlus
