import LeanS7CommPlusTls.ClientFacts
import LeanS7CommPlusTls.Engine

/-!
# What the engine reads comes from the pinned PLC

`EngineRun` is every sequence of the engine's operations: records from anyone fed in any
pieces, writes, drains and reads, refused or not, with the application data the reads
handed out. For all of them:

* `received_authenticated` — the bytes read are a prefix of the application records the
  TLS client opened, in order. Each was opened after a full handshake in which a
  CertificateVerify signature over that handshake's transcript was checked with the key of
  one certificate, the same for the whole session, whose SHA-256 is the pinned
  fingerprint. By tls13-lean's `ClientOrigin`, under its assumptions (below), each record
  was sealed by the owner of that key in this session.
* `write_needs_accepted`, `read_needs_accepted` — before the certificate is accepted
  nothing is encrypted and nothing is handed out, so no password goes to another peer.
* `failed_stays`, `failed_refuses` — after a rejected record the engine feeds and writes
  nothing more, so keys that sealed an alert seal nothing else.

What this assumes is what `ClientSecurity` and `HaclStar.Model.Corresponds` name: the C
primitives compute their models, the signature scheme is not forged and the PLC's key not
stolen, transcript hashes do not collide, and the key exchange, HKDF and AEAD keep their
integrity. The statement is about origin, not secrecy. That the SHA-256 of `LeanS7CommPlus`
has no collision is what turns "a certificate with this fingerprint" into "the PLC's
certificate". `IO.Ref`, the random source, the socket and the COTP data units are trusted.
-/

namespace LeanS7CommPlus.Tls

open ClientFacts
open _root_.Tls.Client (Config Delivery deliveryBytes)
open _root_.Tls.Authentication.Session (ClientDelivery ClientSecurity ClientOrigin)

/-- The operations of an engine from its start, and the application data read so far. -/
inductive EngineRun (config : Config) (check : CertificateCheck) : EngineState → ByteArray → Prop
  | start {state : EngineState} : EngineState.start config check = .ok state →
      EngineRun config check state .empty
  | feed {state : EngineState} {received : ByteArray} (data : ByteArray) :
      EngineRun config check state received → EngineRun config check (state.feed data).2 received
  | write {state : EngineState} {received : ByteArray} (data : ByteArray) :
      EngineRun config check state received → EngineRun config check (state.write data).2 received
  | drain {state : EngineState} {received : ByteArray} :
      EngineRun config check state received → EngineRun config check state.drain.2 received
  | refused {state : EngineState} {received : ByteArray} {message : String} :
      EngineRun config check state received → state.read.1 = .error message →
      EngineRun config check state.read.2 received
  | read {state : EngineState} {received bytes : ByteArray} :
      EngineRun config check state received → state.read.1 = .ok bytes →
      EngineRun config check state.read.2 (received ++ bytes)
  | frameRefused {state : EngineState} {received : ByteArray} {message : String} :
      EngineRun config check state received → state.nextFrame.1 = .error message →
      EngineRun config check state.nextFrame.2 received
  | frame {state : EngineState} {received bytes : ByteArray} :
      EngineRun config check state received → state.nextFrame.1 = .ok bytes →
      EngineRun config check state.nextFrame.2 (received ++ bytes)

/-- The engine's client is a run of tls13-lean's client, whose plaintext is what was read
    and what waits. -/
structure Explained (config : Config) (check : CertificateCheck) (state : EngineState)
    (received : ByteArray) : Prop where
  check_eq : state.check = check
  run : ∃ initial ops out, (∀ op ∈ ops, Used op) ∧ _root_.Tls.Client.start config = .ok initial ∧
    _root_.Tls.Client.run initial.state ops = .ok out ∧ out.state = state.client ∧
    received ++ state.incoming = out.plaintext
  accepted : received ≠ .empty → state.accepted = true

theorem accepted_iff {state : EngineState} : state.accepted = true ↔
    state.client.phase = .connected ∧
      ∃ certificate, state.client.peerCertificates[0]? = some certificate ∧
        state.check.accepts certificate = true := by
  have connected : ∀ phase : _root_.Tls.Client.Phase, (phase == .connected) = true ↔ phase = .connected := by
    intro phase; cases phase <;> decide
  simp [connected, EngineState.accepted, _root_.Tls.Client.State.connected, EngineState.peerCertificate?,
    Option.any_eq_true]

/-- Whatever the client does once connected, the certificate stays accepted. -/
theorem accepted_of_view {state next : EngineState} (check : next.check = state.check)
    (view : _root_.Tls.Client.authenticationView next.client = _root_.Tls.Client.authenticationView state.client)
    (h : state.accepted = true) : next.accepted = true := by
  rw [accepted_iff] at h ⊢
  rw [view_phase view, view_certificates view, check]
  exact h

theorem Explained.step {config : Config} {check : CertificateCheck} {state : EngineState}
    {received : ByteArray} (before : Explained config check state received)
    {op : _root_.Tls.Client.Op} {output : _root_.Tls.Client.Output} (used : Used op)
    (stepped : _root_.Tls.Client.step state.client op = .ok output) :
    Explained config check (state.advance output) received := by
  obtain ⟨initial, ops, out, usedOps, started, executed, same, bytes⟩ := before.run
  refine ⟨before.check_eq, ⟨initial, ops ++ [op], _, ?_, started,
    run_snoc executed (same.symm ▸ stepped), rfl, ?_⟩, fun some => ?_⟩
  · intro candidate member
    rcases List.mem_append.mp member with earlier | last
    · exact usedOps candidate earlier
    · rw [List.mem_singleton.mp last]; exact used
  · simp only [EngineState.advance, ← bytes, ByteArray.append_assoc]
  · have accepted := before.accepted some
    exact accepted_of_view (state := state) rfl
      (step_retains used stepped (accepted_iff.mp accepted).1) accepted

theorem frameLength_le (buffer : ByteArray) : frameLength buffer ≤ buffer.size := by
  unfold frameLength
  split
  · omega
  · split
    · exact Nat.le_refl _
    · simp only
      split
      · omega
      · split
        · rename_i h; exact h.1
        · omega

theorem frameLength_cases (buffer : ByteArray) : frameLength buffer = 0 ∨ 4 ≤ frameLength buffer := by
  unfold frameLength
  split
  · exact .inl rfl
  · split
    · right; omega
    · simp only
      split
      · exact .inl rfl
      · split <;> (right; omega)

theorem extract_split (bytes : ByteArray) {n : Nat} (h : n ≤ bytes.size) :
    bytes = bytes.extract 0 n ++ bytes.extract n bytes.size := by
  rw [ByteArray.extract_append_extract]
  simp [Nat.max_eq_right h]

theorem EngineRun.explained {config : Config} {check : CertificateCheck} {state : EngineState}
    {received : ByteArray} (executed : EngineRun config check state received) :
    Explained config check state received := by
  induction executed with
  | start started =>
    unfold EngineState.start at started
    split at started
    · rename_i output h
      cases started
      exact ⟨rfl, ⟨output, [], { state := output.state }, by simp, h, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    · cases started
  | @feed state received data _ before =>
    unfold EngineState.feed
    split
    · exact before
    · split
      · rename_i output h
        exact before.step (op := .feed data) trivial (by simp [_root_.Tls.Client.step, _root_.Tls.Client.feed, h]; rfl)
      · exact ⟨before.check_eq, before.run, before.accepted⟩
  | @write state received data _ before =>
    unfold EngineState.write
    split
    · exact before
    · split
      · split
        · rename_i output h
          exact before.step (op := .send data) trivial h
        · exact before
      · exact before
  | drain _ before => exact ⟨before.check_eq, before.run, before.accepted⟩
  | @refused state received message _ refused before =>
    unfold EngineState.read at refused ⊢
    split at refused
    · cases refused
    · rename_i closed
      rw [ite_eq_right closed]
      exact before
  | @read state received bytes _ read before =>
    unfold EngineState.read at read ⊢
    split at read
    · rename_i open_
      cases read
      rw [ite_eq_left open_]
      obtain ⟨initial, ops, out, used, started, executed, same, plaintext⟩ := before.run
      exact ⟨before.check_eq, ⟨initial, ops, out, used, started, executed, same,
        by simpa using plaintext⟩, fun _ => open_⟩
    · cases read
  | @frameRefused state received message _ refused before =>
    unfold EngineState.nextFrame at refused ⊢
    split at refused
    · cases refused
    · rename_i closed
      rw [ite_eq_right closed]
      exact before
  | @frame state received bytes _ read before =>
    unfold EngineState.nextFrame at read ⊢
    split at read
    · rename_i open_
      cases read
      rw [ite_eq_left open_]
      obtain ⟨initial, ops, out, used, started, executed, same, plaintext⟩ := before.run
      refine ⟨before.check_eq, ⟨initial, ops, out, used, started, executed, same, ?_⟩, fun _ => open_⟩
      rw [← plaintext, ByteArray.append_assoc]
      congr 1
      exact (extract_split state.incoming (frameLength_le state.incoming)).symm
    · cases read

/-- A whole frame has at least its header. -/
theorem nextFrame_size {state : EngineState} {bytes : ByteArray} (h : state.nextFrame.1 = .ok bytes) :
    bytes = .empty ∨ 4 ≤ bytes.size := by
  unfold EngineState.nextFrame at h
  split at h
  · cases h
    rcases frameLength_cases state.incoming with zero | whole
    · left; rw [zero]; exact ByteArray.size_eq_zero_iff.mp (by simp)
    · right
      have := frameLength_le state.incoming
      simp only [ByteArray.size_extract]; omega
  · cases h

theorem nextFrame_needs_accepted {state : EngineState} (h : state.accepted = false) :
    state.nextFrame = (.error engineNotAccepted, state) := by
  simp [EngineState.nextFrame, h]

/-- What is known of one delivery: the certificate whose key its handshake was signed with,
    and the origin tls13-lean derives for its record. -/
def DeliveredBy {config : Config} (certificate : TLS13.X509.Certificate) (delivery : Delivery config) : Prop :=
  ∃ session : ClientDelivery delivery,
    session.authentication.authentication.parsed[0]! = certificate ∧
    ∀ model, model.Corresponds → ∀ security : ClientSecurity model session, ClientOrigin security

/-- **Everything read from a session comes from the holder of the accepted certificate's
    key**, under the assumptions `ClientSecurity` names. With a pin, that certificate's
    SHA-256 is the pinned fingerprint. -/
theorem received_authenticated {config : Config} {check : CertificateCheck} {state : EngineState}
    {received : ByteArray} (noTicket : config.resumptionTicket = none)
    (executed : EngineRun config check state received) (some : received ≠ .empty) :
    ∃ certificate, check.accepts certificate = true ∧
      ∃ (deliveries : List (Delivery config)) (waiting : ByteArray),
        received ++ waiting = deliveryBytes deliveries ∧
        ∀ delivery ∈ deliveries, DeliveredBy certificate delivery := by
  have explained := executed.explained
  obtain ⟨_, certificate, first, accepts⟩ := accepted_iff.mp (explained.accepted some)
  obtain ⟨initial, ops, out, used, started, ran, same, bytes⟩ := explained.run
  obtain ⟨deliveries, delivered, certificates⟩ := run_deliveries_certificates used started ran
  refine ⟨certificate, explained.check_eq ▸ accepts, deliveries, state.incoming,
    bytes.trans delivered, fun delivery member => ?_⟩
  obtain ⟨session, signer⟩ := delivery_authenticated delivery (delivery_full noTicket delivery)
  refine ⟨session, ?_, fun model ffi security =>
    _root_.Tls.Authentication.Session.client_origin ffi session security⟩
  rw [← certificates delivery member, same, first] at signer
  exact (Option.some.inj signer).symm

/-- `received_authenticated` for a pinned fingerprint and the configuration `Engine.new`
    uses. -/
theorem received_from_pinned {serverName : String} {clientRandom x25519Private p256Private : ByteArray}
    {fingerprint : ByteArray} {state : EngineState} {received : ByteArray}
    (executed : EngineRun (engineConfig serverName clientRandom x25519Private p256Private)
      (.pin fingerprint) state received) (some : received ≠ .empty) :
    ∃ certificate, Sha256.hash certificate.encoded = fingerprint ∧
      ∃ (deliveries : List (Delivery (engineConfig serverName clientRandom x25519Private p256Private)))
        (waiting : ByteArray), received ++ waiting = deliveryBytes deliveries ∧
        ∀ delivery ∈ deliveries, DeliveredBy certificate delivery := by
  obtain ⟨certificate, accepts, rest⟩ := received_authenticated rfl executed some
  exact ⟨certificate, by simpa [CertificateCheck.accepts] using accepts, rest⟩

/-- Application data is encrypted only for an accepted certificate; a refused write
    changes nothing, so it queues no record. -/
theorem write_needs_accepted {state : EngineState} (data : ByteArray) (h : state.accepted = false) :
    (∃ message, (state.write data).1 = .error message) ∧ (state.write data).2 = state := by
  unfold EngineState.write
  split
  · exact ⟨⟨_, rfl⟩, rfl⟩
  · simp [h]

theorem read_needs_accepted {state : EngineState} (h : state.accepted = false) :
    state.read = (.error engineNotAccepted, state) := by
  simp [EngineState.read, h]

/-- A failed engine refuses records and writes and keeps its state. -/
theorem failed_refuses {state : EngineState} (h : state.failed = true) (data : ByteArray) :
    state.feed data = (.error engineFailed, state) ∧ state.write data = (.error engineFailed, state) := by
  simp [EngineState.feed, EngineState.write, h]

/-- A record the client rejects fails the engine for good. -/
theorem failed_stays {state : EngineState} {data : ByteArray} {message : String}
    (h : (state.feed data).1 = .error message) : (state.feed data).2.failed = true := by
  unfold EngineState.feed at h ⊢
  split
  · assumption
  · rename_i live
    rw [ite_eq_right live] at h
    split
    · rename_i output fed
      simp [fed] at h
    · rfl

/-! The build fails if these come to depend on another axiom (`sorryAx`, a compiler axiom). -/

/-- info: 'LeanS7CommPlus.Tls.received_authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms received_authenticated
/-- info: 'LeanS7CommPlus.Tls.received_from_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms received_from_pinned

end LeanS7CommPlus.Tls
