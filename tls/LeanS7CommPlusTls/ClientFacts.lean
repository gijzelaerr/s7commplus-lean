import Lean
import Tls.Authentication.Session

/-!
# What tls13-lean's client keeps once connected

tls13-lean proves, for every application byte its client hands out, a history that ends in
a verified CertificateVerify and Finished. A pinned certificate needs one fact more: which
certificate that was. Here: once the handshake is done, no record changes the certificates
the client holds (`feed_retains`, `send_retains`), so every delivery of a run was read in a
state that holds the certificates of the run's last state (`run_sources_certificates`), and
the CertificateVerify behind a delivery was checked with the key of the first of them
(`delivery_authenticated`).

The proofs unfold definitions that tls13-lean keeps private, which `open_private` names; a
new tls13-lean commit may need them adapted.
-/

namespace LeanS7CommPlus.Tls

/-- `open_private a b in M`: let `a` name the private `Tls.Client.a` of module `M`. -/
elab "open_private " ids:ident* " in " m:ident : command => do
  for id in ids do
    let full := `Tls.Client ++ id.getId
    let name := Lean.mkPrivateNameCore m.getId full
    unless (← Lean.getEnv).contains name do
      Lean.throwErrorAt id m!"module {m.getId} has no private {full}"
    Lean.Elab.Command.modifyScope fun scope =>
      { scope with openDecls := .explicit id.getId name :: scope.openDecls }

end LeanS7CommPlus.Tls

namespace LeanS7CommPlus.Tls.ClientFacts

open _root_.Tls _root_.Tls.Client

open_private processRecord processRecords processProtectedRecord acceptKeyUpdate_buffered takeHandshake?_size in Tls.Client
open_private replayRecords replayFeed replayRun replayStep except_bind_ok_inv unless_ok if_throw_ok
  phase_eq_of_beq feedWithFailure_ok in Tls.Client.Laws
open_private recordDeliverySources acceptKeyUpdate_authenticationView processAlert_authenticationView
  sealApplication_authenticationView run_deliveries_exact in Tls.Client.Authentication

/-- Equal views are equal in what this file needs. -/
theorem view_phase {a b : State} (h : authenticationView a = authenticationView b) : a.phase = b.phase :=
  by have := congrArg (·.phase) h; exact this

theorem view_certificates {a b : State} (h : authenticationView a = authenticationView b) :
    a.peerCertificates = b.peerCertificates :=
  by have := congrArg (·.peerCertificates) h; exact this

theorem processHandshakeBuffer_retains {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) (connected : state.phase = .connected) :
    authenticationView next = authenticationView state := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; rfl
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    all_goals first
      | cases h; done
      | (rename_i phase; exact absurd (connected.symm.trans phase) (by decide))
      | skip
    split at h
    · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      have result := processHandshakeBuffer_retains h connected
      exact result
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        split at h
        · cases h
        · rename_i stateK wireK hacc
          split at h
          · cases h
          · rename_i stateF moreWire hnext
            have hbuf : stateK.handshakeBuffer.front.size < state.handshakeBuffer.front.size := by
              rw [acceptKeyUpdate_buffered hacc]; exact hsize
            have same := acceptKeyUpdate_authenticationView hacc
            have result := processHandshakeBuffer_retains hnext ((view_phase same).trans connected)
            cases h
            exact result.trans same
      · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by all_goals first | exact hsize | exact hbuf

theorem processRecord_retains {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire)) (connected : state.phase = .connected) :
    authenticationView next = authenticationView state := by
  unfold processRecord at h
  simp only [pure_bind, connected] at h
  split at h
  case h_2 => cases h
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨keys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨⟨nextReadKeys, plaintext⟩, _, h⟩ := except_bind_ok_inv h
  split at h
  · split at h
    · cases h; rfl
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h; rfl
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
        cases h
        have result := processHandshakeBuffer_retains hp connected
        exact result
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
        cases h
        have result := (processAlert_authenticationView hp).1
        exact result
      · cases h
  · rename_i other
    exact absurd (show (state.phase == .connected) = true by rw [connected]; rfl) other

theorem processRecords_retains {records : List Record.RawRecord} :
    ∀ {state : State} {plain wire : ByteArray} {out : Output},
      processRecords state records plain wire = .ok out → state.phase = .connected →
      authenticationView out.state = authenticationView state := by
  induction records with
  | nil => intro state plain wire out h _; cases h; rfl
  | cons record rest ih =>
    intro state plain wire out h connected
    unfold processRecords at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · rename_i next cleartext outbound hp
        have same := processRecord_retains hp connected
        exact (ih h ((view_phase same).trans connected)).trans same

/-- Every delivery of a list of records was read in a connected state that holds the
    certificates of the last state, which is
    connected too. -/
theorem processRecords_sources {records : List Record.RawRecord} :
    ∀ {state : State} {plain wire : ByteArray} {out : Output},
      processRecords state records plain wire = .ok out →
      ∀ source ∈ replayRecords (fun s r _ => recordDeliverySources s r) state records,
        out.state.phase = .connected ∧ out.state.peerCertificates = source.1.peerCertificates := by
  induction records with
  | nil => intro state plain wire out _ source member; simp [replayRecords] at member
  | cons record rest ih =>
    intro state plain wire out h source member
    unfold processRecords at h
    simp only [replayRecords] at member
    split at h
    · rename_i closed
      simp [closed] at member
    · rename_i available
      split at h
      · cases h
      · rename_i next cleartext outbound hp
        simp only [available, hp, Bool.false_eq_true, ite_false, List.mem_append] at member
        rcases member with first | later
        · have here : source = (state, record) ∧ state.phase = .connected := by
            unfold recordDeliverySources at first
            repeat' split at first
            all_goals first
              | (rename_i connected
                 exact ⟨List.mem_singleton.mp first, phase_eq_of_beq connected⟩)
              | cases first
          obtain ⟨rfl, connected⟩ := here
          have same := processRecord_retains hp connected
          have all := (processRecords_retains h ((view_phase same).trans connected)).trans same
          exact ⟨(view_phase all).trans connected, view_certificates all⟩
        · exact ih h source later

/-- Once the handshake is done, received bytes change nothing the evidence rests on. -/
theorem feed_retains {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out) (connected : state.phase = .connected) :
    authenticationView out.state = authenticationView state := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  have result := processRecords_retains hp connected
  exact result

theorem send_retains {state : State} {plain : ByteArray} {out : Output}
    (h : sealApplication state plain = .ok out) :
    authenticationView out.state = authenticationView state :=
  (sealApplication_authenticationView h).1

theorem feed_sources {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out) :
    ∀ source ∈ replayFeed (fun s r _ => recordDeliverySources s r) state chunk,
      out.state.phase = .connected ∧ out.state.peerCertificates = source.1.peerCertificates := by
  intro source member
  unfold feedWithFailure at h
  split at h
  case isTrue => cases h
  split at h
  · rename_i closed
    simp [replayFeed, closed] at member
  · rename_i available
    split at h
    rename_i decoder records trailing decoded
    split at h
    · cases h
    · rename_i result processed
      have same : result = out := by
        split at h
        · exact Except.ok.inj h
        · split at h
          · exact Except.ok.inj h
          · cases h
      subst result
      rw [replayFeed, ite_eq_right available] at member
      simp only [decoded] at member
      exact processRecords_sources processed source member

/-! ## Runs of the two operations a session uses -/

/-- What the engine asks of the client: feed records, and seal application data. -/
def Used : Op → Prop
  | .feed _ | .send _ => True
  | _ => False

theorem step_retains {state : State} {op : Op} {out : Output} (used : Used op)
    (h : step state op = .ok out) (connected : state.phase = .connected) :
    authenticationView out.state = authenticationView state := by
  cases op with
  | feed chunk =>
    simp only [step, feed] at h
    split at h
    · rename_i output hf
      cases h
      exact feed_retains hf connected
    · cases h
  | send plain => exact send_retains h
  | _ => exact used.elim

theorem run_retains {ops : List Op} :
    ∀ {state : State} {out : Output}, (∀ op ∈ ops, Used op) → run state ops = .ok out →
      state.phase = .connected → authenticationView out.state = authenticationView state := by
  induction ops with
  | nil => intro state out _ h _; cases h; rfl
  | cons op rest ih =>
    intro state out used h connected
    unfold run at h
    split at h
    · cases h
    · rename_i first hs
      split at h
      · cases h
      · rename_i final hr
        have same := step_retains (used op List.mem_cons_self) hs connected
        have later := ih (fun op member => used op (List.mem_cons_of_mem _ member)) hr
          ((view_phase same).trans connected)
        cases h
        exact later.trans same

/-- One more operation at the end of a run. -/
theorem run_snoc {ops : List Op} {op : Op} {next : Output} :
    ∀ {state : State} {out : Output}, run state ops = .ok out → step out.state op = .ok next →
      run state (ops ++ [op]) = .ok
        { next with wireBytes := out.wireBytes ++ next.wireBytes, plaintext := out.plaintext ++ next.plaintext } := by
  induction ops with
  | nil =>
    intro state out h hs
    cases h
    simp [run, hs]
  | cons first rest ih =>
    intro state out h hs
    unfold run at h
    split at h
    · cases h
    · rename_i head hh
      split at h
      · cases h
      · rename_i final hr
        cases h
        simp only [List.cons_append, run, hh, ih hr hs, ByteArray.append_assoc]

/-- Every delivery of a run was read in a state that holds the certificates of the run's
    last state. -/
theorem run_sources_certificates {ops : List Op} :
    ∀ {state : State} {out : Output}, (∀ op ∈ ops, Used op) → run state ops = .ok out →
      ∀ source ∈ runDeliverySources state ops,
        out.state.phase = .connected ∧ out.state.peerCertificates = source.1.peerCertificates := by
  induction ops with
  | nil => intro state out _ _ source member; simp [runDeliverySources, replayRun] at member
  | cons op rest ih =>
    intro state out used h source member
    have usedRest : ∀ op ∈ rest, Used op := fun op member => used op (List.mem_cons_of_mem _ member)
    unfold run at h
    split at h
    · cases h
    · rename_i first hs
      split at h
      · cases h
      · rename_i final hr
        cases h
        simp only [runDeliverySources, replayRun, hs, List.mem_append] at member
        rcases member with now | later
        · have usedOp := used op List.mem_cons_self
          cases op with
          | feed chunk =>
            simp only [step, feed] at hs
            split at hs
            · rename_i output hf
              cases hs
              obtain ⟨finished, here⟩ := feed_sources hf source now
              have kept := run_retains usedRest hr finished
              exact ⟨(view_phase kept).trans finished, (view_certificates kept).trans here⟩
            · cases hs
          | send plain => simp [replayStep] at now
          | _ => exact usedOp.elim
        · exact ih usedRest hr source later

/-! ## The certificate behind a delivery -/

theorem completeServerHandshake_certificates {state next : State} {message : Handshake.Message}
    {wire : ByteArray} (h : completeServerHandshake state message = .ok (next, wire)) :
    next.peerCertificates = state.peerCertificates := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h; rfl

open Authentication Authentication.Session in
/-- The evidence tls13-lean gives for a delivery of a full handshake, with the certificate
    named: its signature was checked with the key of the first certificate the reading state
    holds. -/
theorem delivery_authenticated {config : Config} (delivery : Delivery config)
    (full : delivery.before.resumed = false) :
    ∃ session : ClientDelivery delivery,
      delivery.before.peerCertificates[0]? = some session.authentication.authentication.parsed[0]! := by
  obtain ⟨source, generation, refines⟩ := client_delivery_key_source delivery
  have fullBefore := source.resumedRetained.symm.trans full
  obtain ⟨signatureBefore, signatureMessage, signatureHistory, signaturePhase,
    signatureAccepted, signatureCanonical, afterSignature⟩ :=
      source.finishedHistory.finished_signature source.finishedPhase fullBefore
  obtain ⟨certificateBefore, certificateMessage, certificate, parsed, certificateHistory,
    certificatePhase, decoded, certificateCanonical, afterCertificate⟩ :=
      signatureHistory.signature_certificate signaturePhase
  have selectedCertificates : signatureBefore.peerCertificates = parsed := by
    have := congrArg (·.peerCertificates) afterCertificate; exact this
  have sameCertificates : source.finishedBefore.peerCertificates = signatureBefore.peerCertificates := by
    have := congrArg (·.peerCertificates) afterSignature; exact this
  have policy := (completeServerHandshake_verifiedChain source.finished).1
  rw [source.finishedHistory.policy (by rw [source.finishedPhase]; decide),
    sameCertificates, selectedCertificates] at policy
  let authentication : PeerAuthentication config source.established := {
    certificateBefore, certificateMessage, certificate, parsed, signatureBefore, signatureMessage
    finishedBefore := source.finishedBefore, finishedMessage := source.finishedMessage
    established := source.established, wire := source.wire
    certificateHistory, signatureHistory, finishedHistory := source.finishedHistory
    certificatePhase, signaturePhase, finishedPhase := source.finishedPhase
    helloSource := source.finishedHistory.hello_selection (by rw [source.finishedPhase]; decide)
      (by rw [source.finishedPhase]; decide)
    decoded, certificateCanonical, selectedCertificates
    selectedLeaf := by have := congrArg (·.leafPublicKey?) afterCertificate; exact this
    certificateTranscript := by have := congrArg (·.transcript) afterCertificate; exact this
    signatureAccepted, signatureCanonical
    signatureTranscript := by have := congrArg (·.transcript) afterSignature; exact this
    sameSuite := by have := congrArg (·.suite) afterSignature; exact this
    sameHandshakeSecret := by have := congrArg (·.handshakeSecret?) afterSignature; exact this
    sameServerSecret := by have := congrArg (·.serverHandshakeTrafficSecret?) afterSignature; exact this
    sameClientSecret := by have := congrArg (·.clientHandshakeTrafficSecret?) afterSignature; exact this
    completed := source.finished, finishedCanonical := source.finishedCanonical
    retained := rfl, published := policy }
  obtain ⟨signature⟩ := Peers.client_signature_query authentication
  obtain ⟨finished⟩ := client_finished_query authentication
  have absent : source.helloBefore.selectedPSK source.hello = none := by
    simpa using source.resumed.symm.trans fullBefore
  refine ⟨⟨source, generation, refines, ⟨absent, authentication, rfl, rfl, rfl, signature, finished⟩⟩, ?_⟩
  have held : delivery.before.peerCertificates = parsed := by
    have kept := congrArg (·.peerCertificates) source.retained
    have kept : delivery.before.peerCertificates = source.established.peerCertificates := kept
    rw [kept, completeServerHandshake_certificates source.finished, sameCertificates, selectedCertificates]
  rw [held]
  exact authentication.decoded_leaf.2.1

/-- Without a ticket to resume, every delivery comes from a full handshake. -/
theorem delivery_full {config : Config} (noTicket : config.resumptionTicket = none)
    (delivery : Delivery config) : delivery.before.resumed = false := by
  cases mode : delivery.before.resumed with
  | false => rfl
  | true =>
    obtain ⟨source, _, _⟩ := Authentication.client_delivery_key_source delivery
    have selected := source.resumed.symm.trans (source.resumedRetained.symm.trans mode)
    obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp selected
    obtain ⟨_, ticket, _⟩ := source.selected_ticket selected
    rw [noTicket] at ticket
    cases ticket

/-- The deliveries of a run, each read in a state that holds the certificates of the run's
    last state. -/
theorem run_deliveries_certificates {config : Config} {initial out : Output} {ops : List Op}
    (used : ∀ op ∈ ops, Used op) (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) :
    ∃ deliveries : List (Delivery config), out.plaintext = deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, out.state.peerCertificates = delivery.before.peerCertificates := by
  obtain ⟨deliveries, ⟨_, sources⟩, bytes⟩ := start_run_deliveries_exact started executed
  refine ⟨deliveries, bytes, fun delivery member => ?_⟩
  exact (run_sources_certificates used executed delivery.source
    (sources ▸ List.mem_map_of_mem member)).2

end LeanS7CommPlus.Tls.ClientFacts
