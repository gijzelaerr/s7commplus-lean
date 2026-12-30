import LeanS7CommPlusTls.TlsWireAssurance

/-!
# The client's operations inside TLS

`TlsClient` runs the plain client's operations over `sessionWire`: `Client.stepW`, which every
request with an answer goes through, `Client.sendOnlyW` (credit updates) and
`Client.awaitNotificationW` (waiting for a notification). Here they run on a `TlsTrace`, for
every byte the PLC or an attacker can send:

* `Joined.step`, `Joined.sendOnly`, `Joined.awaitNotification`, and the subscription and alarm
  operations built from them (`Joined.trySubscribe`, `Joined.receiveNotification`,
  `Joined.unsubscribe`, `Joined.subscribeAlarms`, `Joined.receiveAlarmNotification`,
  `Joined.unsubscribeAlarms`, `Joined.readAlarms`) — an operation that succeeds through TLS
  gives what it gives on a plain trace (`ClientIO.traceWire`) whose frames are those the PLC
  sent inside TLS. So the theorems of `ClientIO`, `OperationsIO`, `MultiIO` and
  `SubscriptionIO` say what a TLS session's operations do.
* `operation_from_pinned` — the frames such an operation used all came from the holder of the
  accepted certificate's key: no other peer can put a value, a notification or an alarm into
  the session.
* `operation_step_refused`, `sendOnly_refused` — while the certificate is not accepted, a
  request sends nothing.
-/

namespace LeanS7CommPlus.Tls

open LeanS7 LeanS7CommPlus ClientIO TlsSessionIO
open _root_.Tls.Client (Config)

section Joined
variable {config : Config} {check : CertificateCheck}

theorem receiveFrame_ok {fuel : Nat} {frame received : ByteArray} {t t' : TlsTrace}
    (run : EngineRun config check t.engine received)
    (h : receiveFrameW tlsTraceWire fuel t = .ok frame t') :
    4 ≤ frame.size ∧ EngineRun config check t'.engine (received ++ frame) := by
  induction fuel generalizing t with
  | zero => cases h
  | succ fuel ih =>
    unfold receiveFrameW at h
    obtain ⟨bytes, t₁, taken, h⟩ := run_bind_ok h
    obtain ⟨value, rfl⟩ := attempt_ok taken
    have run₁ := run.frame value
    split at h
    · rename_i whole
      cases h
      exact ⟨whole, run₁⟩
    · rename_i short
      rcases nextFrame_size value with rfl | whole
      · obtain ⟨_, t₂, fed, h⟩ := run_bind_ok h
        rw [ByteArray.append_empty] at run₁
        exact ih (feed_ok run₁ fed) h
      · exact absurd whole short

theorem Joined.receiveUnit : Joined config check (sessionWire tlsTraceWire).receiveUnit traceWire.receiveUnit := by
  refine ⟨fun {t t' frame received} run h => ?_⟩
  obtain ⟨size, run'⟩ := receiveFrame_ok run h
  have carried := Carried.cons .empty frame size .nil
  rw [ByteArray.append_empty, ByteArray.empty_append] at carried
  exact ⟨[frame], #[], frame, carried, run', fun sent rest => by rw [Array.append_empty]; rfl⟩

theorem Joined.send (frame : ByteArray) :
    Joined config check ((sessionWire tlsTraceWire).send frame) (traceWire.send frame) := by
  refine ⟨fun {t t' value received} run h => ?_⟩
  obtain ⟨_, t₁, written, h⟩ := run_bind_ok h
  obtain ⟨-, rfl⟩ := attempt_ok written
  rw [flush_run] at h
  cases h
  exact ⟨[], #[frame], .empty, .nil, by rw [ByteArray.append_empty]; exact (run.write frame).drain,
    fun sent rest => rfl⟩

/-- Give `h` from both sides of a `match` or `if` on the same value. -/
theorem Joined.ite {c : Prop} [Decidable c] {x x' : TlsTraceM α} {y y' : TraceM α}
    (h : Joined config check x y) (h' : Joined config check x' y') :
    Joined config check (if c then x else x') (if c then y else y') := by
  split
  · exact h
  · exact h'

theorem Joined.receiveMore (units : Nat) (buffer : ByteArray) (fuel : Nat) :
    Joined config check (receiveMoreW (sessionWire tlsTraceWire) units buffer fuel)
      (receiveMoreW traceWire units buffer fuel) := by
  induction fuel generalizing units buffer with
  | zero => simp only [receiveMoreW]; exact .ite (.pure _) (.failW _ _)
  | succ fuel ih =>
    simp only [receiveMoreW]
    exact .ite (.pure _) (.ite (.failW _ _) (.bind .receiveUnit fun _ => ih _ _))

theorem Joined.receiveMessage (start : ByteArray) :
    Joined config check (receiveMessageW (sessionWire tlsTraceWire) start) (receiveMessageW traceWire start) :=
  .bind (.ite .receiveUnit (.pure _)) fun _ => .receiveMore _ _ _

theorem Joined.skipSystemEvents (frame : ByteArray) (fuel : Nat) :
    Joined config check (skipSystemEventsW (sessionWire tlsTraceWire) frame fuel)
      (skipSystemEventsW traceWire frame fuel) := by
  induction fuel generalizing frame with
  | zero => simp only [skipSystemEventsW]; exact .ite (.failW _ _) (.pure _)
  | succ fuel ih =>
    simp only [skipSystemEventsW]
    cases systemEventPayload? frame with
    | none => exact .pure _
    | some payload => exact .ite (.bind (.receiveMessage _) fun _ => ih _) (.failW _ _)

theorem Joined.receiveReply :
    Joined config check (receiveReplyW (sessionWire tlsTraceWire)) (receiveReplyW traceWire) :=
  .bind (.receiveMessage _) fun _ => .skipSystemEvents _ _

theorem Joined.sortReplies (keyed : Option Keyed) (expected : UInt16) (queue : Array ByteArray) (stale fuel : Nat) :
    Joined config check (sortRepliesW (sessionWire tlsTraceWire) keyed expected queue stale fuel)
      (sortRepliesW traceWire keyed expected queue stale fuel) := by
  induction fuel generalizing queue stale with
  | zero => exact .failW _ _
  | succ fuel ih =>
    simp only [sortRepliesW]
    refine .bind .receiveReply fun frame => ?_
    cases sortIncoming keyed expected frame with
    | error message => exact .failW _ _
    | ok incoming =>
      cases incoming with
      | reply => exact .pure _
      | notification message => exact ih _ _
      | stale => exact .ite (.failW _ _) (ih _ _)

theorem Joined.exchange (client : Client) (request : Request) :
    Joined config check (client.exchangeW (sessionWire tlsTraceWire) request) (client.exchangeW traceWire request) := by
  unfold Client.exchangeW
  cases client.prepare request with
  | none => exact .failW _ _
  | some prepared =>
    exact .bind (.send _) fun _ => .bind (.sortReplies _ _ _ _ _) fun _ => .bind (.orFailText _) fun _ => .pure _

/-- One request of any operation of the client. -/
theorem Joined.step (client : Client) (request : Request) (sessionId : ByteArray → Option UInt32) :
    Joined config check (client.stepW (sessionWire tlsTraceWire) request sessionId)
      (client.stepW traceWire request sessionId) := by
  unfold Client.stepW
  refine .bind (.exchange _ _) fun result => ?_
  obtain ⟨reply, payload, header, sent, keyed, notifications⟩ := result
  dsimp only
  cases sent.receive request header reply (sessionId payload) with
  | none => exact .failW _ _
  | some session => exact .pure _

theorem Joined.sendOnly (client : Client) (request : Request) (refusal : String) :
    Joined config check (client.sendOnlyW (sessionWire tlsTraceWire) request refusal)
      (client.sendOnlyW traceWire request refusal) := by
  unfold Client.sendOnlyW
  cases client.prepare request with
  | none => exact .failW _ _
  | some prepared => exact .bind (.send _) fun _ => .pure _

theorem Joined.awaitNotification (client : Client) :
    Joined config check (client.awaitNotificationW (sessionWire tlsTraceWire)) (client.awaitNotificationW traceWire) := by
  unfold Client.awaitNotificationW
  refine .bind .receiveReply fun frame => ?_
  cases sortIncoming client.keyed client.session.sequence frame with
  | error message => exact .failW _ _
  | ok incoming => cases incoming <;> exact .pure _

/-! ## Subscriptions and alarms -/

theorem Joined.trySubscribe (client : Client) (items : List Subscription.RefItem) (options : SubscriptionOptions) :
    Joined config check (client.trySubscribeW (sessionWire tlsTraceWire) items options)
      (client.trySubscribeW traceWire items options) := by
  unfold Client.trySubscribeW
  cases client.subscriptionRequest items options with
  | error message => exact .pure _
  | ok request => exact .bind (.step _ _ _) fun _ => .pure _

theorem Joined.sendCredit (client : Client) (subscriptionId : UInt32) (creditLimit : Nat) :
    Joined config check (client.sendCreditW (sessionWire tlsTraceWire) subscriptionId creditLimit)
      (client.sendCreditW traceWire subscriptionId creditLimit) := by
  unfold Client.sendCreditW
  split
  · exact .sendOnly _ _ _
  · exact .bind (.failW _ _) fun _ => .sendOnly _ _ _

theorem Joined.sendCreditIf (client : Client) (credit : Option (UInt32 × Nat)) :
    Joined config check (client.sendCreditIfW (sessionWire tlsTraceWire) credit)
      (client.sendCreditIfW traceWire credit) := by
  cases credit with
  | none => exact .pure _
  | some credit => exact .sendCredit _ _ _

theorem Joined.awaitIfEmpty (client : Client) :
    Joined config check (client.awaitIfEmptyW (sessionWire tlsTraceWire)) (client.awaitIfEmptyW traceWire) :=
  .ite (.awaitNotification _) (.pure _)

theorem Joined.notificationRound (subscriptionId : Option UInt32)
    {next : Client → TlsTraceM (Client × Notification)} {next' : Client → TraceM (Client × Notification)}
    (hnext : ∀ client, Joined config check (next client) (next' client)) (client : Client) :
    Joined config check (client.notificationRoundW (sessionWire tlsTraceWire) subscriptionId next)
      (client.notificationRoundW traceWire subscriptionId next') := by
  unfold Client.notificationRoundW
  refine .bind (.awaitIfEmpty _) fun client => ?_
  cases client.notifications[0]? with
  | none => exact hnext _
  | some message =>
    refine .bind (.orFailText _) fun (client, credit, target) => .bind (.sendCreditIf _ _) fun client => ?_
    cases target with
    | none => exact hnext _
    | some routed =>
      refine .bind (.orFailText _) fun result => ?_
      cases result with
      | none => exact hnext _
      | some result => exact .pure _

/-- **Notifications inside TLS**: what `receiveNotificationW` returns through TLS is what it
    returns on a plain trace of the frames the PLC sent. -/
theorem Joined.receiveNotification (subscriptionId : Option UInt32) (fuel : Nat) (client : Client) :
    Joined config check (Client.receiveNotificationW (sessionWire tlsTraceWire) subscriptionId fuel client)
      (Client.receiveNotificationW traceWire subscriptionId fuel client) := by
  induction fuel generalizing client with
  | zero => exact .failW _ _
  | succ fuel ih =>
    simp only [Client.receiveNotificationW]
    refine .bind ?_ fun result => ?_
    · unfold Client.queuedForW
      cases subscriptionId with
      | none => exact .pure _
      | some id => exact .orFailText _
    · cases result with
      | none => exact .notificationRound _ ih _
      | some result => exact .pure _

theorem Joined.unsubscribe (client : Client) (subscriptionId : UInt32) :
    Joined config check (client.unsubscribeW (sessionWire tlsTraceWire) subscriptionId)
      (client.unsubscribeW traceWire subscriptionId) :=
  .bind (.orFailText _) fun _ => .bind (.step _ _ _) fun _ => .bind (.orFailText _) fun _ =>
    .bind (.orFailText _) fun _ => .pure _

theorem Joined.subscribeAlarms (client : Client) (options : AlarmOptions) :
    Joined config check (client.subscribeAlarmsW (sessionWire tlsTraceWire) options)
      (client.subscribeAlarmsW traceWire options) :=
  .bind (.orFailText _) fun _ => .bind (.step _ _ _) fun _ => .bind (.orFailText _) fun _ =>
    .bind (.orFailText _) fun _ => .pure _

theorem Joined.unsubscribeAlarms (client : Client) (subscriptionId : UInt32) :
    Joined config check (client.unsubscribeAlarmsW (sessionWire tlsTraceWire) subscriptionId)
      (client.unsubscribeAlarmsW traceWire subscriptionId) :=
  .bind (.orFailText _) fun _ => .bind (.step _ _ _) fun _ => .bind (.orFailText _) fun _ =>
    .bind (.orFailText _) fun _ => .pure _

theorem Joined.readAlarms (client : Client) :
    Joined config check (client.readAlarmsW (sessionWire tlsTraceWire)) (client.readAlarmsW traceWire) :=
  .bind (.step _ _ _) fun _ => .bind (.orFailText _) fun _ => .pure _

theorem Joined.nextAlarmMessage (client : Client) :
    Joined config check (client.nextAlarmMessageW (sessionWire tlsTraceWire)) (client.nextAlarmMessageW traceWire) := by
  unfold Client.nextAlarmMessageW
  cases client.alarmFrames[0]? with
  | some message => exact .pure _
  | none =>
    refine .bind (.awaitIfEmpty _) fun client => ?_
    cases client.notifications[0]? <;> exact .pure _

theorem Joined.receiveAlarmNotification (fuel : Nat) (client : Client) :
    Joined config check (Client.receiveAlarmNotificationW (sessionWire tlsTraceWire) fuel client)
      (Client.receiveAlarmNotificationW traceWire fuel client) := by
  induction fuel generalizing client with
  | zero => exact .failW _ _
  | succ fuel ih =>
    simp only [Client.receiveAlarmNotificationW]
    refine .bind (.nextAlarmMessage _) fun (client, message) => ?_
    cases message with
    | none => exact ih _
    | some message =>
      refine .bind (.orFailText _) fun (client, credit, event) => .bind (.sendCreditIf _ _) fun client => ?_
      cases event with
      | none => exact ih _
      | some event => exact .pure _

/-! ## The operations of `SessionOps` -/

theorem Joined.orFail [Repr ε] (label : String) (result : Except ε α) :
    Joined config check (orFailW label result) (orFailW label result) := by
  cases result with
  | ok value => exact .pure value
  | error error => exact .failW _ _

theorem Joined.readExchange (client : Client) (request : ReadRequest) :
    Joined config check (Client.readExchangeW (sessionWire tlsTraceWire) client request)
      (Client.readExchangeW traceWire client request) :=
  .bind (.step _ _ _) fun _ => .bind (.orFail _ _) fun _ => .pure _

theorem Joined.writeExchange (client : Client) (request : WriteRequest) :
    Joined config check (Client.writeExchangeW (sessionWire tlsTraceWire) client request)
      (Client.writeExchangeW traceWire client request) :=
  .bind (.step _ _ _) fun _ => .bind (.orFail _ _) fun _ => .pure _

theorem Joined.explore (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    Joined config check (client.exploreTreesW (sessionWire tlsTraceWire) exploreId attributes)
      (client.exploreTreesW traceWire exploreId attributes) := by
  refine .bind (.step _ _ _) fun (client, payload) => ?_
  dsimp only
  cases exploreItems payload (client.peer == .controller) client.exploreIdentified with
  | ok items => exact .pure _
  | error message => exact .failW _ _

theorem Joined.tryExplore (client : Client) (exploreId : UInt32) (attributes : List UInt32) :
    Joined config check (client.tryExploreW (sessionWire tlsTraceWire) exploreId attributes)
      (client.tryExploreW traceWire exploreId attributes) :=
  .bind (.step _ _ _) fun _ => .pure _

/-- Reading data-block bytes, as an example of the operations on `SessionOps`: each is made of
    the exchanges above. -/
theorem Joined.readDb (client : Client) (db : UInt16) (start size : UInt32) :
    Joined config check ((Client.wireOps (sessionWire tlsTraceWire)).readDb client db start size)
      ((Client.wireOps traceWire).readDb client db start size) :=
  .bind (.bind (.readExchange _ _) fun _ => .bind (.orFail _ _) fun _ => .bind (.orFailText _) fun _ => .pure _)
    fun _ => .bind (.orFailText _) fun _ => .pure _

end Joined

/-! ## What the operations use comes from the pinned PLC -/

/-- **An operation inside TLS uses only what the pinned PLC sent.** An operation joined to its
    run on a plain trace (all the ones above) that succeeds at any time after the engine
    started gives what it gives on the frames read, and those came from the holder of the
    accepted certificate's key. -/
theorem operation_from_pinned {config : Config} {check : CertificateCheck}
    (noTicket : config.resumptionTicket = none) {x : TlsTraceM α} {y : TraceM α} (joined : Joined config check x y)
    {t t' : TlsTrace} {value : α} {received : ByteArray} (run : EngineRun config check t.engine received)
    (h : x t = .ok value t') :
    ∃ (messages : List ByteArray) (frames : Array ByteArray) (read : ByteArray), Carried messages read ∧
      EngineRun config check t'.engine (received ++ read) ∧
      (messages ≠ [] → FromAccepted config check (received ++ read)) ∧
      y ⟨#[], messages⟩ = .ok value ⟨frames, []⟩ := by
  obtain ⟨messages, frames, read, carried, run', same⟩ := joined.messages run h
  have replayed := same #[] []
  rw [List.append_nil, Array.empty_append] at replayed
  exact ⟨messages, frames, read, carried, run',
    fun some => received_authenticated noTicket run' (carried.append_ne_empty received some), replayed⟩

theorem send_refused {t : TlsTrace} (h : t.engine.accepted = false) (frame : ByteArray) :
    Refused ((sessionWire tlsTraceWire).send frame) t := by
  obtain ⟨⟨message, refused⟩, same⟩ := write_needs_accepted frame h
  have failed := attempt_run (·.write frame) t
  simp only [refused, same] at failed
  exact ⟨_, run_bind_of_error _ failed⟩

/-- While the certificate is not accepted, no request of any operation is sent. -/
theorem operation_step_refused {t : TlsTrace} (h : t.engine.accepted = false) (client : Client) (request : Request)
    (sessionId : ByteArray → Option UInt32) :
    Refused (client.stepW (sessionWire tlsTraceWire) request sessionId) t := by
  unfold Client.stepW
  refine Refused.bind ?_ _
  unfold Client.exchangeW
  cases client.prepare request with
  | none => exact ⟨_, rfl⟩
  | some prepared => exact Refused.bind (send_refused h _) _

theorem sendOnly_refused {t : TlsTrace} (h : t.engine.accepted = false) (client : Client) (request : Request)
    (refusal : String) : Refused (client.sendOnlyW (sessionWire tlsTraceWire) request refusal) t := by
  unfold Client.sendOnlyW
  cases client.prepare request with
  | none => exact ⟨_, rfl⟩
  | some prepared => exact Refused.bind (send_refused h _) _

/-- info: 'LeanS7CommPlus.Tls.operation_from_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms operation_from_pinned

end LeanS7CommPlus.Tls
