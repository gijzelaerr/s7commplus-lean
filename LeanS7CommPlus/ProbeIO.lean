import LeanS7CommPlus.Client

/-!
# Probing bundled keys across connections

A CPU that advertises no public-key fingerprint (a CPU 1512SP F-1 PN on FW V1.8.4) is
probed with the bundled S7-1500 or S7-1200 keys, as s7commplus does: `Client.openWithCandidates`
runs the SessionKey setup with each key in turn, on a fresh connection for every key after
the first, until the controller accepts one. It is `Client.openWithCandidatesW` on real
connections (`Client.ioProbeOps`). Here the same code runs on a log of what it does with
connections (`ProbeEvent`): a key tried, a connection closed, a fresh connection opened.
What each attempt returns is an arbitrary function of everything that happened before
(`Oracle`), so the theorems hold for every controller:

* `ProbeIO.probe_log` — every run, whether it succeeds or fails, does a prefix of
  `probeAll`: the keys in the given order, each at most once, the connection of each
  refused key closed before the next key is tried, and the next key tried only on a fresh
  connection.
* `ProbeIO.probe_ok` — a run that succeeds stops at the first key the controller accepted:
  every key before it was refused, its connection closed and a fresh one opened, and the
  session returned is the one that key's setup gave.
* `ProbeIO.probe_refused` — when the controller refuses every key, every key is tried once,
  in order, each connection is closed, and the run fails with `refusedEveryKey`.

`SessionKeyIO.openSessionKey_ok` says what one key's setup sends on its connection. Not
covered: the sockets, and closing a connection (a failure to close is ignored).
-/

namespace LeanS7CommPlus
namespace ProbeIO

/-- What probing does with connections. -/
inductive ProbeEvent where
  /-- The SessionKey setup with this key was run on the current connection. -/
  | tried (fingerprint : String)
  /-- The current connection was closed. -/
  | closed
  /-- A fresh connection was opened (its CreateObject sent). -/
  | created
  deriving DecidableEq, Repr

/-- The log of a probe run; an error keeps it. -/
abbrev ProbeM := EStateM IO.Error (List ProbeEvent)

/-- What the controller and the network do: the outcome of opening a fresh connection and
    of one key's setup, each a function of everything logged before it. -/
structure Oracle where
  create : List ProbeEvent → Except IO.Error (Client × CreateObjectReply)
  openKey : List ProbeEvent → Client → CreateObjectReply → ByteArray → String → Except IO.Error Client

/-- Run `outcome`, logging `event` whatever it gives. -/
def logging (event : ProbeEvent) (outcome : Except IO.Error α) : ProbeM α := fun log =>
  match outcome with
  | .ok value => .ok value (log ++ [event])
  | .error error => .error error (log ++ [event])

/-- The probe operations on an oracle, logged. -/
def loggedOps (oracle : Oracle) : ProbeOps ProbeM where
  create := fun log => logging .created (oracle.create log) log
  close _ := fun log => .ok () (log ++ [.closed])
  openKey client reply challenge fingerprint := fun log =>
    logging (.tried fingerprint) (oracle.openKey log client reply challenge fingerprint) log

/-- The log of a run's end, whether it succeeded or failed. -/
def logOf : EStateM.Result IO.Error (List ProbeEvent) α → List ProbeEvent
  | .ok _ log => log
  | .error _ log => log

/-- Everything probing `fingerprints` can do when every key is refused: each key tried,
    its connection closed, and a fresh connection opened before the next. -/
def probeAll : List String → List ProbeEvent
  | [] => []
  | [fingerprint] => [.tried fingerprint, .closed]
  | fingerprint :: rest => [.tried fingerprint, .closed, .created] ++ probeAll rest

/-- A refused key: tried, its connection closed, a fresh one opened. -/
def refusedKey (fingerprint : String) : List ProbeEvent := [.tried fingerprint, .closed, .created]

theorem probeAll_cons (fingerprint : String) {rest : List String} (h : rest ≠ []) :
    probeAll (fingerprint :: rest) = refusedKey fingerprint ++ probeAll rest := by
  cases rest with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- Every run does a prefix of `probeAll`: the keys in order, each at most once, every
    later key only after the connection before it was closed and a fresh one opened. -/
theorem probe_log (oracle : Oracle) :
    ∀ (fingerprints : List String) (client : Client) (reply : CreateObjectReply) (log : List ProbeEvent),
      ∃ done, logOf (Client.openWithCandidatesW (loggedOps oracle) client reply fingerprints log) = log ++ done ∧
        done <+: probeAll fingerprints
  | [], client, reply, log => ⟨[], by simp [Client.openWithCandidatesW, logOf, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw], List.nil_prefix⟩
  | fingerprint :: rest, client, reply, log => by
    simp only [Client.openWithCandidatesW]
    cases hc : reply.challenge with
    | none =>
      exact ⟨[], by simp [logOf, throw, throwThe, MonadExceptOf.throw, EStateM.throw],
        List.nil_prefix⟩
    | some challenge =>
      have hhead : [ProbeEvent.tried fingerprint] <+: probeAll (fingerprint :: rest) := by
        cases rest <;> simp [probeAll]
      simp only [bind, EStateM.bind, tryCatch, MonadExcept.tryCatch, tryCatchThe,
        MonadExceptOf.tryCatch, EStateM.tryCatch, loggedOps, logging]
      cases ho : oracle.openKey log client reply challenge fingerprint with
      | ok session => exact ⟨[.tried fingerprint], by simp [logOf], hhead⟩
      | error e =>
        simp only [EStateM.Backtrackable.restore, EStateM.dummyRestore]
        cases rest with
        | nil =>
          exact ⟨[.tried fingerprint, .closed], by simp [logOf, throw, throwThe, MonadExceptOf.throw,
            EStateM.throw], by simp [probeAll]⟩
        | cons next more =>
          cases hcr : oracle.create (log ++ [.tried fingerprint, .closed]) with
          | error e' =>
            refine ⟨refusedKey fingerprint, by simp [logOf, hcr, refusedKey, EStateM.bind], ?_⟩
            rw [probeAll_cons _ (List.cons_ne_nil _ _)]
            exact List.prefix_append _ _
          | ok created =>
            obtain ⟨client', reply'⟩ := created
            obtain ⟨done, hd, hp⟩ :=
              probe_log oracle (next :: more) client' reply' (log ++ refusedKey fingerprint)
            refine ⟨refusedKey fingerprint ++ done, ?_, ?_⟩
            · simp only [loggedOps, logging, List.append_assoc, refusedKey] at hd ⊢
              simpa [hcr, EStateM.bind] using hd
            · rw [probeAll_cons _ (List.cons_ne_nil _ _)]
              exact (List.prefix_append_right_inj _).mpr hp

/-- A run that succeeds stopped at the first key the controller accepted: every key before
    it was refused (its connection closed and a fresh one opened), and the session is what
    the accepted key's setup gave on the connection of that moment. -/
theorem probe_ok (oracle : Oracle) :
    ∀ {fingerprints : List String} {client session : Client} {reply : CreateObjectReply}
      {log log' : List ProbeEvent},
      Client.openWithCandidatesW (loggedOps oracle) client reply fingerprints log = .ok session log' →
      ∃ refused accepted untried,
        fingerprints = refused ++ accepted :: untried ∧
        log' = log ++ refused.flatMap refusedKey ++ [.tried accepted] ∧
        ∃ client' reply' challenge,
          oracle.openKey (log ++ refused.flatMap refusedKey) client' reply' challenge accepted = .ok session
  | [], client, session, reply, log, log', h => by
    simp [Client.openWithCandidatesW, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  | fingerprint :: rest, client, session, reply, log, log', h => by
    simp only [Client.openWithCandidatesW] at h
    cases hc : reply.challenge with
    | none => simp [hc, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
    | some challenge =>
      simp only [hc, bind, EStateM.bind, tryCatch, MonadExcept.tryCatch, tryCatchThe,
        MonadExceptOf.tryCatch, EStateM.tryCatch, loggedOps, logging] at h
      cases ho : oracle.openKey log client reply challenge fingerprint with
      | ok accepted =>
        simp only [ho, EStateM.Result.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], fingerprint, rest, rfl, by simp, client, reply, challenge, by simpa using ho⟩
      | error e =>
        simp only [ho, EStateM.Backtrackable.restore, EStateM.dummyRestore] at h
        cases rest with
        | nil => simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
        | cons next more =>
          cases hcr : oracle.create (log ++ [.tried fingerprint, .closed]) with
          | error e' => simp [hcr, EStateM.bind] at h
          | ok created =>
            obtain ⟨client', reply'⟩ := created
            have h' : Client.openWithCandidatesW (loggedOps oracle) client' reply' (next :: more)
                (log ++ refusedKey fingerprint) = .ok session log' := by
              simp only [loggedOps, logging, refusedKey]
              simpa [hcr, EStateM.bind] using h
            obtain ⟨refused, accepted, untried, hf, hl, hk⟩ := probe_ok oracle h'
            refine ⟨fingerprint :: refused, accepted, untried, by simp [hf], ?_, ?_⟩
            · simp [hl, refusedKey]
            · simpa [refusedKey] using hk

/-- When every fresh connection opens with a challenge and the controller refuses every
    key, every key is tried once, in order, each connection is closed, and the run fails
    with `refusedEveryKey`. -/
theorem probe_refused (oracle : Oracle)
    (hcreate : ∀ log, ∃ client reply, oracle.create log = .ok (client, reply) ∧ reply.challenge.isSome)
    (hrefuse : ∀ log client reply challenge fingerprint,
      ∃ e, oracle.openKey log client reply challenge fingerprint = .error e) :
    ∀ (fingerprints : List String) (client : Client) (reply : CreateObjectReply) (log : List ProbeEvent),
      reply.challenge.isSome →
      Client.openWithCandidatesW (loggedOps oracle) client reply fingerprints log =
        .error (IO.userError refusedEveryKey) (log ++ probeAll fingerprints)
  | [], client, reply, log, _ => by
    simp [Client.openWithCandidatesW, probeAll, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  | fingerprint :: rest, client, reply, log, hc => by
    obtain ⟨challenge, hc'⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨e, ho⟩ := hrefuse log client reply challenge fingerprint
    simp only [Client.openWithCandidatesW, hc', bind, EStateM.bind, tryCatch, MonadExcept.tryCatch,
      tryCatchThe, MonadExceptOf.tryCatch, EStateM.tryCatch, loggedOps, logging, ho,
      EStateM.Backtrackable.restore, EStateM.dummyRestore]
    cases rest with
    | nil => simp [probeAll, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    | cons next more =>
      obtain ⟨client', reply', hcr, hc''⟩ := hcreate (log ++ [.tried fingerprint, .closed])
      have ih := probe_refused oracle hcreate hrefuse (next :: more) client' reply'
        (log ++ refusedKey fingerprint) hc''
      simp only [loggedOps, logging, refusedKey] at ih
      rw [probeAll_cons _ (List.cons_ne_nil _ _)]
      simpa [hcr, refusedKey, EStateM.bind] using ih

end ProbeIO
end LeanS7CommPlus
