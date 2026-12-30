import LeanS7CommPlus.Cli

/-!
# What the command-line clients can change on the controller

Both command-line clients run their commands with `Cli.runCommandW` on a session's
operations (`Cli.CliOps`). Two facts bound what a command can do to the controller:

* `CliAssurance.runCommand_withoutControl` — a command that does not change the
  controller (`Command.changesController` is false) runs exactly the same, in any monad
  and on any session, when the session's two controller-changing operations, the
  SetMultiVariables exchange (`SessionOps.writeExchange`) and SetVariable of another
  object (`SessionOps.setVariable`, which sets the clock and the operating state), are
  replaced by failures that send nothing (`CliOps.withoutControl`). Such a command never
  uses them: reading, browsing, identification, subscriptions, alarms and reconnecting
  write nothing to the controller.
* `CliAssurance.parseCommand_allowControl` — the two commands that change the clock or
  the operating state (`Command.needsAllowControl`) are parsed only from arguments that
  end with `--allow-control`.

What each operation sends on the wire is proved where it is written (`OperationsIO`,
`MultiIO`, `SubscriptionIO`, `ClientIO`).
-/

namespace LeanS7CommPlus
namespace Cli

/-- Whether a command writes to the controller or changes its clock or operating state. -/
def Command.changesController : Command → Bool
  | .write .. | .writeMulti .. | .writeLidsMulti .. | .writeTags .. | .copyValue .. | .setClock .. | .setOperatingState .. => true
  | _ => false

section
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- A session's operations with the controller-changing ones, writes and SetVariable of
    another object, replaced by failures that do nothing else. -/
def _root_.LeanS7CommPlus.SessionOps.withoutControl (ops : SessionOps σ m) : SessionOps σ m :=
  { ops with
    writeExchange := fun _ _ => failW "this command does not write to the controller"
    setVariable := fun _ _ _ _ => failW "this command does not change the controller" }

/-- `SessionOps.withoutControl` for the commands' operations. -/
def CliOps.withoutControl (ops : CliOps σ m) : CliOps σ m :=
  { ops with toSessionOps := ops.toSessionOps.withoutControl }

end

end Cli

namespace CliAssurance

open Cli

section
variable {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

theorem leafRoots_withoutControl (ops : SessionOps σ m) :
    ops.withoutControl.leafRoots = ops.leafRoots := by
  funext session roots blocks
  induction blocks generalizing session roots with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨area, name, number⟩ := block
    simp only [SessionOps.leafRoots, ih]
    rfl

theorem receiveNotifications_withoutControl (ops : CliOps σ m) (id : Option UInt32) (flush : Bool) :
    ∀ count, receiveNotificationsW ops.withoutControl id flush count = receiveNotificationsW ops id flush count
  | 0 => rfl
  | count + 1 => by
    simp only [receiveNotificationsW, receiveNotifications_withoutControl ops id flush count]
    rfl

theorem receiveAlarms_withoutControl (ops : CliOps σ m) :
    ∀ count, receiveAlarmsW ops.withoutControl count = receiveAlarmsW ops count
  | 0 => rfl
  | count + 1 => by
    simp only [receiveAlarmsW, receiveAlarms_withoutControl ops count]
    rfl

end

/-- A command that does not change the controller runs the same on a session that cannot
    write to it or set its variables: it never uses those operations. -/
theorem runCommand_withoutControl {σ : Type} {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (ops : CliOps σ m) (limits : BatchLimits) (session : σ) (command : Command)
    (h : command.changesController = false) :
    runCommandW ops.withoutControl limits session command = runCommandW ops limits session command := by
  cases command with
  | blockProperties relationId dictionaries => cases dictionaries <;> (simp only [runCommandW, someDictionariesW]; rfl)
  | symbols =>
    simp only [runCommandW, SessionOps.allTags, CliOps.withoutControl, leafRoots_withoutControl]
    rfl
  | symbolsOf blocks =>
    simp only [runCommandW, SessionOps.tagsOf, CliOps.withoutControl, leafRoots_withoutControl]
    rfl
  | readTags tags =>
    simp only [runCommandW, SessionOps.readTags, SessionOps.resolveTags, SessionOps.resolveTagLeaves,
      CliOps.withoutControl, leafRoots_withoutControl]
    rfl
  | readTag tag =>
    simp only [runCommandW, SessionOps.readTag, SessionOps.resolveTagLeaves,
      CliOps.withoutControl, leafRoots_withoutControl]
    rfl
  | readValues names =>
    simp only [runCommandW, SessionOps.readValues, SessionOps.planValues, CliOps.withoutControl, leafRoots_withoutControl]
    rfl
  | subscribe count variables =>
    simp only [runCommandW, receiveNotifications_withoutControl]
    rfl
  | subscribeReconnect count variables =>
    simp only [runCommandW, receiveNotifications_withoutControl]
    rfl
  | subscribeAlarms count =>
    simp only [runCommandW, receiveAlarms_withoutControl]
    rfl
  | _ => first | rfl | simp [Command.changesController] at h

/-- The clock and operating-state commands are parsed only from arguments ending with
    `--allow-control`. -/
theorem parseCommand_allowControl {args : List String} {command : Command}
    (hp : parseCommand args = some command) (hc : command.needsAllowControl = true) :
    args.getLast? = some "--allow-control" := by
  unfold parseCommand at hp
  split at hp
  · assumption
  · cases ho : parseOtherCommand args with
    | none => simp [ho] at hp
    | some c =>
      simp only [ho, Option.filter] at hp
      split at hp
      · cases hp; simp_all
      · cases hp

end CliAssurance
end LeanS7CommPlus
