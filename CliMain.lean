import LeanS7CommPlus

/-!
A command-line client for the integration tests and for PLCs without TLS:

    s7commplus-lean-cli [--emulator] [--max-items N] [--max-request-bytes N]
        [--sessionkey | --test-key2 HEX] [--password PW] [--renew] [--auto-reconnect]
        HOST PORT COMMAND [; COMMAND...]

The commands, their output and the batch limits are those of `LeanS7CommPlus.Cli`,
shared with `s7commplus-lean-tls-cli`.

With `--sessionkey` first, the client opens a V1 SessionKey session. With
`--test-key2 HEX` instead, it does the same but uses that key2 rather than a random one,
so that the session key matches the one the emulator is configured with; everything
else in the blob is drawn at random. `--password PW` after either legitimates the
session with that password, and `--renew` renews the session key once after connecting.
The legitimation reads the protection level before and after it and fails unless the level
dropped; stderr gets both levels, or that the PLC already grants full access and the
password was not sent.
`--emulator` says the peer is the s7commplus emulator: its keyed replies carry their
IntegrityIds where `responseIntegrity .emulator` and `emulatorReplyIdFill` say, not where
a controller of the same key family puts them, and its EXPLORE replies have no ExploreId
before the objects. Their values are checked as a controller's are (`replyIntegrityId`),
which needs an emulator from gijzelaerr/s7commplus-python#288 or later, and with a key of
family 00 one from gijzelaerr/s7commplus-python#292 or later.

Commands separated by `;` arguments run one after another on the same session. With
`--auto-reconnect`, a read that finds the connection dropped reconnects and runs once more,
as s7commplus's `auto_reconnect` does (`Lifecycle.withAutoReconnect`, `Command.retriedOnDrop`).

A PLC that accepts only TLS sessions refuses the session here, and the error says so
(`createObjectRefusal`); use `s7commplus-lean-tls-cli` for it.
-/

open LeanS7 LeanS7CommPlus LeanS7CommPlus.Cli

def usage : String :=
  "usage: s7commplus-lean-cli [--emulator] [--sessionkey | --test-key2 HEX] [--password PW] [--renew] " ++
    "[--auto-reconnect] " ++ commandUsage

/-- A lost connection, as s7commplus's `S7ConnectionError`: a disconnect or a socket
    failure, not a timeout. Windows reports a send on a reset socket as an invalid
    argument carrying an OS code (libuv's ENOTCONN, 4053); the client's own input errors
    carry code 0. -/
def connectionLost (error : IO.Error) : Bool :=
  match error with
  | .invalidArgument _ code _ => code != 0
  -- On macOS a reset seen by a receive with a deadline (Std's `Selectable.one`) came back
  -- as a user error holding the socket error's text (CI run of 2026-12-15).
  | .userError message => message.startsWith "resource vanished (error code: "
  | _ =>
    match classifyClientError error with
    | .disconnected | .transport => true
    | _ => false

/-- Run a command; with auto-reconnect a read that finds the connection dropped
    reconnects and runs once more (`Lifecycle.withAutoReconnect`). -/
def runWithAutoReconnect (client : Client) (limits : BatchLimits) (command : Command) : IO Client := do
  let op : StateT Client IO (Lifecycle.Outcome Unit) := fun client => do
    try
      let client ← runCommand client limits command
      pure (.ok (), client)
    catch error =>
      if client.autoReconnect then
        IO.eprintln s!"auto-reconnect: command failed (connection lost: {connectionLost error}): {error}"
      pure (if connectionLost error then .dropped (toString error) else .failed (toString error), client)
  let onDrop (message : String) : StateT Client IO Lifecycle.Recovery := fun client => do
    let now ← IO.monoMsNow
    let context : Lifecycle.DropContext :=
      { sameSession := true, hasParameters := client.parameters.isSome,
        dependents := !client.registry.states.isEmpty || !client.registry.restorable.isEmpty ||
          !client.alarmIds.isEmpty,
        sinceLastAttemptMs := client.lastAutoReconnectMs.map (now - ·) }
    let decision := Lifecycle.recover context
    IO.eprintln s!"auto-reconnect: {reprStr decision} after: {message}"
    match decision with
    | .rebuild =>
      let client ← try ({ client with lastAutoReconnectMs := some now } : Client).reconnect
        catch error => throw <| IO.userError s!"auto-reconnect failed: {error}"
      pure (.rebuild, { client with lastAutoReconnectMs := some now })
    | decision => pure (decision, client)
  let before := client.lastAutoReconnectMs
  let (outcome, client) ← (Lifecycle.withAutoReconnect client.autoReconnect command.retriedOnDrop op onDrop).run client
  -- A failure of the read run again on the new session says so.
  let again := if client.lastAutoReconnectMs != before then "after auto-reconnect: " else ""
  match outcome with
  | .ok () => pure client
  | .dropped message | .failed message => throw <| IO.userError (again ++ message)

def run (args : List String) : IO UInt32 := do
  -- `--emulator`: the peer is the s7commplus emulator, which places keyed replies'
  -- IntegrityIds differently from a real controller (see `responseIntegrity` and
  -- `emulatorReplyIdFill`) and sends EXPLORE replies without an ExploreId; it applies
  -- from the session setup on.
  let emulator := args.contains "--emulator"
  let args := args.filter (· != "--emulator")
  let some (limits, args) := parseLimits args | IO.eprintln usage; return 2
  let (mode, args) : Option (Option ByteArray) × List String := match args with
    | "--sessionkey" :: rest => (some none, rest)
    | "--test-key2" :: hex :: rest => (some (parseHex hex), rest)
    | _ => (none, args)
  let (password, args) : Option String × List String := match args with
    | "--password" :: password :: rest => (some password, rest)
    | _ => (none, args)
  let (renew, args) := match args with
    | "--renew" :: rest => (true, rest)
    | _ => (false, args)
  let (autoReconnect, args) := match args with
    | "--auto-reconnect" :: rest => (true, rest)
    | _ => (false, args)
  match args with
  | host :: portText :: commandArgs => do
    let (some port, some commands) := (portText.toNat?, parseCommands commandArgs)
      | IO.eprintln usage; return 2
    let client ← match mode with
      | some testKey2 =>
        Client.connectSessionKey host (UInt16.ofNat port) testKey2 password
          (peer := if emulator then .emulator else .controller)
      | none => Client.connect host (UInt16.ofNat port)
    let client := if emulator then { client with peer := .emulator } else client
    let client := { client with autoReconnect }
    -- The legitimation report goes to stderr; stdout carries only the commands' results.
    match client.legitimation with
    | some (.legitimated before after _) => IO.eprintln s!"legitimated, protection level {before} -> {after}"
    | some (.notNeeded level _) =>
      IO.eprintln s!"not legitimated: the PLC grants full access (protection level {level})"
    | none => if password == some "" then IO.eprintln "warning: the password is empty; not legitimated"
    let client ← if renew then client.renewSessionKey (mode.bind id) else pure client
    let mut client := client
    for command in commands do
      client ← runWithAutoReconnect client limits command
      (← IO.getStdout).flush
    -- A PLC that resets the connection after a read leaves nothing to close.
    try client.close catch _ => pure ()
    return 0
  | _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try run args
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1
