import LeanS7CommPlus

/-!
A command-line client for the integration tests and for PLCs without TLS:

    s7commplus-lean-cli [--emulator] [--max-items N] [--max-request-bytes N] [--session-role N]
        [--sessionkey | --test-key2 HEX] [--password PW] [--renew] [--auto-reconnect]
        HOST PORT COMMAND [; COMMAND...]

The commands, their output and the batch limits are those of `LeanS7CommPlus.Cli`,
shared with `s7commplus-lean-tls-cli`.

With `--sessionkey` first, the client opens a V1 SessionKey session. With
`--test-key2 HEX` instead, it does the same but uses that key2 rather than a random one,
so that the session key matches the one the emulator is configured with; everything
else in the blob is drawn at random. `--password PW` after either legitimates the
session with that password, and `--renew` renews the session key once after connecting.
`--session-role N` asks for a ServerSession.Role, as s7commplus's `session_role` does; without
it none is asked for.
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
    "[--auto-reconnect] " ++ commandUsage ++ " [; COMMAND...]"

def run (args : List String) : IO UInt32 := do
  -- `--emulator`: the peer is the s7commplus emulator, which places keyed replies'
  -- IntegrityIds differently from a real controller (see `responseIntegrity` and
  -- `emulatorReplyIdFill`) and sends EXPLORE replies without an ExploreId; it applies
  -- from the session setup on.
  let emulator := args.contains "--emulator"
  let args := args.filter (· != "--emulator")
  let some (limits, args) := parseLimits args | IO.eprintln usage; return 2
  let some (role, args) := parseSessionRole args | IO.eprintln usage; return 2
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
          (peer := if emulator then .emulator else .controller) (role := role)
      | none => Client.connect host (UInt16.ofNat port) (role := role)
    let client := if emulator then { client with peer := .emulator } else client
    let client := { client with autoReconnect }
    let client ← if renew then client.renewSessionKey (mode.bind id) else pure client
    runCommands id (fun client change => change client) Client.close client limits commands
    return 0
  | _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try run args
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1
