import LeanS7CommPlusTls

/-!
    s7commplus-lean-tls-cli (--pin SHA256HEX | --insecure) [--password PW [--user NAME]]
        [--emulator] [--auto-reconnect] [--max-items N] [--max-request-bytes N]
        HOST PORT COMMAND [; COMMAND...]

Opens an S7CommPlus session over TLS and runs commands on it. The commands, their output,
the batch limits and `--auto-reconnect` are those of the plain client (`LeanS7CommPlus.Cli`),
subscriptions, alarms and reconnecting included.
`--pin` checks the PLC certificate's SHA-256 fingerprint; `--insecure` accepts any
certificate and says so. `--password` legitimates the session after it opens, in the
exchange the firmware expects; `--user` adds a user name (user management) to the new
exchange, which the legacy one has no field for. `--emulator` says the peer is the
s7commplus emulator, whose EXPLORE replies have no ExploreId and IntegrityId before the
objects.
-/

open LeanS7CommPlus LeanS7CommPlus.Tls LeanS7CommPlus.Cli

def usage : String :=
  "usage: s7commplus-lean-tls-cli (--pin SHA256HEX | --insecure) [--password PW [--user NAME]] " ++
    "[--emulator] [--auto-reconnect] " ++ commandUsage ++ " [; COMMAND...]"

/-- The credentials after the certificate check: `--password PW` and `--user NAME`, in
    either order, each at most once. -/
def parseCredentials : List String → Option String → Option String →
    Option (Option String × Option String × List String)
  | "--password" :: value :: rest, none, user => parseCredentials rest (some value) user
  | "--user" :: value :: rest, password, none => parseCredentials rest password (some value)
  | "--password" :: _, _, _ => none
  | "--user" :: _, _, _ => none
  | rest, password, user => some (password, user, rest)

def run (check : CertificateCheck) (password : Option String) (user : String) (peer : PeerProfile)
    (limits : BatchLimits) (role : Option UInt32) (autoReconnect : Bool) (host : String) (port : Nat)
    (commands : List Command) : IO UInt32 := do
  try
    let (client, description, report) ← TlsClient.connect host (UInt16.ofNat port) check (password := password)
      (user := user) (peer := peer) (role := role)
    IO.eprintln s!"connected over {description}"
    if password.isSome then
      match report with
      | some report =>
        IO.eprintln s!"legitimated ({report.mode.name}), protection level {report.before} -> {report.after}"
        if report.mode == .legacy && !user.isEmpty then
          IO.eprintln "warning: the legacy legitimation has no user name; --user was not sent"
      | none =>
        if password == some "" then IO.eprintln "warning: the password is empty; not legitimated"
        else IO.eprintln s!"not legitimated: the PLC grants full access (protection level {client.protectionLevel.getD 0})"
    let client := { client with client := { client.client with autoReconnect } }
    runCommands (·.client) (fun session change => { session with client := change session.client })
      TlsClient.close client limits commands
    return 0
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1

def main (args : List String) : IO UInt32 := do
  let parsed : Option (CertificateCheck × List String) := match args with
    | "--pin" :: hex :: rest =>
      (parseHex (String.ofList (hex.toList.filter (· != ':')))).bind fun fingerprint =>
        if fingerprint.size == 32 then some (.pin fingerprint, rest) else none
    | "--insecure" :: rest => some (.insecure, rest)
    | _ => none
  let some (check, rest) := parsed | do IO.eprintln usage; return 2
  let some (password, user, rest) := parseCredentials rest none none | do IO.eprintln usage; return 2
  if user.isSome && password.isNone then
    IO.eprintln "--user needs --password"
    return 2
  let peer : PeerProfile := if rest.contains "--emulator" then .emulator else .controller
  let rest := rest.filter (· != "--emulator")
  let autoReconnect := rest.contains "--auto-reconnect"
  let rest := rest.filter (· != "--auto-reconnect")
  let some (limits, rest) := parseLimits rest | do IO.eprintln usage; return 2
  let some (role, rest) := parseSessionRole rest | do IO.eprintln usage; return 2
  if let .insecure := check then IO.eprintln "warning: --insecure accepts any certificate"
  match rest with
  | host :: portText :: commandArgs =>
    match portText.toNat?, parseCommands commandArgs with
    | some port, some commands => run check password (user.getD "") peer limits role autoReconnect host port commands
    | _, _ => do IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2
