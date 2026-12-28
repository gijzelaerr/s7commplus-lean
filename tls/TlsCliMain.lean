import LeanS7CommPlusTls

/-!
    s7commplus-lean-tls-cli (--pin SHA256HEX | --insecure) [--password PW [--user NAME]]
        [--emulator] [--max-items N] [--max-request-bytes N] HOST PORT COMMAND

Opens an S7CommPlus session over TLS and runs one command. The commands, their output
and the batch limits are those of the plain client (`LeanS7CommPlus.Cli`): `read`,
`write`, `browse`, `read-lids`, `type-of`, `type-info`, `symbols`, `read-tag`,
`read-multi`, `write-multi`, `read-lids-multi`, `write-lids-multi` and `read-tags`.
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
    "[--emulator] " ++ commandUsage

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
    (limits : BatchLimits) (host : String) (port : Nat) (command : Command) : IO UInt32 := do
  try
    let (client, description, report) ← TlsClient.connect host (UInt16.ofNat port) check (password := password)
      (user := user) (peer := peer)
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
    let client ← runCommand client limits command
    client.close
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
  let some (limits, rest) := parseLimits rest | do IO.eprintln usage; return 2
  if let .insecure := check then IO.eprintln "warning: --insecure accepts any certificate"
  match rest with
  | host :: portText :: commandArgs =>
    match portText.toNat?, parseCommand commandArgs with
    | some port, some command => run check password (user.getD "") peer limits host port command
    | _, _ => do IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2
