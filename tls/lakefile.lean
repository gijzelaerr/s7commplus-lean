import Lake
open Lake DSL System

/-! The optional TLS part of s7commplus-lean: the pure-Lean TLS 1.3 client of tls13-lean
and an S7CommPlus client over it. Kept out of the main package so that the library, its
proofs and its CI need no native dependency. tls13-lean compiles HACL* (C) for its
primitives, so the build needs a C compiler (`cc`), and `curl`, `tar` and `sha256sum` (or
`shasum`) with network access to fetch the pinned HACL* archive once. -/

package «s7commplus-lean-tls»

require «s7commplus-lean» from ".."

-- Follows main; lake-manifest.json records the commit.
require «tls13-lean» from git "https://github.com/pb64-lean/tls13-lean" @ "main"

-- The globs also build the proofs (ClientFacts, EngineAssurance), which nothing imports.
@[default_target]
lean_lib LeanS7CommPlusTls where
  globs := #[.andSubmodules `LeanS7CommPlusTls]

@[default_target]
lean_exe «s7commplus-lean-tls-cli» where
  root := `TlsCliMain
