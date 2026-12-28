# s7commplus-lean 0.3.0 readiness — 2026-12-23

The repository owner asked on 2026-12-23 for this release, ahead of those of s7commplus and
its ports, so that their conformance checks can pin a released version.

## Version

0.3.0 rather than 0.2.1: the changes since 0.2.0 add client operations and CLI commands, rename
the Lake packages and executables (#91) and change what `writeTags` takes (#94). They are the
72 commits after `v0.2.0` up to #131 (`git log v0.2.0..79a2870`), listed by subject in
[the release notes](../docs/releases/0.3.0.md).

The release change itself sets `version = "0.3.0"` in `lakefile.toml` and in the corpus
manifest, adds the notes and this record, and corrects stale statements in the README. No
Lean source changes. The corpus stays at 1.2.0, with the same `decode.json`. The s7-lean pin
(`v0.4.0`, commit `80893bd`) and `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) are unchanged.

## Open work left out

- #128, building the TLS package on upstream tls13-lean, waits for upstream.
- #132, reading the protection level around a SessionKey legitimation, waits for a hardware run.

## Local validation (Linux, Lean 4.37.0-rc1)

Run on 2026-12-23 on `79a2870`, with s7commplus at the commit CI pins (`7e7812f`):

- `lake build` of the five targets: completed.
- `lake exe s7commplus-lean-tests`: all tests passed.
- `lake exe s7commplus-lean-axioms`: 5258 theorems checked, 538 documented names resolved, 154 of
  154 codecs stated in a theorem, 0 failures.
- `python integration/run.py`: all checks passed.
- `python integration/fuzz.py 1`: accept-different 0 for every kind.
- `python integration/conformance.py check-oracle`: 11093 of 11093 cases pass; `check-python`
  and `integration/devices_table.py --check` pass.

On the release change, the build, tests, axiom audit and `conformance.py verify` were run again
and pass. The `tls/` package, the TLA+ models and the other fuzzer seeds are left to CI, which
runs them on the pull request and on `main`.

## Not covered

No controller was run for this record; the hardware results are those recorded by the changes
themselves. Gate H2 is half met and H3 mostly met (see
[the contract](../docs/COMPLETENESS.md)). The pinned toolchain is a Lean release candidate.
