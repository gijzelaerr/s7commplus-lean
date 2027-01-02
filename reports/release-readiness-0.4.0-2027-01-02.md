# s7commplus-lean 0.4.0 readiness — 2027-01-02

The repository owner asked on 2027-01-02 for one release round of the S7 libraries. This record
prepares the release; the owner decides about publishing it.

## Version

0.4.0 rather than 0.3.1: the 20 commits after `v0.3.0` up to #152 (`git log v0.3.0..97ef4e9`) add
client operations and CLI commands and change the default session role (#136).

The release change itself sets `version = "0.4.0"` in `lakefile.toml` and in the corpus manifest,
adds the notes and this record, and corrects the number of corpus cases in the README. No Lean
source changes. The corpus stays at 1.6.0, which the ports already pin at `97ef4e9`; the last
released corpus was 1.2.0. The s7-lean pin (`v0.6.0`) and `lean-toolchain`
(`leanprover/lean4:v4.37.0-rc1`) are unchanged.

## Open work left out

- #132, reading the protection level around a SessionKey legitimation, waits for a hardware run.

## Local validation (Linux, Lean 4.37.0-rc1)

Run on 2027-01-02 on `97ef4e9` with the new version number, with s7commplus at the commit CI pins
(`052deb7`):

- `lake build` of the five targets from a clean checkout: completed.
- `lake exe s7commplus-lean-tests`: all tests passed.
- `lake exe s7commplus-lean-axioms`: 8097 theorems checked, 731 documented names resolved, 184 of
  184 codecs stated in a theorem, 0 failures.
- `python integration/run.py`: all checks passed.
- `python integration/fuzz.py 1`: accept-different 0 for every kind.
- `python integration/conformance.py verify`, `check-oracle` and `check-python`, and
  `integration/devices_table.py --check`: pass.

The `tls/` package, the TLA+ models and the other fuzzer seeds are left to CI and earlier changes.

## Not covered

No controller was run for this record; the hardware results are those recorded by the changes
themselves. Installing trace jobs and block watches, and loading a snapshot with this client, have
never run on a controller. The pinned toolchain is a Lean release candidate.
