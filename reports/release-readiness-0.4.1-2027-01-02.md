# s7commplus-lean 0.4.1 readiness — 2027-01-02

This record prepares a release after 0.4.0; the owner decides about publishing it.

## Version

0.4.1: the only commit after `v0.4.0` is #154, which fixes the password login without TLS on
newer S7-1200 firmware and the reading of trace times. It adds no client operation.

The release change itself sets `version = "0.4.1"` in `lakefile.toml` and in the corpus manifest,
adds the notes and this record, and corrects the number of corpus cases in the README. No Lean
source changes. The corpus is 1.7.0, which the ports already pin at `39ff4a4`. The s7-lean pin
(`v0.6.0`) and `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) are unchanged.

## Open work left out

- #132, reading the protection level around a SessionKey legitimation, waits for a hardware run.
- Reads split over several requests go one at a time; s7commplus-python and the other ports send
  several at once (gijzelaerr/s7commplus-python#368).

## Local validation (Linux, Lean 4.37.0-rc1)

Run on 2027-01-02 on `39ff4a4` with the new version number, with s7commplus 0.12.0 (`b728d55`,
the commit CI pins):

- `lake build` of the five targets: completed.
- `lake exe s7commplus-lean-tests`: all tests passed.
- `lake exe s7commplus-lean-axioms`: 8126 theorems checked, 736 documented names resolved, 184 of
  184 codecs stated in a theorem, 0 failures.
- `python integration/run.py`: all checks passed.
- `python integration/fuzz.py` with seeds 1, 2 and 7: accept-different 0 for every kind. The release change repairs the
  comparisons of the kinds `station` and `reassemble`, which had compared nothing since an internal s7commplus function
  changed, and makes the fuzzer fail when a kind compares nothing.
- `python integration/conformance.py verify`, `check-oracle` and `check-python`, and
  `integration/devices_table.py --check`: pass.

The `tls/` package, the TLA+ models and the other fuzzer seeds are left to CI.

## Not covered

The password login fix has never run on a controller. The pinned toolchain is a Lean release
candidate.
