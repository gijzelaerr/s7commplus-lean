# s7commplus-lean repository guidance

s7commplus-lean is an exploratory Lean 4 implementation of the Siemens S7CommPlus
protocol with machine-checked codec properties. See
[the implementation plan](docs/plans/implementation.md) for scope, phases and the
owner's decisions.

## Layout

- `LeanS7CommPlus/`: the library. `LeanS7CommPlus.lean` imports every module.
- `Tests.lean`: deterministic unit and fixture tests (`s7commplus-lean-tests`).
- `AxiomAuditMain.lean`: fails if a project theorem depends on anything beyond
  `propext`, `Classical.choice` and `Quot.sound`, if the README, `docs/PROOFS.md` or
  `docs/COMPLETENESS.md` cites a theorem that does not exist, or if a codec (`decode*`,
  `encode*`, `parse*`) appears in no theorem and is not listed in `docs/COVERAGE.md`
  (`s7commplus-lean-axioms`).
- `CliMain.lean`, `DecodeMain.lean`: the command-line client and the decoder oracle used by
  `integration/run.py` and `integration/fuzz.py`. The commands of both CLIs (this one and
  `tls/TlsCliMain.lean`) live in `LeanS7CommPlus/Cli.lean`, on the `PlcSession` operations.
- `LeanS7CommPlus/TagValues.lean`: the values in a tag's bytes as s7commplus's `read_value` and
  `write_value` read and write them.
- `LeanS7CommPlus/TagStructures.lean`: how they put the leaves of a struct or array together and
  take such a value apart (`values.assemble`, `values.split`).
- `LeanS7CommPlus/TagTree.lean`, `Symbols.lean`: the tags of a program with their addresses, and finding one by
  name; `Browse.lean`: the tags of some data blocks, and noticing a changed program.
- `LeanS7CommPlus/NamedValues.lean`: reading and writing tags, structs and arrays by name.
- `LeanS7CommPlus/BlockLookup.lean`: a block by its name or number; `ExploreTags.lean`: the tags, block interface
  and data blocks in one EXPLORE reply.
- `LeanS7CommPlus/SubscriptionGroups.lean`: splitting a large subscription over several requests.
- `fixtures/`: frames and replies from real controllers, each file with the
  device, firmware, source URL and who captured it.
- Dependency: [s7-lean](https://github.com/gijzelaerr/s7-lean) for the byte cursor,
  big-endian codecs, TPKT/COTP and the reverse-read lemmas. The toolchain must stay
  identical to s7-lean's.

## Required checks

```console
lake build LeanS7CommPlus s7commplus-lean-tests s7commplus-lean-axioms s7commplus-lean-cli s7commplus-lean-decode
lake exe s7commplus-lean-tests
lake exe s7commplus-lean-axioms
python -m pip install "s7commplus==<the release .github/workflows/ci.yml pins>"
python integration/run.py     # the Lean client against the Python emulator
python integration/fuzz.py    # differential fuzzer; accept-different must be 0
```

For changes to `tls/` (Linux; tls13-lean builds HACL* with a C compiler and fetches it
with `curl`, `tar` and `sha256sum`):

```console
cd tls && lake build
python integration.py   # the TLS CLI against the Python emulator with TLS (needs cryptography)
```

`integration/run.py` needs the s7commplus emulator from gijzelaerr/s7commplus-python#292 or later (its
family-00 pass) and `tls/integration.py` one from gijzelaerr/s7commplus-python#288 or later
(the version `.github/workflows/ci.yml` installs for the TLS job).

## Conventions

- Decoders are total `Except` functions over a bounded cursor; no panicking
  `ByteArray` indexing.
- Classify a decoder as strict, lenient or lossy before proving anything about it,
  and add its round-trip and canonical-form (or proved leniency) theorem in the same
  PR that adds it.
- Controller behaviour is evidence, not a theorem: model it as a named parameter
  and cite the capture or hardware run that fixes it.
- The Python [s7commplus](https://github.com/gijzelaerr/s7commplus-python) package is the
  behavioural reference. Do not translate code from thomas-v2/S7CommPlusDriver
  (LGPL-3.0); constants may be used with a citation. Code derived from
  bonk-dev/HarpoS7 (MIT) must keep its licence notice and attribution.
- Commit messages and PR descriptions follow s7-lean's conventions.
