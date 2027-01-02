"""Conformance corpus of the S7CommPlus decoders, with the Lean decoders' answers.

The corpus is for implementations in other languages: each one ships a decoder
oracle that speaks the line protocol of DecodeMain.lean and must give the same
answer as the Lean oracle on every case (conformance/v1/README.md).

The inputs are the differential fuzzer's seeds (integration/fuzz.py), every
truncation of each seed, two one-byte extensions and a fixed set of mutations
drawn from a seeded generator that does not depend on Python's ``random``.
The expected answers come from the Lean oracle (s7commplus-lean-decode), never
from Python.

usage:
  conformance.py generate                 write conformance/v1/decode.json and MANIFEST.json
  conformance.py verify                   fail if the checked-in corpus differs from a regenerated one
  conformance.py check-oracle [--kinds K,K] CMD [ARG...]
                                          run any decoder oracle against the corpus; every answer must match.
                                          --kinds limits the run to the kinds an implementation has so far
  conformance.py check-python             run s7commplus's decoders against the corpus, as fuzz.py compares them
"""

import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "conformance" / "v1"
DECODE = CORPUS / "decode.json"
MANIFEST = CORPUS / "MANIFEST.json"

CORPUS_VERSION = "1.7.0"
MUTATIONS_PER_SEED = 24
# Truncations of long seeds are taken at this many evenly spaced lengths, plus the last
# byte off, so that the alarm and type-information seeds do not dominate the corpus.
MAX_TRUNCATIONS = 24


class Lcg:
    """A 64-bit linear congruential generator (Knuth's MMIX constants).

    Simple enough to reproduce in any language, so the mutated inputs are a fixed list
    rather than whatever the running Python's ``random`` happens to produce.
    """

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def below(self, bound: int) -> int:
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        return (self.state >> 33) % bound


def mutate(rng: Lcg, data: bytes) -> bytes:
    """The four mutations of fuzz.py: replace, truncate, insert and flip a bit."""
    choice = rng.below(4)
    buffer = bytearray(data)
    if choice == 0 and buffer:
        buffer[rng.below(len(buffer))] = rng.below(256)
    elif choice == 1 and buffer:
        del buffer[rng.below(len(buffer)) :]
    elif choice == 2:
        buffer.insert(rng.below(len(buffer) + 1), rng.below(256))
    elif buffer:
        buffer[rng.below(len(buffer))] ^= 1 << rng.below(8)
    return bytes(buffer)


def truncation_lengths(size: int) -> list[int]:
    if size <= MAX_TRUNCATIONS:
        return list(range(size))
    lengths = {size * i // MAX_TRUNCATIONS for i in range(MAX_TRUNCATIONS)}
    lengths.add(size - 1)
    return sorted(lengths)


def inputs() -> list[tuple[str, str, bytes]]:
    """Every case as (id, kind, input), in a stable order; ids stay put when seeds are appended."""
    from fuzz import seeds

    out: list[tuple[str, str, bytes]] = []
    numbers: Counter[str] = Counter()
    seen: set[tuple[str, bytes]] = set()

    def add(case_id: str, kind: str, data: bytes) -> None:
        if (kind, data) not in seen:
            seen.add((kind, data))
            out.append((case_id, kind, data))

    for kind, seed in seeds():
        number = numbers[kind]
        numbers[kind] += 1
        base = f"{kind}-{number:03d}"
        add(base, kind, seed)
        for length in truncation_lengths(len(seed)):
            add(f"{base}-truncated-{length}", kind, seed[:length])
        add(f"{base}-extended-00", kind, seed + b"\x00")
        add(f"{base}-extended-ff", kind, seed + b"\xff")
        rng = Lcg(int.from_bytes(hashlib.sha256(base.encode()).digest()[:8], "big"))
        for index in range(MUTATIONS_PER_SEED):
            add(f"{base}-mutated-{index:02d}", kind, mutate(rng, seed))
    return out


def run_oracle(command: list[str], cases: list[tuple[str, bytes]]) -> list[str]:
    answers = subprocess.run(
        command,
        input="".join(f"{kind} {data.hex()}\n" for kind, data in cases),
        capture_output=True,
        text=True,
        check=True,
        timeout=600,
    ).stdout.splitlines()
    if len(answers) != len(cases):
        raise SystemExit(f"the oracle answered {len(answers)} of {len(cases)} inputs")
    return answers


def expectation(answer: str) -> dict[str, object]:
    if answer == "err":
        return {"status": "reject"}
    parts = answer.split(" ")
    if len(parts) != 3 or parts[0] != "ok":
        raise SystemExit(f"unexpected oracle answer {answer!r}")
    return {"status": "accept", "result": parts[1], "consumed": int(parts[2])}


def answer_of(expected: dict[str, object]) -> str:
    if expected["status"] == "reject":
        return "err"
    return f"ok {expected['result']} {expected['consumed']}"


def lean_oracle() -> list[str]:
    from fuzz import ORACLE

    if not ORACLE.exists():
        raise SystemExit(f"{ORACLE} is missing: run `lake build s7commplus-lean-decode` first")
    return [str(ORACLE)]


def dump(document: object) -> str:
    return json.dumps(document, indent=1, ensure_ascii=True) + "\n"


def build() -> dict[str, str]:
    """The corpus files, by name, as the generator writes them."""
    cases = inputs()
    answers = run_oracle(lean_oracle(), [(kind, data) for _, kind, data in cases])
    decode = {
        "schema_version": 1,
        "protocol": "S7CommPlus decoder oracle",
        "cases": [
            {"id": case_id, "kind": kind, "input_hex": data.hex(), "expected": expectation(answer)}
            for (case_id, kind, data), answer in zip(cases, answers)
        ],
    }
    files = {"decode.json": dump(decode)}
    manifest = {
        "manifest_version": 1,
        "corpus": "s7commplus-lean-conformance",
        "corpus_version": CORPUS_VERSION,
        "lean_s7commplus_version": lake_version(),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "files": [
            {
                "name": name,
                "protocol": json.loads(text)["protocol"],
                "schema_version": 1,
                "cases": len(json.loads(text)["cases"]),
                "bytes": len(text.encode()),
                "sha256": hashlib.sha256(text.encode()).hexdigest(),
                "generator": "python integration/conformance.py generate",
            }
            for name, text in sorted(files.items())
        ],
    }
    files["MANIFEST.json"] = dump(manifest)
    return files


def lake_version() -> str:
    for line in (ROOT / "lakefile.toml").read_text(encoding="utf-8").splitlines():
        if line.startswith("version"):
            return line.split("=", 1)[1].strip().strip('"')
    raise SystemExit("lakefile.toml has no version")


def generate() -> None:
    CORPUS.mkdir(parents=True, exist_ok=True)
    for name, text in build().items():
        (CORPUS / name).write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {CORPUS / name}")


def verify() -> None:
    stale = [
        name
        for name, text in build().items()
        if not (CORPUS / name).exists() or (CORPUS / name).read_text(encoding="utf-8") != text
    ]
    if stale:
        raise SystemExit(
            f"the checked-in corpus is out of date ({', '.join(stale)}): run `python integration/conformance.py generate`"
        )
    print("the checked-in corpus equals the generator's output")


def load_cases() -> list[dict[str, object]]:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        data = (CORPUS / entry["name"]).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise SystemExit(f"{entry['name']} does not match its SHA-256 in MANIFEST.json")
    cases: list[dict[str, object]] = json.loads(DECODE.read_text(encoding="utf-8"))["cases"]
    return cases


def check_oracle(arguments: list[str]) -> None:
    cases = load_cases()
    if arguments[:1] == ["--kinds"] and len(arguments) > 2:
        kinds = set(arguments[1].split(","))
        unknown = kinds - {str(c["kind"]) for c in cases}
        if unknown:
            raise SystemExit(f"the corpus has no kind {', '.join(sorted(unknown))}")
        cases = [c for c in cases if c["kind"] in kinds]
        arguments = arguments[2:]
    command = arguments
    answers = run_oracle(command, [(str(c["kind"]), bytes.fromhex(str(c["input_hex"]))) for c in cases])
    failures = [(case, answer) for case, answer in zip(cases, answers) if answer != answer_of(case["expected"])]  # type: ignore[arg-type]
    for case, answer in failures[:20]:
        print(
            f"  FAIL {case['id']} ({case['kind']} {case['input_hex']}): expected {answer_of(case['expected'])!r}, got {answer!r}"
        )  # type: ignore[arg-type]
    print(f"{len(cases) - len(failures)} of {len(cases)} cases pass")
    if failures:
        raise SystemExit(f"{len(failures)} cases fail")


def check_python() -> None:
    from fuzz import lean_as_python, python_decode

    cases = load_cases()
    counts: Counter[tuple[str, str]] = Counter()
    different: list[str] = []
    for case in cases:
        kind = str(case["kind"])
        expected = answer_of(case["expected"])  # type: ignore[arg-type]
        python = python_decode(kind, bytes.fromhex(str(case["input_hex"])))
        expected = lean_as_python(kind, expected, python)
        if python == "quirk":
            outcome = "python-quirk"
        elif expected.startswith("ok") and python.startswith("ok"):
            outcome = "both-accept-equal" if expected == python else "accept-different"
            if outcome == "accept-different":
                different.append(f"{case['id']}: lean {expected} python {python}")
        elif expected == "err" and python == "err":
            outcome = "both-reject"
        elif expected == "err":
            outcome = "lean-rejects"
        else:
            outcome = "python-rejects"
        counts[(kind, outcome)] += 1
    print(f"{len(cases)} cases")
    for kind in sorted({k for k, _ in counts}):
        row = ", ".join(
            f"{o} {counts[(kind, o)]}"
            for o in ("both-accept-equal", "both-reject", "lean-rejects", "python-rejects", "accept-different")
        )
        if counts[(kind, "python-quirk")]:
            row += f", python-quirk {counts[(kind, 'python-quirk')]}"
        print(f"  {kind:12} {row}")
    for line in different[:20]:
        print("  DIFFERENT", line)
    if different:
        raise SystemExit(f"{len(different)} cases decode differently")


def main() -> None:
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    match sys.argv[1]:
        case "generate":
            generate()
        case "verify":
            verify()
        case "check-oracle" if len(sys.argv) > 2:
            check_oracle(sys.argv[2:])
        case "check-python":
            check_python()
        case _:
            raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
