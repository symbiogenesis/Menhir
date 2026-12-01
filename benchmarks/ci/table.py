"""Compare table generation using two Menhir builds from the same input directory."""

import argparse
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from report import format_seconds, format_time_change


GRAMMARS = (
    ("SystemVerilog", "sysver"),
    ("CCA C++", "cca_cpp"),
    ("OxCaml", "oxcaml"),
)
SUFFIXES = (".ml", ".mli")


def generate(binary, grammar, output):
    artifacts = [output.with_suffix(suffix) for suffix in SUFFIXES]
    for artifact in artifacts:
        artifact.unlink(missing_ok=True)

    start = time.perf_counter()
    result = subprocess.run(
        [binary, "--table", "--base", output, grammar],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    elapsed = time.perf_counter() - start

    if result.returncode != 0:
        raise RuntimeError(
            f"{binary} exited with status {result.returncode} for {grammar}\n"
            f"{result.stderr.decode(errors='replace')}"
        )
    return elapsed, [artifact.read_bytes() for artifact in artifacts]


def benchmark(binaries, grammar, output, runs):
    samples = [[], []]
    expected = None
    for run in range(runs):
        order = (0, 1) if run % 2 == 0 else (1, 0)
        for index in order:
            binary = binaries[index]
            elapsed, artifacts = generate(binary, grammar, output)
            if expected is None:
                expected = artifacts
            for suffix, actual, reference in zip(SUFFIXES, artifacts, expected):
                if actual != reference:
                    raise RuntimeError(f"{binary} generated a different {suffix} for {grammar}")
            samples[index].append(elapsed)
    return tuple(statistics.median(times) for times in samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline_binary", type=Path)
    parser.add_argument("candidate_binary", type=Path)
    parser.add_argument("--runs", type=int, default=5, help="runs per binary and grammar")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")

    binaries = (args.baseline_binary.resolve(), args.candidate_binary.resolve())
    rows = []
    with tempfile.TemporaryDirectory(prefix="menhir-table-") as directory:
        # Both builds embed the same output path in generated source locations.
        output = Path(directory) / "Parser"
        for label, stem in GRAMMARS:
            print(f"Benchmarking {label}", file=sys.stderr, flush=True)
            grammar = Path("test/static/good") / f"{stem}.mly"
            baseline, candidate = benchmark(binaries, grammar, output, args.runs)
            rows.append(
                f"| {label} | {format_seconds(baseline)} | {format_seconds(candidate)} | "
                f"{format_time_change(baseline, candidate)} |"
            )

    print("\n### Generating OCaml parse tables\n")
    print(
        f"Elapsed time for `menhir --table` across {args.runs} paired runs. "
        "Generated `.ml` and `.mli` files matched byte for byte.\n"
    )
    print("| Grammar | Baseline | Candidate | Change |")
    print("| --- | ---: | ---: | ---: |")
    print("\n".join(rows))


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as error:
        sys.exit(str(error))
