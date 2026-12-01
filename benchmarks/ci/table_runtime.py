#!/usr/bin/env python3
"""Compare native runtimes of table parsers using two release builds of Menhir."""

import argparse
from pathlib import Path
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory


BENCHMARKS = Path(__file__).resolve().parents[1]
WORKLOADS = {"calc": "Calc", "json": "JSON"}
VALUES = 150_000
PARSES = 30


def build(checkout: Path, output: Path) -> Path:
    install = checkout / "_build" / "install" / "default"
    menhir = install / "bin" / "menhir"
    lib = install / "lib" / "menhirLib"
    archive = lib / "menhirLib.cmxa"
    for required in (menhir, archive):
        if not required.is_file():
            raise SystemExit(
                f"Missing {required}. Build the checkout with dune build --release @install."
            )

    output.mkdir()
    shutil.copyfile(BENCHMARKS / "parsers/calc-stratified/parser.mly", output / "calc.mly")
    shutil.copyfile(BENCHMARKS / "parsers/json/parser.mly", output / "json.mly")
    shutil.copyfile(BENCHMARKS / "parsers/json/ast.ml", output / "ast.ml")
    shutil.copyfile(BENCHMARKS / "ci/table_runtime.ml", output / "table_runtime.ml")

    for workload in WORKLOADS:
        subprocess.run([menhir, "--table", f"{workload}.mly"], cwd=output, check=True)
    subprocess.run(
        [
            "ocamlopt", "-I", lib, "-o", "table_runtime", archive, "ast.ml",
            "calc.mli", "calc.ml", "json.mli", "json.ml", "table_runtime.ml",
        ],
        cwd=output,
        check=True,
    )
    return output / "table_runtime"


def measure(executable: Path, workload: str) -> tuple[float, int]:
    result = subprocess.run(
        [executable, workload, str(VALUES), str(PARSES)],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    cpu, allocated = result.stdout.split()
    return float(cpu), int(allocated)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline_checkout", type=Path)
    parser.add_argument("candidate_checkout", type=Path)
    parser.add_argument("--runs", type=int, default=5, help="paired runs per workload (default: 5)")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")

    with TemporaryDirectory(prefix="menhir-table-runtime-") as directory:
        executables = {
            "baseline": build(args.baseline_checkout.resolve(), Path(directory) / "baseline"),
            "candidate": build(args.candidate_checkout.resolve(), Path(directory) / "candidate"),
        }
        print("### Native table parser runtime\n")
        print(f"Median of {args.runs} paired runs. Each run parses {VALUES:,} values {PARSES} times.")
        print()
        print(
            "| Workload | Baseline CPU (s) | Candidate CPU (s) | "
            "Baseline allocated (bytes) | Candidate allocated (bytes) |"
        )
        print("| --- | ---: | ---: | ---: | ---: |")
        for workload, name in WORKLOADS.items():
            samples = {variant: [] for variant in executables}
            for pair in range(args.runs):
                order = ("baseline", "candidate") if pair % 2 == 0 else ("candidate", "baseline")
                for variant in order:
                    samples[variant].append(measure(executables[variant], workload))
            baseline_cpu, baseline_allocated = (median(column) for column in zip(*samples["baseline"]))
            candidate_cpu, candidate_allocated = (median(column) for column in zip(*samples["candidate"]))
            print(
                f"| {name} | {baseline_cpu:.4f} | {candidate_cpu:.4f} | "
                f"{baseline_allocated:,.0f} | {candidate_allocated:,.0f} |"
            )


if __name__ == "__main__":
    main()
