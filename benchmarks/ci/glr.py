"""Compare native GLR runtimes from two Dune release builds."""

import argparse
from pathlib import Path
import shlex
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory


def write_grammar(path):
    # The unused-on-input branches make the automaton large without changing
    # how many tokens the deterministic cases must read.
    alternatives = range(2_000)
    grammar = ["%token A PLUS P EOF AMB"]
    grammar += [f"%token B{i}" for i in alternatives]
    grammar += ["%start <int> main", "%type <int> run expr", "%%", "main:"]
    grammar += ["| n = run EOF { n }", "| AMB n = expr EOF { n }"]
    grammar += [f"| B{i} EOF {{ 0 }}" for i in alternatives]
    grammar += [
        "%merge { fun _ _ -> assert false }",
        "run: A { 1 } | n = run A { n + 1 }",
        "%merge { fun _ _ -> assert false }",
        "expr:",
        "| A { 1 }",
        "| l = expr PLUS r = expr { l * r }",
        "| l = expr PLUS" + " P" * 16 + " r = expr { l * r }",
        "%merge { ( + ) }",
    ]
    path.write_text("\n".join(grammar) + "\n", encoding="utf-8")


def build(checkout, directory):
    directory.mkdir()
    write_grammar(directory / "parser.mly")
    shutil.copyfile(Path(__file__).with_name("glr_main.ml"), directory / "main.ml")

    artifacts = checkout / "_build" / "default"
    menhir = artifacts / "executable" / "stage2" / "main.exe"
    glr = artifacts / "GLR"
    byte_objects = glr / ".menhirGLR.objs" / "byte"
    native_objects = glr / ".menhirGLR.objs" / "native"
    library = glr / "menhirGLR.cmxa"
    for artifact in (menhir, library):
        if not artifact.is_file():
            raise FileNotFoundError(
                f"Missing {artifact}. Build {checkout} with dune build --release @install."
            )

    ocamlc = shlex.join(["ocamlc", "-I", str(byte_objects)])
    subprocess.run(
        [menhir, "--GLR", "--infer", "--ocamlc", ocamlc, "parser.mly"],
        cwd=directory, check=True, stdout=sys.stderr,
    )
    executable = directory / "glr.exe"
    subprocess.run(
        [
            "ocamlopt", "-I", "+unix", "-I", byte_objects, "-I", native_objects,
            "unix.cmxa", library, "parser.mli", "parser.ml", "main.ml", "-o", executable,
        ],
        cwd=directory, check=True, stdout=sys.stderr,
    )
    return executable


def measure(executable, workload, parses):
    output = subprocess.check_output([executable, workload, str(parses)], text=True)
    cpu_seconds, words = map(float, output.split())
    return cpu_seconds / parses, words / parses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline_checkout", type=Path)
    parser.add_argument("candidate_checkout", type=Path)
    parser.add_argument("--runs", type=int, default=5, help="paired samples per workload")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")

    workloads = [
        ("short", "Deterministic, 2 tokens", 30_000),
        ("long", "Deterministic, 100,001 tokens", 20),
        ("fork", "Ambiguous, 100 operands", 8),
        ("fork-long", "Ambiguous, 100 operands with 16 padding tokens per operator", 8),
    ]
    with TemporaryDirectory(prefix="menhir-glr-") as temporary:
        directory = Path(temporary)
        executables = {
            "baseline": build(args.baseline_checkout.resolve(), directory / "baseline"),
            "candidate": build(args.candidate_checkout.resolve(), directory / "candidate"),
        }
        print("### GLR parser runtime\n")
        print(
            f"Median of {args.runs} paired samples. Each sample checks the semantic "
            "result and consumes the full input.\n"
        )
        print(
            "| Workload | Parses per sample | Baseline CPU µs/parse | Candidate CPU µs/parse "
            "| Speedup | Baseline words/parse | Candidate words/parse |"
        )
        print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
        for workload, label, parses in workloads:
            samples = {"baseline": [], "candidate": []}
            for run in range(args.runs):
                order = ("baseline", "candidate") if run % 2 == 0 else ("candidate", "baseline")
                for variant in order:
                    samples[variant].append(measure(executables[variant], workload, parses))
            baseline_cpu, baseline_words = map(median, zip(*samples["baseline"]))
            candidate_cpu, candidate_words = map(median, zip(*samples["candidate"]))
            speedup = baseline_cpu / candidate_cpu
            print(
                f"| {label} | {parses:,} | {baseline_cpu * 1e6:.3f} | "
                f"{candidate_cpu * 1e6:.3f} | {speedup:.2f}× | "
                f"{baseline_words:,.0f} | {candidate_words:,.0f} |"
            )


if __name__ == "__main__":
    main()
