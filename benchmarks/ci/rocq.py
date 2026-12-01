"""Compare the safety validator on CompCert's C grammar."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import re
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

from report import format_seconds, format_time_change


def prepare(checkout: Path, fixtures: Path, output: Path) -> list[str]:
    output.mkdir()
    for filename in ("Cabs.v", "Parser.vy"):
        shutil.copyfile(fixtures / filename, output / filename)

    menhir = checkout / "_build/install/default/bin/menhir"
    library = checkout / "coq-menhirlib/src"
    rocq = ["rocq", "c", "-q", "-R", str(library), "MenhirLib"]
    with ThreadPoolExecutor(max_workers=2) as pool:
        gen_future = pool.submit(subprocess.run, [menhir, "--rocq", "--strict", "Parser.vy"], cwd=output, check=True)
        cabs_future = pool.submit(subprocess.run, [*rocq, "Cabs.v"], cwd=output, check=True)
        gen_future.result()
        cabs_future.result()
    subprocess.run([*rocq, "Parser.v"], cwd=output, check=True)

    (output / "Safety.v").write_text(
        "Require Parser.\n"
        "Time Eval vm_compute in (Parser.MenhirLibParser.safe_validator tt).\n",
        encoding="utf-8",
    )
    return [*rocq, "Safety.v"]


def measure(command: list[str], output: Path) -> float:
    result = subprocess.run(command, cwd=output, text=True, stdout=subprocess.PIPE, check=True)
    timing = re.search(r"Finished transaction in ([0-9.]+) secs", result.stdout)
    if not timing or not re.search(r"^\s*= true\s*$", result.stdout, re.MULTILINE):
        raise RuntimeError(f"Expected a successful safety check in {output}: {result.stdout}")
    return float(timing[1])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=lambda value: Path(value).resolve())
    parser.add_argument("candidate", type=lambda value: Path(value).resolve())
    parser.add_argument("compcert_cparser", type=lambda value: Path(value).resolve())
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be at least 1")

    with tempfile.TemporaryDirectory(prefix="menhir-rocq-") as temporary:
        paths = {name: Path(temporary) / name for name in ("baseline", "candidate")}
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = {
                name: pool.submit(prepare, getattr(args, name), args.compcert_cparser, output)
                for name, output in paths.items()
            }
            commands = {name: future.result() for name, future in futures.items()}
        samples = {name: [] for name in paths}
        for run in range(args.runs):
            variants = tuple(paths) if run % 2 == 0 else reversed(tuple(paths))
            for name in variants:
                samples[name].append(measure(commands[name], paths[name]))

    baseline = statistics.median(samples["baseline"])
    candidate = statistics.median(samples["candidate"])
    print("\n### Validating Rocq parsers\n")
    print(
        f"Rocq VM time (`Eval vm_compute`) for `safe_validator` across {args.runs} paired runs "
        "(verified `= true`).\n"
    )
    print("| Workload | Baseline | Candidate | Change |")
    print("| --- | ---: | ---: | ---: |")
    print(
        f"| CompCert 3.18 safety validator | {format_seconds(baseline)} | "
        f"{format_seconds(candidate)} | {format_time_change(baseline, candidate)} |"
    )


if __name__ == "__main__":
    main()
