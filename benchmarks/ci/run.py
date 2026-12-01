#!/usr/bin/env python3
"""Measure the performance of a Menhir build, alone or against a baseline build.

Typical uses, from the root of the repository:

  # Compare two builds and write the raw results and a report.
  python3 benchmarks/ci/run.py --baseline ../menhir-upstream --candidate . \\
      --compcert ../CompCert/cparser --json results.json --markdown summary.md

  # Measure one build.
  python3 benchmarks/ci/run.py --candidate . --json results.json --markdown summary.md

Each build directory is a checkout of Menhir where
`dune build --profile release @install` has been run. The scripts, grammars and
inputs are those of the checkout that contains this file, whatever the builds.

Three suites exist: `generator` (time and memory of menhir itself), `runtime`
(speed and memory of the generated parsers) and `rocq` (the Rocq back-end on
CompCert's parser; it needs --compcert and the `rocq` command).
"""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time

import generator
from harness import (
    BASELINE, BENCHMARKS, CANDIDATE, REPOSITORY, BenchmarkError, Build, environment, log,
    revision, rss_floor_kib,
)
import readme
import report
import rocq
import runtime

SUITES = ("generator", "runtime", "rocq")


def arguments():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--candidate", type=Path, required=True, metavar="DIR",
                        help="the build to measure")
    parser.add_argument("--baseline", type=Path, metavar="DIR",
                        help="the build to compare with (default: none, absolute figures only)")
    parser.add_argument("--runs", type=int, default=5, metavar="N",
                        help="samples per build and workload (default: 5)")
    parser.add_argument("--heavy-runs", type=int, metavar="N",
                        help="samples for the compilation of generated parsers and of Parser.v "
                             "(default: the smaller of --runs and 3)")
    parser.add_argument("--suites", default=None, metavar="LIST",
                        help="comma-separated subset of generator,runtime,rocq "
                             "(default: all, without rocq unless --compcert is given)")
    parser.add_argument("--compcert", type=Path, metavar="DIR",
                        help="CompCert's cparser directory (Cabs.v and Parser.vy)")
    parser.add_argument("--only", metavar="REGEX",
                        help="restrict the suites to the workloads whose identifier matches")
    parser.add_argument("--require-identical", action="store_true",
                        help="fail if the two builds generate different files")
    parser.add_argument("--jobs", type=int, default=2, metavar="N",
                        help="parallel jobs for the untimed build steps (default: 2)")
    parser.add_argument("--work-dir", type=Path, metavar="DIR",
                        help="keep the working files in this (new or empty) directory")
    parser.add_argument("--provenance", metavar="TEXT",
                        help="where and how this run took place, recorded in the results")
    parser.add_argument("--json", type=Path, metavar="FILE", help="write the raw results")
    parser.add_argument("--markdown", type=Path, metavar="FILE",
                        help="write the detailed report (default: print it)")
    parser.add_argument("--readme", type=Path, metavar="FILE",
                        help="update the section Performance of this README from the results")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    if args.heavy_runs is None:
        args.heavy_runs = min(args.runs, 3)
    if args.heavy_runs < 1:
        parser.error("--heavy-runs must be positive")
    if args.suites is None:
        args.suites = [suite for suite in SUITES if suite != "rocq" or args.compcert]
    else:
        args.suites = args.suites.split(",")
        for suite in args.suites:
            if suite not in SUITES:
                parser.error(f"unknown suite {suite}")
        if "rocq" in args.suites and not args.compcert:
            parser.error("the rocq suite needs --compcert")
    if args.readme and not args.json:
        parser.error("--readme needs --json, because the README is rendered from that file")
    if args.readme and (args.only or set(args.suites) != set(SUITES)):
        parser.error("--readme needs a complete run: all three suites, and no --only")
    return args


def encode(value, level: int = 0) -> str:
    """Serialize the results as JSON, with one line per sample.

    The outer levels are indented; a list of scalars, and everything from a
    sample downwards, is written on a single line, which keeps the file
    compact and its diffs readable.
    """
    scalars = isinstance(value, list) and not any(
        isinstance(item, (dict, list)) for item in value)
    if level >= 5 or scalars or not isinstance(value, (dict, list)) or not value:
        return json.dumps(value)
    inner, outer = " " * (level + 1), " " * level
    if isinstance(value, dict):
        items = [f"{inner}{json.dumps(key)}: {encode(item, level + 1)}"
                 for key, item in value.items()]
        return "{\n" + ",\n".join(items) + "\n" + outer + "}"
    items = [inner + encode(item, level + 1) for item in value]
    return "[\n" + ",\n".join(items) + "\n" + outer + "]"


def measure(args, builds: dict, work: Path) -> list:
    pattern = re.compile(args.only) if args.only else None

    def selected(workload: str) -> bool:
        return pattern is None or pattern.search(workload) is not None

    workloads = []
    if "generator" in args.suites:
        workloads += generator.suite(
            builds, work / "generator", args.runs, args.require_identical, selected)
    if "runtime" in args.suites:
        workloads += runtime.suite(
            builds, work / "runtime", args.runs, args.heavy_runs, args.jobs,
            args.require_identical, selected)
    if "rocq" in args.suites:
        workloads += rocq.suite(
            builds, args.compcert.resolve(), work / "rocq", args.runs, args.heavy_runs,
            args.jobs, args.require_identical, selected)
    if not workloads:
        raise BenchmarkError("no workload was selected")
    return workloads


def main() -> None:
    args = arguments()
    builds = {}
    if args.baseline:
        builds[BASELINE] = Build(BASELINE, args.baseline)
    builds[CANDIDATE] = Build(CANDIDATE, args.candidate)

    start = time.time()
    load_at_start = list(os.getloadavg())
    results = {
        "schema": 1,
        "date": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "provenance": args.provenance,
        "environment": environment(),
        "harness": revision(REPOSITORY, [str(BENCHMARKS)]),
        "builds": {variant: build.revision() for variant, build in builds.items()},
        "method": {
            "runs": args.runs,
            "heavy_runs": args.heavy_runs,
            "sampling": "alternating pairs" if len(builds) == 2 else "repeated",
            "statistic": "median",
            "suites": args.suites,
            "only": args.only,
            "rss_floor_kib": rss_floor_kib(),
        },
    }
    for variant, build in builds.items():
        log(f"{variant}: {report.describe_build(results['builds'][variant])} in {build.root}")

    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
        if any(args.work_dir.iterdir()):
            raise BenchmarkError(f"{args.work_dir} is not empty")
        results["workloads"] = measure(args, builds, args.work_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="menhir-bench-") as work:
            results["workloads"] = measure(args, builds, Path(work))

    results["load_average"] = {"start": load_at_start, "end": list(os.getloadavg())}
    results["duration_seconds"] = round(time.time() - start)

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(encode(results) + "\n", encoding="utf-8")
        log(f"wrote {args.json}")
        # Everything below is rendered from the file, as a later reader would.
        results = json.loads(args.json.read_text(encoding="utf-8"))
    summary = report.render_report(results)
    if args.markdown:
        args.markdown.parent.mkdir(parents=True, exist_ok=True)
        args.markdown.write_text(summary, encoding="utf-8")
        log(f"wrote {args.markdown}")
    else:
        sys.stdout.write(summary)
    if args.readme:
        readme.update(args.readme, results, args.markdown)
        log(f"updated {args.readme}")


if __name__ == "__main__":
    try:
        main()
    except (BenchmarkError, readme.ReadmeError) as error:
        sys.exit(f"error: {error}")
