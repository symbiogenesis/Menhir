"""Shared machinery of the performance suite: builds, commands, paired sampling."""

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time

REPOSITORY = Path(__file__).resolve().parents[2]
BENCHMARKS = REPOSITORY / "benchmarks"
DRIVERS = BENCHMARKS / "ci" / "drivers"
WORKLOADS = BENCHMARKS / "ci" / "workloads"

BASELINE = "baseline"
CANDIDATE = "candidate"


class BenchmarkError(RuntimeError):
    """A build step failed or a measured run did not verify."""


def log(message: str) -> None:
    print(message, file=sys.stderr, flush=True)


# ------------------------------------------------------------------------------
# Running commands.


@dataclass
class Completed:
    """The outcome of a command, with the resources that it consumed."""

    returncode: int
    stdout: bytes
    stderr: bytes
    wall_seconds: float
    user_seconds: float
    system_seconds: float
    max_rss_kib: int

    @property
    def cpu_seconds(self) -> float:
        return self.user_seconds + self.system_seconds


def run(command, cwd, check=True) -> Completed:
    """Run a command and collect its exit status, output and resource usage.

    The resource usage is that of the child and of its descendants, as
    reported by wait4. The output goes to temporary files, so that this
    process does not compete with the child while it runs.
    """
    command = [str(word) for word in command]
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter()
        process = subprocess.Popen(
            command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out, stderr=err
        )
        _, status, usage = os.wait4(process.pid, 0)
        wall = time.perf_counter() - start
        process.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        completed = Completed(
            returncode=process.returncode,
            stdout=out.read(),
            stderr=err.read(),
            wall_seconds=wall,
            user_seconds=usage.ru_utime,
            system_seconds=usage.ru_stime,
            max_rss_kib=usage.ru_maxrss,
        )
    if check and completed.returncode != 0:
        raise BenchmarkError(
            f"command failed with status {completed.returncode} in {cwd}:\n"
            f"  {' '.join(command)}\n"
            f"{completed.stderr.decode(errors='replace')}"
        )
    return completed


def rss_floor_kib() -> int:
    """The smallest peak RSS that `run` can report for a child process.

    The kernel folds the size of the forking process into the peak RSS of
    its child, so a child that stays smaller than this harness is reported
    with the size of the harness. A sample at or below the floor carries no
    information. (This is why the harness never loads a large file.)
    """
    return run(["true"], None).max_rss_kib


def resources(completed: Completed) -> dict:
    """The resource usage of a command, as recorded in a sample.

    The peak RSS is recorded only if it exceeds the floor at that time by a
    margin; otherwise it may be the size of this harness, not of the child.
    """
    floor = rss_floor_kib()
    return {
        "wall_seconds": completed.wall_seconds,
        "cpu_seconds": completed.cpu_seconds,
        "user_seconds": completed.user_seconds,
        "system_seconds": completed.system_seconds,
        "max_rss_kib": completed.max_rss_kib if completed.max_rss_kib > 1.1 * floor else None,
    }


def file_digest(path: Path) -> str:
    """The SHA-256 of a file, computed without loading the file in memory."""
    digest = hashlib.sha256()
    with open(path, "rb") as file:
        for block in iter(lambda: file.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def output_of(command) -> str:
    """The standard output of a short command, or the empty string if it fails."""
    try:
        result = subprocess.run(
            command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True
        )
    except OSError:
        return ""
    return result.stdout.strip() if result.returncode == 0 else ""


# ------------------------------------------------------------------------------
# Builds.


def revision(root: Path, paths=()) -> dict:
    """The Git revision of a checkout, as far as it can be determined.

    `modified` tells whether tracked files (under `paths`, if given) differ
    from that revision.
    """
    git = ["git", "-C", str(root)]
    commit = output_of([*git, "rev-parse", "HEAD"])
    if not commit:
        return {"commit": None, "subject": None, "date": None, "modified": None}
    status = output_of([*git, "status", "--porcelain", "--untracked-files=no", "--", *paths])
    return {
        "commit": commit,
        "subject": output_of([*git, "log", "-1", "--format=%s"]),
        "date": output_of([*git, "log", "-1", "--format=%cI"]),
        "modified": bool(status),
    }


class Build:
    """A checkout of Menhir, built with `dune build --profile release @install`."""

    def __init__(self, role: str, root: Path):
        self.role = role
        self.root = root.resolve()
        self.install = self.root / "_build" / "install" / "default"
        self.menhir = self.install / "bin" / "menhir"
        for required in (self.menhir, self.library("menhirLib") / "menhirLib.cmxa"):
            if not required.is_file():
                raise BenchmarkError(
                    f"{required} does not exist. Build {self.root} with "
                    "dune build --profile release @install."
                )

    def library(self, name: str) -> Path:
        return self.install / "lib" / name

    def revision(self) -> dict:
        return revision(self.root)


def environment() -> dict:
    """The machine and the toolchain, as recorded in the results."""

    def read(path):
        try:
            return Path(path).read_text()
        except OSError:
            return ""

    cpu_model = re.search(r"^model name\s*:\s*(.*)$", read("/proc/cpuinfo"), re.M)
    memory = re.search(r"MemTotal:\s+(\d+) kB", read("/proc/meminfo"))
    distribution = re.search(r'^PRETTY_NAME="?([^"\n]*)', read("/etc/os-release"), re.M)
    kernel = platform.release()
    rocq = output_of(["rocq", "--print-version"]).split()
    return {
        "system": platform.system(),
        "kernel": kernel,
        "distribution": distribution[1] if distribution else None,
        "virtualization": "WSL2" if "microsoft" in kernel.lower() else None,
        "machine": platform.machine(),
        "cpu_model": cpu_model[1] if cpu_model else None,
        "cpu_count": os.cpu_count(),
        "memory_kib": int(memory[1]) if memory else None,
        "python": platform.python_version(),
        "ocaml": output_of(["ocamlopt", "-version"]) or None,
        "dune": output_of(["dune", "--version"]) or None,
        "rocq": rocq[0] if rocq else None,
        "rocq_stdlib": output_of(["opam", "var", "rocq-stdlib:version"]) or None,
    }


# ------------------------------------------------------------------------------
# Paired sampling.


def paired(measure, variants, runs: int) -> dict:
    """Sample every variant `runs` times, alternating the order of the variants.

    `measure(variant)` returns one sample. With two variants, run number i
    measures them in the order (baseline, candidate) if i is even and in
    the opposite order if i is odd, so that a drift in the state of the
    machine affects both alike, and sample i of one variant is paired with
    sample i of the other.
    """
    variants = list(variants)
    samples = {variant: [] for variant in variants}
    for index in range(runs):
        for variant in variants if index % 2 == 0 else reversed(variants):
            samples[variant].append(measure(variant))
    return samples
