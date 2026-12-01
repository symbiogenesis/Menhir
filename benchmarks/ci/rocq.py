"""Performance of the Rocq back-end on CompCert's C grammar.

Every build generates Parser.v with its own `menhir`. Its own copy of the
library coq-menhirlib is compiled here, in the working directory, with the
`rocq` found in the PATH, so that every .vo involved in a measurement comes
from the same Rocq installation and so that the checkouts are not modified.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil

from harness import BenchmarkError, Build, file_digest, log, paired, resources, run

FIXTURES = ("Cabs.v", "Parser.vy")
GENERATE = ["--rocq", "--strict", "Parser.vy"]

# The validators that Parser.v runs when it is compiled. Each of them is also
# evaluated on its own, by Rocq's virtual machine.
VALIDATORS = {
    "safe": ("safe_validator", "safety validator"),
    "complete": ("complete_validator", "completeness validator"),
}


def prepare(build: Build, fixtures: Path, where: Path, jobs: int) -> list:
    """Compile the build's library and Cabs.v. Returns the prefix of a `rocq c` command."""
    library = where / "MenhirLib"
    library.mkdir(parents=True)
    source = build.root / "coq-menhirlib" / "src"
    for path in sorted(source.glob("*.v")):
        shutil.copyfile(path, library / path.name)
    shutil.copyfile(source / "_CoqProject", library / "_CoqProject")
    run(["rocq", "makefile", "--no-rocq-package-warning", "-f", "_CoqProject",
         "-o", "CoqMakefile"], library)
    run(["make", "--no-print-directory", "-f", "CoqMakefile", f"-j{jobs}", "all"], library)
    for name in FIXTURES:
        shutil.copyfile(fixtures / name, where / name)
    rocq = ["rocq", "c", "-q", "-R", "MenhirLib", "MenhirLib"]
    run([*rocq, "Cabs.v"], where)
    for key, (function, _) in VALIDATORS.items():
        (where / f"Validate_{key}.v").write_text(
            "Require Parser.\n"
            f"Time Eval vm_compute in (Parser.MenhirLibParser.{function} tt).\n",
            encoding="utf-8",
        )
    return rocq


def generate(build: Build, where: Path) -> dict:
    (where / "Parser.v").unlink(missing_ok=True)
    completed = run([build.menhir, *GENERATE], where)
    sample = resources(completed)
    sample["output_bytes"] = (where / "Parser.v").stat().st_size
    sample["outputs"] = {"Parser.v": file_digest(where / "Parser.v")}
    return sample


def compile_parser(rocq, where: Path) -> dict:
    """Compile Parser.v. Its proofs of safety and completeness run both validators."""
    (where / "Parser.vo").unlink(missing_ok=True)
    completed = run([*rocq, "Parser.v"], where)
    if not (where / "Parser.vo").is_file():
        raise BenchmarkError(f"rocq did not produce Parser.vo in {where}")
    return resources(completed)


def validate(rocq, where: Path, key: str) -> dict:
    """Evaluate a validator in Rocq's virtual machine, and check that it returns true."""
    completed = run([*rocq, f"Validate_{key}.v"], where)
    output = completed.stdout.decode(errors="replace")
    timing = re.search(r"Finished transaction in ([0-9.]+) secs \(([0-9.]+)u,([0-9.]+)s\)", output)
    if not timing or not re.search(r"^\s*= true\s*$", output, re.MULTILINE):
        raise BenchmarkError(f"{VALIDATORS[key][0]} did not evaluate to true in {where}:\n{output}")
    return {
        "wall_seconds": float(timing[1]),
        "cpu_seconds": float(timing[2]) + float(timing[3]),
    }


def suite(builds: dict, fixtures: Path, work: Path, runs: int, heavy_runs: int, jobs: int,
          require_identical: bool, selected) -> list:
    for name in FIXTURES:
        if not (fixtures / name).is_file():
            raise BenchmarkError(f"{fixtures / name} does not exist")
    wanted = [key for key in ("generate", "compile", *VALIDATORS) if selected(f"rocq:{key}")]
    if not wanted:
        return []

    log("rocq: compiling coq-menhirlib for every build")
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = {
            variant: pool.submit(prepare, build, fixtures, work / variant, max(1, jobs // 2))
            for variant, build in builds.items()
        }
        rocq = {variant: future.result() for variant, future in futures.items()}

    def record(key, label, samples, facts):
        return {
            "id": f"rocq:{key}",
            "suite": "rocq",
            "group": "rocq",
            "label": label,
            "detail": False,
            "parameters": facts,
            "samples": samples,
        }

    records = []
    log("rocq: rocq:generate")
    samples = paired(lambda variant: generate(builds[variant], work / variant), builds, runs)
    outputs = {}
    for variant, values in samples.items():
        outputs[variant] = values[0]["outputs"]
        for value in values:
            if value["outputs"] != outputs[variant]:
                raise BenchmarkError(
                    f"rocq:generate: the {variant} build produced different outputs in different runs")
            del value["outputs"]
    facts = {"command": ["menhir", *GENERATE], "output_sha256": outputs}
    if len(builds) == 2:
        first, second = outputs.values()
        facts["outputs_identical"] = first == second
        facts["differing_outputs"] = [] if first == second else ["Parser.v"]
        if require_identical and first != second:
            raise BenchmarkError("rocq:generate: the builds generate different Parser.v")
    if "generate" in wanted:
        records.append(record("generate", "`menhir --rocq`: generating `Parser.v`", samples, facts))

    # Parser.vo is needed by the validators, so Parser.v is compiled at least once.
    log("rocq: rocq:compile")
    samples = paired(
        lambda variant: compile_parser(rocq[variant], work / variant), builds,
        heavy_runs if "compile" in wanted else 1,
    )
    if "compile" in wanted:
        records.append(record(
            "compile", "`rocq c Parser.v`: checking the generated parser, proofs included",
            samples, {"command": ["rocq", "c", "Parser.v"]},
        ))

    for key, (function, description) in VALIDATORS.items():
        if key in wanted:
            log(f"rocq: rocq:{key}")
            samples = paired(
                lambda variant: validate(rocq[variant], work / variant, key), builds, runs)
            records.append(record(
                key, f"`{function}`: {description}, `vm_compute`", samples,
                {"command": ["Eval", "vm_compute", "in", f"({function} tt)"], "result": "true"},
            ))
    return records
