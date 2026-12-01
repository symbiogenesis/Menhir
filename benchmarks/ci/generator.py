"""Performance of the generator: time and memory of `menhir` on large grammars.

Every build processes the same grammar and writes its output at the same
path, so that the generated files can be compared byte for byte.
"""

from dataclasses import dataclass
from pathlib import Path
import shutil

from harness import REPOSITORY, BenchmarkError, file_digest, log, paired, resources, run

GRAMMARS = REPOSITORY / "test" / "static" / "good"


@dataclass(frozen=True)
class Mode:
    key: str
    label: str
    flags: tuple
    # Whether the grammar's semantic actions are replaced with unit actions.
    # The code back-end needs the type of every nonterminal symbol, so it
    # needs OCaml's type inference, which the actions of the test grammars
    # cannot go through because they refer to modules that are not there.
    stripped: bool = False


MODES = {
    mode.key: mode
    for mode in (
        Mode("table", "`--table`", ("--table",)),
        Mode("code", "code back-end", (), stripped=True),
        Mode("glr", "`--GLR`", ("--GLR",)),
    )
}

# The grammars are those of test/static/good. The first three are the largest
# ones that the table back-end is routinely tested on. The code and GLR
# back-ends are measured on grammars that they accept and that they process
# in a few seconds at most.
WORKLOADS = (
    ("table", "sysver"),
    ("table", "cca_cpp"),
    ("table", "oxcaml"),
    ("table", "ocaml"),
    ("code", "oxcaml"),
    ("code", "ocaml"),
    ("code", "cca_fortran"),
    ("glr", "cca_fortran"),
    ("glr", "ocaml"),
    ("glr", "cryptolineParser"),
)


def flags_of(stem: str) -> list:
    """The flags that the test suite passes to Menhir for this grammar."""
    path = GRAMMARS / f"{stem}.flags"
    return path.read_text().split() if path.is_file() else []


def prepare(builds: dict, mode: Mode, stem: str, where: Path) -> tuple:
    """Set up the input of a workload. Returns the commands and facts about the input."""
    where.mkdir(parents=True)
    source = GRAMMARS / f"{stem}.mly"
    grammar = where / f"{stem}.mly"
    facts = {"grammar_bytes": source.stat().st_size}
    commands = {}
    if not mode.stripped:
        shutil.copyfile(source, grammar)
        for variant, build in builds.items():
            commands[variant] = [
                build.menhir, *mode.flags, *flags_of(stem), "--base", "parser", grammar.name]
        facts["command"] = ["menhir", *mode.flags, *flags_of(stem), f"{stem}.mly"]
        return commands, facts

    # Strip the semantic actions, once per build, and check that the builds
    # agree; then let each build go through the two-step inference protocol,
    # so that the timed command does not include a run of the OCaml compiler.
    # Every command receives the grammar's own flags (such as --lalr), so that
    # all back-ends are measured on the automaton that the test suite builds.
    stripped = {}
    for variant, build in builds.items():
        completed = run(
            [build.menhir, "--only-preprocess-uu", *flags_of(stem), source], where)
        stripped[variant] = completed.stdout
    facts["stripped_grammars_identical"] = len(set(stripped.values())) == 1
    grammar.write_bytes(list(stripped.values())[-1])
    for variant, build in builds.items():
        private = where / variant
        private.mkdir()
        run([build.menhir, *mode.flags, *flags_of(stem), f"../{grammar.name}",
             "--infer-write-query", "mock.ml"], private)
        reply = run(["ocamlc", "-i", "mock.ml"], private)
        (private / "mock.mli").write_bytes(reply.stdout)
        commands[variant] = [
            build.menhir, *mode.flags, *flags_of(stem), "--base", "parser", grammar.name,
            "--infer-read-reply", f"{variant}/mock.mli"]
    facts["command"] = [
        "menhir", *mode.flags, *flags_of(stem), f"{stem}-without-actions.mly",
        "--infer-read-reply", "mock.mli"]
    return commands, facts


def generate(command, where: Path) -> dict:
    """Run the generator once. Returns its resource usage and the digests of its output."""
    outputs = [where / "parser.ml", where / "parser.mli"]
    for output in outputs:
        output.unlink(missing_ok=True)
    completed = run(command, where)
    for output in outputs:
        if not output.is_file():
            raise BenchmarkError(f"{' '.join(map(str, command))} did not produce {output.name}")
    return {
        **resources(completed),
        "output_bytes": sum(output.stat().st_size for output in outputs),
        "outputs": {output.name: file_digest(output) for output in outputs},
        "diagnostics": completed.stderr.decode(errors="replace"),
    }


def compare(workload: str, samples: dict) -> dict:
    """Check that every build is deterministic, and compare the builds' outputs."""
    outputs, diagnostics = {}, {}
    for variant, values in samples.items():
        outputs[variant] = values[0]["outputs"]
        diagnostics[variant] = values[0]["diagnostics"]
        for value in values:
            if value["outputs"] != outputs[variant] or value["diagnostics"] != diagnostics[variant]:
                raise BenchmarkError(
                    f"{workload}: the {variant} build produced different outputs in different runs")
            # Now that all samples are known to agree, record these once per build.
            del value["outputs"], value["diagnostics"]
    # The diagnostics can be long, so only their size is recorded.
    facts = {
        "output_sha256": outputs,
        "diagnostics_lines": {
            variant: len(text.splitlines()) for variant, text in diagnostics.items()},
    }
    if len(samples) == 2:
        first, second = samples
        facts["outputs_identical"] = outputs[first] == outputs[second]
        facts["differing_outputs"] = sorted(
            name for name in outputs[first] if outputs[first][name] != outputs[second][name])
        facts["diagnostics_identical"] = diagnostics[first] == diagnostics[second]
    return facts


def suite(builds: dict, work: Path, runs: int, require_identical: bool, selected) -> list:
    records = []
    for mode_key, stem in WORKLOADS:
        workload = f"generator:{mode_key}:{stem}"
        if not selected(workload):
            continue
        log(f"generator: {workload}")
        mode = MODES[mode_key]
        where = work / f"{mode_key}--{stem}"
        commands, facts = prepare(builds, mode, stem, where)
        samples = paired(lambda variant: generate(commands[variant], where), builds, runs)
        facts.update(compare(workload, samples))
        if require_identical and facts.get("outputs_identical") is False:
            raise BenchmarkError(
                f"{workload}: the builds generate different {', '.join(facts['differing_outputs'])}")
        records.append({
            "id": workload,
            "suite": "generator",
            "group": "generator",
            "label": f"`{stem}.mly` · {mode.label}",
            "detail": False,
            "parameters": facts,
            "samples": samples,
        })
    return records
