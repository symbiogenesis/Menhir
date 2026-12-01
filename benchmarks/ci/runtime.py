"""Runtime performance of generated parsers.

For every build, this suite generates parsers with the build's own `menhir`,
compiles them with ocamlopt against the build's own runtime libraries, and
runs them on inputs that are shared by all builds. Every executable verifies
each of its parses (semantic value and consumed input) and prints one line of
JSON; see `drivers/bench.ml`.
"""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import shlex
import shutil

from harness import (
    BENCHMARKS, DRIVERS, WORKLOADS, BenchmarkError, Build, file_digest, log, paired, run,
)
import inputs

OCAMLOPT = ["ocamlopt"]  # the compiler's default settings


# ------------------------------------------------------------------------------
# Grammars.


@dataclass(frozen=True)
class Grammar:
    """A grammar, with the OCaml modules that surround its parser."""

    name: str
    directory: Path | None  # where parser.mly and its companions are found
    oracle: str  # how the semantic values are verified, for the report
    modules: tuple = ()  # the modules that the parser depends on, in order
    lexer: bool = True  # whether lexer.mll exists
    check: Path | None = None  # the oracle, compiled under the name Check
    driver: Path = DRIVERS / "tokens_main.ml"
    api: bool = True  # whether the driver goes through the module Api


INDEPENDENT = "independent oracle"
AGREEMENT = "agreement of all back-ends, APIs and builds"
UNVERIFIED = "not verified: a single executable ran on this input, so there was nothing to agree with"
CLOSED_FORM = "closed-form expected value"

GRAMMARS = {
    grammar.name: grammar
    for grammar in (
        Grammar(
            "calc", BENCHMARKS / "parsers" / "calc", INDEPENDENT,
            check=DRIVERS / "check_calc.ml",
        ),
        Grammar(
            "calc-stratified", BENCHMARKS / "parsers" / "calc-stratified", INDEPENDENT,
            check=DRIVERS / "check_calc.ml",
        ),
        Grammar(
            "json", BENCHMARKS / "parsers" / "json", INDEPENDENT,
            modules=("ast.ml",), check=DRIVERS / "check_json.ml",
        ),
        Grammar(
            "houblix", BENCHMARKS / "parsers" / "houblix", AGREEMENT,
            modules=(
                "position.mli", "position.ml", "error.mli", "error.ml",
                "AST.ml", "ASTHelper.ml", "lexerHelper.ml",
            ),
            check=DRIVERS / "check_houblix.ml",
        ),
        Grammar(
            "recovery", WORKLOADS / "recovery", INDEPENDENT,
            check=WORKLOADS / "recovery" / "check.ml",
        ),
        Grammar(
            "json-text", WORKLOADS / "json-text", INDEPENDENT,
            modules=("ast.ml",), check=WORKLOADS / "json-text" / "check.ml",
            driver=WORKLOADS / "json-text" / "main.ml",
        ),
        Grammar(
            "synthetic", None, CLOSED_FORM, lexer=False,
            driver=WORKLOADS / "glr-synthetic" / "main.ml", api=False,
        ),
    )
}


# ------------------------------------------------------------------------------
# Back-ends and APIs.


@dataclass(frozen=True)
class Generation:
    """A way of invoking Menhir, and the runtime library that the result needs."""

    key: str
    label: str
    short: str
    flags: tuple
    libraries: tuple = ()


GENERATIONS = {
    generation.key: generation
    for generation in (
        Generation("code", "code back-end", "code", ()),
        Generation("code-O0", "code back-end, -O 0", "code, `-O 0`", ("-O", "0")),
        Generation("code-O1", "code back-end, -O 1", "code, `-O 1`", ("-O", "1")),
        Generation("table", "table back-end", "table", ("--table",), ("menhirLib",)),
        Generation(
            "table-legacy", "table back-end, legacy strategy", "table",
            ("--table", "--strategy", "legacy"), ("menhirLib",),
        ),
        Generation("glr", "GLR back-end", "GLR", ("--GLR",), ("menhirGLR",)),
    )
}

# For every API: how a table names it, and the module that implements it.
# The monolithic API, which every back-end offers, needs no name.
APIS = {
    "monolithic": ("", "api_monolithic.ml"),
    "loop": ("`loop`", "api_loop.ml"),
    "loop-handle": ("`loop_handle`", "api_loop_handle.ml"),
    "manual": ("manual `offer`/`resume` loop", "api_manual.ml"),
    "glr": ("", "api_glr.ml"),
    "direct": ("", None),
}


# ------------------------------------------------------------------------------
# Workloads.


@dataclass(frozen=True)
class Workload:
    grammar: str
    generation: str
    api: str
    input: str
    group: str
    repeats: int
    detail: bool = False

    @property
    def parser(self):
        return (self.grammar, self.generation)

    @property
    def id(self):
        return f"runtime:{self.grammar}:{self.generation}:{self.api}:{self.input}"


# The number of timed passes over the input. It is the same for all builds;
# it is chosen so that a process spends a few tenths of a second in the timed
# loop, and is smaller for the slower back-ends.
PASSES = {"code": 100, "code-O0": 100, "code-O1": 100, "table": 30, "table-legacy": 30, "glr": 12}


def workloads() -> list:
    rows = []

    def add(grammar, generation, api, kind, group, repeats=None, detail=False):
        repeats = PASSES[generation] if repeats is None else repeats
        rows.append(Workload(grammar, generation, api, kind, group, repeats, detail))

    for grammar in ("calc", "calc-stratified", "json", "houblix"):
        for kind in ("large", "small"):
            add(grammar, "code", "monolithic", kind, "code")
            add(grammar, "table", "monolithic", kind, "table")
        for level in ("code-O0", "code-O1"):
            add(grammar, level, "monolithic", "large", "code-levels", detail=True)
        for api in ("loop", "loop-handle", "manual"):
            add(grammar, "table", api, "large", "incremental")
        add(grammar, "glr", "glr", "large", "glr")
    for grammar in ("calc-stratified", "json"):
        add(grammar, "code", "monolithic", "errors", "errors", repeats=200)
        add(grammar, "table", "monolithic", "errors", "errors", repeats=60)
        add(grammar, "table", "loop-handle", "errors", "errors", repeats=60)
        add(grammar, "glr", "glr", "errors", "errors", repeats=24)
    add("recovery", "table-legacy", "monolithic", "lines", "errors", repeats=60)
    add("recovery", "table-legacy", "loop", "lines", "errors", repeats=60)
    add("json-text", "code", "monolithic", "text", "end-to-end", repeats=8)
    add("json-text", "table", "monolithic", "text", "end-to-end", repeats=8)
    add("json-text", "table", "loop-handle", "text", "end-to-end", repeats=8)
    add("json-text", "glr", "glr", "text", "end-to-end", repeats=4)
    for kind, repeats in inputs.SYNTHETIC_REPEATS.items():
        add("synthetic", "glr", "direct", kind, "glr-synthetic", repeats=repeats)
    return rows


def label(workload: Workload, described: inputs.Input) -> str:
    """The name of a workload in a table: grammar, back-end and API where they vary, input."""
    if workload.grammar == "synthetic":
        return described.label
    parts = [f"`{workload.grammar}`"]
    generation = GENERATIONS[workload.generation].short
    api = APIS[workload.api][0]
    if workload.group == "incremental":
        parts.append(api)
    elif workload.group in ("errors", "end-to-end"):
        parts.append(f"{generation}, {api}" if api else generation)
    elif workload.group == "code-levels":
        parts.append(generation)
    parts.append(described.label)
    return " · ".join(parts)


# ------------------------------------------------------------------------------
# Building the executables.


def includes(build: Build, generation: Generation) -> list:
    flags = ["-I", "+unix"]
    for library in generation.libraries:
        flags += ["-I", str(build.library(library))]
    return flags


def prepare_parser(build: Build, grammar: Grammar, generation: Generation, directory: Path):
    """Generate the parser and compile everything that precedes parser.ml."""
    directory.mkdir(parents=True)
    if grammar.directory is None:
        inputs.write_synthetic_grammar(directory / "parser.mly")
    else:
        for path in sorted(grammar.directory.iterdir()):
            if path.is_file():
                shutil.copyfile(path, directory / path.name)
    shutil.copyfile(DRIVERS / "bench.ml", directory / "bench.ml")
    if grammar.check is not None:
        shutil.copyfile(grammar.check, directory / "check.ml")
    flags = includes(build, generation)
    run([*OCAMLOPT, "-c", *flags, "bench.ml", *grammar.modules], directory)
    ocamlc = shlex.join(["ocamlc", *flags])
    run(
        [build.menhir, *generation.flags, "--infer", "--ocamlc", ocamlc, "parser.mly"],
        directory,
    )
    run([*OCAMLOPT, "-c", *flags, "parser.mli"], directory)


def compile_parser(build: Build, generation: Generation, directory: Path) -> dict:
    """Compile parser.ml to native code, and measure the compiler."""
    completed = run([*OCAMLOPT, "-c", *includes(build, generation), "parser.ml"], directory)
    return {
        "compile_cpu_seconds": completed.cpu_seconds,
        "compile_wall_seconds": completed.wall_seconds,
        "ml_bytes": (directory / "parser.ml").stat().st_size,
        "mli_bytes": (directory / "parser.mli").stat().st_size,
        "object_bytes": (directory / "parser.o").stat().st_size,
    }


def link_parser(build: Build, grammar: Grammar, generation: Generation, directory: Path, apis):
    """Compile what follows parser.ml and link one executable per API."""
    flags = includes(build, generation)
    objects = ["bench.cmx"]
    objects += [Path(module).with_suffix(".cmx").name for module in grammar.modules
                if module.endswith(".ml")]
    objects.append("parser.cmx")
    if grammar.lexer:
        run(["ocamllex", "-q", "lexer.mll"], directory)
        run([*OCAMLOPT, "-c", *flags, "lexer.ml"], directory)
        objects.append("lexer.cmx")
    if grammar.check is not None:
        run([*OCAMLOPT, "-c", *flags, "check.ml"], directory)
        objects.append("check.cmx")
    archives = ["unix.cmxa"]
    archives += [str(build.library(library) / f"{library}.cmxa") for library in generation.libraries]
    for api in apis:
        target = directory / f"api-{api}"
        target.mkdir()
        sources = []
        if grammar.api:
            shutil.copyfile(DRIVERS / APIS[api][1], target / "api.ml")
            sources.append("api.ml")
        shutil.copyfile(grammar.driver, target / "main.ml")
        sources.append("main.ml")
        run(
            [*OCAMLOPT, "-I", "..", *flags, *archives,
             *[f"../{name}" for name in objects], *sources, "-o", "main.exe"],
            target,
        )


def identical(paths) -> bool:
    """Whether the files have the same contents."""
    return len({file_digest(path) for path in paths}) == 1


def measure(executable: Path, arguments, directory: Path) -> dict:
    completed = run([executable, *arguments], directory, check=False)
    if completed.returncode != 0:
        raise BenchmarkError(
            f"{executable} {' '.join(map(str, arguments))} exited with status "
            f"{completed.returncode}:\n{completed.stderr.decode(errors='replace')}"
        )
    sample = json.loads(completed.stdout)
    sample["process_cpu_seconds"] = completed.cpu_seconds
    sample["process_wall_seconds"] = completed.wall_seconds
    return sample


# ------------------------------------------------------------------------------
# The suite.


def suite(builds: dict, work: Path, runs: int, compile_runs: int, jobs: int,
          require_identical: bool, selected) -> list:
    """Build, verify and measure. Returns the list of workload records."""
    chosen = [workload for workload in workloads() if selected(workload.id)]
    if not chosen:
        return []
    parsers = sorted({workload.parser for workload in chosen})
    apis = {parser: sorted({w.api for w in chosen if w.parser == parser}) for parser in parsers}

    def directory(variant, parser):
        return work / variant / f"{parser[0]}--{parser[1]}"

    def for_all(action):
        """Run an untimed build step for every parser and build, in parallel."""
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = [
                pool.submit(action, builds[variant], GRAMMARS[parser[0]],
                            GENERATIONS[parser[1]], directory(variant, parser), parser)
                for parser in parsers for variant in builds
            ]
            for future in futures:
                future.result()

    log(f"runtime: generating {len(parsers)} parsers per build")
    for_all(lambda build, grammar, generation, where, _: prepare_parser(
        build, grammar, generation, where))

    records = []
    log("runtime: compiling the generated parsers")
    for parser in parsers:
        grammar, generation = GRAMMARS[parser[0]], GENERATIONS[parser[1]]
        samples = paired(
            lambda variant: compile_parser(builds[variant], generation, directory(variant, parser)),
            builds, compile_runs,
        )
        facts = {
            "grammar": grammar.name,
            "menhir_flags": [*generation.flags, "--infer"],
            "ocamlopt_flags": OCAMLOPT[1:],
        }
        if len(builds) == 2:
            facts["outputs_identical"] = identical(
                directory(variant, parser) / "parser.ml" for variant in builds
            ) and identical(directory(variant, parser) / "parser.mli" for variant in builds)
            if require_identical and not facts["outputs_identical"]:
                raise BenchmarkError(
                    f"parser:{parser[0]}:{parser[1]}: the builds generate different parsers")
        records.append({
            "id": f"parser:{parser[0]}:{parser[1]}",
            "suite": "runtime",
            "group": "artifacts",
            "label": f"`{grammar.name}` · {generation.label}",
            "detail": True,
            "parameters": facts,
            "samples": samples,
        })

    for_all(lambda build, grammar, generation, where, parser: link_parser(
        build, grammar, generation, where, apis[parser]))

    def executable(variant, workload):
        return directory(variant, workload.parser) / f"api-{workload.api}" / "main.exe"

    log("runtime: preparing the inputs")
    candidate = builds[list(builds)[-1]]
    described = {}
    for workload in chosen:
        key = (workload.grammar, workload.input)
        if key not in described:
            described[key] = inputs.make(
                candidate, GRAMMARS[workload.grammar], workload.input, work / "inputs", jobs)

    # The digest of the verified results of every (grammar, input) pair. It
    # must be the same whatever the back-end, the API and the build.
    digests = {}
    # The distinct executables that ran on every (grammar, input) pair.
    witnesses = {}
    for index, workload in enumerate(chosen, start=1):
        log(f"runtime: [{index}/{len(chosen)}] {workload.id}")
        key = (workload.grammar, workload.input)
        described_input = described[key]
        arguments = [*described_input.arguments, str(workload.repeats)]

        def sample(variant, workload=workload, arguments=arguments):
            program = executable(variant, workload)
            return measure(program, arguments, program.parent)

        samples = paired(sample, builds, runs)
        for variant, values in samples.items():
            witnesses.setdefault(key, set()).add(file_digest(executable(variant, workload)))
            for value in values:
                digest = (value.pop("digest"), value["tokens"], value["rejected"])
                if digests.setdefault(key, digest) != digest:
                    raise BenchmarkError(
                        f"{workload.id} ({variant}): the verified results differ from "
                        f"those of another back-end, API or build on the same input"
                    )
        records.append({
            "id": workload.id,
            "suite": "runtime",
            "group": workload.group,
            "label": label(workload, described_input)
            + (f", {digests[key][2]} rejected" if workload.input == "errors" else ""),
            "detail": workload.detail,
            "parameters": {
                "grammar": workload.grammar,
                "generation": workload.generation,
                "menhir_flags": [*GENERATIONS[workload.generation].flags, "--infer"],
                "api": workload.api,
                "input": workload.input,
                "input_description": described_input.description,
                "input_sha256": described_input.sha256,
                "passes": workload.repeats,
                "tokens_per_pass": digests[key][1],
                "rejected_per_pass": digests[key][2],
                "ocamlopt_flags": OCAMLOPT[1:],
                # When both builds produce the same executable, byte for byte,
                # any difference between their samples is measurement noise.
                **({"executables_identical": identical(
                    executable(variant, workload) for variant in builds)}
                   if len(builds) == 2 else {}),
            },
            "verification": {
                "method": GRAMMARS[workload.grammar].oracle,
                "digest": digests[key][0],
            },
            "samples": samples,
            "input_key": key,
        })
    # A grammar without an oracle is verified by the agreement of several
    # executables. If a single one ran on an input, nothing was compared.
    for record in records:
        key = record.pop("input_key", None)
        if key is not None and record["verification"]["method"] == AGREEMENT \
                and len(witnesses[key]) < 2:
            record["verification"]["method"] = UNVERIFIED
    return records
