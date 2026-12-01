#!/usr/bin/env python3
"""Check that the runtime suite's verification rejects wrong results.

A benchmark that verifies its results is only as good as its verification.
This script builds a few benchmark executables with one build of Menhir, then
tampers with a grammar, a lexer or an input in ways that a correct check must
notice, and expects every tampered run to fail with the exit status that the
drivers reserve for a failed verification.

  python3 benchmarks/ci/selftest.py --candidate BUILD
"""

import argparse
from dataclasses import replace
from pathlib import Path
import shutil
import sys
import tempfile

from harness import CANDIDATE, BenchmarkError, Build, run
import inputs
import runtime

VERIFICATION_FAILED = 3


def build(candidate: Build, grammar, generation: str, api: str, where: Path, patch=None) -> Path:
    """Build one benchmark executable, after applying `patch` to a copy of the grammar's files."""
    if patch is not None:
        sources = where.with_name(where.name + "-sources")
        shutil.copytree(grammar.directory, sources)
        name, old, new = patch
        text = (sources / name).read_text(encoding="utf-8")
        if old not in text:
            raise BenchmarkError(f"selftest: {name} does not contain {old!r}")
        (sources / name).write_text(text.replace(old, new), encoding="utf-8")
        grammar = replace(grammar, directory=sources)
    generation = runtime.GENERATIONS[generation]
    runtime.prepare_parser(candidate, grammar, generation, where)
    runtime.compile_parser(candidate, generation, where)
    runtime.link_parser(candidate, grammar, generation, where, [api])
    return where / f"api-{api}" / "main.exe"


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--candidate", type=Path, required=True, metavar="DIR",
                        help="a build of Menhir")
    args = parser.parse_args()
    candidate = Build(CANDIDATE, args.candidate)
    failures = 0

    def expect(what: str, status: int, executable: Path, *arguments) -> None:
        nonlocal failures
        completed = run([executable, *arguments, "1"], executable.parent, check=False)
        verdict = "ok" if completed.returncode == status else "FAILED"
        failures += completed.returncode != status
        message = completed.stderr.decode(errors="replace").strip().splitlines()
        print(f"{verdict}: {what}: exit status {completed.returncode}"
              + (f" ({message[0]})" if message else ""))

    with tempfile.TemporaryDirectory(prefix="menhir-selftest-") as directory:
        work = Path(directory)
        calc = runtime.GRAMMARS["calc"]
        text = runtime.GRAMMARS["json-text"]
        recovery = runtime.GRAMMARS["recovery"]
        sentence = Path(inputs.make(candidate, calc, "large", work / "inputs", 2).arguments[0])
        document, expectations = map(
            Path, inputs.make(candidate, text, "text", work / "inputs", 2).arguments)
        lines = Path(inputs.make(candidate, recovery, "lines", work / "inputs", 2).arguments[0])

        program = build(candidate, calc, "code", "monolithic", work / "calc")
        expect("calc: untouched input is accepted", 0, program, sentence)
        tokens = sentence.read_text().split()
        truncated = work / "truncated.tokens"
        truncated.write_text(" ".join(tokens[:-1]) + "\n")
        expect("calc: input without its last token", VERIFICATION_FAILED, program, truncated)
        trailing = work / "trailing.tokens"
        trailing.write_text(" ".join([*tokens, "INT"]) + "\n")
        expect("calc: input with a token after its end", VERIFICATION_FAILED, program, trailing)
        program = build(candidate, calc, "table", "loop-handle", work / "calc-action",
                        ("parser.mly", "{ $1 * $3 }", "{ $1 + $3 }"))
        expect("calc: wrong semantic action", VERIFICATION_FAILED, program, sentence)

        program = build(candidate, text, "code", "monolithic", work / "text")
        expect("json-text: untouched input is accepted", 0, program, document, expectations)
        wrong = work / "wrong.expected"
        wrong.write_text(expectations.read_text().replace("tokens ", "tokens 1"))
        expect("json-text: wrong number of tokens", VERIFICATION_FAILED, program, document, wrong)
        program = build(candidate, text, "code", "monolithic", work / "text-lines",
                        ("lexer.mll", "Lexing.new_line lexbuf; token lexbuf", "token lexbuf"))
        expect("json-text: lexer that loses line numbers", VERIFICATION_FAILED,
               program, document, expectations)
        program = build(candidate, text, "table", "monolithic", work / "text-location",
                        ("parser.mly", "location = $loc }", "location = ($startpos, $startpos) }"))
        expect("json-text: semantic action that stores a wrong location", VERIFICATION_FAILED,
               program, document, expectations)

        program = build(candidate, recovery, "table-legacy", "monolithic", work / "recovery")
        expect("recovery: untouched input is accepted", 0, program, lines)
        unsuitable = work / "unsuitable.tokens"
        unsuitable.write_text("INT PLUS EOL " + lines.read_text())
        expect("recovery: error at the end of a line, which the oracle does not model",
               VERIFICATION_FAILED, program, unsuitable)

    if failures:
        sys.exit(f"{failures} self-test(s) failed")
    print("all self-tests passed")


if __name__ == "__main__":
    try:
        main()
    except BenchmarkError as error:
        sys.exit(f"error: {error}")
