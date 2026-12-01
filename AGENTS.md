# Menhir repository instructions

## Build and test

- Follow `INSTALLATION.md` for compiler and dependency versions. This checkout uses OCaml 5.5.2 and Dune 3.25.0. Run commands from the intended opam switch and check `ocamlopt -version` and `dune --version` before comparing results.
- Use `dune build @install` to build Menhir and its OCaml libraries. Use `--profile release` for performance builds. Use `make test` to run `@test` and `@runtest` across the repository.
- Start with the tests nearest the change. `test/static` checks the generator and its diagnostics. `test/dynamic` and `demos` exercise generated parsers. Useful focused targets include `@test/dynamic/table-compression/runtest`, `@test/dynamic/semantics/test`, `@demos/calc-incremental/test`, and `@demos/calc-GLR/test`.
- `make test` passes on the unchanged base with the pinned toolchain, so treat a failing snapshot as a regression. Inspect the actual diff before changing fixtures, and only promote outputs when the change intentionally affects them.
- Keep test rules independent of the Dune version. Pass file names to the tested program literally and declare them in `(deps ...)`, because Dune 3.24 and newer expand `%{deps}` and `%{dep:...}` with a `./` prefix, which Menhir repeats in diagnostics and in the names of renamed symbols. Do not rely on `(diff ...)` accepting a missing expected file, because Dune 3.22 and newer report it as a difference.
- In `test/static/good`, `NAME.conflicts.exp` and `NAME_stripped.ml.log.exp` are optional. When one is absent, a fallback rule supplies an empty file, so the output must be empty. `dune promote` does not create these files. Copy the output from `_build/default/test/static/good` instead.
- `test/static/src/test.ml` generates `dune.auto` in `test/static/good`, `bad`, and `merge`. After changing it, or after adding, renaming, or removing a grammar, run `dune build @test/static/depend --auto-promote` and commit the result.
- On Windows, use WSL if the OCaml and Rocq tools are installed there. Keep build copies on the Linux filesystem. Check `df -h /tmp /var/tmp` before running multiple builds. A WSL `/tmp` backed by tmpfs can fill while the Linux disk still has plenty of space.

## Code and correctness

- `front/` and `middle/` implement grammar preprocessing and automaton construction. `src/` contains the backends. `base/RowDisplacementEncode.ml` packs sparse tables. `lib/Engine.ml` drives deterministic table parsers, and `GLR/` handles generalized parsing.
- For table packing changes, check decoding as well as the emitted parser and interface. Include cases with sparse and empty rows, negative displacement, and cells spanning machine-word boundaries when relevant.
- For runtime changes, exercise the normal generated entry points. Include error recovery, source positions, input consumption, and incremental checkpoints when they use the changed code. For GLR, cover both deterministic execution and transitions into and out of ambiguity.
- The Rocq backend is in `src/RocqBackend.ml`. Its interpreter and validators are in `coq-menhirlib/src/`. Build `coq-menhirlib` and regenerate the parsers from the same checkout. Use the same Rocq installation and Stdlib for every `.vo` in a check, and keep `ROCQPATH` pointed at the matching library.
- Run `make -C demos/rocq-minicalc test` with that library for Rocq changes. For validator changes, check the relevant proof with `rocq check` and compare `Print Assumptions` against the baseline when claiming that proof assumptions are preserved.

## Benchmarks

- The performance suite is `benchmarks/ci/run.py`; [benchmarks/README.md](benchmarks/README.md) describes its workloads, options and checks. It measures the generator, the generated parsers (code, table, incremental and GLR, including error paths and an end-to-end workload), and the Rocq back-end. `python3 benchmarks/ci/run.py --baseline DIR --candidate DIR` compares two release builds, and `--candidate DIR` alone reports absolute figures for one build. `--only REGEX` restricts a run to the workloads under investigation.
- Focused benchmarks may run locally when investigating or validating a specific change.
- Run comprehensive before-and-after comparisons through the [Performance GitHub Actions workflow](.github/workflows/performance.yml), which runs the same suite. Use the baseline revision as the control and the workflow revision as the candidate.
- The default baseline is the upstream fork point, which the workflow defines in `DEFAULT_BASELINE`. Push a `benchmarks/` branch to compare its head with that baseline, or dispatch the workflow from GitHub Actions, optionally with another baseline ref. The run summary records the revisions, toolchain, workload medians, and the spread of the samples; the raw samples are uploaded as an artifact.
- The performance figures in `README.md` are rendered from `benchmarks/results/latest.json` by `benchmarks/ci/readme.py`. Do not edit them by hand: pass `--json benchmarks/results/latest.json --markdown benchmarks/results/latest.md --readme README.md` to `run.py`, and commit the three files together. `python3 benchmarks/ci/readme.py --check` verifies that they agree.
- For either kind of benchmark, use the same compiler, build profile, inputs, and flags for both revisions. Build separately, alternate the measurement order over several pairs, and report medians with the workload, the metric, and the range of the samples. A change whose pairs do not all agree on its direction is noise. Keep timing separate from compilation and other busy jobs where practical.
- Verify the result of each measured workload. Compare generated files from a common output path when checking byte identity. For parser runs, check semantic results and input consumption. For Rocq validators, confirm that the computed result is `true`.
