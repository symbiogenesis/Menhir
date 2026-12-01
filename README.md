# Menhir — The High-Speed Fork

**A drop-in Menhir fork engineered for faster parse-table generation, leaner table and GLR runtimes, and rapid Rocq validation.**

Menhir is an LR(1) parser generator for OCaml. This fork delivers up to **1.87×**
faster OCaml parse-table generation, lower-allocation native table parsers, up to
**65×** faster GLR execution on short inputs, and **2.02×** faster Rocq safety
validation (tested with Rocq 9.3.0). See the [benchmark results](#performance)
below.

Menhir has a [home page](http://cambium.inria.fr/~fpottier/menhir/).

There is a
[mailing list](https://sympa.inria.fr/sympa/info/menhir)
for announcements of new releases and for discussion of problems,
bugs, feature requests, and so on. Only subscribers can post.

## Installation

Build this fork from source with `make all` and install it with `make install`.
For the Rocq backend, build and install `coq-menhirlib` from the same revision as
the generator. See [INSTALLATION.md](INSTALLATION.md) for details.

The upstream release is also available with `opam install menhir`.

Some instructions for developers can be found in [HOWTO.md](HOWTO.md).

## Main Authors and Contributors

Menhir was created in 2005 by **François Pottier**
and **Yann Régis-Gianas**.

In the beginning, Yann Régis-Gianas contributed the front-end (parsing `.mly`
files, joining multiple `.mly` files, expanding away `%inline` definitions,
expanding away parameterized nonterminal symbols, etc.) while François Pottier
contributed the middle-end (the LR(1) construction algorithms, the LR(1)
conflict explanation algorithm, etc.) and the first back-end (producing OCaml
code).

A second back-end (producing OCaml tables, and relying on the interpreter in
the `menhirLib` library) was implemented in 2008. An initial implementation by
Raja Boujbel and Guillaume Bau was completed and polished by François Pottier.
This project was generously funded by Jane Street Capital, LLC through the
"OCaml Summer Project" initiative.

A third back-end (producing Rocq tables, and relying on a verified validator
and a verified interpreter in the `coq-menhirlib` library) was implemented in
2011 by Jacques-Henri Jourdan.

The incremental API, the inspection API, the notion of *attribute*, and the
library `MenhirSdk` were contributed between 2014 and 2017 by Frédéric Bour.
[Merlin](https://github.com/ocaml/merlin), an emacs mode for OCaml,
contains an impressive incremental, syntax-error-tolerant OCaml parser,
which has been a driving force for Menhir's APIs.

The switch to the `dune` build system was made in 2019 with the help of
Nicolás Ojeda Bär.

The reachability algorithm behind `menhir --list-errors` was implemented in
2015 by François Pottier. A much faster algorithm was contributed in 2021 by
Frédéric Bour.

The new code back-end, which produces efficient and well-typed OCaml code, was
implemented throughout the year 2021 by Émile Trotignon and François Pottier.
It relies on a new intermediate language, StackLang.

The GLR back-end was implemented in the fall of 2025 by François Pottier.

Today, the principal maintainer of Menhir is François Pottier.

The intellectual property of Menhir (including the OCaml libraries
`menhirLib`, `menhirSdk`, `menhirCST`, `menhirGLR`) lies with Inria. The
intellectual property of the Rocq library `coq-menhirlib` lies with Inria and
CNRS.

## Performance

Measured in [GitHub Actions run 46593352736](https://github.com/symbiogenesis/Menhir/actions/runs/46593352736)
comparing baseline `8aba8cb5` against optimized build `bc537b16` (identical
source tree to `master`) on Ubuntu 24.04 (`x86_64`) with OCaml 5.5.2, Dune
3.25.0, Rocq 9.3.0, and Stdlib 9.2.0.

Every number is the median of 5 alternating paired runs per workload. Lower
time and memory are better; negative percentages and `>1×` speedups mean the
fork is faster.

### Generating OCaml parse tables (`menhir --table`)

Elapsed time to compile large grammars into compressed OCaml tables. Generated
`.ml` and `.mli` outputs matched byte for byte across both builds.

| Grammar | Baseline | Candidate | Change |
| --- | ---: | ---: | ---: |
| SystemVerilog | 3.796 s | 2.034 s | -46.4% (1.87×) |
| CCA C++ | 9.072 s | 5.766 s | -36.4% (1.57×) |
| OxCaml | 1.503 s | 1.307 s | -13.0% (1.15×) |

### Running OCaml table parsers (`menhirLib`)

Native CPU time and heap allocations for 30 parses of 150,000 values each.
Semantic results and input consumption were verified on every run.

| Workload | Baseline CPU | Candidate CPU | CPU change | Baseline alloc | Candidate alloc | Alloc change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Calc | 0.871 s | 0.825 s | -5.3% (1.06×) | 3.96 GiB | 3.62 GiB | -8.5% |
| JSON | 1.247 s | 1.182 s | -5.2% (1.06×) | 3.22 GiB | 2.88 GiB | -10.4% |

### Running GLR parsers (`menhirGLR`)

Per-parse CPU time and heap allocations. Semantic results and full input
consumption were verified on every run.

| Workload | Baseline CPU | Candidate CPU | CPU change | Baseline alloc | Candidate alloc | Alloc change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Deterministic (2 tokens) | 17.8 µs | 0.27 µs | -98.5% (65.2×) | 95.7 KiB | 1.25 KiB | -98.7% |
| Deterministic (100,001 tokens) | 12.08 ms | 11.88 ms | -1.6% (1.02×) | 42.0 MiB | 41.9 MiB | -0.2% |
| Ambiguous (100 operands) | 90.7 ms | 68.2 ms | -24.8% (1.33×) | 26.6 MiB | 26.6 MiB | 0.0% |
| Ambiguous (100 operands, 16-token padding) | 197.3 ms | 77.9 ms | -60.5% (2.53×) | 32.9 MiB | 32.9 MiB | 0.0% |

### Validating Rocq parsers (`coq-menhirlib`)

Rocq VM time (`Eval vm_compute`) for `safe_validator` on
[CompCert 3.18](https://github.com/AbsInt/CompCert/tree/v3.18), verified to
evaluate to `true`.

| Workload | Baseline | Candidate | Change |
| --- | ---: | ---: | ---: |
| CompCert 3.18 safety validator | 0.427 s | 0.211 s | -50.6% (2.02×) |

### Reproducing and testing

- **Benchmarks:** Run `.github/workflows/performance.yml` via GitHub Actions, or invoke the scripts under `benchmarks/ci/` locally.
- **Test suites:** Run `make test` for the OCaml regression suite (including 203 table compression cases) and `make -C demos/rocq-minicalc test` for the Rocq regression proofs.
