# Menhir

**A high-performance Menhir fork for fast parser generation and Rocq verification.**

Menhir is an LR(1) parser generator for OCaml. This fork speeds up building
large parsers, running extracted Rocq parsers, and kernel-checking their
safety and completeness proofs. The Rocq backend has been tested with
Rocq 9.3.0. See the
[benchmark results](#performance) below.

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

These measurements use matched builds and identical grammar inputs on WSL 2.
Each comparison isolates a specific optimization. Compare times within a row
because the workloads and benchmark sessions differ.

| Workload | Before | After | Measurement |
| --- | ---: | ---: | --- |
| HoldFast, check `parse_complete` | 142.4 billion | 15.9 billion | CPU instructions, opaque completeness proof |
| HoldFast, replay generated parser definitions and theorems | 89.2 billion | 41.0 billion | CPU instructions, opaque safety proof |
| CompCert 3.18, evaluate the safety validator | 2.93 s | 0.45 s | Median Rocq VM elapsed time, direct top-state check |
| CompCert 3.18, recursively check `Parser.vo` | 157.05 s | 50.86 s | `rocq check` CPU time, shared decoded lookaheads |
| CompCert 3.18, generated Gallina | 2,793,514 bytes | 2,017,007 bytes | Size of `Parser.v`, shared decoded lookaheads |
| SystemVerilog, generate OCaml tables | 5.30 s | 4.18 s | Median elapsed time, reuse of the action matrix |
| SystemVerilog, generate OCaml tables | 465 MiB | 416 MiB | Peak resident memory, reuse of the action matrix |
| CompCert 3.18, evaluate the completeness validator | 5.95 s | 1.92 s | Median Rocq VM elapsed time, production index |
| CompCert 3.18, recursively check `Parser.vo` | 173.58 s | 167.46 s | Elapsed time, production index |
| CompCert 3.18, recursively check `Parser.vo` | 1,537 MiB | 1,411 MiB | Peak resident memory, production index |
| MiniCalc, parse a 240,000-token expression 15 times | 0.914 s | 0.817 s | Median CPU time, extracted semantic-value casts |
| SystemVerilog, generate OCaml tables | 10.70 s | 7.94 s | Median elapsed time, sparse table generation |
| SystemVerilog, generate OCaml tables | 425 MiB | 242 MiB | Median peak resident memory, sparse table generation |
| CCA C++, generate OCaml tables | 561 MiB | 448 MiB | Median peak resident memory, sparse table generation |
| OxCaml, generate OCaml tables | 123 MiB | 92 MiB | Median peak resident memory, sparse table generation |

The Rocq measurements use Rocq 9.3.0. For the CompCert comparison, generate
`Parser.v` from the same `Parser.vy` with `menhir --rocq --strict --dump`, compile
it with `rocq c` against its corresponding `coq-menhirlib`, and run `rocq check`
on the generated `Parser` module. The LR automaton dump and the assumptions of
the four audited parser results matched across the comparison.
[CompCert 3.18](https://github.com/AbsInt/CompCert/tree/v3.18)

The production-index, sparse-table, and extracted-parser benchmarks use
`48584ba9` as the baseline. In the production-index run, CompCert parser
compilation took 28.69 s versus 25.96 s on the baseline. All six new Rocq
regression proofs closed without additional assumptions, including a check that
the validator rejects a corrupted item map.

The table measurements use `menhir --table`. The SystemVerilog and CCA C++
grammars are `test/static/good/sysver.mly` and `test/static/good/cca_cpp.mly`.
Generated OCaml source and interfaces matched byte for byte across eight
configurations, including classic table packing and error recovery. A
differential regression test covers 203 matrices and verifies that every
significant cell decodes correctly with both compressors.

Run `make test` for the OCaml regression suite and
`make -C demos/rocq-minicalc test` with the fork's generator and library for the
Rocq regression proofs.
