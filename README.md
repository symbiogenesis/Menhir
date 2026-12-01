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

These measurements use the dependency-updated fork at `fa0cc716` on ARM64
WSL 2. The OCaml builds use OCaml 5.5.2 and Dune 3.25.0. Proof checking uses
Rocq 9.3.0 and Stdlib 9.2.0. Each comparison uses the same inputs and flags.
Elapsed times vary with host load.

| Workload | Revisions | Before | After | Measurement |
| --- | --- | ---: | ---: | --- |
| HoldFast, check the generated `parse_complete` constant | `2e06cd15` → `fa0cc716` | 143.7 billion | 3.5 million | CPU instructions in the constant check |
| HoldFast, check the generated parser module | `c1337e78` → `fa0cc716` | 89.2 billion | 41.8 billion | CPU instructions in `rocq check -norec` |
| CompCert 3.18, evaluate the safety validator | `f5f9001e` → `e9a4f838` | 1.965 s | 0.402 s | Median Rocq VM elapsed time |
| CompCert 3.18, recursively check `Parser.vo` | `e9a4f838` → `48584ba9` | 58.81 s | 50.24 s | CPU time, shared decoded lookaheads |
| CompCert 3.18, generated Gallina | `e9a4f838` → `fa0cc716` | 2,793,514 bytes | 2,017,007 bytes | Size of `Parser.v` |
| CompCert 3.18, evaluate the completeness validator | `48584ba9` → `fa0cc716` | 2.355 s | 1.392 s | Median Rocq VM elapsed time |
| CompCert 3.18, recursively check `Parser.vo` | `48584ba9` → `fa0cc716` | 50.24 s / 43.74 s | 86.52 s / 38.12 s | CPU time in two paired runs |
| CompCert 3.18, recursively check `Parser.vo` | `48584ba9` → `fa0cc716` | 1,537 MiB | 1,419 MiB | Median peak resident memory |
| MiniCalc, parse a 240,000-token expression 15 times | `48584ba9` → `fa0cc716` | 0.271 s | 0.243 s | Median native CPU time after Rocq extraction |
| SystemVerilog, generate OCaml tables | `e9a4f838` → `48584ba9` | 7.33 s | 6.33 s | Median elapsed time, reuse of the action matrix |
| SystemVerilog, generate OCaml tables | `e9a4f838` → `48584ba9` | 465 MiB | 416 MiB | Median peak resident memory |
| SystemVerilog, generate OCaml tables | `48584ba9` → `fa0cc716` | 6.33 s | 5.98 s | Median elapsed time, sparse table generation |
| SystemVerilog, generate OCaml tables | `48584ba9` → `fa0cc716` | 416 MiB | 241 MiB | Median peak resident memory |
| CCA C++, generate OCaml tables | `48584ba9` → `fa0cc716` | 548 MiB | 426 MiB | Median peak resident memory |
| OxCaml, generate OCaml tables | `48584ba9` → `fa0cc716` | 113 MiB | 91 MiB | Median peak resident memory |

The current HoldFast parser was regenerated from the frozen grammar used
by both baselines with `menhir --rocq --strict`. `rocq check -profile FILE -norec MODULE`
records the instruction counts for the generated module. The nine audited
results close without assumptions.

The CompCert comparison generates `Parser.v` from `Parser.vy` with
`menhir --rocq --strict --dump`. Each parser uses its matching
`coq-menhirlib` for `rocq c` and `rocq check`. The VM rows are medians of five
alternating runs per variant. The lookahead comparison uses one full recursive
check per revision. The two full-check pairs for `48584ba9` and `fa0cc716` ran
in opposite orders. CPU time moved in opposite directions, and peak memory
fell in both pairs. Across three compilation pairs, median elapsed time was
19.38 s on `48584ba9` and 11.25 s on `fa0cc716`. Median compilation peak memory rose
from 991 MiB to 1,042 MiB. The automaton dumps and the assumptions of the
four audited parser results matched.
[CompCert 3.18](https://github.com/AbsInt/CompCert/tree/v3.18)

The MiniCalc row uses seven alternating native runs per variant. Each run
checked the result and the remaining input buffer.

The table tests use `menhir --table` on `sysver.mly`, `cca_cpp.mly`, and
`oxcaml.mly` from `test/static/good`. The controls restore the table
implementation at the listed revision within the `fa0cc716` build. Three
runs per implementation rotate or alternate the order. On SystemVerilog,
the median time for Menhir's “Producing tables and abstract syntax” phase
was 5.93 s with dense tables, 5.14 s with action matrix reuse, and 4.69 s
with sparse tables. Generated OCaml source, interfaces, and table reports
matched byte for byte across eight configurations, including classic
packing and error recovery.

Run `make test` for the OCaml regression suite, which includes 203 table
compression cases, and `make -C demos/rocq-minicalc test` with the matching
generator and library for the Rocq regression proofs.
