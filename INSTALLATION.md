# Installation

## Requirements

You need OCaml (version 4.08 or later) and Dune (version 2.8.0 or later).
The current OCaml build and test toolchain uses OCaml 5.5.2 and Dune 3.25.0.

## Compilation and Installation

Compile and install as follows:

```
  make all     # or: dune build @install
  make install # or: dune install
```

The executable file `menhir` and the libraries `MenhirLib` and `MenhirSdk` are
installed by `dune`. `dune` usually figures out by itself where they should be
installed. If desired, a `--prefix` option can be passed to `dune`.

## Development dependencies

The OCaml regression suite also uses Fix, `ppx_sexp_conv`, and `sexplib`.
Install the test dependencies in an OCaml 5.5.2 switch with opam.

```sh
opam install dune.3.25.0 fix.20261126 ppx_sexp_conv.v0.17.1 sexplib.v0.17.0
```

## Rocq support

The Rocq backend requires Rocq 9.3.0 or later, Stdlib 9.2.0 or later, and
`coq-menhirlib` from the same revision as the generator. Install the tested
Rocq packages and build the fork's support library from the checkout.

```sh
opam install rocq-core.9.3.0 rocq-stdlib.9.2.0
make -C coq-menhirlib
make -C coq-menhirlib install
```
