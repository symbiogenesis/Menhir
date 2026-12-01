# Menhir performance: detailed results

- **Origin:** Local run on a developer machine that was shared with other compilation and test jobs at the time, so the timings are noisy; see the load average and the noise figures below.
- **Date:** 2026-12-01 20:35 UTC
- **Baseline:** `37749ba2` (Use OCaml 5.5.2 in [make versions].)
- **Candidate:** `c29e46f1` (ci: add performance benchmark workflow and runner scripts)
- **Machine and toolchain:** Intel(R) Core(TM) Ultra 7 268V (8 logical CPUs), Ubuntu 24.04.5 LTS under WSL2; OCaml 5.5.2, Dune 3.25.0, Rocq 9.3.0 with Stdlib 9.2.0
- **Load average (1 min) when the suite started and ended:** 9.99 and 7.27
- **Samples:** 7 per build and workload (3 for the compilation of generated parsers and of `Parser.v`)

## Summary

How each area changed from the baseline to the candidate. The sections below show every workload.

| Area | Workloads | Typical change in time | Best to worst workload | Faster / within noise / slower / same executable | Typical change in memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generating parsers | 10 | 1.12× faster | 3.1× faster to 1.07× slower | 5 / 5 / 0 / 0 | peak memory: -4.9% (-53.6% to +11.2%) |
| Running parsers: code back-end | 8 | same executables | – | 0 / 0 / 0 / 8 | allocation: 0.0% |
| Running parsers: table back-end, monolithic API | 8 | 1.35× faster | 1.46× faster to 1.08× faster | 5 / 3 / 0 / 0 | allocation: -38.6% (-42.7% to -34.0%) |
| Running parsers: table back-end, incremental API | 12 | 1.17× faster | 1.43× faster to 1.19× slower | 2 / 10 / 0 / 0 | allocation: -36.4% (-42.7% to 0.0%) |
| Running parsers: GLR back-end, deterministic grammars | 4 | 1.08× faster | 1.13× faster to 1.04× faster | 0 / 4 / 0 / 0 | allocation: -21.5% (-21.7% to -20.0%) |
| Running parsers: GLR back-end, synthetic workloads | 5 | 1.58× faster | 112× faster to 1.05× faster | 4 / 1 / 0 / 0 | allocation: -27.9% (-98.9% to -22.1%) |
| Syntax errors: detection and recovery | 10 | 1.27× faster | 1.47× faster to no change | 4 / 4 / 0 / 2 | allocation: -38.7% (-41.1% to 0.0%) |
| End to end: ocamllex lexer and source locations | 4 | 1.04× faster | 1.15× faster to 1.12× slower | 1 / 2 / 0 / 1 | allocation: -22.2% (-28.1% to 0.0%) |
| Rocq back-end: CompCert's C parser | 4 | 1.46× faster | 35× faster to 1.02× faster | 2 / 2 / 0 / 0 | – |

| Largest gains | Before | After |  |
| --- | ---: | ---: | ---: |
| GLR back-end · per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 24,196 ns/token | 211 ns/token | **112× faster** |
| Rocq back-end · `safe_validator`: safety validator, `vm_compute` | 5.416 s | 148.0 ms | **35× faster** |
| `menhir` · `sysver.mly` · `--table` | 11.67 s | 3.591 s | **3.1× faster** |
| GLR back-end · ambiguous: 100 operands, 16 padding tokens per operator | 216,627 ns/token | 75,355 ns/token | **2.9× faster** |
| `menhir` · `cca_cpp.mly` · `--table` | 25.38 s | 12.75 s | **1.99× faster** |
| Rocq back-end · `rocq c Parser.v`: checking the generated parser, proofs included | 50.35 s | 35.82 s | **1.54× faster** |

Confirmed regressions:

- `menhir` · `cca_fortran.mly` · `--GLR`: 11% more peak memory

- Generated files, compared byte for byte: the builds differ in 1 of the 11 generator workloads (`menhir --rocq`: generating `Parser.v`).
- Generated files, compared byte for byte: the builds agree in all 25 parsers that the runtime workloads are built from.

## How to read this report

- Both builds are measured with the same compiler, inputs and flags. The samples of a workload are taken in pairs, one build right after the other, and the order alternates from pair to pair.
- A cell `a → b` shows the median of the baseline's samples, then the median of the candidate's.
- A change is the median of the per-pair ratios of candidate to baseline, followed in parentheses by the smallest and the largest of these ratios. A change in time is written as a speed factor: `2.0× faster` means half the time. Any other change is a percentage: negative means that the candidate uses less.
- **≈** marks a change whose pairs do not all agree on its direction, or that rests on fewer than 3 pairs. Such a change is within noise. Conversely, two identical builds would escape this mark by chance with probability 2/2^7 = 1.6% per row if the samples were independent, so a small unmarked change is weak evidence on its own.
- `same executable` means that both builds produced one and the same executable, byte for byte, so nothing can have changed. These workloads serve as controls.
- In the summary, the typical change of an area is that of its median workload, where a control counts as no change.
- Parser time is CPU time (user + system) spent in the timed parses, divided by the number of tokens consumed. Allocation is deterministic and carries no range when all pairs agree.
- Every timed parse is verified: its semantic value is compared with a reference that was itself checked, and the amount of input consumed is checked. A failed verification aborts the suite.

## Generating parsers

Time and memory of one run of `menhir` on a grammar of `test/static/good`. Both builds write to the same path, and the generated `.ml` and `.mli` files are compared byte for byte. For the code back-end, the semantic actions are first replaced with unit actions (`--only-preprocess-uu`) and the reply of OCaml's type inference is prepared beforehand, so the timed command is `menhir --infer-read-reply`.

| Workload | CPU time: baseline → candidate | Change | Peak memory: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: |
| `sysver.mly` · `--table` | 11.67 s → 3.591 s | 3.1× faster (2.9× to 3.4×) | 462.3 MiB → 214.7 MiB | -53.6% (-53.6% to -53.5%) | yes |
| `cca_cpp.mly` · `--table` | 25.38 s → 12.75 s | 1.99× faster (1.86× to 3.2×) | 580.0 MiB → 379.3 MiB | -34.6% (-34.6% to -34.5%) | yes |
| `oxcaml.mly` · `--table` | 2.860 s → 1.999 s | 1.39× faster (1.33× to 1.64×) | 85.9 MiB → 62.4 MiB | -27.5% (-27.6% to -27.4%) | yes |
| `ocaml.mly` · `--table` | 776.5 ms → 509.3 ms | 1.62× faster (1.27× to 1.66×) | 37.5 MiB → 28.7 MiB | -23.4% (-23.7% to -23.1%) | yes |
| `oxcaml.mly` · code back-end | 19.03 s → 20.85 s | ≈ 1.06× slower (1.28× slower to 1.10× faster) | 333.2 MiB → 317.3 MiB | -4.8% (-4.8% to -4.7%) | yes |
| `ocaml.mly` · code back-end | 3.925 s → 4.093 s | ≈ 1.07× slower (1.41× slower to 1.10× faster) | 98.5 MiB → 93.6 MiB | -5.1% (-5.3% to -4.5%) | yes |
| `cca_fortran.mly` · code back-end | 4.552 s → 4.831 s | ≈ 1.01× faster (1.08× slower to 1.24× faster) | 157.0 MiB → 152.3 MiB | -3.0% (-3.2% to -2.8%) | yes |
| `cca_fortran.mly` · `--GLR` | 3.567 s → 3.376 s | ≈ 1.03× slower (1.44× slower to 1.43× faster) | 144.9 MiB → 161.1 MiB | +11.2% (+11.1% to +11.4%) | yes |
| `ocaml.mly` · `--GLR` | 624.9 ms → 487.6 ms | 1.24× faster (1.05× to 1.64×) | 45.3 MiB → 45.7 MiB | +0.8% (+0.4% to +1.0%) | yes |
| `cryptolineParser.mly` · `--GLR` | 355.8 ms → 320.2 ms | ≈ 1.03× faster (1.29× slower to 1.54× faster) | 28.8 MiB → 29.6 MiB | +3.0% (+2.1% to +3.1%) | yes |

## Running parsers: code back-end

The code back-end is Menhir's default. Tokens come from an array in memory, so the figures are those of the parser and of its semantic actions.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 21.3 → 19.6 | same executable | 16.8 → 16.8 | 0.0% |
| `calc` · 100 sentences of 1k tokens | 22.4 → 29.4 | same executable | 17.0 → 17.0 | 0.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 23.8 → 26.4 | same executable | 16.3 → 16.3 | 0.0% |
| `calc-stratified` · 100 sentences of 1k tokens | 38.1 → 40.5 | same executable | 16.5 → 16.5 | 0.0% |
| `json` · 1 sentence of 100k tokens | 72.1 → 58.7 | same executable | 33.0 → 33.0 | 0.0% |
| `json` · 100 sentences of 1k tokens | 18.0 → 19.6 | same executable | 33.3 → 33.3 | 0.0% |
| `houblix` · 1 sentence of 100k tokens | 319 → 301 | same executable | 91.4 → 91.4 | 0.0% |
| `houblix` · 100 sentences of 1k tokens | 68.9 → 95.1 | same executable | 92.9 → 92.9 | 0.0% |

## Running parsers: table back-end, monolithic API

`menhir --table`, linked with `menhirLib`, called through `Parser.main`.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 103 → 77.7 | ≈ 1.36× faster (1.07× slower to 1.60× faster) | 350 → 201 | -42.7% |
| `calc` · 100 sentences of 1k tokens | 117 → 91.8 | 1.37× faster (1.19× to 1.52×) | 351 → 201 | -42.6% |
| `calc-stratified` · 1 sentence of 100k tokens | 145 → 106 | 1.42× faster (1.13× to 1.90×) | 434 → 266 | -38.8% |
| `calc-stratified` · 100 sentences of 1k tokens | 153 → 113 | 1.33× faster (1.15× to 1.52×) | 435 → 267 | -38.6% |
| `json` · 1 sentence of 100k tokens | 207 → 143 | ≈ 1.23× faster (1.04× slower to 1.60× faster) | 414 → 254 | -38.6% |
| `json` · 100 sentences of 1k tokens | 129 → 87.6 | 1.46× faster (1.17× to 1.93×) | 416 → 256 | -38.5% |
| `houblix` · 1 sentence of 100k tokens | 480 → 408 | ≈ 1.08× faster (1.10× slower to 1.46× faster) | 497 → 327 | -34.2% |
| `houblix` · 100 sentences of 1k tokens | 171 → 135 | 1.18× faster (1.13× to 1.27×) | 495 → 327 | -34.0% |

## Running parsers: table back-end, incremental API

The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | 123 → 116 | ≈ 1.19× faster (1.14× slower to 1.63× faster) | 350 → 201 | -42.7% |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | 144 → 100 | 1.38× faster (1.20× to 2.0×) | 350 → 201 | -42.7% |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 148 → 159 | ≈ 1.03× faster (1.45× slower to 1.41× faster) | 350 → 350 | 0.0% |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | 180 → 120 | 1.43× faster (1.08× to 1.81×) | 434 → 266 | -38.8% |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | 138 → 113 | ≈ 1.34× faster (1.06× slower to 1.45× faster) | 434 → 266 | -38.8% |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 134 → 135 | ≈ 1.02× faster (1.05× slower to 1.15× faster) | 434 → 434 | 0.0% |
| `json` · `loop` · 1 sentence of 100k tokens | 207 → 155 | ≈ 1.19× faster (1.29× slower to 2.3× faster) | 414 → 254 | -38.6% |
| `json` · `loop_handle` · 1 sentence of 100k tokens | 144 → 112 | ≈ 1.21× faster (1.70× slower to 1.40× faster) | 414 → 254 | -38.6% |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 261 → 258 | ≈ 1.19× slower (1.24× slower to 1.19× faster) | 414 → 414 | 0.0% |
| `houblix` · `loop` · 1 sentence of 100k tokens | 326 → 307 | ≈ 1.06× faster (1.07× slower to 1.22× faster) | 497 → 327 | -34.2% |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | 391 → 417 | ≈ 1.15× faster (1.17× slower to 1.46× faster) | 497 → 327 | -34.2% |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 351 → 316 | ≈ 1.01× slower (1.34× slower to 1.29× faster) | 497 → 497 | 0.0% |

## Running parsers: GLR back-end, deterministic grammars

`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. Menhir reports no conflict in these grammars once their precedence declarations are applied, so the GLR parser has a single stack throughout.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 233 → 209 | ≈ 1.13× faster (1.15× slower to 1.30× faster) | 420 → 329 | -21.7% |
| `calc-stratified` · 1 sentence of 100k tokens | 243 → 250 | ≈ 1.06× faster (1.09× slower to 1.81× faster) | 585 → 458 | -21.7% |
| `json` · 1 sentence of 100k tokens | 599 → 528 | ≈ 1.09× faster (1.17× slower to 1.17× faster) | 561 → 441 | -21.3% |
| `houblix` · 1 sentence of 100k tokens | 963 → 875 | ≈ 1.04× faster (1.67× slower to 1.17× faster) | 649 → 519 | -20.0% |

## Running parsers: GLR back-end, synthetic workloads

A grammar written for the purpose: a deterministic list, an ambiguous expression whose value is the number of its parse trees, and a mix of both. Its automaton is inflated by 2,000 unused alternatives; the first workload parses a 2-token input 20,000 times per pass and so measures the cost of starting a parse.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 24,196 → 211 | 112× faster (83× to 174×) | 49,108 → 535 | -98.9% |
| deterministic: 100,001 tokens | 251 → 270 | ≈ 1.05× faster (1.18× slower to 1.34× faster) | 441 → 343 | -22.1% |
| ambiguous: 100 operands, every bracketing valid | 926,551 → 578,852 | 1.58× faster (1.13× to 1.82×) | 138,127 → 104,154 | -24.6% |
| ambiguous: 100 operands, 16 padding tokens per operator | 216,627 → 75,355 | 2.9× faster (2.4× to 3.5×) | 19,066 → 12,954 | -32.1% |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | 442 → 379 | 1.16× faster (1.01× to 1.27×) | 895 → 645 | -27.9% |

## Syntax errors: detection and recovery

Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the expected token (and, through the incremental API, report its positions). Recovery: a grammar with an `error` production under `--strategy legacy`; the parser must skip each damaged line and still compute the right result.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | 37.8 → 47.6 | same executable | 16.7 → 16.7 | 0.0% |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | 229 → 189 | ≈ 1.28× faster (1.04× slower to 1.58× faster) | 436 → 267 | -38.8% |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | 220 → 165 | ≈ 1.26× faster (1.06× slower to 1.67× faster) | 434 → 266 | -38.6% |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | 423 → 363 | ≈ 1.04× faster (1.10× slower to 1.79× faster) | 557 → 428 | -23.1% |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | 33.0 → 32.6 | same executable | 32.6 → 32.6 | 0.0% |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | 208 → 144 | 1.39× faster (1.26× to 1.70×) | 418 → 251 | -40.0% |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | 205 → 116 | 1.47× faster (1.22× to 2.4×) | 406 → 248 | -38.8% |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | 326 → 341 | ≈ 1.08× faster (1.11× slower to 1.27× faster) | 518 → 402 | -22.3% |
| `recovery` · table · 4,000 lines, 773 with a syntax error | 217 → 151 | 1.47× faster (1.01× to 2.2×) | 487 → 287 | -41.1% |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | 263 → 179 | 1.47× faster (1.22× to 2.1×) | 487 → 287 | -41.1% |

## End to end: ocamllex lexer and source locations

JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic action stores `$loc`. The lexer's time is included; it is the same code for both builds.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | 590 → 672 | same executable | 194 → 194 | 0.0% |
| `json-text` · table · JSON text, 1.8 MB | 842 → 706 | ≈ 1.08× faster (1.28× slower to 1.37× faster) | 559 → 402 | -28.1% |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | 882 → 755 | 1.15× faster (1.05× to 1.64×) | 559 → 402 | -28.1% |
| `json-text` · GLR · JSON text, 1.8 MB | 1,178 → 1,323 | ≈ 1.12× slower (1.35× slower to 1.06× faster) | 679 → 568 | -16.3% |

## Rocq back-end: CompCert's C parser

`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each validator is also timed alone with `Time Eval vm_compute` and must return `true`.

| Workload | CPU time: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | 150.6 ms → 144.2 ms | ≈ 1.02× faster (1.24× slower to 1.18× faster) | **no** |
| `rocq c Parser.v`: checking the generated parser, proofs included | 50.35 s → 35.82 s | 1.54× faster (1.41× to 1.91×) | – |
| `safe_validator`: safety validator, `vm_compute` | 5.416 s → 148.0 ms | 35× faster (24× to 42×) | – |
| `complete_validator`: completeness validator, `vm_compute` | 12.17 s → 8.658 s | ≈ 1.38× faster (1.02× slower to 1.64× faster) | – |

## Running parsers: code back-end at lower optimization levels

The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | 26.1 → 28.0 | same executable | 46.1 → 46.1 | 0.0% |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | 23.2 → 24.2 | same executable | 16.8 → 16.8 | 0.0% |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | 26.4 → 27.6 | same executable | 69.5 → 69.5 | 0.0% |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | 22.0 → 22.1 | same executable | 16.3 → 16.3 | 0.0% |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | 91.7 → 78.7 | same executable | 73.3 → 73.3 | 0.0% |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | 84.3 → 92.0 | same executable | 33.0 → 33.0 | 0.0% |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | 204 → 196 | same executable | 163 → 163 | 0.0% |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | 159 → 156 | same executable | 91.4 → 91.4 | 0.0% |

## Size and compilation time of the generated parsers

The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the CPU time of that compilation.

| Workload | `ocamlopt -c` CPU time: baseline → candidate | Change | Size of `parser.ml`: baseline → candidate | Change | Size of `parser.o`: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code back-end | 73.1 ms → 71.4 ms | ≈ 1.02× faster (1.10× slower to 2.1× faster) | 14.6 KiB → 14.6 KiB | 0.0% | 23.2 KiB → 23.2 KiB | 0.0% | yes |
| `calc` · code back-end, -O 0 | 80.3 ms → 70.1 ms | ≈ 1.17× faster (1.02× slower to 1.23× faster) | 15.2 KiB → 15.2 KiB | 0.0% | 22.4 KiB → 22.4 KiB | 0.0% | yes |
| `calc` · code back-end, -O 1 | 83.0 ms → 85.6 ms | 1.10× slower (1.00× to 1.18×) | 14.6 KiB → 14.6 KiB | 0.0% | 23.2 KiB → 23.2 KiB | 0.0% | yes |
| `calc` · GLR back-end | 100.1 ms → 94.2 ms | ≈ 1.28× faster (1.47× slower to 1.56× faster) | 12.0 KiB → 12.0 KiB | 0.0% | 23.7 KiB → 23.6 KiB | -0.2% | yes |
| `calc` · table back-end | 92.1 ms → 110.7 ms | ≈ 1.05× slower (2.8× slower to 1.12× faster) | 14.4 KiB → 14.4 KiB | 0.0% | 18.5 KiB → 18.5 KiB | -0.2% | yes |
| `calc-stratified` · code back-end | 74.5 ms → 71.6 ms | 1.05× faster (1.04× to 1.14×) | 17.0 KiB → 17.0 KiB | 0.0% | 27.0 KiB → 27.0 KiB | 0.0% | yes |
| `calc-stratified` · code back-end, -O 0 | 66.4 ms → 85.2 ms | ≈ 1.21× slower (1.41× slower to 1.43× faster) | 18.4 KiB → 18.4 KiB | 0.0% | 26.6 KiB → 26.6 KiB | 0.0% | yes |
| `calc-stratified` · code back-end, -O 1 | 86.3 ms → 75.0 ms | ≈ 1.20× faster (1.10× slower to 1.24× faster) | 17.0 KiB → 17.0 KiB | 0.0% | 27.0 KiB → 27.0 KiB | 0.0% | yes |
| `calc-stratified` · GLR back-end | 82.0 ms → 83.4 ms | ≈ 1.10× slower (1.15× slower to 1.39× faster) | 13.6 KiB → 13.6 KiB | 0.0% | 25.6 KiB → 25.6 KiB | -0.2% | yes |
| `calc-stratified` · table back-end | 77.2 ms → 64.2 ms | ≈ 1.41× faster (1.37× slower to 1.43× faster) | 17.2 KiB → 17.2 KiB | 0.0% | 19.5 KiB → 19.5 KiB | -0.2% | yes |
| `houblix` · code back-end | 1.198 s → 1.310 s | ≈ 1.09× slower (1.25× slower to 1.17× faster) | 413.7 KiB → 413.7 KiB | 0.0% | 439.2 KiB → 439.2 KiB | 0.0% | yes |
| `houblix` · code back-end, -O 0 | 1.280 s → 1.192 s | ≈ 1.07× faster (1.12× slower to 1.08× faster) | 451.1 KiB → 451.1 KiB | 0.0% | 454.0 KiB → 454.0 KiB | 0.0% | yes |
| `houblix` · code back-end, -O 1 | 1.077 s → 1.102 s | ≈ 1.01× slower (1.23× slower to 1.08× faster) | 413.7 KiB → 413.7 KiB | 0.0% | 439.2 KiB → 439.2 KiB | 0.0% | yes |
| `houblix` · GLR back-end | 608.5 ms → 589.4 ms | ≈ no change (1.25× slower to 1.05× faster) | 420.7 KiB → 420.7 KiB | 0.0% | 359.1 KiB → 359.1 KiB | 0.0% | yes |
| `houblix` · table back-end | 418.1 ms → 382.4 ms | ≈ 1.09× faster (1.12× slower to 1.23× faster) | 304.9 KiB → 304.9 KiB | 0.0% | 111.8 KiB → 111.8 KiB | 0.0% | yes |
| `json` · code back-end | 83.3 ms → 85.0 ms | ≈ 1.01× slower (1.13× slower to 1.22× faster) | 20.1 KiB → 20.1 KiB | 0.0% | 34.4 KiB → 34.4 KiB | 0.0% | yes |
| `json` · code back-end, -O 0 | 94.6 ms → 110.5 ms | ≈ 1.13× slower (1.30× slower to 1.05× faster) | 25.3 KiB → 25.3 KiB | 0.0% | 35.0 KiB → 35.0 KiB | 0.0% | yes |
| `json` · code back-end, -O 1 | 89.7 ms → 70.9 ms | 1.18× faster (1.07× to 1.82×) | 20.1 KiB → 20.1 KiB | 0.0% | 34.4 KiB → 34.4 KiB | 0.0% | yes |
| `json` · GLR back-end | 105.0 ms → 83.1 ms | ≈ 1.10× faster (1.01× slower to 1.30× faster) | 22.5 KiB → 22.5 KiB | 0.0% | 33.4 KiB → 33.3 KiB | -0.1% | yes |
| `json` · table back-end | 68.0 ms → 78.6 ms | 1.21× slower (1.09× to 1.32×) | 27.2 KiB → 27.2 KiB | 0.0% | 23.0 KiB → 22.9 KiB | -0.1% | yes |
| `json-text` · code back-end | 98.3 ms → 89.8 ms | ≈ 1.02× faster (1.12× slower to 1.39× faster) | 21.9 KiB → 21.9 KiB | 0.0% | 35.1 KiB → 35.1 KiB | 0.0% | yes |
| `json-text` · GLR back-end | 82.4 ms → 73.8 ms | 1.12× faster (1.08× to 1.17×) | 21.5 KiB → 21.5 KiB | 0.0% | 35.0 KiB → 35.0 KiB | -0.1% | yes |
| `json-text` · table back-end | 77.3 ms → 72.4 ms | ≈ 1.07× faster (1.47× slower to 1.23× faster) | 26.0 KiB → 26.0 KiB | 0.0% | 22.6 KiB → 22.6 KiB | -0.1% | yes |
| `recovery` · table back-end, legacy strategy | 67.5 ms → 80.4 ms | ≈ 1.21× slower (1.23× slower to 1.03× faster) | 22.0 KiB → 22.0 KiB | 0.0% | 21.4 KiB → 21.3 KiB | -0.1% | yes |
| `synthetic` · GLR back-end | 4.526 s → 4.963 s | ≈ 1.02× slower (1.10× slower to 1.22× faster) | 13.4 MiB → 13.4 MiB | 0.0% | 7.04 MiB → 7.04 MiB | 0.0% | yes |

## Noise in this run

- Control: 19 workloads run the very same executable in both builds, so the candidate cannot differ from the baseline there, and what they show is the noise that every other row is subject to. Their per-pair ratios range from -42.3% to +74.2%; the median ratio of a workload is off by 5.5% at the median and by 23.5% at worst; 0 of the 19 controls would have passed for a confirmed change.
- `generator` suite, 20 series of time samples: (max − min) / median has median 38.9% and maximum 139.7%.
- `runtime` suite, 118 series of time samples: (max − min) / median has median 48.7% and maximum 136.9%.
- `rocq` suite, 8 series of time samples: (max − min) / median has median 46.8% and maximum 93.2%.

## Verification and inputs

How the reference results are checked:

- agreement of all back-ends, APIs and builds: `houblix`
- closed-form expected value: `synthetic`
- independent oracle: `calc`, `calc-stratified`, `json`, `json-text`, `recovery`

In addition, for every grammar and input, the digest of the verified results must be the same for all back-ends, APIs and builds.

Inputs:

- `calc-stratified`, `json`: the same 100 sentences after deleting, duplicating or swapping one token in each; a parse ends at the first syntax error, and tokens are counted up to that point
- `calc`, `calc-stratified`, `houblix`, `json`: one random sentence with a goal length of 100,000 tokens (`menhir --random-sentence main --random-seed 0`)
- `recovery`: 4,000 lines of arithmetic (48,548 tokens); an unmatched closing parenthesis is inserted in 773 of them, and the parser must skip each damaged line
- `calc`, `calc-stratified`, `houblix`, `json`: 100 random sentences with a goal length of 1,000 tokens (seeds 0 to 99), each parsed separately
- `json-text`: a JSON document of 1,796,450 bytes and 222,623 tokens, read by an ocamllex lexer that maintains line numbers; the semantic actions store the location of every value and key
