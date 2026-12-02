# Menhir performance: detailed results

- **Origin:** GitHub Actions run https://github.com/symbiogenesis/Menhir/actions/runs/46801877341 on a hosted ubuntu-24.04 runner.
- **Date:** 2026-12-02 03:21 UTC
- **Baseline:** `37749ba2` (Use OCaml 5.5.2 in [make versions].)
- **Candidate:** `a44e77d0` (Optimize Rocq completeness validator using PositiveSet and PositiveMap)
- **Machine and toolchain:** AMD EPYC 9V45 96-Core Processor (4 logical CPUs), Ubuntu 24.04.5 LTS; OCaml 5.5.2, Dune 3.25.0, Rocq 9.3.0 with Stdlib 9.2.0
- **Load average (1 min) when the suite started and ended:** 2.46 and 1.21
- **Samples:** 7 per build and workload (3 for the compilation of generated parsers and of `Parser.v`)
- **Benchmark suite:** `a44e77d0` (Optimize Rocq completeness validator using PositiveSet and PositiveMap)

## Summary

How each area changed from the baseline to the candidate. The sections below show every workload.

| Area | Workloads | Typical change in time | Best to worst workload | Faster / within noise / slower / same executable | Typical change in memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generating parsers | 10 | 2.6× faster | 5.7× faster to 2.0× faster | 10 / 0 / 0 / 0 | peak memory: -27.1% (-56.9% to -11.6%) |
| Running parsers: code back-end | 8 | no change | 1.01× faster to 1.01× slower | 1 / 7 / 0 / 0 | allocation: 0.0% |
| Running parsers: table back-end, monolithic API | 8 | 2.4× faster | 2.5× faster to 1.49× faster | 8 / 0 / 0 / 0 | allocation: -69.6% (-73.8% to -62.1%) |
| Running parsers: table back-end, incremental API | 12 | 1.62× faster | 2.4× faster to 1.22× faster | 12 / 0 / 0 / 0 | allocation: -58.5% (-64.6% to -8.0%) |
| Running parsers: GLR back-end, deterministic grammars | 4 | 2.0× faster | 2.2× faster to 1.60× faster | 4 / 0 / 0 / 0 | allocation: -41.1% (-41.8% to -38.2%) |
| Running parsers: GLR back-end, synthetic workloads | 5 | 5.3× faster | 201× faster to 3.7× faster | 5 / 0 / 0 / 0 | allocation: -49.1% (-99.1% to -41.8%) |
| Syntax errors: detection and recovery | 10 | 2.4× faster | 2.6× faster to 1.02× slower | 8 / 2 / 0 / 0 | allocation: -61.2% (-70.5% to 0.0%) |
| End to end: ocamllex lexer and source locations | 4 | 1.22× faster | 1.30× faster to 1.03× faster | 3 / 1 / 0 / 0 | allocation: -37.4% (-49.7% to 0.0%) |
| Rocq back-end: CompCert's C parser | 4 | 2.5× faster | 38× faster to 1.22× faster | 4 / 0 / 0 / 0 | – |

| Largest gains | Before | After |  |
| --- | ---: | ---: | ---: |
| GLR back-end · per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 6,837 ns/token | 34.0 ns/token | **201× faster** |
| Rocq back-end · `safe_validator`: safety validator, `vm_compute` | 1.925 s | 51.0 ms | **38× faster** |
| GLR back-end · ambiguous: 100 operands, 16 padding tokens per operator | 67,941 ns/token | 8,892 ns/token | **7.6× faster** |
| `menhir` · `cca_fortran.mly` · `--GLR` | 1.243 s | 220.5 ms | **5.7× faster** |
| `menhir` · `sysver.mly` · `--table` | 3.849 s | 792.4 ms | **4.9× faster** |
| Rocq back-end · `complete_validator`: completeness validator, `vm_compute` | 3.930 s | 1.317 s | **3.0× faster** |

- Generated files, compared byte for byte: the builds differ in 11 of the 11 generator workloads (`sysver.mly` · `--table`; `cca_cpp.mly` · `--table`; `oxcaml.mly` · `--table`; `ocaml.mly` · `--table`; `oxcaml.mly` · code back-end; `ocaml.mly` · code back-end; `cca_fortran.mly` · code back-end; `cca_fortran.mly` · `--GLR`; `ocaml.mly` · `--GLR`; `cryptolineParser.mly` · `--GLR`; `menhir --rocq`: generating `Parser.v`).
- Generated files, compared byte for byte: the builds differ in 25 of the 25 parsers that the runtime workloads are built from (`calc` · code back-end; `calc` · code back-end, -O 0; `calc` · code back-end, -O 1; `calc` · GLR back-end; `calc` · table back-end; `calc-stratified` · code back-end; `calc-stratified` · code back-end, -O 0; `calc-stratified` · code back-end, -O 1; `calc-stratified` · GLR back-end; `calc-stratified` · table back-end; `houblix` · code back-end; `houblix` · code back-end, -O 0; `houblix` · code back-end, -O 1; `houblix` · GLR back-end; `houblix` · table back-end; `json` · code back-end; `json` · code back-end, -O 0; `json` · code back-end, -O 1; `json` · GLR back-end; `json` · table back-end; `json-text` · code back-end; `json-text` · GLR back-end; `json-text` · table back-end; `recovery` · table back-end, legacy strategy; `synthetic` · GLR back-end).

## How to read this report

- Both builds are measured with the same compiler, inputs and flags. The samples of a workload are taken in pairs, one build right after the other, and the order alternates from pair to pair.
- A cell `a → b` shows the median of the baseline's samples, then the median of the candidate's.
- A change is the median of the per-pair ratios of candidate to baseline, followed in parentheses by the smallest and the largest of these ratios. A change in time is written as a speed factor: `2.0× faster` means half the time. Any other change is a percentage: negative means that the candidate uses less.
- **≈** marks a change whose pairs do not all agree on its direction, or that rests on fewer than 3 pairs. Such a change is within noise, so only the range of its per-pair ratios is shown. Conversely, two identical builds would escape this mark by chance with probability 2/2^7 = 1.6% per row if the samples were independent, so a small unmarked change is weak evidence on its own.
- `same executable` means that both builds produced one and the same executable, byte for byte, so nothing can have changed. These workloads serve as controls.
- In the summary, the typical change of an area is that of its median workload, where a control counts as no change.
- Parser time is CPU time (user + system) spent in the timed parses, divided by the number of tokens consumed. Allocation is deterministic and carries no range when all pairs agree.
- Every timed parse is verified: its semantic value is compared with a reference that was itself checked, and the amount of input consumed is checked. A failed verification aborts the suite.

## Generating parsers

Time and memory of one run of `menhir` on a grammar of `test/static/good`. Both builds write to the same path, and the generated `.ml` and `.mli` files are compared byte for byte. For the code back-end, the semantic actions are first replaced with unit actions (`--only-preprocess-uu`) and the reply of OCaml's type inference is prepared beforehand, so the timed command is `menhir --infer-read-reply`.

| Workload | CPU time: baseline → candidate | Change | Peak memory: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: |
| `sysver.mly` · `--table` | 3.849 s → 792.4 ms | 4.9× faster (4.7× to 5.0×) | 462.8 MiB → 199.5 MiB | -56.9% | **no** |
| `cca_cpp.mly` · `--table` | 6.948 s → 1.842 s | 3.8× faster (3.7× to 4.0×) | 580.5 MiB → 289.9 MiB | -50.1% (-50.1% to -50.0%) | **no** |
| `oxcaml.mly` · `--table` | 465.6 ms → 173.7 ms | 2.7× faster | 86.4 MiB → 55.4 MiB | -35.8% (-36.0% to -35.7%) | **no** |
| `ocaml.mly` · `--table` | 127.6 ms → 62.4 ms | 2.0× faster (2.0× to 2.1×) | 37.8 MiB → 27.5 MiB | -27.1% (-27.4% to -26.9%) | **no** |
| `oxcaml.mly` · code back-end | 1.564 s → 624.4 ms | 2.5× faster | 173.2 MiB → 146.5 MiB | -15.4% (-15.5% to -15.4%) | **no** |
| `ocaml.mly` · code back-end | 409.2 ms → 194.9 ms | 2.1× faster | 65.1 MiB → 57.5 MiB | -11.6% (-11.8% to -11.6%) | **no** |
| `cca_fortran.mly` · code back-end | 1.318 s → 562.5 ms | 2.3× faster (2.3× to 2.4×) | 157.5 MiB → 137.2 MiB | -12.8% (-12.9% to -12.8%) | **no** |
| `cca_fortran.mly` · `--GLR` | 1.243 s → 220.5 ms | 5.7× faster (5.6× to 6.0×) | 145.4 MiB → 64.8 MiB | -55.5% (-55.6% to -55.3%) | **no** |
| `ocaml.mly` · `--GLR` | 189.6 ms → 88.7 ms | 2.1× faster (2.1× to 2.2×) | 45.5 MiB → 33.6 MiB | -26.2% (-26.3% to -25.9%) | **no** |
| `cryptolineParser.mly` · `--GLR` | 111.0 ms → 41.9 ms | 2.6× faster (1.67× to 3.5×) | 29.2 MiB → – | – | **no** |

## Running parsers: code back-end

The code back-end is Menhir's default. Tokens come from an array in memory, so the figures are those of the parser and of its semantic actions.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 9.22 → 9.25 | ≈ 1.04× slower to 1.01× faster | 16.9 → 16.9 | 0.0% |
| `calc` · 100 sentences of 1k tokens | 9.76 → 9.75 | ≈ 1.01× slower to 1.01× faster | 17.1 → 17.1 | 0.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 10.5 → 10.5 | ≈ 1.01× slower to 1.03× faster | 16.4 → 16.4 | 0.0% |
| `calc-stratified` · 100 sentences of 1k tokens | 11.1 → 11.2 | ≈ 1.01× slower to 1.01× faster | 16.6 → 16.6 | 0.0% |
| `json` · 1 sentence of 100k tokens | 19.9 → 20.0 | ≈ 1.02× slower to 1.02× faster | 33.2 → 33.2 | 0.0% |
| `json` · 100 sentences of 1k tokens | 7.68 → 7.67 | ≈ 1.02× slower to 1.02× faster | 33.4 → 33.4 | 0.0% |
| `houblix` · 1 sentence of 100k tokens | 58.4 → 58.6 | ≈ 1.07× slower to 1.06× faster | 91.5 → 91.5 | 0.0% |
| `houblix` · 100 sentences of 1k tokens | 12.9 → 12.8 | 1.01× faster (1.00× to 1.03×) | 93.1 → 93.1 | 0.0% |

## Running parsers: table back-end, monolithic API

`menhir --table`, linked with `menhirLib`, called through `Parser.main`.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 42.9 → 17.8 | 2.4× faster (2.4× to 2.5×) | 351 → 92.1 | -73.8% |
| `calc` · 100 sentences of 1k tokens | 43.8 → 18.4 | 2.4× faster (2.3× to 2.9×) | 351 → 92.6 | -73.7% |
| `calc-stratified` · 1 sentence of 100k tokens | 55.4 → 22.4 | 2.5× faster (2.4× to 2.8×) | 434 → 128 | -70.6% |
| `calc-stratified` · 100 sentences of 1k tokens | 56.8 → 23.2 | 2.5× faster (2.4× to 2.6×) | 435 → 128 | -70.5% |
| `json` · 1 sentence of 100k tokens | 67.4 → 38.0 | 1.77× faster (1.76× to 1.78×) | 415 → 130 | -68.7% |
| `json` · 100 sentences of 1k tokens | 50.5 → 20.5 | 2.5× faster (2.4× to 2.5×) | 416 → 131 | -68.6% |
| `houblix` · 1 sentence of 100k tokens | 119 → 80.0 | 1.49× faster (1.45× to 1.63×) | 497 → 186 | -62.6% |
| `houblix` · 100 sentences of 1k tokens | 65.2 → 26.0 | 2.5× faster | 495 → 188 | -62.1% |

## Running parsers: table back-end, incremental API

The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | 43.5 → 18.7 | 2.3× faster (2.3× to 3.1×) | 351 → 124 | -64.6% |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | 43.2 → 18.4 | 2.3× faster (2.3× to 2.5×) | 351 → 124 | -64.6% |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 43.3 → 28.2 | 1.53× faster (1.51× to 1.58×) | 351 → 311 | -11.4% |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | 56.7 → 23.9 | 2.4× faster (2.3× to 2.4×) | 434 → 160 | -63.2% |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | 54.9 → 23.2 | 2.4× faster (2.3× to 2.4×) | 434 → 160 | -63.2% |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 55.2 → 36.2 | 1.52× faster (1.49× to 1.57×) | 434 → 394 | -9.2% |
| `json` · `loop` · 1 sentence of 100k tokens | 68.5 → 39.8 | 1.71× faster (1.47× to 1.84×) | 415 → 162 | -61.0% |
| `json` · `loop_handle` · 1 sentence of 100k tokens | 68.0 → 39.6 | 1.72× faster (1.71× to 1.73×) | 415 → 162 | -61.0% |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 66.7 → 51.4 | 1.30× faster (1.28× to 1.31×) | 415 → 375 | -9.6% |
| `houblix` · `loop` · 1 sentence of 100k tokens | 118 → 78.8 | 1.50× faster (1.40× to 1.53×) | 497 → 218 | -56.1% |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | 118 → 82.4 | 1.43× faster (1.42× to 1.49×) | 497 → 218 | -56.1% |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 120 → 99.2 | 1.22× faster (1.20× to 1.30×) | 497 → 457 | -8.0% |

## Running parsers: GLR back-end, deterministic grammars

`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. Menhir reports no conflict in these grammars once their precedence declarations are applied, so the GLR parser has a single stack throughout.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 80.5 → 36.6 | 2.2× faster (2.1× to 2.3×) | 422 → 246 | -41.7% |
| `calc-stratified` · 1 sentence of 100k tokens | 94.9 → 43.1 | 2.2× faster (2.1× to 2.4×) | 586 → 341 | -41.8% |
| `json` · 1 sentence of 100k tokens | 119 → 62.1 | 1.90× faster (1.77× to 2.4×) | 561 → 335 | -40.4% |
| `houblix` · 1 sentence of 100k tokens | 189 → 118 | 1.60× faster (1.57× to 1.61×) | 649 → 401 | -38.2% |

## Running parsers: GLR back-end, synthetic workloads

A grammar written for the purpose: a deterministic list, an ambiguous expression whose value is the number of its parse trees, and a mix of both. Its automaton is inflated by 2,000 unused alternatives; the first workload parses a 2-token input 20,000 times per pass and so measures the cost of starting a parse.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 6,837 → 34.0 | 201× faster (194× to 203×) | 49,108 → 456 | -99.1% |
| deterministic: 100,001 tokens | 95.6 → 25.9 | 3.8× faster (2.6× to 3.9×) | 441 → 256 | -41.8% |
| ambiguous: 100 operands, every bracketing valid | 365,034 → 69,988 | 5.3× faster (5.1× to 5.4×) | 138,785 → 70,793 | -49.0% |
| ambiguous: 100 operands, 16 padding tokens per operator | 67,941 → 8,892 | 7.6× faster (7.2× to 7.7×) | 19,346 → 9,129 | -52.8% |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | 203 → 55.1 | 3.7× faster (3.6× to 3.7×) | 895 → 456 | -49.1% |

## Syntax errors: detection and recovery

Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the expected token (and, through the incremental API, report its positions). Recovery: a grammar with an `error` production under `--strategy legacy`; the parser must skip each damaged line and still compute the right result.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | 10.9 → 11.1 | ≈ 1.07× slower to 1.02× faster | 16.7 → 16.7 | 0.0% |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | 56.7 → 23.3 | 2.4× faster (2.4× to 2.5×) | 437 → 129 | -70.5% |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | 56.2 → 24.0 | 2.3× faster (2.3× to 2.4×) | 434 → 160 | -63.1% |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | 80.6 → 38.8 | 2.1× faster (2.0× to 2.1×) | 557 → 345 | -38.1% |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | 7.33 → 7.44 | ≈ 1.03× slower to no change | 32.8 → 32.8 | 0.0% |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | 48.7 → 20.1 | 2.4× faster (2.4× to 3.1×) | 418 → 130 | -69.0% |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | 48.6 → 20.1 | 2.4× faster (2.4× to 2.5×) | 406 → 158 | -61.0% |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | 73.4 → 35.9 | 2.0× faster (1.91× to 2.1×) | 519 → 327 | -36.9% |
| `recovery` · table · 4,000 lines, 773 with a syntax error | 58.6 → 22.4 | 2.6× faster (2.5× to 2.7×) | 488 → 158 | -67.7% |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | 57.8 → 23.7 | 2.4× faster (2.4× to 2.7×) | 488 → 188 | -61.5% |

## End to end: ocamllex lexer and source locations

JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic action stores `$loc`. The lexer's time is included; it is the same code for both builds.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | 144 → 141 | ≈ 1.22× slower to 1.04× faster | 194 → 194 | 0.0% |
| `json-text` · table · JSON text, 1.8 MB | 194 → 157 | 1.24× faster (1.23× to 1.28×) | 559 → 282 | -49.7% |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | 194 → 159 | 1.21× faster (1.03× to 1.22×) | 559 → 314 | -43.9% |
| `json-text` · GLR · JSON text, 1.8 MB | 296 → 226 | 1.30× faster (1.27× to 1.32×) | 681 → 470 | -30.9% |

## Rocq back-end: CompCert's C parser

`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each validator is also timed alone with `Time Eval vm_compute` and must return `true`.

| Workload | CPU time: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | 54.5 ms → 44.5 ms | 1.22× faster (1.21× to 1.25×) | **no** |
| `rocq c Parser.v`: checking the generated parser, proofs included | 17.38 s → 8.156 s | 2.1× faster | – |
| `safe_validator`: safety validator, `vm_compute` | 1.925 s → 51.0 ms | 38× faster (37× to 38×) | – |
| `complete_validator`: completeness validator, `vm_compute` | 3.930 s → 1.317 s | 3.0× faster (3.0× to 3.1×) | – |

## Running parsers: code back-end at lower optimization levels

The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | 9.44 → 9.47 | ≈ 1.03× slower to 1.01× faster | 46.3 → 46.3 | 0.0% |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | 9.29 → 9.30 | ≈ 1.01× slower to 1.02× faster | 16.9 → 16.9 | 0.0% |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | 10.9 → 10.9 | ≈ 1.01× slower to 1.01× faster | 69.6 → 69.6 | 0.0% |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | 10.6 → 10.6 | ≈ 1.01× slower to 1.03× faster | 16.4 → 16.4 | 0.0% |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | 24.0 → 24.1 | ≈ 1.17× slower to 1.01× faster | 73.4 → 73.4 | 0.0% |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | 20.1 → 20.0 | ≈ 1.01× slower to 1.07× faster | 33.2 → 33.2 | 0.0% |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | 64.4 → 67.4 | ≈ 1.06× slower to 1.01× faster | 163 → 163 | 0.0% |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | 57.9 → 58.3 | ≈ 1.02× slower to no change | 91.5 → 91.5 | 0.0% |

## Size and compilation time of the generated parsers

The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the CPU time of that compilation.

| Workload | `ocamlopt -c` CPU time: baseline → candidate | Change | Size of `parser.ml`: baseline → candidate | Change | Size of `parser.o`: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code back-end | 24.4 ms → 24.4 ms | no change (1.00× to 1.02×) | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 0 | 24.3 ms → 24.3 ms | ≈ 1.01× slower to 1.01× faster | 15.2 KiB → 15.3 KiB | +0.5% | 22.4 KiB → 22.4 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 1 | 23.8 ms → 23.8 ms | ≈ no change to 1.03× faster | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · GLR back-end | 23.5 ms → 25.8 ms | 1.10× slower (1.09× to 1.10×) | 12.0 KiB → 13.8 KiB | +15.0% | 23.7 KiB → 31.7 KiB | +33.8% | **no** |
| `calc` · table back-end | 23.2 ms → 23.3 ms | ≈ 1.02× slower to no change | 14.4 KiB → 14.3 KiB | -0.4% | 18.5 KiB → 20.9 KiB | +12.7% | **no** |
| `calc-stratified` · code back-end | 26.1 ms → 25.8 ms | 1.01× faster (1.00× to 1.01×) | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 0 | 26.1 ms → 26.2 ms | ≈ 1.04× slower to 1.01× faster | 18.4 KiB → 18.5 KiB | +0.5% | 26.6 KiB → 26.6 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 1 | 25.4 ms → 25.4 ms | no change | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · GLR back-end | 24.1 ms → 26.4 ms | 1.10× slower (1.09× to 1.10×) | 13.6 KiB → 15.5 KiB | +13.6% | 25.6 KiB → 33.6 KiB | +31.1% | **no** |
| `calc-stratified` · table back-end | 23.7 ms → 23.8 ms | ≈ 1.01× slower to 1.01× faster | 17.2 KiB → 17.0 KiB | -1.4% | 19.5 KiB → 22.0 KiB | +12.6% | **no** |
| `houblix` · code back-end | 333.4 ms → 340.1 ms | 1.02× slower (1.01× to 1.03×) | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 0 | 356.3 ms → 369.5 ms | 1.01× slower (1.01× to 1.05×) | 451.1 KiB → 452.4 KiB | +0.3% | 454.0 KiB → 468.0 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 1 | 337.2 ms → 339.9 ms | ≈ 1.02× slower to 1.01× faster | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · GLR back-end | 200.3 ms → 188.5 ms | 1.06× faster | 420.7 KiB → 293.3 KiB | -30.3% | 359.1 KiB → 283.4 KiB | -21.1% | **no** |
| `houblix` · table back-end | 125.2 ms → 121.2 ms | 1.03× faster (1.03× to 1.04×) | 304.9 KiB → 296.3 KiB | -2.8% | 111.8 KiB → 117.9 KiB | +5.5% | **no** |
| `json` · code back-end | 28.3 ms → 28.3 ms | ≈ 1.01× slower to 1.02× faster | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · code back-end, -O 0 | 30.6 ms → 30.7 ms | ≈ no change to 1.01× faster | 25.3 KiB → 25.4 KiB | +0.7% | 35.0 KiB → 35.0 KiB | 0.0% | **no** |
| `json` · code back-end, -O 1 | 28.2 ms → 28.0 ms | 1.01× faster (1.01× to 1.02×) | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · GLR back-end | 27.3 ms → 29.4 ms | 1.07× slower (1.07× to 1.08×) | 22.5 KiB → 24.1 KiB | +7.3% | 33.4 KiB → 41.3 KiB | +23.6% | **no** |
| `json` · table back-end | 26.8 ms → 26.6 ms | ≈ 1.03× slower to 1.01× faster | 27.2 KiB → 26.3 KiB | -3.3% | 23.0 KiB → 25.7 KiB | +11.7% | **no** |
| `json-text` · code back-end | 31.1 ms → 30.8 ms | 1.01× faster (1.00× to 1.02×) | 21.9 KiB → 22.0 KiB | +0.8% | 35.1 KiB → 34.7 KiB | -1.0% | **no** |
| `json-text` · GLR back-end | 29.1 ms → 31.6 ms | 1.13× slower (1.07× to 1.15×) | 21.5 KiB → 23.2 KiB | +7.7% | 35.0 KiB → 42.3 KiB | +20.6% | **no** |
| `json-text` · table back-end | 26.8 ms → 26.9 ms | ≈ 1.01× slower to 1.03× faster | 26.0 KiB → 25.1 KiB | -3.2% | 22.6 KiB → 25.3 KiB | +11.7% | **no** |
| `recovery` · table back-end, legacy strategy | 26.2 ms → 25.8 ms | 1.03× faster (1.00× to 1.04×) | 22.0 KiB → 21.5 KiB | -2.4% | 21.4 KiB → 23.9 KiB | +12.0% | **no** |
| `synthetic` · GLR back-end | 1.428 s → 1.264 s | 1.14× faster (1.12× to 1.14×) | 13.4 MiB → 9.52 MiB | -29.1% | 7.04 MiB → 3.19 MiB | -54.7% | **no** |

## Noise in this run

- `generator` suite, 20 series of time samples: (max − min) / median has median 2.6% and maximum 60.8%.
- `runtime` suite, 118 series of time samples: (max − min) / median has median 2.7% and maximum 45.7%.
- `rocq` suite, 8 series of time samples: (max − min) / median has median 2.2% and maximum 3.3%.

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
