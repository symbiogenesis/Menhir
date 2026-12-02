# Menhir performance: detailed results

- **Origin:** GitHub Actions run https://github.com/symbiogenesis/Menhir/actions/runs/46839439373 on a hosted ubuntu-24.04 runner.
- **Date:** 2026-12-02 08:15 UTC
- **Baseline:** `37749ba2` (Use OCaml 5.5.2 in [make versions].)
- **Candidate:** `4b56fc38` (glr: emit flat_action once via exn array and optimize MakePacked dispatch)
- **Machine and toolchain:** AMD EPYC 9V74 80-Core Processor (4 logical CPUs), Ubuntu 24.04.5 LTS; OCaml 5.5.2, Dune 3.25.0, Rocq 9.3.0 with Stdlib 9.2.0
- **Load average (1 min) when the suite started and ended:** 3.22 and 1.21
- **Samples:** 7 per build and workload (3 for the compilation of generated parsers and of `Parser.v`)
- **Benchmark suite:** `4b56fc38` (glr: emit flat_action once via exn array and optimize MakePacked dispatch)

## Summary

How each area changed from the baseline to the candidate. The sections below show every workload.

| Area | Workloads | Typical change in time | Best to worst workload | Faster / within noise / slower / same executable | Typical change in memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generating parsers | 10 | 2.5× faster | 5.2× faster to 2.0× faster | 10 / 0 / 0 / 0 | peak memory: -27.4% (-59.2% to -13.4%) |
| Running parsers: code back-end | 8 | no change | 1.03× faster to 1.01× slower | 1 / 7 / 0 / 0 | allocation: 0.0% |
| Running parsers: table back-end, monolithic API | 8 | 3.0× faster | 3.4× faster to 1.59× faster | 8 / 0 / 0 / 0 | allocation: -74.5% (-82.3% to -65.4%) |
| Running parsers: table back-end, incremental API | 12 | 1.91× faster | 3.2× faster to 1.25× faster | 12 / 0 / 0 / 0 | allocation: -61.2% (-75.0% to -10.9%) |
| Running parsers: GLR back-end, deterministic grammars | 4 | 3.2× faster | 3.7× faster to 1.84× faster | 4 / 0 / 0 / 0 | allocation: -98.3% (-100.0% to -86.6%) |
| Running parsers: GLR back-end, synthetic workloads | 5 | 4.4× faster | 209× faster to 2.3× faster | 5 / 0 / 0 / 0 | allocation: -63.5% (-100.0% to -40.0%) |
| Syntax errors: detection and recovery | 10 | 3.0× faster | 3.4× faster to no change | 8 / 2 / 0 / 0 | allocation: -74.2% (-98.9% to 0.0%) |
| End to end: ocamllex lexer and source locations | 4 | 1.25× faster | 1.46× faster to 1.02× faster | 3 / 1 / 0 / 0 | allocation: -47.5% (-71.6% to 0.0%) |
| Rocq back-end: CompCert's C parser | 4 | 3.5× faster | 33× faster to 1.27× faster | 4 / 0 / 0 / 0 | – |

| Largest gains | Before | After |  |
| --- | ---: | ---: | ---: |
| GLR back-end · per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 8,832 ns/token | 42.3 ns/token | **209× faster** |
| Rocq back-end · `safe_validator`: safety validator, `vm_compute` | 2.535 s | 76.0 ms | **33× faster** |
| GLR back-end · ambiguous: 100 operands, 16 padding tokens per operator | 87,716 ns/token | 12,789 ns/token | **6.9× faster** |
| Rocq back-end · `complete_validator`: completeness validator, `vm_compute` | 4.961 s | 813.0 ms | **6.1× faster** |
| `menhir` · `cca_fortran.mly` · `--GLR` | 1.667 s | 325.1 ms | **5.2× faster** |
| `menhir` · `sysver.mly` · `--table` | 4.812 s | 1.018 s | **4.7× faster** |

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
| `sysver.mly` · `--table` | 4.812 s → 1.018 s | 4.7× faster (4.4× to 4.8×) | 462.9 MiB → 188.8 MiB | -59.2% | **no** |
| `cca_cpp.mly` · `--table` | 8.723 s → 2.108 s | 4.1× faster (4.1× to 4.2×) | 580.6 MiB → 291.8 MiB | -49.7% (-49.8% to -49.7%) | **no** |
| `oxcaml.mly` · `--table` | 665.8 ms → 265.5 ms | 2.5× faster (2.5× to 2.6×) | 86.4 MiB → 54.6 MiB | -36.9% (-37.0% to -36.8%) | **no** |
| `ocaml.mly` · `--table` | 182.3 ms → 89.1 ms | 2.0× faster (1.61× to 2.1×) | 37.8 MiB → 27.4 MiB | -27.4% (-27.5% to -27.1%) | **no** |
| `oxcaml.mly` · code back-end | 2.325 s → 910.0 ms | 2.6× faster (2.5× to 2.6×) | 173.2 MiB → 150.0 MiB | -13.4% (-13.5% to -13.3%) | **no** |
| `ocaml.mly` · code back-end | 635.0 ms → 292.5 ms | 2.2× faster (2.0× to 2.3×) | 65.1 MiB → 54.2 MiB | -16.8% (-17.0% to -16.4%) | **no** |
| `cca_fortran.mly` · code back-end | 2.001 s → 835.8 ms | 2.4× faster (2.3× to 2.5×) | 157.5 MiB → 135.4 MiB | -14.0% (-14.0% to -13.9%) | **no** |
| `cca_fortran.mly` · `--GLR` | 1.667 s → 325.1 ms | 5.2× faster (5.1× to 5.2×) | 145.4 MiB → 63.8 MiB | -56.2% (-56.2% to -56.1%) | **no** |
| `ocaml.mly` · `--GLR` | 268.5 ms → 132.6 ms | 2.0× faster | 45.5 MiB → 33.3 MiB | -26.8% (-27.1% to -26.7%) | **no** |
| `cryptolineParser.mly` · `--GLR` | 160.3 ms → 56.9 ms | 2.8× faster (2.7× to 2.8×) | 29.2 MiB → – | – | **no** |

## Running parsers: code back-end

The code back-end is Menhir's default. Tokens come from an array in memory, so the figures are those of the parser and of its semantic actions.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 12.2 → 12.2 | ≈ 1.02× slower to 1.09× faster | 16.9 → 16.9 | 0.0% |
| `calc` · 100 sentences of 1k tokens | 13.1 → 13.1 | ≈ 1.06× slower to 1.01× faster | 17.1 → 17.1 | 0.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 12.5 → 12.5 | ≈ 1.05× slower to 1.07× faster | 16.4 → 16.4 | 0.0% |
| `calc-stratified` · 100 sentences of 1k tokens | 13.2 → 13.3 | ≈ 1.06× slower to 1.06× faster | 16.6 → 16.6 | 0.0% |
| `json` · 1 sentence of 100k tokens | 26.1 → 26.0 | ≈ no change to 1.05× faster | 33.2 → 33.2 | 0.0% |
| `json` · 100 sentences of 1k tokens | 8.99 → 9.01 | ≈ 1.07× slower to 1.05× faster | 33.4 → 33.4 | 0.0% |
| `houblix` · 1 sentence of 100k tokens | 85.1 → 84.3 | ≈ 1.02× slower to 1.01× faster | 91.5 → 91.5 | 0.0% |
| `houblix` · 100 sentences of 1k tokens | 17.6 → 17.1 | 1.03× faster (1.01× to 1.08×) | 93.1 → 93.1 | 0.0% |

## Running parsers: table back-end, monolithic API

`menhir --table`, linked with `menhirLib`, called through `Parser.main`.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 63.0 → 20.1 | 3.1× faster (3.1× to 3.5×) | 351 → 76.7 | -78.1% |
| `calc` · 100 sentences of 1k tokens | 64.5 → 21.2 | 3.0× faster (3.0× to 3.1×) | 351 → 77.3 | -78.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 83.0 → 24.2 | 3.4× faster (3.4× to 3.5×) | 434 → 76.6 | -82.3% |
| `calc-stratified` · 100 sentences of 1k tokens | 85.5 → 25.2 | 3.4× faster (3.3× to 3.4×) | 435 → 77.2 | -82.3% |
| `json` · 1 sentence of 100k tokens | 100 → 48.1 | 2.1× faster (2.0× to 2.2×) | 415 → 120 | -71.0% |
| `json` · 100 sentences of 1k tokens | 76.5 → 25.0 | 3.0× faster (2.9× to 3.3×) | 416 → 121 | -70.9% |
| `houblix` · 1 sentence of 100k tokens | 178 → 113 | 1.59× faster (1.46× to 1.67×) | 497 → 172 | -65.4% |
| `houblix` · 100 sentences of 1k tokens | 99.3 → 35.8 | 2.8× faster (2.7× to 2.8×) | 495 → 170 | -65.7% |

## Running parsers: table back-end, incremental API

The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | 62.6 → 22.1 | 2.8× faster (2.8× to 3.3×) | 351 → 109 | -69.0% |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | 61.8 → 21.6 | 2.9× faster (2.8× to 2.9×) | 351 → 109 | -69.0% |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 61.6 → 36.8 | 1.67× faster (1.63× to 1.70×) | 351 → 295 | -15.8% |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | 83.7 → 25.9 | 3.2× faster (3.1× to 3.5×) | 434 → 109 | -75.0% |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | 83.8 → 25.8 | 3.2× faster (3.1× to 3.3×) | 434 → 109 | -75.0% |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 84.0 → 45.3 | 1.86× faster (1.78× to 1.95×) | 434 → 343 | -21.0% |
| `json` · `loop` · 1 sentence of 100k tokens | 101 → 50.9 | 1.97× faster (1.94× to 2.2×) | 415 → 152 | -63.3% |
| `json` · `loop_handle` · 1 sentence of 100k tokens | 101 → 50.6 | 2.0× faster (1.98× to 2.0×) | 415 → 152 | -63.3% |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 100 → 70.7 | 1.43× faster (1.38× to 1.54×) | 415 → 365 | -12.0% |
| `houblix` · `loop` · 1 sentence of 100k tokens | 178 → 113 | 1.58× faster (1.40× to 1.63×) | 497 → 204 | -59.0% |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | 179 → 115 | 1.55× faster (1.54× to 1.56×) | 497 → 204 | -59.0% |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 180 → 145 | 1.25× faster (1.12× to 1.27×) | 497 → 443 | -10.9% |

## Running parsers: GLR back-end, deterministic grammars

`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. Menhir reports no conflict in these grammars once their precedence declarations are applied, so the GLR parser has a single stack throughout.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 114 → 31.0 | 3.7× faster (3.5× to 3.8×) | 422 → 0.038 | -100.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 137 → 40.9 | 3.4× faster (3.2× to 3.4×) | 586 → 0.073 | -100.0% |
| `json` · 1 sentence of 100k tokens | 174 → 57.2 | 3.0× faster (2.8× to 3.0×) | 561 → 18.5 | -96.7% |
| `houblix` · 1 sentence of 100k tokens | 284 → 155 | 1.84× faster (1.79× to 1.85×) | 649 → 87.2 | -86.6% |

## Running parsers: GLR back-end, synthetic workloads

A grammar written for the purpose: a deterministic list, an ambiguous expression whose value is the number of its parse trees, and a mix of both. Its automaton is inflated by 2,000 unused alternatives; the first workload parses a 2-token input 20,000 times per pass and so measures the cost of starting a parse.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 8,832 → 42.3 | 209× faster (193× to 212×) | 49,108 → 324 | -99.3% |
| deterministic: 100,001 tokens | 102 → 23.1 | 4.4× faster (4.3× to 4.5×) | 441 → 0.007 | -100.0% |
| ambiguous: 100 operands, every bracketing valid | 337,642 → 91,684 | 3.7× faster (3.5× to 3.9×) | 138,785 → 52,485 | -62.2% |
| ambiguous: 100 operands, 16 padding tokens per operator | 87,716 → 12,789 | 6.9× faster (6.8× to 6.9×) | 19,346 → 7,054 | -63.5% |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | 216 → 94.4 | 2.3× faster (2.2× to 2.3×) | 895 → 537 | -40.0% |

## Syntax errors: detection and recovery

Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the expected token (and, through the incremental API, report its positions). Recovery: a grammar with an `error` production under `--strategy legacy`; the parser must skip each damaged line and still compute the right result.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | 13.3 → 13.3 | ≈ 1.03× slower to 1.06× faster | 16.7 → 16.7 | 0.0% |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | 85.8 → 25.3 | 3.4× faster (3.4× to 3.6×) | 437 → 77.8 | -82.2% |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | 86.0 → 27.0 | 3.2× faster | 434 → 109 | -74.9% |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | 119 → 43.2 | 2.7× faster (2.7× to 2.8×) | 557 → 5.91 | -98.9% |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | 8.86 → 9.03 | ≈ 1.09× slower to 1.05× faster | 32.8 → 32.8 | 0.0% |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | 75.0 → 24.7 | 3.0× faster (3.0× to 3.1×) | 418 → 121 | -71.1% |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | 74.8 → 25.5 | 2.9× faster (2.7× to 2.9×) | 406 → 149 | -63.3% |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | 112 → 42.0 | 2.7× faster (2.5× to 2.8×) | 519 → 32.1 | -93.8% |
| `recovery` · table · 4,000 lines, 773 with a syntax error | 85.6 → 24.9 | 3.4× faster (3.3× to 3.5×) | 488 → 99.1 | -79.7% |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | 86.2 → 26.6 | 3.2× faster (3.1× to 3.3×) | 488 → 130 | -73.4% |

## End to end: ocamllex lexer and source locations

JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic action stores `$loc`. The lexer's time is included; it is the same code for both builds.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | 203 → 197 | ≈ 1.16× slower to 1.05× faster | 194 → 194 | 0.0% |
| `json-text` · table · JSON text, 1.8 MB | 278 → 223 | 1.25× faster (1.23× to 1.27×) | 559 → 277 | -50.4% |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | 277 → 222 | 1.24× faster (1.23× to 1.33×) | 559 → 309 | -44.7% |
| `json-text` · GLR · JSON text, 1.8 MB | 440 → 302 | 1.46× faster (1.45× to 1.48×) | 681 → 193 | -71.6% |

## Rocq back-end: CompCert's C parser

`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each validator is also timed alone with `Time Eval vm_compute` and must return `true`.

| Workload | CPU time: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | 78.9 ms → 62.7 ms | 1.27× faster (1.22× to 1.31×) | **no** |
| `rocq c Parser.v`: checking the generated parser, proofs included | 23.68 s → 9.770 s | 2.4× faster | – |
| `safe_validator`: safety validator, `vm_compute` | 2.535 s → 76.0 ms | 33× faster (27× to 34×) | – |
| `complete_validator`: completeness validator, `vm_compute` | 4.961 s → 813.0 ms | 6.1× faster (6.1× to 6.2×) | – |

## Running parsers: code back-end at lower optimization levels

The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | 12.9 → 12.8 | ≈ no change to 1.03× faster | 46.3 → 46.3 | 0.0% |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | 12.1 → 12.2 | 1.01× slower (1.01× to 1.02×) | 16.9 → 16.9 | 0.0% |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | 13.9 → 13.9 | ≈ 1.09× slower to 1.07× faster | 69.6 → 69.6 | 0.0% |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | 12.5 → 12.5 | ≈ 1.01× slower to 1.01× faster | 16.4 → 16.4 | 0.0% |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | 31.9 → 31.9 | ≈ 1.01× slower to 1.07× faster | 73.4 → 73.4 | 0.0% |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | 26.1 → 26.5 | ≈ 1.09× slower to 1.01× faster | 33.2 → 33.2 | 0.0% |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | 95.3 → 96.9 | ≈ 1.06× slower to 1.02× faster | 163 → 163 | 0.0% |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | 85.5 → 83.5 | 1.02× faster (1.01× to 1.03×) | 91.5 → 91.5 | 0.0% |

## Size and compilation time of the generated parsers

The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the CPU time of that compilation.

| Workload | `ocamlopt -c` CPU time: baseline → candidate | Change | Size of `parser.ml`: baseline → candidate | Change | Size of `parser.o`: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code back-end | 34.0 ms → 34.1 ms | no change (1.00× to 1.01×) | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 0 | 34.5 ms → 34.3 ms | ≈ 1.01× slower to no change | 15.2 KiB → 15.3 KiB | +0.5% | 22.4 KiB → 22.4 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 1 | 34.1 ms → 34.0 ms | ≈ 1.01× slower to 1.05× faster | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · GLR back-end | 33.3 ms → 34.2 ms | 1.03× slower (1.02× to 1.04×) | 12.0 KiB → 10.4 KiB | -13.3% | 23.7 KiB → 30.5 KiB | +28.6% | **no** |
| `calc` · table back-end | 32.8 ms → 32.5 ms | ≈ 1.01× slower to 1.01× faster | 14.4 KiB → 12.4 KiB | -13.6% | 18.5 KiB → 20.7 KiB | +11.8% | **no** |
| `calc-stratified` · code back-end | 35.9 ms → 36.2 ms | 1.01× slower (1.01× to 1.03×) | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 0 | 37.3 ms → 37.4 ms | ≈ 1.02× slower to 1.01× faster | 18.4 KiB → 18.5 KiB | +0.5% | 26.6 KiB → 26.6 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 1 | 36.1 ms → 36.1 ms | no change | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · GLR back-end | 34.6 ms → 35.2 ms | 1.02× slower | 13.6 KiB → 11.5 KiB | -16.0% | 25.6 KiB → 31.5 KiB | +23.1% | **no** |
| `calc-stratified` · table back-end | 34.8 ms → 33.0 ms | 1.05× faster (1.05× to 1.06×) | 17.2 KiB → 12.6 KiB | -26.4% | 19.5 KiB → 20.7 KiB | +5.8% | **no** |
| `houblix` · code back-end | 485.7 ms → 492.9 ms | 1.01× slower (1.01× to 1.16×) | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 0 | 517.8 ms → 525.9 ms | 1.02× slower (1.01× to 1.03×) | 451.1 KiB → 452.4 KiB | +0.3% | 454.0 KiB → 468.0 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 1 | 493.9 ms → 501.5 ms | 1.02× slower (1.01× to 1.03×) | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · GLR back-end | 297.7 ms → 246.7 ms | 1.21× faster (1.20× to 1.22×) | 420.7 KiB → 237.0 KiB | -43.7% | 359.1 KiB → 311.2 KiB | -13.3% | **no** |
| `houblix` · table back-end | 182.3 ms → 159.4 ms | 1.15× faster (1.14× to 1.19×) | 304.9 KiB → 262.7 KiB | -13.8% | 111.8 KiB → 110.5 KiB | -1.1% | **no** |
| `json` · code back-end | 39.2 ms → 41.3 ms | ≈ 1.07× slower to 1.07× faster | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · code back-end, -O 0 | 42.8 ms → 42.4 ms | ≈ 1.05× slower to 1.02× faster | 25.3 KiB → 25.4 KiB | +0.7% | 35.0 KiB → 35.0 KiB | 0.0% | **no** |
| `json` · code back-end, -O 1 | 39.3 ms → 39.5 ms | ≈ 1.02× slower to 1.02× faster | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · GLR back-end | 38.8 ms → 37.6 ms | 1.03× faster (1.01× to 1.05×) | 22.5 KiB → 17.3 KiB | -23.2% | 33.4 KiB → 36.2 KiB | +8.4% | **no** |
| `json` · table back-end | 38.0 ms → 36.8 ms | ≈ 1.01× slower to 1.05× faster | 27.2 KiB → 22.7 KiB | -16.4% | 23.0 KiB → 25.1 KiB | +9.2% | **no** |
| `json-text` · code back-end | 43.4 ms → 43.2 ms | ≈ 1.01× slower to 1.01× faster | 21.9 KiB → 22.0 KiB | +0.8% | 35.1 KiB → 34.7 KiB | -1.0% | **no** |
| `json-text` · GLR back-end | 39.7 ms → 39.1 ms | 1.01× faster (1.01× to 1.02×) | 21.5 KiB → 16.9 KiB | -21.4% | 35.0 KiB → 38.6 KiB | +10.3% | **no** |
| `json-text` · table back-end | 37.9 ms → 36.6 ms | 1.01× faster (1.01× to 1.05×) | 26.0 KiB → 21.6 KiB | -16.7% | 22.6 KiB → 24.7 KiB | +9.1% | **no** |
| `recovery` · table back-end, legacy strategy | 36.4 ms → 34.4 ms | 1.06× faster (1.01× to 1.06×) | 22.0 KiB → 16.7 KiB | -24.0% | 21.4 KiB → 22.6 KiB | +5.9% | **no** |
| `synthetic` · GLR back-end | 2.050 s → 913.1 ms | 2.3× faster (2.2× to 2.3×) | 13.4 MiB → 8.37 MiB | -37.7% | 7.04 MiB → 2.62 MiB | -62.8% | **no** |

## Noise in this run

- `generator` suite, 20 series of time samples: (max − min) / median has median 3.2% and maximum 30.7%.
- `runtime` suite, 118 series of time samples: (max − min) / median has median 3.6% and maximum 18.6%.
- `rocq` suite, 8 series of time samples: (max − min) / median has median 2.1% and maximum 23.7%.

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
