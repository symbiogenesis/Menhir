# Menhir performance: detailed results

- **Origin:** GitHub Actions run https://github.com/symbiogenesis/Menhir/actions/runs/46821176293 on a hosted ubuntu-24.04 runner.
- **Date:** 2026-12-02 06:00 UTC
- **Baseline:** `37749ba2` (Use OCaml 5.5.2 in [make versions].)
- **Candidate:** `82f5f6d8` (feat: add GitHub Actions workflow for performance benchmarks)
- **Machine and toolchain:** Intel(R) Xeon(R) 6975P-C (4 logical CPUs), Ubuntu 24.04.5 LTS; OCaml 5.5.2, Dune 3.25.0, Rocq 9.3.0 with Stdlib 9.2.0
- **Load average (1 min) when the suite started and ended:** 3.21 and 1.01
- **Samples:** 7 per build and workload (3 for the compilation of generated parsers and of `Parser.v`)
- **Benchmark suite:** `82f5f6d8` (feat: add GitHub Actions workflow for performance benchmarks)

## Summary

How each area changed from the baseline to the candidate. The sections below show every workload.

| Area | Workloads | Typical change in time | Best to worst workload | Faster / within noise / slower / same executable | Typical change in memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generating parsers | 10 | 2.7× faster | 5.7× faster to 1.91× faster | 10 / 0 / 0 / 0 | peak memory: -25.9% (-56.8% to -13.4%) |
| Running parsers: code back-end | 8 | no change | 1.01× faster to no change | 2 / 6 / 0 / 0 | allocation: 0.0% |
| Running parsers: table back-end, monolithic API | 8 | 2.4× faster | 2.7× faster to 1.53× faster | 8 / 0 / 0 / 0 | allocation: -69.6% (-73.8% to -62.1%) |
| Running parsers: table back-end, incremental API | 12 | 1.67× faster | 2.4× faster to 1.24× faster | 12 / 0 / 0 / 0 | allocation: -58.5% (-64.6% to -8.0%) |
| Running parsers: GLR back-end, deterministic grammars | 4 | 3.0× faster | 3.3× faster to 1.83× faster | 4 / 0 / 0 / 0 | allocation: -98.3% (-100.0% to -86.6%) |
| Running parsers: GLR back-end, synthetic workloads | 5 | 3.9× faster | 141× faster to 2.8× faster | 5 / 0 / 0 / 0 | allocation: -52.1% (-100.0% to -36.6%) |
| Syntax errors: detection and recovery | 10 | 2.4× faster | 2.6× faster to no change | 8 / 2 / 0 / 0 | allocation: -65.4% (-98.9% to 0.0%) |
| End to end: ocamllex lexer and source locations | 4 | 1.20× faster | 1.37× faster to 1.03× faster | 3 / 1 / 0 / 0 | allocation: -46.8% (-71.6% to 0.0%) |
| Rocq back-end: CompCert's C parser | 4 | 3.3× faster | 36× faster to 1.27× faster | 4 / 0 / 0 / 0 | – |

| Largest gains | Before | After |  |
| --- | ---: | ---: | ---: |
| GLR back-end · per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 5,503 ns/token | 39.2 ns/token | **141× faster** |
| Rocq back-end · `safe_validator`: safety validator, `vm_compute` | 2.366 s | 65.0 ms | **36× faster** |
| GLR back-end · ambiguous: 100 operands, 16 padding tokens per operator | 79,263 ns/token | 10,852 ns/token | **7.3× faster** |
| `menhir` · `sysver.mly` · `--table` | 4.563 s | 797.2 ms | **5.7× faster** |
| Rocq back-end · `complete_validator`: completeness validator, `vm_compute` | 4.494 s | 845.0 ms | **5.3× faster** |
| `menhir` · `cca_fortran.mly` · `--GLR` | 1.494 s | 289.1 ms | **5.1× faster** |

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
| `sysver.mly` · `--table` | 4.563 s → 797.2 ms | 5.7× faster (5.6× to 5.8×) | 462.8 MiB → 200.0 MiB | -56.8% | **no** |
| `cca_cpp.mly` · `--table` | 8.410 s → 1.747 s | 4.8× faster (4.8× to 5.0×) | 580.6 MiB → 294.0 MiB | -49.4% | **no** |
| `oxcaml.mly` · `--table` | 572.2 ms → 210.7 ms | 2.7× faster (2.7× to 2.8×) | 86.4 MiB → 55.6 MiB | -35.7% (-35.9% to -35.6%) | **no** |
| `ocaml.mly` · `--table` | 156.8 ms → 74.4 ms | 2.1× faster (2.1× to 2.2×) | 37.8 MiB → 28.0 MiB | -25.9% (-25.9% to -25.7%) | **no** |
| `oxcaml.mly` · code back-end | 1.886 s → 677.5 ms | 2.8× faster (2.7× to 2.8×) | 173.3 MiB → 150.0 MiB | -13.4% (-13.6% to -13.4%) | **no** |
| `ocaml.mly` · code back-end | 503.4 ms → 221.1 ms | 2.3× faster (2.2× to 2.3×) | 65.0 MiB → 54.1 MiB | -16.8% (-17.0% to -16.6%) | **no** |
| `cca_fortran.mly` · code back-end | 1.627 s → 624.6 ms | 2.6× faster (2.6× to 2.7×) | 157.5 MiB → 135.4 MiB | -14.1% (-14.1% to -13.9%) | **no** |
| `cca_fortran.mly` · `--GLR` | 1.494 s → 289.1 ms | 5.1× faster (5.1× to 5.3×) | 145.4 MiB → 65.8 MiB | -54.7% (-54.9% to -54.7%) | **no** |
| `ocaml.mly` · `--GLR` | 228.4 ms → 118.5 ms | 1.91× faster (1.85× to 1.95×) | 45.5 MiB → 35.0 MiB | -23.2% (-23.5% to -22.9%) | **no** |
| `cryptolineParser.mly` · `--GLR` | 132.5 ms → 50.3 ms | 2.6× faster (2.6× to 2.7×) | 29.1 MiB → – | – | **no** |

## Running parsers: code back-end

The code back-end is Menhir's default. Tokens come from an array in memory, so the figures are those of the parser and of its semantic actions.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 10.4 → 10.4 | ≈ 1.01× slower to 1.02× faster | 16.9 → 16.9 | 0.0% |
| `calc` · 100 sentences of 1k tokens | 10.9 → 10.9 | ≈ 1.02× slower to no change | 17.1 → 17.1 | 0.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 11.5 → 11.4 | ≈ 1.01× slower to 1.01× faster | 16.4 → 16.4 | 0.0% |
| `calc-stratified` · 100 sentences of 1k tokens | 11.9 → 11.9 | ≈ 1.01× slower to no change | 16.6 → 16.6 | 0.0% |
| `json` · 1 sentence of 100k tokens | 25.4 → 25.4 | ≈ 1.01× slower to 1.01× faster | 33.2 → 33.2 | 0.0% |
| `json` · 100 sentences of 1k tokens | 8.69 → 8.70 | ≈ no change to 1.01× faster | 33.4 → 33.4 | 0.0% |
| `houblix` · 1 sentence of 100k tokens | 77.5 → 76.4 | 1.01× faster (1.01× to 1.02×) | 91.5 → 91.5 | 0.0% |
| `houblix` · 100 sentences of 1k tokens | 16.1 → 15.9 | 1.01× faster | 93.1 → 93.1 | 0.0% |

## Running parsers: table back-end, monolithic API

`menhir --table`, linked with `menhirLib`, called through `Parser.main`.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 53.4 → 20.1 | 2.7× faster (2.6× to 2.7×) | 351 → 92.1 | -73.8% |
| `calc` · 100 sentences of 1k tokens | 54.2 → 20.8 | 2.6× faster | 351 → 92.6 | -73.7% |
| `calc-stratified` · 1 sentence of 100k tokens | 64.8 → 27.1 | 2.4× faster | 434 → 128 | -70.6% |
| `calc-stratified` · 100 sentences of 1k tokens | 65.8 → 27.6 | 2.4× faster (2.4× to 2.5×) | 435 → 128 | -70.5% |
| `json` · 1 sentence of 100k tokens | 85.6 → 47.8 | 1.80× faster (1.78× to 1.82×) | 415 → 130 | -68.7% |
| `json` · 100 sentences of 1k tokens | 61.6 → 24.3 | 2.5× faster (2.5× to 2.6×) | 416 → 131 | -68.6% |
| `houblix` · 1 sentence of 100k tokens | 153 → 99.5 | 1.53× faster (1.52× to 1.55×) | 497 → 186 | -62.6% |
| `houblix` · 100 sentences of 1k tokens | 79.7 → 33.1 | 2.4× faster (2.4× to 3.2×) | 495 → 188 | -62.1% |

## Running parsers: table back-end, incremental API

The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | 51.3 → 21.1 | 2.4× faster | 351 → 124 | -64.6% |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | 51.0 → 20.9 | 2.4× faster (2.4× to 2.5×) | 351 → 124 | -64.6% |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 50.7 → 32.0 | 1.59× faster (1.57× to 1.59×) | 351 → 311 | -11.4% |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | 66.6 → 27.4 | 2.4× faster | 434 → 160 | -63.2% |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | 64.4 → 27.6 | 2.3× faster (2.3× to 2.4×) | 434 → 160 | -63.2% |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 65.0 → 40.1 | 1.62× faster (1.60× to 1.63×) | 434 → 394 | -9.2% |
| `json` · `loop` · 1 sentence of 100k tokens | 87.4 → 50.9 | 1.72× faster (1.70× to 1.74×) | 415 → 162 | -61.0% |
| `json` · `loop_handle` · 1 sentence of 100k tokens | 86.7 → 49.9 | 1.73× faster (1.63× to 1.74×) | 415 → 162 | -61.0% |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 87.1 → 62.7 | 1.39× faster (1.34× to 1.41×) | 415 → 375 | -9.6% |
| `houblix` · `loop` · 1 sentence of 100k tokens | 161 → 113 | 1.43× faster (1.24× to 1.45×) | 497 → 218 | -56.1% |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | 157 → 106 | 1.49× faster (1.45× to 1.50×) | 497 → 218 | -56.1% |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 160 → 128 | 1.24× faster (1.22× to 1.27×) | 497 → 457 | -8.0% |

## Running parsers: GLR back-end, deterministic grammars

`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. Menhir reports no conflict in these grammars once their precedence declarations are applied, so the GLR parser has a single stack throughout.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 97.0 → 29.1 | 3.3× faster (3.3× to 3.4×) | 422 → 0.038 | -100.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 118 → 39.3 | 3.0× faster (3.0× to 3.1×) | 586 → 0.073 | -100.0% |
| `json` · 1 sentence of 100k tokens | 151 → 51.5 | 2.9× faster (2.5× to 3.0×) | 561 → 18.5 | -96.7% |
| `houblix` · 1 sentence of 100k tokens | 256 → 141 | 1.83× faster (1.79× to 1.87×) | 649 → 87.2 | -86.6% |

## Running parsers: GLR back-end, synthetic workloads

A grammar written for the purpose: a deterministic list, an ambiguous expression whose value is the number of its parse trees, and a mix of both. Its automaton is inflated by 2,000 unused alternatives; the first workload parses a 2-token input 20,000 times per pass and so measures the cost of starting a parse.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 5,503 → 39.2 | 141× faster (136× to 147×) | 49,108 → 328 | -99.3% |
| deterministic: 100,001 tokens | 77.2 → 21.0 | 3.7× faster (3.5× to 3.7×) | 441 → 0.007 | -100.0% |
| ambiguous: 100 operands, every bracketing valid | 297,200 → 76,953 | 3.9× faster (3.8× to 3.9×) | 138,785 → 72,069 | -48.1% |
| ambiguous: 100 operands, 16 padding tokens per operator | 79,263 → 10,852 | 7.3× faster (7.2× to 7.4×) | 19,346 → 9,259 | -52.1% |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | 192 → 68.0 | 2.8× faster (2.8× to 2.9×) | 895 → 568 | -36.6% |

## Syntax errors: detection and recovery

Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the expected token (and, through the incremental API, report its positions). Recovery: a grammar with an `error` production under `--strategy legacy`; the parser must skip each damaged line and still compute the right result.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | 11.9 → 11.9 | ≈ no change to 1.01× faster | 16.7 → 16.7 | 0.0% |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | 66.0 → 27.6 | 2.4× faster | 437 → 129 | -70.5% |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | 65.2 → 28.2 | 2.3× faster | 434 → 160 | -63.1% |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | 100.0 → 40.8 | 2.5× faster (2.4× to 2.5×) | 557 → 5.92 | -98.9% |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | 8.49 → 8.48 | ≈ no change to 1.01× faster | 32.8 → 32.8 | 0.0% |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | 59.1 → 23.1 | 2.6× faster | 418 → 130 | -69.0% |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | 58.8 → 23.7 | 2.5× faster (2.4× to 3.3×) | 406 → 158 | -61.0% |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | 88.5 → 35.7 | 2.5× faster | 519 → 32.1 | -93.8% |
| `recovery` · table · 4,000 lines, 773 with a syntax error | 69.8 → 27.0 | 2.6× faster | 488 → 158 | -67.7% |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | 67.2 → 27.6 | 2.4× faster (2.4× to 2.5×) | 488 → 188 | -61.5% |

## End to end: ocamllex lexer and source locations

JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic action stores `$loc`. The lexer's time is included; it is the same code for both builds.

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | 187 → 182 | ≈ no change to 1.04× faster | 194 → 194 | 0.0% |
| `json-text` · table · JSON text, 1.8 MB | 247 → 205 | 1.21× faster (1.20× to 1.22×) | 559 → 282 | -49.7% |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | 243 → 206 | 1.19× faster (1.17× to 1.20×) | 559 → 314 | -43.9% |
| `json-text` · GLR · JSON text, 1.8 MB | 363 → 263 | 1.37× faster (1.36× to 1.54×) | 681 → 193 | -71.6% |

## Rocq back-end: CompCert's C parser

`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each validator is also timed alone with `Time Eval vm_compute` and must return `true`.

| Workload | CPU time: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | 67.4 ms → 52.6 ms | 1.27× faster (1.25× to 1.32×) | **no** |
| `rocq c Parser.v`: checking the generated parser, proofs included | 20.88 s → 8.804 s | 2.4× faster (2.3× to 2.4×) | – |
| `safe_validator`: safety validator, `vm_compute` | 2.366 s → 65.0 ms | 36× faster (36× to 37×) | – |
| `complete_validator`: completeness validator, `vm_compute` | 4.494 s → 845.0 ms | 5.3× faster | – |

## Running parsers: code back-end at lower optimization levels

The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).

| Workload | Time (ns/token): baseline → candidate | Change | Allocation (bytes/token): baseline → candidate | Change |
| --- | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | 10.9 → 10.9 | ≈ no change | 46.3 → 46.3 | 0.0% |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | 10.5 → 10.5 | ≈ no change to 1.01× faster | 16.9 → 16.9 | 0.0% |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | 12.1 → 12.1 | ≈ 1.01× slower to no change | 69.6 → 69.6 | 0.0% |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | 11.5 → 11.4 | ≈ no change to 1.04× faster | 16.4 → 16.4 | 0.0% |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | 31.1 → 31.1 | ≈ 1.01× slower to no change | 73.4 → 73.4 | 0.0% |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | 25.4 → 25.4 | ≈ no change to 1.01× faster | 33.2 → 33.2 | 0.0% |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | 87.3 → 89.3 | 1.02× slower (1.01× to 1.03×) | 163 → 163 | 0.0% |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | 80.2 → 78.8 | ≈ no change to 1.03× faster | 91.5 → 91.5 | 0.0% |

## Size and compilation time of the generated parsers

The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the CPU time of that compilation.

| Workload | `ocamlopt -c` CPU time: baseline → candidate | Change | Size of `parser.ml`: baseline → candidate | Change | Size of `parser.o`: baseline → candidate | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code back-end | 27.8 ms → 26.6 ms | 1.05× faster | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 0 | 26.2 ms → 26.0 ms | 1.01× faster (1.01× to 1.05×) | 15.2 KiB → 15.3 KiB | +0.5% | 22.4 KiB → 22.4 KiB | 0.0% | **no** |
| `calc` · code back-end, -O 1 | 25.5 ms → 25.7 ms | no change (1.00× to 1.02×) | 14.6 KiB → 14.6 KiB | +0.5% | 23.2 KiB → 23.2 KiB | 0.0% | **no** |
| `calc` · GLR back-end | 25.7 ms → 29.8 ms | 1.16× slower (1.15× to 1.17×) | 12.0 KiB → 12.9 KiB | +8.1% | 23.7 KiB → 38.9 KiB | +64.4% | **no** |
| `calc` · table back-end | 25.2 ms → 25.4 ms | ≈ 1.02× slower to 1.05× faster | 14.4 KiB → 14.3 KiB | -0.4% | 18.5 KiB → 20.9 KiB | +12.7% | **no** |
| `calc-stratified` · code back-end | 27.6 ms → 28.0 ms | ≈ 1.01× slower to 1.04× faster | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 0 | 28.8 ms → 29.0 ms | ≈ 1.01× slower to 1.01× faster | 18.4 KiB → 18.5 KiB | +0.5% | 26.6 KiB → 26.6 KiB | 0.0% | **no** |
| `calc-stratified` · code back-end, -O 1 | 28.2 ms → 28.4 ms | ≈ no change to 1.04× faster | 17.0 KiB → 17.1 KiB | +0.6% | 27.0 KiB → 27.0 KiB | 0.0% | **no** |
| `calc-stratified` · GLR back-end | 26.9 ms → 30.8 ms | 1.15× slower (1.10× to 1.18×) | 13.6 KiB → 14.9 KiB | +9.1% | 25.6 KiB → 42.9 KiB | +67.6% | **no** |
| `calc-stratified` · table back-end | 26.3 ms → 25.9 ms | 1.02× faster (1.01× to 1.07×) | 17.2 KiB → 17.0 KiB | -1.4% | 19.5 KiB → 22.0 KiB | +12.6% | **no** |
| `houblix` · code back-end | 412.5 ms → 423.9 ms | 1.03× slower (1.02× to 1.03×) | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 0 | 441.7 ms → 450.6 ms | 1.02× slower | 451.1 KiB → 452.4 KiB | +0.3% | 454.0 KiB → 468.0 KiB | +3.1% | **no** |
| `houblix` · code back-end, -O 1 | 421.4 ms → 430.7 ms | 1.02× slower (1.01× to 1.02×) | 413.7 KiB → 414.9 KiB | +0.3% | 439.2 KiB → 452.7 KiB | +3.1% | **no** |
| `houblix` · GLR back-end | 256.8 ms → 315.6 ms | 1.24× slower (1.21× to 1.24×) | 420.7 KiB → 308.2 KiB | -26.7% | 359.1 KiB → 505.4 KiB | +40.7% | **no** |
| `houblix` · table back-end | 155.7 ms → 150.6 ms | 1.03× faster (1.02× to 1.04×) | 304.9 KiB → 296.3 KiB | -2.8% | 111.8 KiB → 117.9 KiB | +5.5% | **no** |
| `json` · code back-end | 32.6 ms → 31.9 ms | 1.03× faster (1.01× to 1.07×) | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · code back-end, -O 0 | 36.2 ms → 34.7 ms | 1.04× faster (1.00× to 1.04×) | 25.3 KiB → 25.4 KiB | +0.7% | 35.0 KiB → 35.0 KiB | 0.0% | **no** |
| `json` · code back-end, -O 1 | 31.3 ms → 31.3 ms | ≈ 1.01× slower to no change | 20.1 KiB → 20.3 KiB | +0.9% | 34.4 KiB → 34.4 KiB | 0.0% | **no** |
| `json` · GLR back-end | 30.6 ms → 38.0 ms | 1.24× slower (1.23× to 1.24×) | 22.5 KiB → 23.9 KiB | +6.3% | 33.4 KiB → 59.4 KiB | +77.9% | **no** |
| `json` · table back-end | 29.5 ms → 29.2 ms | ≈ 1.03× slower to 1.02× faster | 27.2 KiB → 26.3 KiB | -3.3% | 23.0 KiB → 25.7 KiB | +11.7% | **no** |
| `json-text` · code back-end | 34.9 ms → 34.0 ms | 1.01× faster (1.01× to 1.08×) | 21.9 KiB → 22.0 KiB | +0.8% | 35.1 KiB → 34.7 KiB | -1.0% | **no** |
| `json-text` · GLR back-end | 31.1 ms → 39.5 ms | 1.27× slower | 21.5 KiB → 23.6 KiB | +9.7% | 35.0 KiB → 60.9 KiB | +73.8% | **no** |
| `json-text` · table back-end | 29.9 ms → 29.9 ms | ≈ 1.01× slower to no change | 26.0 KiB → 25.1 KiB | -3.2% | 22.6 KiB → 25.3 KiB | +11.7% | **no** |
| `recovery` · table back-end, legacy strategy | 29.1 ms → 28.6 ms | 1.01× faster (1.01× to 1.02×) | 22.0 KiB → 21.5 KiB | -2.4% | 21.4 KiB → 23.9 KiB | +12.0% | **no** |
| `synthetic` · GLR back-end | 1.642 s → 1.537 s | 1.08× faster (1.07× to 1.09×) | 13.4 MiB → 9.01 MiB | -32.9% | 7.04 MiB → 4.60 MiB | -34.6% | **no** |

## Noise in this run

- `generator` suite, 20 series of time samples: (max − min) / median has median 2.8% and maximum 7.0%.
- `runtime` suite, 118 series of time samples: (max − min) / median has median 1.2% and maximum 34.6%.
- `rocq` suite, 8 series of time samples: (max − min) / median has median 2.0% and maximum 4.7%.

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
