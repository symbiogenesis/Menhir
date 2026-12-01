# Menhir performance comparison

- **Origin:** Local run on a developer machine that was shared with other compilation and test jobs at the time, so the timings are noisy; see the load average and the noise figures below.
- **Date:** 2026-12-01 20:35 UTC
- **Baseline:** `37749ba2` (Use OCaml 5.5.2 in [make versions].)
- **Candidate:** `c29e46f1` (ci: add performance benchmark workflow and runner scripts)
- **Machine and toolchain:** Intel(R) Core(TM) Ultra 7 268V (8 logical CPUs), Ubuntu 24.04.5 LTS under WSL2; OCaml 5.5.2, Dune 3.25.0, Rocq 9.3.0 with Stdlib 9.2.0
- **Load average (1 min) when the suite started and ended:** 9.99 and 7.27
- **Samples:** 7 per build and workload (3 for the compilation of generated parsers and of `Parser.v`)

## Summary

Change from baseline to candidate, aggregated over the workloads of each area. The fourth column counts the workloads where every pair of samples shows less time (faster), where the pairs disagree (unclear), where every pair shows more time (slower), and where both builds run the same executable, so that nothing can have changed; the latter count as 0% in the mean.

| Area | Workloads | Time: geometric mean (range) | Faster / unclear / slower / same executable | Other metrics: geometric mean (range) |
| --- | ---: | ---: | ---: | ---: |
| Generating parsers | 10 | -23.9% (-68.0% to +7.3%) | 5 / 5 / 0 / 0 | peak RSS: -16.2% (-53.6% to +11.2%) |
| Running parsers: code back-end | 8 | none: same executables | 0 / 0 / 0 / 8 | ns/token, fastest pass: none: same executables; bytes/token: 0.0% |
| Running parsers: table back-end, monolithic API | 8 | -23.1% (-31.6% to -7.8%) | 5 / 3 / 0 / 0 | ns/token, fastest pass: -23.6% (-29.7% to -7.9%); bytes/token: -38.6% (-42.7% to -34.0%) |
| Running parsers: table back-end, incremental API | 12 | -12.3% (-30.0% to +19.0%) | 2 / 10 / 0 / 0 | ns/token, fastest pass: -14.9% (-25.3% to +12.6%); bytes/token: -27.8% (-42.7% to 0.0%) |
| Running parsers: GLR back-end, deterministic grammars | 4 | -7.4% (-11.9% to -3.6%) | 0 / 4 / 0 / 0 | ns/token, fastest pass: -9.0% (-18.4% to -0.2%); bytes/token: -21.2% (-21.7% to -20.0%) |
| Running parsers: GLR back-end, synthetic workloads | 5 | -72.4% (-99.1% to -5.2%) | 4 / 1 / 0 / 0 | ns/token, fastest pass: -73.0% (-99.3% to +3.2%); bytes/token: -68.4% (-98.9% to -22.1%) |
| Syntax errors: detection and recovery | 10 | -18.8% (-32.0% to 0.0%) | 4 / 4 / 0 / 2 | ns/token, fastest pass: -18.3% (-29.4% to 0.0%); bytes/token: -29.9% (-41.1% to 0.0%) |
| End to end: ocamllex lexer and source locations | 4 | -2.5% (-12.8% to +12.3%) | 1 / 2 / 0 / 1 | ns/token, fastest pass: -3.5% (-13.3% to +3.2%); bytes/token: -18.9% (-28.1% to 0.0%) |
| Rocq back-end: CompCert's C parser | 4 | -66.1% (-97.1% to -1.6%) | 2 / 2 / 0 / 0 | – |

- Generated files, compared byte for byte: the builds differ in 1 of the 11 generator workloads (`menhir --rocq`: generating `Parser.v`).
- Generated files, compared byte for byte: the builds agree in all 25 parsers that the runtime workloads are built from.

## Method

Both builds are measured with the same compiler, inputs and flags. The samples of a workload are taken in pairs, one build right after the other, and the order alternates from pair to pair. A cell shows the median of the samples. A change is the median of the per-pair ratios of candidate to baseline, followed by the smallest and largest of these ratios in brackets: negative means that the candidate uses less.

A change is marked **≈** when the pairs do not all agree on its direction, or when there are fewer than 3 pairs; such a change cannot be told apart from noise. Conversely, if the samples were independent, a comparison of two identical builds would escape this mark by chance with probability 2/2^7 = 1.6% per row, and more often than that when the machine drifts, so a small unmarked change in a long table is weak evidence on its own. Allocation figures are deterministic and carry no range when all pairs agree.

Parser time is CPU time (user + system) spent in the timed parses, divided by the number of tokens consumed. A process makes several passes over its input: `ns/token` averages over all of them, and `ns/token, fastest pass` keeps the fastest one, which suffers less from interference by other processes but leaves out the major GC work that happens to fall in other passes. Every timed parse is verified: its semantic value is compared with a reference that was itself checked, and the amount of input consumed is checked. A failed verification aborts the suite.

Noise in this run, measured on its own samples:

- Control: 19 workloads run the very same executable in both builds, so the candidate cannot differ from the baseline there. What these workloads show is the noise that the other rows are subject to:
  - `ns/token`: the per-pair ratios range from -42.3% to +74.2%; the median ratio of a workload is off by 5.5% at the median and by 23.5% at worst; 0 of the 19 controls would have passed for a consistent change.
  - `ns/token, fastest pass`: the per-pair ratios range from -31.4% to +63.3%; the median ratio of a workload is off by 0.9% at the median and by 10.9% at worst; 0 of the 19 controls would have passed for a consistent change.
- `generator` suite, 20 series of time samples: (max − min) / median has median 38.9% and maximum 139.7%.
- `runtime` suite, 118 series of time samples: (max − min) / median has median 48.7% and maximum 136.9%.
- `rocq` suite, 8 series of time samples: (max − min) / median has median 46.8% and maximum 93.2%.

## Generating parsers

Time and memory of one run of `menhir` on a grammar of `test/static/good`. Both builds write to the same path, and the generated `.ml` and `.mli` files are compared byte for byte. For the code back-end, the semantic actions are first replaced with unit actions (`--only-preprocess-uu`) and the reply of OCaml's type inference is prepared beforehand, so the timed command is `menhir --infer-read-reply`.

| Workload | Baseline CPU time | Candidate CPU time | Change | Baseline peak RSS | Candidate peak RSS | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `sysver.mly` · `--table` | 11.67 s (9.897 s – 14.26 s) | 3.591 s (3.252 s – 4.913 s) | -68.0% (÷3.1) [-70.7%, -65.6%] | 462.3 MiB (462.1 MiB – 462.4 MiB) | 214.7 MiB (214.4 MiB – 214.8 MiB) | -53.6% (÷2.2) [-53.6%, -53.5%] | yes |
| `cca_cpp.mly` · `--table` | 25.38 s (20.24 s – 41.61 s) | 12.75 s (9.417 s – 19.04 s) | -49.8% [-68.9%, -46.2%] | 580.0 MiB (579.5 MiB – 580.3 MiB) | 379.3 MiB (379.1 MiB – 379.6 MiB) | -34.6% [-34.6%, -34.5%] | yes |
| `oxcaml.mly` · `--table` | 2.860 s (2.719 s – 3.203 s) | 1.999 s (1.865 s – 2.162 s) | -27.9% [-39.1%, -24.8%] | 85.9 MiB (85.8 MiB – 86.1 MiB) | 62.4 MiB (62.1 MiB – 62.5 MiB) | -27.5% [-27.6%, -27.4%] | yes |
| `ocaml.mly` · `--table` | 776.5 ms (678.9 ms – 870.2 ms) | 509.3 ms (476.4 ms – 533.8 ms) | -38.1% [-39.8%, -21.4%] | 37.5 MiB (37.3 MiB – 37.5 MiB) | 28.7 MiB (28.5 MiB – 28.8 MiB) | -23.4% [-23.7%, -23.1%] | yes |
| `oxcaml.mly` · code back-end | 19.03 s (15.34 s – 23.03 s) | 20.85 s (19.34 s – 24.10 s) | ≈ +5.8% [-9.5%, +27.7%] | 333.2 MiB (332.9 MiB – 333.3 MiB) | 317.3 MiB (317.2 MiB – 317.4 MiB) | -4.8% [-4.8%, -4.7%] | yes |
| `ocaml.mly` · code back-end | 3.925 s (2.890 s – 4.582 s) | 4.093 s (3.348 s – 4.397 s) | ≈ +7.3% [-9.1%, +40.7%] | 98.5 MiB (98.2 MiB – 98.6 MiB) | 93.6 MiB (93.4 MiB – 93.7 MiB) | -5.1% [-5.3%, -4.5%] | yes |
| `cca_fortran.mly` · code back-end | 4.552 s (4.160 s – 7.104 s) | 4.831 s (4.037 s – 5.709 s) | ≈ -1.2% [-19.6%, +7.8%] | 157.0 MiB (156.9 MiB – 157.3 MiB) | 152.3 MiB (152.2 MiB – 152.5 MiB) | -3.0% [-3.2%, -2.8%] | yes |
| `cca_fortran.mly` · `--GLR` | 3.567 s (2.496 s – 4.566 s) | 3.376 s (2.828 s – 3.803 s) | ≈ +3.1% [-30.3%, +44.2%] | 144.9 MiB (144.7 MiB – 145.1 MiB) | 161.1 MiB (160.9 MiB – 161.2 MiB) | +11.2% [+11.1%, +11.4%] | yes |
| `ocaml.mly` · `--GLR` | 624.9 ms (492.8 ms – 861.3 ms) | 487.6 ms (442.6 ms – 589.9 ms) | -19.1% [-38.9%, -4.6%] | 45.3 MiB (45.2 MiB – 45.3 MiB) | 45.7 MiB (45.5 MiB – 45.8 MiB) | +0.8% [+0.4%, +1.0%] | yes |
| `cryptolineParser.mly` · `--GLR` | 355.8 ms (258.0 ms – 755.1 ms) | 320.2 ms (242.9 ms – 537.5 ms) | ≈ -2.8% [-35.2%, +29.5%] | 28.8 MiB (28.7 MiB – 29.0 MiB) | 29.6 MiB (29.5 MiB – 29.7 MiB) | +3.0% [+2.1%, +3.1%] | yes |

| Workload | Build | wall time | output |
| --- | ---: | ---: | ---: |
| `sysver.mly` · `--table` | baseline | 12.29 s (10.41 s – 15.37 s) | 51.7 MiB |
| `sysver.mly` · `--table` | candidate | 3.631 s (3.409 s – 5.553 s) | 51.7 MiB |
| `cca_cpp.mly` · `--table` | baseline | 32.53 s (24.18 s – 55.14 s) | 25.1 MiB |
| `cca_cpp.mly` · `--table` | candidate | 14.34 s (13.15 s – 24.16 s) | 25.1 MiB |
| `oxcaml.mly` · `--table` | baseline | 4.091 s (3.177 s – 4.581 s) | 5.67 MiB |
| `oxcaml.mly` · `--table` | candidate | 2.537 s (2.126 s – 3.880 s) | 5.67 MiB |
| `ocaml.mly` · `--table` | baseline | 1.060 s (747.1 ms – 1.655 s) | 1.76 MiB |
| `ocaml.mly` · `--table` | candidate | 582.4 ms (494.7 ms – 1.074 s) | 1.76 MiB |
| `oxcaml.mly` · code back-end | baseline | 25.94 s (18.78 s – 36.75 s) | 17.3 MiB |
| `oxcaml.mly` · code back-end | candidate | 24.51 s (22.80 s – 35.76 s) | 17.3 MiB |
| `ocaml.mly` · code back-end | baseline | 6.676 s (4.845 s – 9.143 s) | 5.68 MiB |
| `ocaml.mly` · code back-end | candidate | 7.152 s (6.623 s – 8.251 s) | 5.68 MiB |
| `cca_fortran.mly` · code back-end | baseline | 9.333 s (8.095 s – 12.87 s) | 8.00 MiB |
| `cca_fortran.mly` · code back-end | candidate | 8.757 s (7.821 s – 11.96 s) | 8.00 MiB |
| `cca_fortran.mly` · `--GLR` | baseline | 5.999 s (4.815 s – 7.821 s) | 27.7 MiB |
| `cca_fortran.mly` · `--GLR` | candidate | 5.518 s (4.022 s – 8.342 s) | 27.7 MiB |
| `ocaml.mly` · `--GLR` | baseline | 751.1 ms (523.2 ms – 907.5 ms) | 3.36 MiB |
| `ocaml.mly` · `--GLR` | candidate | 608.7 ms (472.9 ms – 922.8 ms) | 3.36 MiB |
| `cryptolineParser.mly` · `--GLR` | baseline | 383.1 ms (274.4 ms – 999.1 ms) | 2.06 MiB |
| `cryptolineParser.mly` · `--GLR` | candidate | 350.5 ms (243.2 ms – 1.015 s) | 2.06 MiB |

## Running parsers: code back-end

The code back-end is Menhir's default. Tokens come from an array in memory, so the figures are those of the parser and of its semantic actions.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 21.3 (19.1 – 24.3) | 19.6 (18.2 – 22.3) | same executable (noise: -19.8% to +11.0%) | 11.8 (11.4 – 12.0) | 11.6 (11.5 – 12.0) | same executable (noise: -3.7% to +1.4%) | 16.8 | 16.8 | 0.0% |
| `calc` · 100 sentences of 1k tokens | 22.4 (20.2 – 30.4) | 29.4 (21.9 – 38.2) | same executable (noise: -3.3% to +59.5%) | 12.4 (12.2 – 12.5) | 12.3 (12.0 – 12.5) | same executable (noise: -2.0% to +0.6%) | 17.0 | 17.0 | 0.0% |
| `calc-stratified` · 1 sentence of 100k tokens | 23.8 (22.4 – 28.7) | 26.4 (23.3 – 43.8) | same executable (noise: -1.6% to +74.2%) | 12.8 (12.4 – 13.2) | 12.8 (12.5 – 13.2) | same executable (noise: -3.0% to +2.0%) | 16.3 | 16.3 | 0.0% |
| `calc-stratified` · 100 sentences of 1k tokens | 38.1 (29.2 – 48.0) | 40.5 (30.0 – 48.6) | same executable (noise: -9.0% to +25.5%) | 13.2 (12.8 – 14.6) | 13.1 (12.6 – 13.7) | same executable (noise: -7.0% to +2.5%) | 16.5 | 16.5 | 0.0% |
| `json` · 1 sentence of 100k tokens | 72.1 (61.4 – 82.9) | 58.7 (55.2 – 102) | same executable (noise: -26.4% to +44.5%) | 19.1 (17.8 – 22.3) | 18.4 (18.0 – 20.0) | same executable (noise: -10.2% to +3.3%) | 33.0 | 33.0 | 0.0% |
| `json` · 100 sentences of 1k tokens | 18.0 (14.9 – 22.7) | 19.6 (15.5 – 38.6) | same executable (noise: -16.7% to +70.1%) | 10.9 (10.6 – 11.2) | 11.1 (10.5 – 11.2) | same executable (noise: -4.0% to +4.9%) | 33.3 | 33.3 | 0.0% |
| `houblix` · 1 sentence of 100k tokens | 319 (254 – 341) | 301 (264 – 315) | same executable (noise: -15.5% to +11.7%) | 101 (87.2 – 148) | 95.9 (80.8 – 120) | same executable (noise: -26.7% to +12.5%) | 91.4 | 91.4 | 0.0% |
| `houblix` · 100 sentences of 1k tokens | 68.9 (57.5 – 110) | 95.1 (50.9 – 118) | same executable (noise: -11.5% to +66.0%) | 26.3 (24.1 – 33.0) | 26.4 (20.6 – 27.7) | same executable (noise: -20.0% to +2.7%) | 92.9 | 92.9 | 0.0% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | baseline | 46.9 (41.1 – 52.5) | 2.10 | 0.000 | 8.00 | 0 | 6.93 MiB | 13.0 MiB |
| `calc` · 1 sentence of 100k tokens | candidate | 51.0 (44.8 – 55.1) | 2.10 | 0.000 | 8.00 | 0 | 6.93 MiB | 13.0 MiB (12.9 MiB – 13.0 MiB) |
| `calc` · 100 sentences of 1k tokens | baseline | 44.6 (32.9 – 49.4) | 2.12 | 0.000 | 8.10 | 0 | 2.27 MiB | 7.65 MiB (7.60 MiB – 7.71 MiB) |
| `calc` · 100 sentences of 1k tokens | candidate | 34.0 (26.2 – 45.6) | 2.12 | 0.000 | 8.10 | 0 | 2.27 MiB | 7.67 MiB (7.61 MiB – 7.71 MiB) |
| `calc-stratified` · 1 sentence of 100k tokens | baseline | 42.0 (34.9 – 44.7) | 2.04 | 0.001 | 7.79 | 0 | 6.45 MiB | 12.0 MiB |
| `calc-stratified` · 1 sentence of 100k tokens | candidate | 37.9 (22.8 – 42.9) | 2.04 | 0.001 | 7.79 | 0 | 6.45 MiB | 12.0 MiB (11.9 MiB – 12.0 MiB) |
| `calc-stratified` · 100 sentences of 1k tokens | baseline | 26.3 (20.8 – 34.2) | 2.07 | 0.000 | 7.89 | 0 | 2.12 MiB | 7.52 MiB (7.44 MiB – 7.55 MiB) |
| `calc-stratified` · 100 sentences of 1k tokens | candidate | 24.7 (20.6 – 33.3) | 2.07 | 0.000 | 7.89 | 0 | 2.12 MiB | 7.52 MiB (7.45 MiB – 7.55 MiB) |
| `json` · 1 sentence of 100k tokens | baseline | 13.9 (12.1 – 16.3) | 4.14 | 1.61 | 17.0 | 2.37 | 19.5 MiB | 25.3 MiB (25.2 MiB – 25.3 MiB) |
| `json` · 1 sentence of 100k tokens | candidate | 17.0 (9.76 – 18.1) | 4.14 | 1.61 | 17.0 | 2.37 | 19.5 MiB | 25.3 MiB |
| `json` · 100 sentences of 1k tokens | baseline | 55.6 (44.1 – 67.3) | 4.17 | 0.019 | 15.9 | 0 | 6.94 MiB | 11.9 MiB (11.8 MiB – 11.9 MiB) |
| `json` · 100 sentences of 1k tokens | candidate | 51.0 (25.9 – 64.6) | 4.17 | 0.019 | 15.9 | 0 | 6.94 MiB | 11.9 MiB |
| `houblix` · 1 sentence of 100k tokens | baseline | 3.13 (2.93 – 3.94) | 11.4 | 6.81 | 46.2 | 5.07 | 40.9 MiB | 45.1 MiB (45.0 MiB – 45.1 MiB) |
| `houblix` · 1 sentence of 100k tokens | candidate | 3.33 (3.17 – 3.79) | 11.4 | 6.81 | 46.2 | 5.07 | 40.9 MiB | 45.0 MiB (45.0 MiB – 45.1 MiB) |
| `houblix` · 100 sentences of 1k tokens | baseline | 14.5 (9.06 – 17.4) | 11.6 | 0.161 | 44.4 | 0.104 | 24.1 MiB | 26.6 MiB |
| `houblix` · 100 sentences of 1k tokens | candidate | 10.5 (8.47 – 19.7) | 11.6 | 0.161 | 44.4 | 0.104 | 24.1 MiB | 26.6 MiB (26.6 MiB – 26.7 MiB) |

## Running parsers: table back-end, monolithic API

`menhir --table`, linked with `menhirLib`, called through `Parser.main`.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 103 (89.6 – 124) | 77.7 (70.1 – 130) | ≈ -26.6% [-37.4%, +7.0%] | 57.3 (55.0 – 71.9) | 40.8 (40.3 – 42.7) | -27.1% [-40.6%, -26.7%] | 350 | 201 | -42.7% |
| `calc` · 100 sentences of 1k tokens | 117 (108 – 140) | 91.8 (78.3 – 99.0) | -27.0% [-34.0%, -16.1%] | 56.4 (54.0 – 58.2) | 41.7 (40.9 – 42.5) | -25.9% [-28.5%, -22.8%] | 351 | 201 | -42.6% |
| `calc-stratified` · 1 sentence of 100k tokens | 145 (132 – 208) | 106 (91.2 – 129) | -29.7% [-47.5%, -11.5%] | 69.9 (67.7 – 90.5) | 51.9 (51.1 – 54.7) | -26.4% [-42.4%, -23.3%] | 434 | 266 | -38.8% |
| `calc-stratified` · 100 sentences of 1k tokens | 153 (114 – 193) | 113 (91.7 – 168) | -25.0% [-34.3%, -12.7%] | 73.5 (68.5 – 75.6) | 52.9 (51.2 – 55.9) | -27.2% [-29.8%, -24.3%] | 435 | 267 | -38.6% |
| `json` · 1 sentence of 100k tokens | 207 (158 – 265) | 143 (141 – 215) | ≈ -18.8% [-37.5%, +3.8%] | 90.4 (81.3 – 151) | 69.4 (64.9 – 90.7) | -21.4% [-52.9%, -0.5%] | 414 | 254 | -38.6% |
| `json` · 100 sentences of 1k tokens | 129 (107 – 148) | 87.6 (72.9 – 121) | -31.6% [-48.1%, -14.7%] | 67.5 (62.9 – 71.2) | 48.2 (46.3 – 49.9) | -29.7% [-32.9%, -22.4%] | 416 | 256 | -38.5% |
| `houblix` · 1 sentence of 100k tokens | 480 (408 – 562) | 408 (358 – 617) | ≈ -7.8% [-31.4%, +9.8%] | 259 (238 – 276) | 245 (197 – 377) | ≈ -7.9% [-17.3%, +46.1%] | 497 | 327 | -34.2% |
| `houblix` · 100 sentences of 1k tokens | 171 (143 – 230) | 135 (115 – 195) | -15.5% [-21.0%, -11.8%] | 96.7 (85.6 – 117) | 74.8 (64.7 – 85.0) | -21.4% [-36.3%, -10.7%] | 495 | 327 | -34.0% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | baseline | 9.68 (8.05 – 11.2) | 43.8 | 0.015 | 167 | 0 | 7.00 MiB | 13.1 MiB |
| `calc` · 1 sentence of 100k tokens | candidate | 12.9 (7.72 – 14.3) | 25.1 | 0.009 | 95.7 | 0 | 7.00 MiB | 13.1 MiB (13.0 MiB – 13.1 MiB) |
| `calc` · 100 sentences of 1k tokens | baseline | 8.54 (7.15 – 9.23) | 43.9 | 0.017 | 167 | 0 | 2.68 MiB | 8.05 MiB (8.02 MiB – 8.10 MiB) |
| `calc` · 100 sentences of 1k tokens | candidate | 10.9 (10.1 – 12.8) | 25.2 | 0.013 | 96.0 | 0 | 2.55 MiB | 7.94 MiB (7.89 MiB – 7.95 MiB) |
| `calc-stratified` · 1 sentence of 100k tokens | baseline | 6.88 (4.81 – 7.60) | 54.3 | 0.036 | 207 | 0 | 7.24 MiB | 12.9 MiB (12.8 MiB – 13.0 MiB) |
| `calc-stratified` · 1 sentence of 100k tokens | candidate | 9.42 (7.77 – 11.0) | 33.2 | 0.023 | 127 | 0 | 7.02 MiB | 12.6 MiB (12.6 MiB – 12.7 MiB) |
| `calc-stratified` · 100 sentences of 1k tokens | baseline | 6.56 (5.19 – 8.74) | 54.3 | 0.031 | 207 | 0 | 2.68 MiB | 8.09 MiB (8.03 MiB – 8.10 MiB) |
| `calc-stratified` · 100 sentences of 1k tokens | candidate | 8.88 (5.94 – 10.9) | 33.4 | 0.023 | 127 | 0 | 2.52 MiB | 7.91 MiB (7.89 MiB – 7.94 MiB) |
| `json` · 1 sentence of 100k tokens | baseline | 4.82 (3.77 – 6.34) | 51.8 | 2.29 | 199 | 3.09 | 20.6 MiB | 26.3 MiB (26.3 MiB – 26.4 MiB) |
| `json` · 1 sentence of 100k tokens | candidate | 7.00 (4.64 – 7.12) | 31.8 | 2.24 | 123 | 3.09 | 20.4 MiB | 26.2 MiB (26.1 MiB – 26.2 MiB) |
| `json` · 100 sentences of 1k tokens | baseline | 7.74 (6.77 – 9.37) | 51.9 | 0.259 | 199 | 0.688 | 9.22 MiB | 14.2 MiB (14.2 MiB – 14.3 MiB) |
| `json` · 100 sentences of 1k tokens | candidate | 11.4 (8.30 – 13.7) | 32.0 | 0.163 | 122 | 0.344 | 8.13 MiB | 13.2 MiB (13.0 MiB – 13.2 MiB) |
| `houblix` · 1 sentence of 100k tokens | baseline | 2.08 (1.78 – 2.45) | 62.1 | 8.50 | 240 | 6.56 | 40.6 MiB | 42.9 MiB (42.8 MiB – 42.9 MiB) |
| `houblix` · 1 sentence of 100k tokens | candidate | 2.45 (1.62 – 2.79) | 40.9 | 8.20 | 159 | 6.21 | 40.3 MiB | 42.5 MiB (42.5 MiB – 42.6 MiB) |
| `houblix` · 100 sentences of 1k tokens | baseline | 5.84 (4.34 – 6.99) | 61.9 | 0.852 | 236 | 1.04 | 24.5 MiB | 27.1 MiB (27.0 MiB – 27.1 MiB) |
| `houblix` · 100 sentences of 1k tokens | candidate | 7.40 (5.14 – 8.69) | 40.8 | 0.601 | 156 | 0.692 | 24.3 MiB | 26.8 MiB (26.7 MiB – 26.8 MiB) |

## Running parsers: the candidate's back-ends side by side

CPU time per token of the candidate build on the 100k-token sentences.

| Grammar (ns/token) | code | table | table, `loop` | table, `loop_handle` | table, manual loop | GLR |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` | 19.6 | 77.7 | 116 | 100 | 159 | 209 |
| `calc-stratified` | 26.4 | 106 | 120 | 113 | 135 | 250 |
| `houblix` | 301 | 408 | 307 | 417 | 316 | 875 |
| `json` | 58.7 | 143 | 155 | 112 | 258 | 528 |

## Running parsers: table back-end, incremental API

The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | 123 (105 – 189) | 116 (85.0 – 138) | ≈ -16.3% [-38.6%, +14.1%] | 55.0 (53.9 – 57.8) | 41.4 (40.3 – 42.9) | -25.3% [-28.4%, -20.5%] | 350 | 201 | -42.7% |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | 144 (127 – 174) | 100 (84.8 – 111) | -27.5% [-51.2%, -16.6%] | 53.1 (51.9 – 67.1) | 41.8 (40.2 – 42.0) | -22.3% [-37.4%, -19.1%] | 350 | 201 | -42.7% |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 148 (128 – 191) | 159 (123 – 207) | ≈ -2.5% [-29.3%, +45.3%] | 55.0 (53.3 – 162) | 51.9 (50.9 – 161) | -5.2% [-32.4%, -0.6%] | 350 | 350 | 0.0% |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | 180 (126 – 265) | 120 (97.8 – 176) | -30.0% [-44.8%, -7.5%] | 70.2 (69.4 – 71.8) | 52.8 (52.6 – 54.9) | -24.5% [-26.7%, -21.7%] | 434 | 266 | -38.8% |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | 138 (128 – 177) | 113 (91.6 – 146) | ≈ -25.4% [-31.2%, +5.8%] | 70.7 (67.7 – 74.1) | 54.6 (52.4 – 58.7) | -20.8% [-26.5%, -19.3%] | 434 | 266 | -38.8% |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 134 (129 – 154) | 135 (125 – 137) | ≈ -1.5% [-12.9%, +5.5%] | 71.1 (70.4 – 77.7) | 71.1 (70.6 – 80.2) | ≈ +0.9% [-8.9%, +11.0%] | 434 | 434 | 0.0% |
| `json` · `loop` · 1 sentence of 100k tokens | 207 (156 – 334) | 155 (120 – 275) | ≈ -15.6% [-56.4%, +28.7%] | 93.3 (87.4 – 205) | 74.5 (64.4 – 169) | ≈ -23.5% [-63.6%, +93.5%] | 414 | 254 | -38.6% |
| `json` · `loop_handle` · 1 sentence of 100k tokens | 144 (123 – 161) | 112 (99.8 – 251) | ≈ -17.6% [-28.7%, +69.8%] | 88.8 (82.6 – 91.9) | 72.3 (65.8 – 83.0) | -18.9% [-22.4%, -5.5%] | 414 | 254 | -38.6% |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 261 (154 – 351) | 258 (183 – 337) | ≈ +19.0% [-15.7%, +23.7%] | 93.4 (79.3 – 198) | 164 (80.5 – 208) | ≈ +12.6% [-6.1%, +146.6%] | 414 | 414 | 0.0% |
| `houblix` · `loop` · 1 sentence of 100k tokens | 326 (289 – 358) | 307 (278 – 338) | ≈ -5.7% [-17.9%, +6.6%] | 214 (177 – 244) | 181 (154 – 230) | ≈ -12.0% [-30.2%, +2.9%] | 497 | 327 | -34.2% |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | 391 (302 – 522) | 417 (262 – 453) | ≈ -13.2% [-31.6%, +17.0%] | 222 (188 – 355) | 201 (167 – 257) | ≈ -24.0% [-27.7%, +24.8%] | 497 | 327 | -34.2% |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | 351 (250 – 413) | 316 (282 – 555) | ≈ +0.7% [-22.5%, +34.4%] | 210 (160 – 237) | 182 (175 – 209) | ≈ -7.3% [-23.7%, +30.8%] | 497 | 497 | 0.0% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · `loop` · 1 sentence of 100k tokens | baseline | 8.15 (5.28 – 9.51) | 43.8 | 0.015 | 167 | 0 | 7.00 MiB | 13.1 MiB (13.0 MiB – 13.1 MiB) |
| `calc` · `loop` · 1 sentence of 100k tokens | candidate | 8.60 (7.24 – 11.8) | 25.1 | 0.009 | 95.7 | 0 | 7.00 MiB | 13.1 MiB (13.0 MiB – 13.1 MiB) |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | baseline | 6.94 (5.75 – 7.89) | 43.8 | 0.015 | 167 | 0 | 7.00 MiB | 13.1 MiB (13.0 MiB – 13.1 MiB) |
| `calc` · `loop_handle` · 1 sentence of 100k tokens | candidate | 9.97 (8.97 – 11.8) | 25.1 | 0.009 | 95.7 | 0 | 7.00 MiB | 13.1 MiB |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | baseline | 6.74 (5.24 – 7.80) | 43.8 | 0.015 | 167 | 0 | 7.00 MiB | 13.1 MiB |
| `calc` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | candidate | 6.27 (4.84 – 8.11) | 43.8 | 0.015 | 167 | 0 | 7.00 MiB | 13.1 MiB (13.0 MiB – 13.1 MiB) |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | baseline | 5.55 (3.78 – 7.93) | 54.3 | 0.036 | 207 | 0 | 7.24 MiB | 12.8 MiB (12.8 MiB – 13.1 MiB) |
| `calc-stratified` · `loop` · 1 sentence of 100k tokens | candidate | 8.34 (5.69 – 10.2) | 33.2 | 0.024 | 127 | 0 | 7.02 MiB | 12.7 MiB (12.6 MiB – 12.7 MiB) |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | baseline | 7.25 (5.66 – 7.82) | 54.3 | 0.036 | 207 | 0 | 7.24 MiB | 12.8 MiB (12.8 MiB – 13.1 MiB) |
| `calc-stratified` · `loop_handle` · 1 sentence of 100k tokens | candidate | 8.84 (6.85 – 10.9) | 33.2 | 0.023 | 127 | 0 | 6.99 MiB | 12.6 MiB (12.5 MiB – 12.7 MiB) |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | baseline | 7.45 (6.48 – 7.73) | 54.3 | 0.036 | 207 | 0 | 7.24 MiB | 12.8 MiB (12.8 MiB – 13.0 MiB) |
| `calc-stratified` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | candidate | 7.43 (7.32 – 7.97) | 54.3 | 0.036 | 207 | 0 | 7.24 MiB | 12.9 MiB (12.8 MiB – 13.0 MiB) |
| `json` · `loop` · 1 sentence of 100k tokens | baseline | 4.84 (2.99 – 6.39) | 51.8 | 2.29 | 199 | 3.09 | 20.6 MiB | 26.3 MiB (26.3 MiB – 26.4 MiB) |
| `json` · `loop` · 1 sentence of 100k tokens | candidate | 6.44 (3.64 – 8.30) | 31.8 | 2.24 | 123 | 3.09 | 20.5 MiB | 26.1 MiB (26.1 MiB – 26.2 MiB) |
| `json` · `loop_handle` · 1 sentence of 100k tokens | baseline | 6.96 (6.23 – 8.12) | 51.8 | 2.29 | 199 | 3.09 | 20.6 MiB | 26.3 MiB |
| `json` · `loop_handle` · 1 sentence of 100k tokens | candidate | 8.89 (3.98 – 10.0) | 31.8 | 2.23 | 123 | 3.09 | 20.4 MiB | 26.2 MiB |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | baseline | 3.83 (2.85 – 6.51) | 51.8 | 2.29 | 199 | 3.09 | 20.6 MiB | 26.3 MiB (26.2 MiB – 26.3 MiB) |
| `json` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | candidate | 3.88 (2.97 – 5.47) | 51.8 | 2.29 | 199 | 3.09 | 20.6 MiB | 26.3 MiB |
| `houblix` · `loop` · 1 sentence of 100k tokens | baseline | 3.07 (2.79 – 3.46) | 62.1 | 8.50 | 240 | 6.56 | 40.6 MiB | 42.8 MiB (41.9 MiB – 42.8 MiB) |
| `houblix` · `loop` · 1 sentence of 100k tokens | candidate | 3.25 (2.95 – 3.59) | 40.9 | 8.20 | 159 | 6.21 | 40.3 MiB | 42.5 MiB (40.6 MiB – 42.6 MiB) |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | baseline | 2.56 (1.92 – 3.31) | 62.1 | 8.50 | 240 | 6.56 | 40.6 MiB | 42.8 MiB |
| `houblix` · `loop_handle` · 1 sentence of 100k tokens | candidate | 2.40 (2.21 – 3.82) | 40.9 | 8.20 | 159 | 6.21 | 40.3 MiB | 42.5 MiB |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | baseline | 2.85 (2.42 – 3.99) | 62.1 | 8.50 | 240 | 6.56 | 40.6 MiB | 42.8 MiB (42.2 MiB – 42.9 MiB) |
| `houblix` · manual `offer`/`resume` loop · 1 sentence of 100k tokens | candidate | 3.16 (1.80 – 3.54) | 62.1 | 8.50 | 240 | 6.56 | 40.6 MiB | 42.9 MiB (40.8 MiB – 42.9 MiB) |

## Running parsers: GLR back-end, deterministic grammars

`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. Menhir reports no conflict in these grammars once their precedence declarations are applied, so the GLR parser has a single stack throughout.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | 233 (208 – 294) | 209 (181 – 258) | ≈ -11.9% [-23.3%, +14.5%] | 158 (113 – 181) | 147 (100 – 182) | ≈ -15.3% [-35.2%, +16.3%] | 420 | 329 | -21.7% |
| `calc-stratified` · 1 sentence of 100k tokens | 243 (226 – 452) | 250 (214 – 258) | ≈ -5.8% [-44.7%, +9.1%] | 183 (163 – 249) | 189 (162 – 203) | ≈ -0.6% [-24.3%, +16.2%] | 585 | 458 | -21.7% |
| `json` · 1 sentence of 100k tokens | 599 (549 – 641) | 528 (470 – 669) | ≈ -8.1% [-14.5%, +17.4%] | 430 (271 – 479) | 390 (373 – 494) | ≈ -0.2% [-21.4%, +43.9%] | 561 | 441 | -21.3% |
| `houblix` · 1 sentence of 100k tokens | 963 (704 – 1,221) | 875 (679 – 1,877) | ≈ -3.6% [-14.3%, +66.8%] | 704 (550 – 964) | 540 (410 – 722) | -18.4% [-41.8%, -7.0%] | 649 | 519 | -20.0% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · 1 sentence of 100k tokens | baseline | 4.30 (3.40 – 4.81) | 44.6 | 0.037 | 182 | 11.7 | 18.0 MiB | 24.5 MiB (24.4 MiB – 24.5 MiB) |
| `calc` · 1 sentence of 100k tokens | candidate | 4.79 (3.87 – 5.54) | 33.2 | 0.019 | 134 | 10.8 | 18.4 MiB | 25.5 MiB (25.4 MiB – 25.5 MiB) |
| `calc-stratified` · 1 sentence of 100k tokens | baseline | 4.12 (2.21 – 4.42) | 64.7 | 0.097 | 258 | 12.3 | 17.1 MiB | 25.1 MiB (25.0 MiB – 25.2 MiB) |
| `calc-stratified` · 1 sentence of 100k tokens | candidate | 4.00 (3.88 – 4.66) | 48.9 | 0.056 | 197 | 12.3 | 16.8 MiB | 24.3 MiB (24.2 MiB – 24.3 MiB) |
| `json` · 1 sentence of 100k tokens | baseline | 1.67 (1.56 – 1.82) | 61.9 | 2.40 | 241 | 10.3 | 26.5 MiB | 32.9 MiB (32.9 MiB – 33.0 MiB) |
| `json` · 1 sentence of 100k tokens | candidate | 1.89 (1.49 – 2.13) | 47.0 | 2.31 | 185 | 10.3 | 26.3 MiB | 33.5 MiB (33.4 MiB – 33.5 MiB) |
| `houblix` · 1 sentence of 100k tokens | baseline | 1.04 (0.819 – 1.42) | 72.9 | 11.5 | 287 | 12.1 | 43.3 MiB | 49.6 MiB (48.3 MiB – 49.6 MiB) |
| `houblix` · 1 sentence of 100k tokens | candidate | 1.14 (0.533 – 1.47) | 56.7 | 10.1 | 223 | 11.2 | 41.8 MiB | 48.1 MiB (46.2 MiB – 48.1 MiB) |

## Running parsers: GLR back-end, synthetic workloads

A grammar written for the purpose: a deterministic list, an ambiguous expression whose value is the number of its parse trees, and a mix of both. Its automaton is inflated by 2,000 unused alternatives; the first workload parses a 2-token input 20,000 times per pass and so measures the cost of starting a parse.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | 24,196 (19,658 – 36,613) | 211 (170 – 337) | -99.1% (÷112) [-99.4%, -98.8%] | 18,927 (16,749 – 23,259) | 126 (115 – 153) | -99.3% (÷151) [-99.5%, -99.1%] | 49,108 | 535 | -98.9% (÷92) |
| deterministic: 100,001 tokens | 251 (229 – 380) | 270 (184 – 346) | ≈ -5.2% [-25.3%, +17.6%] | 180 (153 – 195) | 172 (138 – 214) | ≈ +3.2% [-29.1%, +12.9%] | 441 | 343 | -22.1% |
| ambiguous: 100 operands, every bracketing valid | 926,551 (813,800 – 1,039,598) | 578,852 (512,790 – 919,749) | -36.7% [-45.2%, -11.5%] | 806,721 (777,363 – 883,637) | 543,891 (478,478 – 822,547) | -32.4% [-40.9%, -6.9%] | 138,127 | 104,154 | -24.6% |
| ambiguous: 100 operands, 16 padding tokens per operator | 216,627 (173,088 – 270,489) | 75,355 (57,787 – 91,606) | -65.3% (÷2.9) [-71.1%, -57.8%] | 180,865 (163,497 – 254,289) | 64,420 (51,629 – 84,206) | -64.4% (÷2.8) [-71.5%, -53.0%] | 19,066 | 12,954 | -32.1% |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | 442 (343 – 489) | 379 (298 – 424) | -13.4% [-21.0%, -0.7%] | 354 (315 – 409) | 304 (273 – 343) | -13.3% [-25.7%, -0.3%] | 895 | 645 | -27.9% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | baseline | 0.041 (0.027 – 0.051) | 81.5 | 4.69 | 176,940 | 88,470 | 1.87 MiB | 5.73 MiB (5.43 MiB – 5.85 MiB) |
| per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives | candidate | 4.74 (2.97 – 5.89) | 66.8 | 0.013 | 255 | 0 | 593.8 KiB | 6.55 MiB (6.45 MiB – 6.60 MiB) |
| deterministic: 100,001 tokens | baseline | 3.98 (2.63 – 4.37) | 47.0 | 0.006 | 215 | 40.0 | 5.73 MiB | 13.0 MiB (12.9 MiB – 13.1 MiB) |
| deterministic: 100,001 tokens | candidate | 3.70 (2.89 – 5.42) | 34.9 | 0.003 | 165 | 40.5 | 5.83 MiB | 12.8 MiB (12.6 MiB – 12.9 MiB) |
| ambiguous: 100 operands, every bracketing valid | baseline | 0.001 | 17,186 | 1,131 | 85,821 | 14,925 | 1.95 MiB | 8.24 MiB (8.08 MiB – 8.29 MiB) |
| ambiguous: 100 operands, every bracketing valid | candidate | 0.002 (0.001 – 0.002) | 12,871 | 456 | 54,726 | 7,463 | 1.73 MiB | 8.15 MiB (8.02 MiB – 8.22 MiB) |
| ambiguous: 100 operands, 16 padding tokens per operator | baseline | 0.005 (0.004 – 0.006) | 2,366 | 169 | 11,905 | 2,101 | 2.34 MiB | 8.56 MiB (8.43 MiB – 8.65 MiB) |
| ambiguous: 100 operands, 16 padding tokens per operator | candidate | 0.013 (0.011 – 0.017) | 1,597 | 79.1 | 6,723 | 1,120 | 2.03 MiB | 8.34 MiB (8.07 MiB – 8.46 MiB) |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | baseline | 2.26 (2.05 – 2.92) | 103 | 0.201 | 421 | 64.5 | 6.08 MiB | 13.4 MiB (13.3 MiB – 13.4 MiB) |
| into and out of ambiguity: 2,000 ambiguous islands of 5 operands between deterministic runs of 20 tokens | candidate | 2.64 (2.36 – 3.36) | 71.9 | 0.080 | 339 | 64.5 | 6.10 MiB | 13.5 MiB (13.4 MiB – 13.5 MiB) |

## Syntax errors: detection and recovery

Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the expected token (and, through the incremental API, report its positions). Recovery: a grammar with an `error` production under `--strategy legacy`; the parser must skip each damaged line and still compute the right result.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | 37.8 (29.3 – 58.6) | 47.6 (30.5 – 54.3) | same executable (noise: -7.3% to +47.4%) | 21.7 (20.2 – 22.8) | 21.7 (21.3 – 22.5) | same executable (noise: -2.1% to +6.5%) | 16.7 | 16.7 | 0.0% |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | 229 (192 – 266) | 189 (143 – 205) | ≈ -22.1% [-36.8%, +4.5%] | 128 (115 – 139) | 92.1 (88.0 – 97.9) | -24.8% [-36.8%, -23.3%] | 436 | 267 | -38.8% |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | 220 (177 – 234) | 165 (128 – 236) | ≈ -20.7% [-40.0%, +5.6%] | 129 (122 – 144) | 93.6 (88.0 – 101) | -24.4% [-36.3%, -22.2%] | 434 | 266 | -38.6% |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | 423 (309 – 650) | 363 (296 – 448) | ≈ -4.2% [-44.1%, +10.1%] | 249 (211 – 400) | 250 (194 – 283) | ≈ -7.8% [-51.4%, +18.6%] | 557 | 428 | -23.1% |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | 33.0 (28.8 – 35.3) | 32.6 (29.5 – 38.5) | same executable (noise: -7.5% to +20.7%) | 15.9 (15.6 – 17.5) | 16.5 (15.5 – 17.4) | same executable (noise: -2.8% to +6.4%) | 32.6 | 32.6 | 0.0% |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | 208 (189 – 262) | 144 (122 – 172) | -28.1% [-41.2%, -20.8%] | 103 (99.1 – 106) | 77.0 (75.6 – 81.3) | -24.5% [-28.3%, -19.0%] | 418 | 251 | -40.0% |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | 205 (159 – 279) | 116 (112 – 151) | -31.8% [-58.4%, -18.0%] | 100 (97.7 – 108) | 76.6 (74.7 – 79.7) | -22.9% [-27.0%, -20.9%] | 406 | 248 | -38.8% |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | 326 (257 – 448) | 341 (225 – 409) | ≈ -7.3% [-21.2%, +10.9%] | 183 (176 – 215) | 156 (146 – 193) | ≈ -14.5% [-31.6%, +9.7%] | 518 | 402 | -22.3% |
| `recovery` · table · 4,000 lines, 773 with a syntax error | 217 (173 – 305) | 151 (113 – 203) | -32.0% [-54.8%, -0.8%] | 114 (108 – 121) | 81.3 (77.3 – 84.9) | -29.4% [-32.2%, -27.2%] | 487 | 287 | -41.1% |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | 263 (164 – 288) | 179 (112 – 213) | -31.8% [-52.1%, -18.1%] | 117 (109 – 129) | 85.7 (80.3 – 113) | -27.7% [-31.7%, -3.6%] | 487 | 287 | -41.1% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | baseline | 26.4 (17.1 – 34.1) | 2.08 | 0.000 | 7.95 | 0 | 2.12 MiB | 7.51 MiB (7.50 MiB – 7.53 MiB) |
| `calc-stratified` · code · 100 damaged sentences of 1k tokens, 69 rejected | candidate | 21.0 (18.4 – 32.8) | 2.08 | 0.000 | 7.95 | 0 | 2.12 MiB | 7.53 MiB (7.52 MiB – 7.54 MiB) |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | baseline | 4.36 (3.76 – 5.20) | 54.6 | 0.031 | 208 | 0.237 | 2.93 MiB | 8.35 MiB (8.34 MiB – 8.39 MiB) |
| `calc-stratified` · table · 100 damaged sentences of 1k tokens, 69 rejected | candidate | 5.29 (4.89 – 6.99) | 33.4 | 0.023 | 127 | 0 | 2.77 MiB | 8.16 MiB (8.12 MiB – 8.19 MiB) |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | baseline | 4.54 (4.27 – 5.66) | 54.2 | 0.031 | 207 | 0.237 | 2.93 MiB | 8.35 MiB (8.31 MiB – 8.35 MiB) |
| `calc-stratified` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 69 rejected | candidate | 6.05 (4.24 – 7.78) | 33.3 | 0.022 | 127 | 0 | 2.68 MiB | 8.09 MiB (8.08 MiB – 8.12 MiB) |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | baseline | 2.36 (1.54 – 3.23) | 66.2 | 0.132 | 268 | 30.8 | 3.28 MiB | 8.68 MiB (8.62 MiB – 8.73 MiB) |
| `calc-stratified` · GLR · 100 damaged sentences of 1k tokens, 69 rejected | candidate | 2.75 (2.23 – 3.38) | 50.2 | 0.074 | 206 | 30.2 | 3.35 MiB | 8.67 MiB (8.65 MiB – 8.70 MiB) |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | baseline | 30.3 (28.3 – 34.7) | 4.08 | 0.014 | 15.6 | 0.109 | 2.83 MiB | 8.09 MiB (8.07 MiB – 8.12 MiB) |
| `json` · code · 100 damaged sentences of 1k tokens, 96 rejected | candidate | 30.6 (26.0 – 33.9) | 4.08 | 0.014 | 15.6 | 0.109 | 2.83 MiB | 8.10 MiB (8.07 MiB – 8.12 MiB) |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | baseline | 4.81 (3.82 – 5.29) | 52.2 | 0.188 | 200 | 1.82 | 3.11 MiB | 8.43 MiB (8.37 MiB – 8.45 MiB) |
| `json` · table · 100 damaged sentences of 1k tokens, 96 rejected | candidate | 6.94 (5.82 – 8.19) | 31.3 | 0.119 | 120 | 1.09 | 3.14 MiB | 8.41 MiB (8.41 MiB – 8.46 MiB) |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | baseline | 4.89 (3.58 – 6.28) | 50.7 | 0.184 | 194 | 1.82 | 3.11 MiB | 8.39 MiB (8.37 MiB – 8.43 MiB) |
| `json` · table, `loop_handle` · 100 damaged sentences of 1k tokens, 96 rejected | candidate | 8.61 (6.63 – 8.96) | 31.0 | 0.114 | 119 | 1.09 | 3.11 MiB | 8.42 MiB (8.41 MiB – 8.47 MiB) |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | baseline | 3.07 (2.23 – 3.89) | 61.4 | 0.346 | 253 | 37.3 | 2.74 MiB | 8.02 MiB (8.00 MiB – 8.05 MiB) |
| `json` · GLR · 100 damaged sentences of 1k tokens, 96 rejected | candidate | 2.93 (2.44 – 4.44) | 47.0 | 0.255 | 197 | 36.4 | 2.61 MiB | 7.89 MiB (7.88 MiB – 7.96 MiB) |
| `recovery` · table · 4,000 lines, 773 with a syntax error | baseline | 4.60 (3.28 – 5.77) | 60.9 | 0.010 | 232 | 0 | 3.83 MiB | 9.37 MiB (9.36 MiB – 9.39 MiB) |
| `recovery` · table · 4,000 lines, 773 with a syntax error | candidate | 6.60 (4.93 – 8.82) | 35.9 | 0.007 | 137 | 0 | 3.70 MiB | 9.32 MiB (9.31 MiB – 9.36 MiB) |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | baseline | 3.80 (3.47 – 6.11) | 60.9 | 0.010 | 232 | 0 | 3.83 MiB | 9.39 MiB (9.38 MiB – 9.42 MiB) |
| `recovery` · table, `loop` · 4,000 lines, 773 with a syntax error | candidate | 5.57 (4.69 – 8.96) | 35.9 | 0.007 | 137 | 0 | 3.70 MiB | 9.32 MiB (9.32 MiB – 9.35 MiB) |

## End to end: ocamllex lexer and source locations

JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic action stores `$loc`. The lexer's time is included; it is the same code for both builds.

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | 590 (477 – 767) | 672 (489 – 859) | same executable (noise: -16.8% to +54.2%) | 448 (390 – 628) | 494 (410 – 710) | same executable (noise: -12.2% to +63.3%) | 194 | 194 | 0.0% |
| `json-text` · table · JSON text, 1.8 MB | 842 (740 – 949) | 706 (682 – 1,023) | ≈ -7.8% [-26.9%, +27.6%] | 653 (624 – 752) | 641 (533 – 704) | ≈ -2.9% [-29.1%, +12.8%] | 559 | 402 | -28.1% |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | 882 (736 – 1,129) | 755 (666 – 812) | -12.8% [-39.1%, -5.2%] | 658 (612 – 832) | 601 (565 – 668) | ≈ -13.3% [-32.2%, +9.1%] | 559 | 402 | -28.1% |
| `json-text` · GLR · JSON text, 1.8 MB | 1,178 (965 – 1,414) | 1,323 (912 – 1,774) | ≈ +12.3% [-5.5%, +35.0%] | 1,035 (880 – 1,178) | 1,068 (826 – 1,383) | ≈ +3.2% [-8.2%, +23.1%] | 679 | 568 | -16.3% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `json-text` · code · JSON text, 1.8 MB | baseline | 1.69 (1.30 – 2.10) | 23.3 | 10.3 | 91.0 | 5.05 | 63.9 MiB | 65.8 MiB (65.7 MiB – 65.8 MiB) |
| `json-text` · code · JSON text, 1.8 MB | candidate | 1.49 (1.16 – 2.05) | 23.3 | 10.3 | 91.0 | 5.05 | 63.9 MiB | 65.8 MiB (65.7 MiB – 65.8 MiB) |
| `json-text` · table · JSON text, 1.8 MB | baseline | 1.19 (1.05 – 1.35) | 68.9 | 10.9 | 266 | 5.05 | 70.4 MiB | 72.2 MiB (72.1 MiB – 72.2 MiB) |
| `json-text` · table · JSON text, 1.8 MB | candidate | 1.42 (0.977 – 1.47) | 49.3 | 10.8 | 190 | 5.05 | 70.7 MiB | 72.4 MiB (72.4 MiB – 72.5 MiB) |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | baseline | 1.13 (0.886 – 1.36) | 68.9 | 10.9 | 266 | 5.05 | 70.4 MiB | 72.2 MiB (72.1 MiB – 72.2 MiB) |
| `json-text` · table, `loop_handle` · JSON text, 1.8 MB | candidate | 1.32 (1.23 – 1.50) | 49.3 | 10.8 | 190 | 5.05 | 70.6 MiB | 72.4 MiB (72.4 MiB – 72.5 MiB) |
| `json-text` · GLR · JSON text, 1.8 MB | baseline | 0.849 (0.707 – 1.04) | 75.8 | 13.7 | 340 | 8.98 | 89.0 MiB | 96.4 MiB (96.3 MiB – 96.4 MiB) |
| `json-text` · GLR · JSON text, 1.8 MB | candidate | 0.756 (0.564 – 1.10) | 62.0 | 13.5 | 289 | 7.86 | 89.0 MiB | 94.5 MiB |

## Running parsers: code back-end at lower optimization levels

The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).

| Workload | Baseline ns/token | Candidate ns/token | Change | Baseline ns/token, fastest pass | Candidate ns/token, fastest pass | Change | Baseline bytes/token | Candidate bytes/token | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | 26.1 (22.7 – 39.4) | 28.0 (26.2 – 36.6) | same executable (noise: -30.9% to +24.0%) | 12.0 (11.8 – 12.1) | 11.9 (11.6 – 12.2) | same executable (noise: -1.9% to +0.8%) | 46.1 | 46.1 | 0.0% |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | 23.2 (19.9 – 37.0) | 24.2 (20.3 – 34.3) | same executable (noise: -13.0% to +34.5%) | 11.2 (11.1 – 11.6) | 11.2 (10.7 – 11.5) | same executable (noise: -4.9% to +3.0%) | 16.8 | 16.8 | 0.0% |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | 26.4 (23.6 – 39.3) | 27.6 (23.8 – 33.6) | same executable (noise: -29.9% to +20.9%) | 14.3 (13.8 – 14.6) | 14.3 (14.0 – 14.5) | same executable (noise: -1.6% to +2.1%) | 69.5 | 69.5 | 0.0% |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | 22.0 (19.9 – 23.6) | 22.1 (21.5 – 32.6) | same executable (noise: -8.6% to +48.5%) | 12.8 (12.7 – 13.0) | 12.9 (12.7 – 12.9) | same executable (noise: -0.5% to +1.0%) | 16.3 | 16.3 | 0.0% |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | 91.7 (67.1 – 118) | 78.7 (61.5 – 121) | same executable (noise: -26.7% to +32.2%) | 27.1 (25.3 – 28.5) | 28.5 (24.4 – 30.9) | same executable (noise: -7.0% to +22.1%) | 73.3 | 73.3 | 0.0% |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | 84.3 (49.5 – 105) | 92.0 (48.9 – 95.1) | same executable (noise: -11.1% to +11.0%) | 19.5 (18.0 – 20.4) | 18.5 (17.5 – 20.0) | same executable (noise: -12.7% to +11.4%) | 33.0 | 33.0 | 0.0% |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | 204 (182 – 393) | 196 (165 – 227) | same executable (noise: -42.3% to +5.9%) | 108 (82.7 – 118) | 97.2 (77.0 – 134) | same executable (noise: -31.4% to +23.7%) | 163 | 163 | 0.0% |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | 159 (150 – 189) | 156 (142 – 190) | same executable (noise: -20.7% to +19.5%) | 74.5 (66.9 – 87.3) | 75.4 (67.9 – 82.6) | same executable (noise: -10.1% to +12.4%) | 91.4 | 91.4 | 0.0% |

| Workload | Build | Mtokens/s | minor words/token | promoted words/token | minor GCs/Mtoken | major GCs/Mtoken | peak major heap | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | baseline | 38.3 (25.4 – 44.0) | 5.77 | 0.001 | 22.0 | 0 | 6.93 MiB | 13.0 MiB (13.0 MiB – 13.1 MiB) |
| `calc` · code, `-O 0` · 1 sentence of 100k tokens | candidate | 35.8 (27.3 – 38.1) | 5.77 | 0.001 | 22.0 | 0 | 6.93 MiB | 13.0 MiB |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | baseline | 43.0 (27.0 – 50.2) | 2.10 | 0.000 | 8.00 | 0 | 6.93 MiB | 13.0 MiB (12.9 MiB – 13.0 MiB) |
| `calc` · code, `-O 1` · 1 sentence of 100k tokens | candidate | 41.3 (29.2 – 49.3) | 2.10 | 0.000 | 8.00 | 0 | 6.93 MiB | 13.0 MiB (12.9 MiB – 13.0 MiB) |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | baseline | 38.0 (25.5 – 42.4) | 8.69 | 0.003 | 33.2 | 0 | 6.61 MiB | 12.2 MiB (12.1 MiB – 12.2 MiB) |
| `calc-stratified` · code, `-O 0` · 1 sentence of 100k tokens | candidate | 36.2 (29.8 – 42.0) | 8.69 | 0.003 | 33.2 | 0 | 6.61 MiB | 12.2 MiB (12.1 MiB – 12.2 MiB) |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | baseline | 45.5 (42.4 – 50.3) | 2.04 | 0.001 | 7.79 | 0 | 6.45 MiB | 12.0 MiB (11.9 MiB – 12.0 MiB) |
| `calc-stratified` · code, `-O 1` · 1 sentence of 100k tokens | candidate | 45.3 (30.6 – 46.4) | 2.04 | 0.001 | 7.79 | 0 | 6.45 MiB | 12.0 MiB |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | baseline | 10.9 (8.49 – 14.9) | 9.16 | 1.94 | 36.3 | 2.78 | 19.8 MiB | 25.7 MiB (25.7 MiB – 25.8 MiB) |
| `json` · code, `-O 0` · 1 sentence of 100k tokens | candidate | 12.7 (8.25 – 16.3) | 9.16 | 1.94 | 36.3 | 2.78 | 19.8 MiB | 25.7 MiB (25.7 MiB – 25.8 MiB) |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | baseline | 11.9 (9.53 – 20.2) | 4.14 | 1.61 | 17.0 | 2.37 | 19.5 MiB | 25.3 MiB |
| `json` · code, `-O 1` · 1 sentence of 100k tokens | candidate | 10.9 (10.5 – 20.4) | 4.14 | 1.61 | 17.0 | 2.37 | 19.5 MiB | 25.3 MiB (25.2 MiB – 25.3 MiB) |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | baseline | 4.91 (2.54 – 5.49) | 20.4 | 7.56 | 80.6 | 5.59 | 40.9 MiB | 45.1 MiB (43.3 MiB – 45.1 MiB) |
| `houblix` · code, `-O 0` · 1 sentence of 100k tokens | candidate | 5.10 (4.41 – 6.08) | 20.4 | 7.56 | 80.6 | 5.59 | 40.9 MiB | 45.1 MiB (44.5 MiB – 45.1 MiB) |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | baseline | 6.27 (5.29 – 6.69) | 11.4 | 6.81 | 46.2 | 5.07 | 40.9 MiB | 45.1 MiB (45.0 MiB – 45.1 MiB) |
| `houblix` · code, `-O 1` · 1 sentence of 100k tokens | candidate | 6.40 (5.27 – 7.06) | 11.4 | 6.81 | 46.2 | 5.07 | 40.9 MiB | 45.0 MiB (45.0 MiB – 45.1 MiB) |

## Size and compilation time of the generated parsers

The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the CPU time of that compilation.

| Workload | Baseline `ocamlopt -c` CPU time | Candidate `ocamlopt -c` CPU time | Change | Baseline `parser.ml` | Candidate `parser.ml` | Change | Baseline `parser.o` | Candidate `parser.o` | Change | Identical output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calc` · code back-end | 73.1 ms (69.3 ms – 86.3 ms) | 71.4 ms (40.5 ms – 76.2 ms) | ≈ -2.2% [-53.0%, +9.9%] | 14.6 KiB | 14.6 KiB | 0.0% | 23.2 KiB | 23.2 KiB | 0.0% | yes |
| `calc` · code back-end, -O 0 | 80.3 ms (75.9 ms – 82.2 ms) | 70.1 ms (65.3 ms – 77.1 ms) | ≈ -14.7% [-18.7%, +1.7%] | 15.2 KiB | 15.2 KiB | 0.0% | 22.4 KiB | 22.4 KiB | 0.0% | yes |
| `calc` · code back-end, -O 1 | 83.0 ms (77.5 ms – 88.1 ms) | 85.6 ms (83.3 ms – 103.9 ms) | +10.4% [+0.3%, +18.0%] | 14.6 KiB | 14.6 KiB | 0.0% | 23.2 KiB | 23.2 KiB | 0.0% | yes |
| `calc` · GLR back-end | 100.1 ms (83.5 ms – 121.0 ms) | 94.2 ms (64.0 ms – 123.1 ms) | ≈ -22.1% [-36.1%, +47.4%] | 12.0 KiB | 12.0 KiB | 0.0% | 23.7 KiB | 23.6 KiB | -0.2% | yes |
| `calc` · table back-end | 92.1 ms (65.9 ms – 105.4 ms) | 110.7 ms (82.3 ms – 181.9 ms) | ≈ +5.0% [-10.6%, +176.1%] | 14.4 KiB | 14.4 KiB | 0.0% | 18.5 KiB | 18.5 KiB | -0.2% | yes |
| `calc-stratified` · code back-end | 74.5 ms (68.8 ms – 91.3 ms) | 71.6 ms (65.6 ms – 79.9 ms) | -4.7% [-12.4%, -3.9%] | 17.0 KiB | 17.0 KiB | 0.0% | 27.0 KiB | 27.0 KiB | 0.0% | yes |
| `calc-stratified` · code back-end, -O 0 | 66.4 ms (64.4 ms – 121.5 ms) | 85.2 ms (80.1 ms – 91.0 ms) | ≈ +20.7% [-29.9%, +41.4%] | 18.4 KiB | 18.4 KiB | 0.0% | 26.6 KiB | 26.6 KiB | 0.0% | yes |
| `calc-stratified` · code back-end, -O 1 | 86.3 ms (83.4 ms – 93.3 ms) | 75.0 ms (71.8 ms – 91.5 ms) | ≈ -16.8% [-19.5%, +9.7%] | 17.0 KiB | 17.0 KiB | 0.0% | 27.0 KiB | 27.0 KiB | 0.0% | yes |
| `calc-stratified` · GLR back-end | 82.0 ms (66.6 ms – 116.0 ms) | 83.4 ms (73.0 ms – 94.2 ms) | ≈ +9.5% [-28.1%, +15.0%] | 13.6 KiB | 13.6 KiB | 0.0% | 25.6 KiB | 25.6 KiB | -0.2% | yes |
| `calc-stratified` · table back-end | 77.2 ms (71.5 ms – 90.2 ms) | 64.2 ms (54.0 ms – 97.6 ms) | ≈ -28.9% [-30.0%, +36.6%] | 17.2 KiB | 17.2 KiB | 0.0% | 19.5 KiB | 19.5 KiB | -0.2% | yes |
| `houblix` · code back-end | 1.198 s (1.081 s – 1.322 s) | 1.310 s (1.132 s – 1.356 s) | ≈ +9.4% [-14.3%, +25.4%] | 413.7 KiB | 413.7 KiB | 0.0% | 439.2 KiB | 439.2 KiB | 0.0% | yes |
| `houblix` · code back-end, -O 0 | 1.280 s (1.209 s – 1.341 s) | 1.192 s (1.120 s – 1.503 s) | ≈ -6.8% [-7.3%, +12.1%] | 451.1 KiB | 451.1 KiB | 0.0% | 454.0 KiB | 454.0 KiB | 0.0% | yes |
| `houblix` · code back-end, -O 1 | 1.077 s (1.075 s – 1.191 s) | 1.102 s (1.084 s – 1.329 s) | ≈ +0.8% [-7.5%, +23.4%] | 413.7 KiB | 413.7 KiB | 0.0% | 439.2 KiB | 439.2 KiB | 0.0% | yes |
| `houblix` · GLR back-end | 608.5 ms (589.7 ms – 618.2 ms) | 589.4 ms (589.0 ms – 760.6 ms) | ≈ -0.1% [-4.6%, +25.0%] | 420.7 KiB | 420.7 KiB | 0.0% | 359.1 KiB | 359.1 KiB | 0.0% | yes |
| `houblix` · table back-end | 418.1 ms (363.4 ms – 463.0 ms) | 382.4 ms (377.5 ms – 405.9 ms) | ≈ -8.5% [-18.5%, +11.7%] | 304.9 KiB | 304.9 KiB | 0.0% | 111.8 KiB | 111.8 KiB | 0.0% | yes |
| `json` · code back-end | 83.3 ms (75.2 ms – 86.2 ms) | 85.0 ms (68.4 ms – 87.2 ms) | ≈ +1.1% [-18.0%, +13.1%] | 20.1 KiB | 20.1 KiB | 0.0% | 34.4 KiB | 34.4 KiB | 0.0% | yes |
| `json` · code back-end, -O 0 | 94.6 ms (86.3 ms – 116.5 ms) | 110.5 ms (97.1 ms – 122.9 ms) | ≈ +12.5% [-5.2%, +30.0%] | 25.3 KiB | 25.3 KiB | 0.0% | 35.0 KiB | 35.0 KiB | 0.0% | yes |
| `json` · code back-end, -O 1 | 89.7 ms (75.6 ms – 117.7 ms) | 70.9 ms (64.6 ms – 76.2 ms) | -15.0% [-45.1%, -6.2%] | 20.1 KiB | 20.1 KiB | 0.0% | 34.4 KiB | 34.4 KiB | 0.0% | yes |
| `json` · GLR back-end | 105.0 ms (82.1 ms – 106.9 ms) | 83.1 ms (82.4 ms – 95.4 ms) | ≈ -9.2% [-22.9%, +1.3%] | 22.5 KiB | 22.5 KiB | 0.0% | 33.4 KiB | 33.3 KiB | -0.1% | yes |
| `json` · table back-end | 68.0 ms (65.0 ms – 68.2 ms) | 78.6 ms (73.8 ms – 90.1 ms) | +20.9% [+8.6%, +32.3%] | 27.2 KiB | 27.2 KiB | 0.0% | 23.0 KiB | 22.9 KiB | -0.1% | yes |
| `json-text` · code back-end | 98.3 ms (80.3 ms – 103.7 ms) | 89.8 ms (74.6 ms – 96.4 ms) | ≈ -1.9% [-28.1%, +11.9%] | 21.9 KiB | 21.9 KiB | 0.0% | 35.1 KiB | 35.1 KiB | 0.0% | yes |
| `json-text` · GLR back-end | 82.4 ms (75.0 ms – 89.9 ms) | 73.8 ms (69.2 ms – 77.1 ms) | -10.5% [-14.2%, -7.8%] | 21.5 KiB | 21.5 KiB | 0.0% | 35.0 KiB | 35.0 KiB | -0.1% | yes |
| `json-text` · table back-end | 77.3 ms (76.3 ms – 78.1 ms) | 72.4 ms (63.4 ms – 111.8 ms) | ≈ -6.4% [-18.8%, +46.6%] | 26.0 KiB | 26.0 KiB | 0.0% | 22.6 KiB | 22.6 KiB | -0.1% | yes |
| `recovery` · table back-end, legacy strategy | 67.5 ms (65.2 ms – 73.2 ms) | 80.4 ms (70.9 ms – 81.7 ms) | ≈ +21.1% [-3.2%, +23.2%] | 22.0 KiB | 22.0 KiB | 0.0% | 21.4 KiB | 21.3 KiB | -0.1% | yes |
| `synthetic` · GLR back-end | 4.526 s (4.144 s – 6.503 s) | 4.963 s (4.217 s – 5.341 s) | ≈ +1.8% [-17.9%, +9.7%] | 13.4 MiB | 13.4 MiB | 0.0% | 7.04 MiB | 7.04 MiB | 0.0% | yes |

## Rocq back-end: CompCert's C parser

`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each validator is also timed alone with `Time Eval vm_compute` and must return `true`.

| Workload | Baseline CPU time | Candidate CPU time | Change | Identical output |
| --- | ---: | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | 150.6 ms (123.7 ms – 166.7 ms) | 144.2 ms (135.5 ms – 198.1 ms) | ≈ -1.6% [-15.2%, +24.2%] | **no** |
| `rocq c Parser.v`: checking the generated parser, proofs included | 50.35 s (47.22 s – 57.32 s) | 35.82 s (24.68 s – 37.20 s) | -35.1% [-47.7%, -28.9%] | – |
| `safe_validator`: safety validator, `vm_compute` | 5.416 s (4.189 s – 6.912 s) | 148.0 ms (133.0 ms – 271.0 ms) | -97.1% (÷35) [-97.6%, -95.8%] | – |
| `complete_validator`: completeness validator, `vm_compute` | 12.17 s (10.46 s – 16.63 s) | 8.658 s (7.584 s – 14.07 s) | ≈ -27.5% [-39.0%, +2.1%] | – |

| Workload | Build | wall time | peak RSS |
| --- | ---: | ---: | ---: |
| `menhir --rocq`: generating `Parser.v` | baseline | 152.1 ms (123.9 ms – 183.5 ms) | – |
| `menhir --rocq`: generating `Parser.v` | candidate | 147.0 ms (137.2 ms – 201.9 ms) | – |
| `rocq c Parser.v`: checking the generated parser, proofs included | baseline | 50.35 s (47.26 s – 57.99 s) | 1.01 GiB (1017.6 MiB – 1.01 GiB) |
| `rocq c Parser.v`: checking the generated parser, proofs included | candidate | 38.65 s (24.80 s – 38.76 s) | 845.5 MiB (838.9 MiB – 845.5 MiB) |
| `safe_validator`: safety validator, `vm_compute` | baseline | 5.416 s (4.188 s – 7.496 s) | – |
| `safe_validator`: safety validator, `vm_compute` | candidate | 149.0 ms (134.0 ms – 280.0 ms) | – |
| `complete_validator`: completeness validator, `vm_compute` | baseline | 12.19 s (10.46 s – 16.65 s) | – |
| `complete_validator`: completeness validator, `vm_compute` | candidate | 8.656 s (7.591 s – 14.07 s) | – |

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
