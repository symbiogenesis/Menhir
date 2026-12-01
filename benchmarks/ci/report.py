"""Statistics and Markdown rendering for the results of the performance suite.

Everything here is a pure function of the results (the JSON document that
run.py writes), so a report can be regenerated from a committed file.
"""

from dataclasses import dataclass
import math
import statistics
from typing import Callable

BASELINE = "baseline"
CANDIDATE = "candidate"


# ------------------------------------------------------------------------------
# Formatting.


def format_duration(seconds: float) -> str:
    """Format a duration adaptively across microseconds, milliseconds, and seconds."""
    if seconds < 1e-3:
        us = seconds * 1e6
        return f"{us:.2f} µs" if us < 10 else f"{us:.1f} µs"
    if seconds < 1.0:
        ms = seconds * 1e3
        return f"{ms:.2f} ms" if ms < 20 else f"{ms:.1f} ms"
    return f"{seconds:.3f} s" if seconds < 10 else f"{seconds:.2f} s"


def format_bytes(num_bytes: float) -> str:
    """Format a byte count using adaptive IEC binary units."""
    if num_bytes < 1024:
        return f"{num_bytes:.0f} B"
    for unit, scale in (("KiB", 1024), ("MiB", 1024**2), ("GiB", 1024**3)):
        value = num_bytes / scale
        if value < 1024 or unit == "GiB":
            return f"{value:.2f} {unit}" if value < 10 else f"{value:.1f} {unit}"
    return f"{num_bytes:.0f} B"


def format_number(value: float) -> str:
    """Format a nonnegative quantity with about three significant digits."""
    if value == 0:
        return "0"
    if value >= 100:
        return f"{value:,.0f}"
    if value >= 10:
        return f"{value:.1f}"
    if value >= 1:
        return f"{value:.2f}"
    return f"{value:.3f}"


def format_pct(ratio: float) -> str:
    """Format a ratio of candidate to baseline as a percentage change."""
    pct = 100.0 * (ratio - 1.0)
    if abs(pct) < 0.05:
        return "0.0%"
    return f"{pct:+.1f}%"


def format_factor(ratio: float) -> str:
    """Format a ratio that is far from 1 as a multiplication or a division."""
    factor = ratio if ratio >= 1 else 1 / ratio
    text = f"{factor:.0f}" if factor >= 20 else f"{factor:.1f}"
    return f"×{text}" if ratio >= 1 else f"÷{text}"


# ------------------------------------------------------------------------------
# Metrics. A metric maps a sample to a number, or to None if it is absent.


@dataclass(frozen=True)
class Metric:
    title: str
    value: Callable
    format: Callable
    # A noisy metric varies from run to run; its range is shown and tested.
    noisy: bool = True


def tokens(sample):
    return sample["tokens"] * sample["repeats"]


def words(sample, key):
    return sample[key] / tokens(sample)


def rss(sample, key="max_rss_kib"):
    kib = sample.get(key)
    return kib * 1024 if kib else None


NS_PER_TOKEN = Metric(
    "ns/token", lambda s: 1e9 * s["cpu_seconds"] / tokens(s), format_number)
MTOKENS_PER_SECOND = Metric(
    "Mtokens/s", lambda s: tokens(s) / s["cpu_seconds"] / 1e6, format_number)
# The fastest of the passes of a process is less sensitive to interference
# from other processes than the mean of its passes, which NS_PER_TOKEN uses.
FASTEST_PASS = Metric(
    "ns/token, fastest pass", lambda s: 1e9 * s["best_pass_cpu_seconds"] / s["tokens"],
    format_number)
BYTES_PER_TOKEN = Metric(
    "bytes/token",
    lambda s: (s["minor_words"] + s["major_words"] - s["promoted_words"])
    * s["word_bytes"] / tokens(s),
    format_number, noisy=False)
MINOR_WORDS = Metric(
    "minor words/token", lambda s: words(s, "minor_words"), format_number, noisy=False)
PROMOTED_WORDS = Metric(
    "promoted words/token", lambda s: words(s, "promoted_words"), format_number)
MINOR_COLLECTIONS = Metric(
    "minor GCs/Mtoken", lambda s: 1e6 * words(s, "minor_collections"), format_number)
MAJOR_COLLECTIONS = Metric(
    "major GCs/Mtoken", lambda s: 1e6 * words(s, "major_collections"), format_number)
TOP_HEAP = Metric(
    "peak major heap", lambda s: s["top_heap_words"] * s["word_bytes"], format_bytes)
PEAK_RSS = Metric("peak RSS", lambda s: rss(s, "peak_rss_kib"), format_bytes)

WALL = Metric("wall time", lambda s: s["wall_seconds"], format_duration)
CPU = Metric("CPU time", lambda s: s["cpu_seconds"], format_duration)
MAX_RSS = Metric("peak RSS", rss, format_bytes)
OUTPUT_SIZE = Metric("output", lambda s: s["output_bytes"], format_bytes, noisy=False)

COMPILE_CPU = Metric("`ocamlopt -c` CPU time", lambda s: s["compile_cpu_seconds"], format_duration)
ML_SIZE = Metric("`parser.ml`", lambda s: s["ml_bytes"], format_bytes, noisy=False)
OBJECT_SIZE = Metric("`parser.o`", lambda s: s["object_bytes"], format_bytes, noisy=False)


# ------------------------------------------------------------------------------
# Statistics.


@dataclass(frozen=True)
class Summary:
    """The median and the range of a list of numbers."""

    median: float
    low: float
    high: float
    count: int

    @property
    def spread(self) -> float:
        """The width of the range, relative to the median."""
        return (self.high - self.low) / self.median if self.median else 0.0


def summarize(values) -> Summary | None:
    values = [value for value in values if value is not None]
    if not values:
        return None
    return Summary(statistics.median(values), min(values), max(values), len(values))


def variant(workload: dict, metric: Metric, name: str) -> Summary | None:
    return summarize(metric.value(sample) for sample in workload["samples"].get(name, ()))


def ratio(workload: dict, metric: Metric) -> Summary | None:
    """The ratios of candidate to baseline, over the pairs of samples.

    Sample i of the candidate is paired with sample i of the baseline: they
    were taken one right after the other. The median of these ratios is the
    reported change; their range shows how far the pairs agree.
    """
    samples = workload["samples"]
    if BASELINE not in samples or CANDIDATE not in samples:
        return None
    ratios = []
    for before, after in zip(samples[BASELINE], samples[CANDIDATE]):
        before, after = metric.value(before), metric.value(after)
        if before is None or after is None:
            return None
        if before == after:
            ratios.append(1.0)
        elif before == 0:
            return None
        else:
            ratios.append(after / before)
    return summarize(ratios)


MINIMUM_PAIRS = 3


def faster(change: Summary) -> bool:
    """Whether every pair of samples shows a decrease, over enough pairs to mean something."""
    return change.count >= MINIMUM_PAIRS and change.high < 1.0


def slower(change: Summary) -> bool:
    """Whether every pair of samples shows an increase, over enough pairs to mean something."""
    return change.count >= MINIMUM_PAIRS and change.low > 1.0


def distinguishable(change: Summary) -> bool:
    """Whether the pairs of samples agree on the direction of the change."""
    return faster(change) or slower(change)


def geometric_mean(values) -> float:
    return math.exp(statistics.fmean(math.log(value) for value in values))


# ------------------------------------------------------------------------------
# Cells.


def cell(summary: Summary | None, metric: Metric, with_range: bool) -> str:
    if summary is None:
        return "–"
    text = metric.format(summary.median)
    if with_range and metric.noisy and summary.count > 1:
        low, high = metric.format(summary.low), metric.format(summary.high)
        if low != high:
            text += f" ({low} – {high})"
    return text


def same_executable(workload: dict) -> bool:
    """Whether both builds run this workload with one and the same executable.

    This happens when the two builds generate the same parser and the parser
    needs no runtime library. Such a workload is a control: the candidate
    cannot differ from the baseline, so whatever difference is measured is
    noise.
    """
    return workload["parameters"].get("executables_identical") is True


def change_cell(change: Summary | None, metric: Metric, control: bool = False) -> str:
    """Format a change: the median ratio, its range over the pairs, and a verdict.

    The mark ≈ means that the pairs of samples do not all agree on the
    direction of the change, so it cannot be told apart from noise.
    """
    if change is None:
        return "–"
    if control and metric.noisy:
        return f"same executable (noise: {format_pct(change.low)} to {format_pct(change.high)})"
    text = format_pct(change.median)
    if change.median <= 0.5 or change.median >= 2.0:
        text += f" ({format_factor(change.median)})"
    if format_pct(change.low) != format_pct(change.high):
        text += f" [{format_pct(change.low)}, {format_pct(change.high)}]"
    elif not metric.noisy:
        return text
    return text if distinguishable(change) else f"≈ {text}"


def table(header, rows) -> list:
    lines = ["| " + " | ".join(header) + " |"]
    lines.append("| " + " | ".join(["---"] + ["---:"] * (len(header) - 1)) + " |")
    lines += ["| " + " | ".join(row) + " |" for row in rows]
    return lines


def comparison_table(workloads, metrics, with_range: bool, first="Workload") -> list:
    """One row per workload. For every metric: baseline, candidate, change.

    A last column tells whether the builds generated identical files, for
    the workloads where this was checked.
    """
    identity = any("outputs_identical" in workload["parameters"] for workload in workloads)
    header = [first]
    for metric in metrics:
        header += [f"Baseline {metric.title}", f"Candidate {metric.title}", "Change"]
    if identity:
        header.append("Identical output")
    rows = []
    for workload in workloads:
        row = [workload["label"]]
        for metric in metrics:
            row += [
                cell(variant(workload, metric, BASELINE), metric, with_range),
                cell(variant(workload, metric, CANDIDATE), metric, with_range),
                change_cell(ratio(workload, metric), metric, same_executable(workload)),
            ]
        if identity:
            identical = workload["parameters"].get("outputs_identical")
            row.append("–" if identical is None else "yes" if identical else "**no**")
        rows.append(row)
    return table(header, rows)


def absolute_table(workloads, metrics, variants, first="Workload") -> list:
    """One row per workload and build, without a comparison."""
    several = len(variants) > 1
    header = [first] + (["Build"] if several else []) + [metric.title for metric in metrics]
    rows = []
    for workload in workloads:
        for name in variants:
            row = [workload["label"]] + ([name] if several else [])
            row += [cell(variant(workload, metric, name), metric, True) for metric in metrics]
            rows.append(row)
    return table(header, rows)


# ------------------------------------------------------------------------------
# The structure of a report.


@dataclass(frozen=True)
class Group:
    key: str
    title: str
    text: str
    metrics: tuple  # the metrics that are compared
    extra: tuple = ()  # more metrics, shown per build in the full report
    detail: bool = False  # whether the group is left out of the short report
    headline: str = ""  # how the group is named in the summary


RUNTIME = (NS_PER_TOKEN, FASTEST_PASS, BYTES_PER_TOKEN)
GC = (MTOKENS_PER_SECOND, MINOR_WORDS, PROMOTED_WORDS, MINOR_COLLECTIONS, MAJOR_COLLECTIONS,
      TOP_HEAP, PEAK_RSS)

GROUPS = (
    Group(
        "generator", "Generating parsers",
        "Time and memory of one run of `menhir` on a grammar of `test/static/good`. Both builds "
        "write to the same path, and the generated `.ml` and `.mli` files are compared byte for "
        "byte. For the code back-end, the semantic actions are first replaced with unit actions "
        "(`--only-preprocess-uu`) and the reply of OCaml's type inference is prepared beforehand, "
        "so the timed command is `menhir --infer-read-reply`.",
        (CPU, MAX_RSS), (WALL, OUTPUT_SIZE), headline="generating parsers",
    ),
    Group(
        "code", "Running parsers: code back-end",
        "The code back-end is Menhir's default. Tokens come from an array in memory, so the "
        "figures are those of the parser and of its semantic actions.",
        RUNTIME, GC, headline="code back-end parsers",
    ),
    Group(
        "table", "Running parsers: table back-end, monolithic API",
        "`menhir --table`, linked with `menhirLib`, called through `Parser.main`.",
        RUNTIME, GC, headline="table back-end parsers, monolithic API",
    ),
    Group(
        "incremental", "Running parsers: table back-end, incremental API",
        "The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and "
        "by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.",
        RUNTIME, GC, headline="table back-end parsers, incremental API",
    ),
    Group(
        "glr", "Running parsers: GLR back-end, deterministic grammars",
        "`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. "
        "Menhir reports no conflict in these grammars once their precedence declarations are "
        "applied, so the GLR parser has a single stack throughout.",
        RUNTIME, GC, headline="GLR parsers on deterministic grammars",
    ),
    Group(
        "glr-synthetic", "Running parsers: GLR back-end, synthetic workloads",
        "A grammar written for the purpose: a deterministic list, an ambiguous expression "
        "whose value is the number of its parse trees, and a mix of both. Its automaton is "
        "inflated by 2,000 unused alternatives; the first workload parses a 2-token input "
        "20,000 times per pass and so measures the cost of starting a parse.",
        RUNTIME, GC, headline="GLR parsers on synthetic workloads",
    ),
    Group(
        "errors", "Syntax errors: detection and recovery",
        "Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the "
        "expected token (and, through the incremental API, report its positions). Recovery: a "
        "grammar with an `error` production under `--strategy legacy`; the parser must skip "
        "each damaged line and still compute the right result.",
        RUNTIME, GC, headline="syntax error detection and recovery",
    ),
    Group(
        "end-to-end", "End to end: ocamllex lexer and source locations",
        "JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic "
        "action stores `$loc`. The lexer's time is included; it is the same code for both builds.",
        RUNTIME, GC, headline="end-to-end parsing with an ocamllex lexer",
    ),
    Group(
        "code-levels", "Running parsers: code back-end at lower optimization levels",
        "The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).",
        RUNTIME, GC, detail=True,
    ),
    Group(
        "artifacts", "Size and compilation time of the generated parsers",
        "The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the "
        "CPU time of that compilation.",
        (COMPILE_CPU, ML_SIZE, OBJECT_SIZE), detail=True,
    ),
    Group(
        "rocq", "Rocq back-end: CompCert's C parser",
        "`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled "
        "with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each "
        "validator is also timed alone with `Time Eval vm_compute` and must return `true`.",
        (CPU,), (WALL, MAX_RSS), headline="Rocq back-end",
    ),
)


def workloads_of(results: dict, group: Group, detail: bool) -> list:
    return [
        workload for workload in results["workloads"]
        if workload["group"] == group.key and (detail or not workload["detail"])
    ]


def variants_of(results: dict) -> list:
    return list(results["builds"])


def comparing(results: dict) -> bool:
    return len(results["builds"]) == 2


# ------------------------------------------------------------------------------
# Summaries across workloads.


@dataclass(frozen=True)
class Aggregate:
    """The changes of one metric across the workloads of a group."""

    count: int
    mean: float  # geometric mean of the per-workload median ratios
    low: float  # smallest per-workload median ratio
    high: float  # largest per-workload median ratio
    better: int  # workloads where every pair shows a decrease
    worse: int  # workloads where every pair shows an increase
    controls: int  # workloads where both builds run the same executable

    @property
    def unclear(self) -> int:
        return self.count - self.better - self.worse - self.controls


def aggregate(workloads, metric: Metric) -> Aggregate | None:
    """Aggregate the changes of a metric. A control counts as no change at all."""
    medians, better, worse, controls = [], 0, 0, 0
    for workload in workloads:
        change = ratio(workload, metric)
        if change is None:
            continue
        if metric.noisy and same_executable(workload):
            medians.append(1.0)
            controls += 1
        else:
            medians.append(change.median)
            if metric.noisy:
                better += faster(change)
                worse += slower(change)
            else:
                better += change.high < 1.0
                worse += change.low > 1.0
    if not medians:
        return None
    return Aggregate(
        len(medians), geometric_mean(medians), min(medians), max(medians),
        better, worse, controls,
    )


def aggregate_cell(summary: Aggregate | None) -> str:
    if summary is None:
        return "–"
    if summary.controls == summary.count:
        return "none: same executables"
    text = format_pct(summary.mean)
    if summary.count > 1 and format_pct(summary.low) != format_pct(summary.high):
        text += f" ({format_pct(summary.low)} to {format_pct(summary.high)})"
    return text


def summary_table(results: dict) -> list:
    """One row per group: how the group's main metrics changed across its workloads."""
    header = ["Area", "Workloads", "Time: geometric mean (range)",
              "Faster / unclear / slower / same executable",
              "Other metrics: geometric mean (range)"]
    rows = []
    for group in GROUPS:
        workloads = workloads_of(results, group, detail=False)
        if not workloads or group.detail:
            continue
        time = aggregate(workloads, group.metrics[0])
        if time is None:
            continue
        others = "; ".join(
            f"{metric.title}: {aggregate_cell(aggregate(workloads, metric))}"
            for metric in group.metrics[1:]
        )
        rows.append([
            group.title, str(time.count), aggregate_cell(time),
            f"{time.better} / {time.unclear} / {time.worse} / {time.controls}", others or "–",
        ])
    return table(header, rows)


def controls(results: dict) -> list:
    """What the workloads that run the same executable in both builds say about noise."""
    lines = []
    for metric in (NS_PER_TOKEN, FASTEST_PASS):
        changes = []
        for workload in results["workloads"]:
            if same_executable(workload):
                change = ratio(workload, metric)
                if change is not None:
                    changes.append(change)
        if not changes:
            return []
        if not lines:
            lines.append(
                f"- Control: {len(changes)} workloads run the very same executable in both "
                "builds, so the candidate cannot differ from the baseline there. What these "
                "workloads show is the noise that the other rows are subject to:"
            )
        medians = sorted(abs(change.median - 1.0) for change in changes)
        fooled = sum(distinguishable(change) for change in changes)
        lines.append(
            f"  - `{metric.title}`: the per-pair ratios range from "
            f"{format_pct(min(c.low for c in changes))} to "
            f"{format_pct(max(c.high for c in changes))}; the median ratio of a workload is off "
            f"by {100 * statistics.median(medians):.1f}% at the median and by "
            f"{100 * medians[-1]:.1f}% at worst; {fooled} of the {len(changes)} controls would "
            "have passed for a consistent change."
        )
    return lines


def noise(results: dict) -> list:
    """For every suite, the run-to-run spread of the time samples of each build."""
    lines = controls(results)
    for suite in ("generator", "runtime", "rocq"):
        spreads = []
        for group in GROUPS:
            if group.key == "artifacts":
                continue
            for workload in results["workloads"]:
                if workload["suite"] == suite and workload["group"] == group.key:
                    for name in variants_of(results):
                        summary = variant(workload, group.metrics[0], name)
                        if summary is not None and summary.count > 1:
                            spreads.append(summary.spread)
        if spreads:
            lines.append(
                f"- `{suite}` suite, {len(spreads)} series of time samples: (max − min) / median "
                f"has median {100 * statistics.median(spreads):.1f}% and maximum "
                f"{100 * max(spreads):.1f}%."
            )
    return lines


# ------------------------------------------------------------------------------
# Provenance.


def short(commit) -> str:
    return commit[:8] if commit else "unknown"


def describe_build(build: dict) -> str:
    text = f"`{short(build['commit'])}`"
    if build.get("modified"):
        text += " with local modifications"
    if build.get("subject"):
        text += f" ({build['subject']})"
    return text


def describe_environment(results: dict) -> str:
    env = results["environment"]
    system = env.get("distribution") or env.get("system") or "unknown system"
    if env.get("virtualization"):
        system += f" under {env['virtualization']}"
    cpu = env.get("cpu_model") or env.get("machine") or "unknown CPU"
    tools = f"OCaml {env.get('ocaml')}, Dune {env.get('dune')}"
    if any(workload["suite"] == "rocq" for workload in results["workloads"]):
        tools += f", Rocq {env.get('rocq')}"
        if env.get("rocq_stdlib"):
            tools += f" with Stdlib {env['rocq_stdlib']}"
    return f"{cpu} ({env.get('cpu_count')} logical CPUs), {system}; {tools}"


def provenance(results: dict) -> list:
    builds = results["builds"]
    method = results["method"]
    lines = []
    if results.get("provenance"):
        lines.append(f"- **Origin:** {results['provenance']}")
    lines.append(f"- **Date:** {results['date']}")
    if comparing(results):
        lines.append(f"- **Baseline:** {describe_build(builds[BASELINE])}")
    lines.append(f"- **Candidate:** {describe_build(builds[CANDIDATE])}")
    lines.append(f"- **Machine and toolchain:** {describe_environment(results)}")
    load = results.get("load_average")
    if load:
        lines.append(
            "- **Load average (1 min) when the suite started and ended:** "
            f"{load['start'][0]:.2f} and {load['end'][0]:.2f}"
        )
    lines.append(
        f"- **Samples:** {method['runs']} per build and workload "
        f"({method['heavy_runs']} for the compilation of generated parsers and of `Parser.v`)"
    )
    return lines


def method(results: dict) -> list:
    runs = results["method"]["runs"]
    lines = []
    if comparing(results):
        lines += [
            "Both builds are measured with the same compiler, inputs and flags. The samples of "
            "a workload are taken in pairs, one build right after the other, and the order "
            "alternates from pair to pair. A cell shows the median of the samples. A change is "
            "the median of the per-pair ratios of candidate to baseline, followed by the smallest "
            "and largest of these ratios in brackets: negative means that the candidate uses "
            "less.",
            "",
            "A change is marked **≈** when the pairs do not all agree on its direction, or when "
            f"there are fewer than {MINIMUM_PAIRS} pairs; such a change cannot be told apart "
            "from noise. Conversely, if the samples were independent, a comparison of two "
            "identical builds would escape this mark by chance with probability "
            f"2/2^{runs} = {100 * 2 / 2**runs:.1f}% per row, and more often than that when the "
            "machine drifts, so a small unmarked change in a long table is weak evidence on its "
            "own. Allocation figures are deterministic and carry no range when all pairs agree.",
        ]
    else:
        lines += [
            "A cell shows the median of the samples and, in parentheses, the smallest and the "
            "largest sample.",
        ]
    lines += [
        "",
        "Parser time is CPU time (user + system) spent in the timed parses, divided by the "
        "number of tokens consumed. A process makes several passes over its input: `ns/token` "
        "averages over all of them, and `ns/token, fastest pass` keeps the fastest one, which "
        "suffers less from interference by other processes but leaves out the major GC work "
        "that happens to fall in other passes. Every timed parse is verified: its semantic "
        "value is compared with a reference that was itself checked, and the amount of input "
        "consumed is checked. A failed verification aborts the suite.",
    ]
    return lines


# ------------------------------------------------------------------------------
# Notes that depend on the data.


def identity_notes(results: dict) -> list:
    """What the byte-for-byte comparison of the generated files found."""
    if not comparing(results):
        return []
    lines = []
    for what, artifacts in (
        ("generator workloads", False),
        ("parsers that the runtime workloads are built from", True),
    ):
        checked = [
            workload for workload in results["workloads"]
            if "outputs_identical" in workload["parameters"]
            and (workload["group"] == "artifacts") == artifacts
        ]
        different = [w for w in checked if not w["parameters"]["outputs_identical"]]
        if not checked:
            continue
        if different:
            lines.append(
                f"- Generated files, compared byte for byte: the builds differ in "
                f"{len(different)} of the {len(checked)} {what} ("
                + "; ".join(workload["label"] for workload in different) + ")."
            )
        else:
            lines.append(
                f"- Generated files, compared byte for byte: the builds agree in all "
                f"{len(checked)} {what}."
            )
    return lines


def verification_notes(results: dict) -> list:
    methods = {}
    for workload in results["workloads"]:
        check = workload.get("verification")
        if check:
            methods.setdefault(check["method"], set()).add(workload["parameters"]["grammar"])
    if not methods:
        return []
    lines = ["How the reference results are checked:", ""]
    for name, grammars in sorted(methods.items()):
        lines.append(f"- {name}: " + ", ".join(f"`{g}`" for g in sorted(grammars)))
    lines += [
        "",
        "In addition, for every grammar and input, the digest of the verified results must be "
        "the same for all back-ends, APIs and builds.",
    ]
    return lines


def input_notes(results: dict) -> list:
    seen = {}
    for workload in results["workloads"]:
        parameters = workload["parameters"]
        if "input_description" in parameters and parameters["grammar"] != "synthetic":
            key = (parameters["input"], parameters["input_description"])
            seen.setdefault(key, set()).add(parameters["grammar"])
    if not seen:
        return []
    lines = ["Inputs:", ""]
    for (_, description), grammars in sorted(seen.items()):
        lines.append(f"- {', '.join(f'`{g}`' for g in sorted(grammars))}: {description}")
    return lines


# ------------------------------------------------------------------------------
# Reports.


def group_section(results: dict, group: Group, full: bool, level: str) -> list:
    workloads = workloads_of(results, group, detail=full)
    if not workloads:
        return []
    lines = [f"{level} {group.title}", "", group.text, ""]
    if not comparing(results):
        lines += absolute_table(workloads, group.metrics + group.extra, variants_of(results))
        return lines + [""]
    lines += comparison_table(workloads, group.metrics, full)
    lines.append("")
    if full and group.extra:
        lines += absolute_table(workloads, group.extra, variants_of(results))
        lines.append("")
    return lines


def side_by_side(results: dict) -> list:
    """The candidate's back-ends and APIs, side by side, on the large inputs."""
    columns = (
        ("code", "monolithic", "code"),
        ("table", "monolithic", "table"),
        ("table", "loop", "table, `loop`"),
        ("table", "loop-handle", "table, `loop_handle`"),
        ("table", "manual", "table, manual loop"),
        ("glr", "glr", "GLR"),
    )
    index = {}
    for workload in results["workloads"]:
        parameters = workload["parameters"]
        if workload["suite"] == "runtime" and parameters.get("input") == "large":
            key = (parameters["grammar"], parameters["generation"], parameters["api"])
            index[key] = workload
    grammars = sorted({grammar for grammar, _, _ in index})
    rows = []
    for grammar in grammars:
        row = [f"`{grammar}`"]
        for generation, api, _ in columns:
            workload = index.get((grammar, generation, api))
            summary = variant(workload, NS_PER_TOKEN, CANDIDATE) if workload else None
            row.append(cell(summary, NS_PER_TOKEN, False))
        rows.append(row)
    if not rows:
        return []
    return table(["Grammar (ns/token)"] + [title for _, _, title in columns], rows)


def render(results: dict, full: bool, level: str = "##") -> list:
    """The body of a report: summary, method, and one section per group."""
    lines = []
    if comparing(results):
        lines += [f"{level} Summary", ""]
        lines += [
            "Change from baseline to candidate, aggregated over the workloads of each area. "
            "The fourth column counts the workloads where every pair of samples shows less time "
            "(faster), where the pairs disagree (unclear), where every pair shows more time "
            "(slower), and where both builds run the same executable, so that nothing can "
            "have changed; the latter count as 0% in the mean.",
            "",
        ]
        lines += summary_table(results)
        lines.append("")
        notes = identity_notes(results)
        if notes:
            lines += notes + [""]
    lines += [f"{level} Method", ""]
    lines += method(results)
    lines.append("")
    spread = noise(results)
    if spread:
        lines += ["Noise in this run, measured on its own samples:", ""] + spread + [""]
    for group in GROUPS:
        if group.detail and not full:
            continue
        lines += group_section(results, group, full, level)
        if group.key == "table" and full:
            matrix = side_by_side(results)
            if matrix:
                lines += [
                    f"{level} Running parsers: the candidate's back-ends side by side", "",
                    "CPU time per token of the candidate build on the 100k-token sentences.", "",
                ] + matrix + [""]
    if full:
        for notes in (verification_notes(results), input_notes(results)):
            if notes:
                lines += notes + [""]
    return lines


def render_summary(results: dict) -> str:
    """The full report, as a Markdown document."""
    title = "Menhir performance comparison" if comparing(results) else "Menhir performance"
    lines = [f"# {title}", ""]
    lines += provenance(results)
    lines.append("")
    lines += render(results, full=True)
    return "\n".join(lines).rstrip() + "\n"
