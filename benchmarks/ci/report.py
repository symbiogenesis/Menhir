"""Statistics and Markdown rendering for the results of the performance suite.

Everything here is a pure function of the results (the JSON document that
run.py writes), so a report can be regenerated from a committed file.

Two documents are rendered from the same statistics: a short overview, which
readme.py places in the README, and a detailed report, which shows every
workload.
"""

from dataclasses import dataclass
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


def format_factor(factor: float) -> str:
    """Format a factor that is at least 1: `1.30×`, `3.1×`, `35×`."""
    if factor >= 9.95:
        return f"{factor:.0f}×"
    if factor >= 1.995:
        return f"{factor:.1f}×"
    return f"{factor:.2f}×"


NO_CHANGE = "no change"


def format_speed(ratio: float) -> str:
    """Format a ratio of candidate time to baseline time as a speed factor.

    Half the time is `2.0× faster`; twice the time is `2.0× slower`.
    """
    factor = format_factor(1 / ratio if ratio < 1 else ratio)
    if factor == "1.00×":
        return NO_CHANGE
    return f"{factor} faster" if ratio < 1 else f"{factor} slower"


def format_saving(ratio: float) -> str:
    """Format a ratio of candidate to baseline memory in words: `39% less`."""
    if ratio >= 1.995:
        return f"{format_factor(ratio)} more"
    pct = round(100.0 * (1.0 - ratio))
    if pct == 0:
        return NO_CHANGE
    return f"{pct}% less" if pct > 0 else f"{-pct}% more"


# ------------------------------------------------------------------------------
# Metrics. A metric maps a sample to a number, or to None if it is absent.


@dataclass(frozen=True)
class Metric:
    title: str  # the heading of a column
    noun: str  # how a sentence names the quantity
    value: Callable
    format: Callable
    unit: str = ""  # appended to a formatted value, if `format` gives a bare number
    # A noisy metric varies from run to run; its range is shown and tested.
    noisy: bool = True
    # A change in a time is reported as a speed factor, any other change as a percentage.
    time: bool = False

    def show(self, value: float) -> str:
        """Format a value so that it can stand alone, with its unit."""
        return f"{self.format(value)} {self.unit}".rstrip()


def tokens(sample):
    return sample["tokens"] * sample["repeats"]


def rss(sample):
    kib = sample.get("max_rss_kib")
    return kib * 1024 if kib else None


# CPU time of all timed parses of a process, per token consumed.
NS_PER_TOKEN = Metric(
    "Time (ns/token)", "time", lambda s: 1e9 * s["cpu_seconds"] / tokens(s),
    format_number, unit="ns/token", time=True)
BYTES_PER_TOKEN = Metric(
    "Allocation (bytes/token)", "allocation",
    lambda s: (s["minor_words"] + s["major_words"] - s["promoted_words"])
    * s["word_bytes"] / tokens(s),
    format_number, unit="bytes/token", noisy=False)

CPU = Metric("CPU time", "time", lambda s: s["cpu_seconds"], format_duration, time=True)
MAX_RSS = Metric("Peak memory", "peak memory", rss, format_bytes)

COMPILE_CPU = Metric(
    "`ocamlopt -c` CPU time", "compilation time", lambda s: s["compile_cpu_seconds"],
    format_duration, time=True)
ML_SIZE = Metric(
    "Size of `parser.ml`", "source size", lambda s: s["ml_bytes"], format_bytes, noisy=False)
OBJECT_SIZE = Metric(
    "Size of `parser.o`", "object size", lambda s: s["object_bytes"], format_bytes, noisy=False)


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


def improved(change: Summary, metric: Metric) -> bool:
    """Whether every pair of samples shows a decrease, over enough pairs to mean something."""
    return (change.count >= MINIMUM_PAIRS or not metric.noisy) and change.high < 1.0


def worsened(change: Summary, metric: Metric) -> bool:
    """Whether every pair of samples shows an increase, over enough pairs to mean something."""
    return (change.count >= MINIMUM_PAIRS or not metric.noisy) and change.low > 1.0


def confirmed(change: Summary, metric: Metric) -> bool:
    """Whether the pairs of samples agree on the direction of the change."""
    return improved(change, metric) or worsened(change, metric)


def same_executable(workload: dict) -> bool:
    """Whether both builds run this workload with one and the same executable.

    This happens when the two builds generate the same parser and the parser
    needs no runtime library. Such a workload is a control: the candidate
    cannot differ from the baseline, so whatever difference is measured is
    noise.
    """
    return workload["parameters"].get("executables_identical") is True


# ------------------------------------------------------------------------------
# Cells.


def cell(summary: Summary | None, metric: Metric) -> str:
    return "–" if summary is None else metric.format(summary.median)


def change_text(ratio_: float, metric: Metric) -> str:
    return format_speed(ratio_) if metric.time else format_pct(ratio_)


def change_range(change: Summary, metric: Metric) -> str:
    """The smallest and the largest per-pair change, or nothing if they read the same."""
    low, high = change.low, change.high
    if change_text(low, metric) == change_text(high, metric):
        return ""
    if not metric.time:
        return f"{format_pct(low)} to {format_pct(high)}"
    if high < 1.0:
        return f"{format_factor(1 / high)} to {format_factor(1 / low)}"
    if low > 1.0:
        return f"{format_factor(low)} to {format_factor(high)}"
    return f"{format_speed(high)} to {format_speed(low)}"


def change_cell(change: Summary | None, metric: Metric, control: bool = False) -> str:
    """Format a change: the median of the per-pair ratios, then their range.

    The mark ≈ means that the pairs of samples do not all agree on the
    direction of the change, so it cannot be told apart from noise. Such a
    change is shown by its range alone: its median is not an estimate of
    anything, and it can even contradict the two medians next to it.
    """
    if change is None:
        return "–"
    if control and metric.noisy:
        return "same executable"
    text = change_text(change.median, metric)
    spread = change_range(change, metric)
    if not spread and not metric.noisy:
        return text
    if not confirmed(change, metric):
        return f"≈ {spread or text}"
    return f"{text} ({spread})" if spread else text


def table(header, rows, align_left: int = 1) -> list:
    """A Markdown table whose first `align_left` columns are left-aligned."""
    marks = ["---"] * align_left + ["---:"] * (len(header) - align_left)
    lines = ["| " + " | ".join(header) + " |", "| " + " | ".join(marks) + " |"]
    lines += ["| " + " | ".join(row) + " |" for row in rows]
    return lines


def comparison_table(workloads, metrics) -> list:
    """One row per workload. For every metric: baseline → candidate, then the change.

    A last column tells whether the builds generated identical files, for
    the workloads where this was checked.
    """
    identity = any("outputs_identical" in workload["parameters"] for workload in workloads)
    header = ["Workload"]
    for metric in metrics:
        header += [f"{metric.title}: baseline → candidate", "Change"]
    if identity:
        header.append("Identical output")
    rows = []
    for workload in workloads:
        row = [workload["label"]]
        for metric in metrics:
            before = cell(variant(workload, metric, BASELINE), metric)
            after = cell(variant(workload, metric, CANDIDATE), metric)
            row += [
                f"{before} → {after}",
                change_cell(ratio(workload, metric), metric, same_executable(workload)),
            ]
        if identity:
            identical = workload["parameters"].get("outputs_identical")
            row.append("–" if identical is None else "yes" if identical else "**no**")
        rows.append(row)
    return table(header, rows)


def absolute_table(workloads, metrics) -> list:
    """One row per workload, for a single build: the median and the range of the samples."""
    rows = []
    for workload in workloads:
        row = [workload["label"]]
        for metric in metrics:
            summary = variant(workload, metric, CANDIDATE)
            text = cell(summary, metric)
            if summary is not None and metric.noisy and summary.count > 1:
                low, high = metric.format(summary.low), metric.format(summary.high)
                if low != high:
                    text += f" ({low} – {high})"
            row.append(text)
        rows.append(row)
    return table(["Workload"] + [metric.title for metric in metrics], rows)


# ------------------------------------------------------------------------------
# The structure of a report.


@dataclass(frozen=True)
class Group:
    key: str
    area: str  # the name of the group, in overviews
    short: str  # what precedes the label of one of the group's workloads, out of context
    title: str  # the heading of the group's section
    text: str
    metrics: tuple  # the metrics that are compared: a time first, then memory or sizes
    detail: bool = False  # whether the group is left out of overviews


RUNTIME = (NS_PER_TOKEN, BYTES_PER_TOKEN)

GROUPS = (
    Group(
        "generator", "Generating parsers", "`menhir`", "Generating parsers",
        "Time and memory of one run of `menhir` on a grammar of `test/static/good`. Both builds "
        "write to the same path, and the generated `.ml` and `.mli` files are compared byte for "
        "byte. For the code back-end, the semantic actions are first replaced with unit actions "
        "(`--only-preprocess-uu`) and the reply of OCaml's type inference is prepared beforehand, "
        "so the timed command is `menhir --infer-read-reply`.",
        (CPU, MAX_RSS),
    ),
    Group(
        "code", "Parsers: code back-end", "Code back-end", "Running parsers: code back-end",
        "The code back-end is Menhir's default. Tokens come from an array in memory, so the "
        "figures are those of the parser and of its semantic actions.",
        RUNTIME,
    ),
    Group(
        "table", "Parsers: table back-end", "Table back-end",
        "Running parsers: table back-end, monolithic API",
        "`menhir --table`, linked with `menhirLib`, called through `Parser.main`.",
        RUNTIME,
    ),
    Group(
        "incremental", "Parsers: table back-end, incremental API", "Table back-end",
        "Running parsers: table back-end, incremental API",
        "The same parsers, driven through `MenhirInterpreter`: by `loop`, by `loop_handle`, and "
        "by a hand-written loop that calls `offer` and `resume` and sees every checkpoint.",
        RUNTIME,
    ),
    Group(
        "glr", "Parsers: GLR back-end", "GLR back-end",
        "Running parsers: GLR back-end, deterministic grammars",
        "`menhir --GLR`, linked with `menhirGLR`, on the same grammars and inputs as above. "
        "Menhir reports no conflict in these grammars once their precedence declarations are "
        "applied, so the GLR parser has a single stack throughout.",
        RUNTIME,
    ),
    Group(
        "glr-synthetic", "Parsers: GLR back-end, ambiguity and start-up", "GLR back-end",
        "Running parsers: GLR back-end, synthetic workloads",
        "A grammar written for the purpose: a deterministic list, an ambiguous expression "
        "whose value is the number of its parse trees, and a mix of both. Its automaton is "
        "inflated by 2,000 unused alternatives; the first workload parses a 2-token input "
        "20,000 times per pass and so measures the cost of starting a parse.",
        RUNTIME,
    ),
    Group(
        "errors", "Syntax errors: detection and recovery", "Syntax errors",
        "Syntax errors: detection and recovery",
        "Detection: 100 sentences, each damaged in one place; a parse must stop at exactly the "
        "expected token (and, through the incremental API, report its positions). Recovery: a "
        "grammar with an `error` production under `--strategy legacy`; the parser must skip "
        "each damaged line and still compute the right result.",
        RUNTIME,
    ),
    Group(
        "end-to-end", "Lexing and parsing JSON text", "Lexing and parsing",
        "End to end: ocamllex lexer and source locations",
        "JSON text is read by an ocamllex lexer that tracks line numbers, and every semantic "
        "action stores `$loc`. The lexer's time is included; it is the same code for both builds.",
        RUNTIME,
    ),
    Group(
        "rocq", "Rocq back-end: CompCert's C parser", "Rocq back-end",
        "Rocq back-end: CompCert's C parser",
        "`Parser.vy` of CompCert 3.18. Each build's own copy of `coq-menhirlib` is compiled "
        "with the same Rocq. Compiling `Parser.v` runs both validators inside its proofs; each "
        "validator is also timed alone with `Time Eval vm_compute` and must return `true`.",
        (CPU,),
    ),
    Group(
        "code-levels", "", "", "Running parsers: code back-end at lower optimization levels",
        "The code back-end with `-O 0` and `-O 1` (the default is `-O 2`).",
        RUNTIME, detail=True,
    ),
    Group(
        "artifacts", "", "", "Size and compilation time of the generated parsers",
        "The generated `parser.ml`, the object file that `ocamlopt -c` makes of it, and the "
        "CPU time of that compilation.",
        (COMPILE_CPU, ML_SIZE, OBJECT_SIZE), detail=True,
    ),
)


def workloads_of(results: dict, group: Group) -> list:
    return [workload for workload in results["workloads"] if workload["group"] == group.key]


def comparing(results: dict) -> bool:
    return len(results["builds"]) == 2


# ------------------------------------------------------------------------------
# Summaries across workloads.


@dataclass(frozen=True)
class Aggregate:
    """The changes of one metric across the workloads of a group."""

    count: int
    typical: float  # median of the per-workload median ratios
    low: float  # smallest per-workload median ratio
    high: float  # largest per-workload median ratio
    better: int  # workloads where every pair shows a decrease
    worse: int  # workloads where every pair shows an increase
    controls: int  # workloads where both builds run the same executable
    best: float | None  # the median ratio of the largest confirmed decrease

    @property
    def unclear(self) -> int:
        return self.count - self.better - self.worse - self.controls


def aggregate(workloads, metric: Metric) -> Aggregate | None:
    """Aggregate the changes of a metric. A control counts as no change at all."""
    medians, gains, worse, controls = [], [], 0, 0
    for workload in workloads:
        change = ratio(workload, metric)
        if change is None:
            continue
        if metric.noisy and same_executable(workload):
            medians.append(1.0)
            controls += 1
            continue
        medians.append(change.median)
        if improved(change, metric):
            gains.append(change.median)
        worse += worsened(change, metric)
    if not medians:
        return None
    return Aggregate(
        len(medians), statistics.median(medians), min(medians), max(medians),
        len(gains), worse, controls, min(gains, default=None),
    )


@dataclass(frozen=True)
class Area:
    """One line of an overview: a group, with its time and its memory aggregated."""

    group: Group
    time: Aggregate
    memory: Aggregate | None
    memory_metric: Metric | None


def areas(results: dict) -> list:
    found = []
    for group in GROUPS:
        if group.detail:
            continue
        workloads = workloads_of(results, group)
        time = aggregate(workloads, group.metrics[0])
        if time is None:
            continue
        metric = group.metrics[1] if len(group.metrics) > 1 else None
        found.append(Area(group, time, aggregate(workloads, metric) if metric else None, metric))
    return found


@dataclass(frozen=True)
class Finding:
    """A confirmed change of one metric of one workload."""

    group: Group
    workload: dict
    metric: Metric
    change: Summary

    @property
    def name(self) -> str:
        return f"{self.group.short} · {self.workload['label']}"

    def before(self) -> str:
        return self.metric.show(variant(self.workload, self.metric, BASELINE).median)

    def after(self) -> str:
        return self.metric.show(variant(self.workload, self.metric, CANDIDATE).median)


def findings(results: dict, wanted: Callable) -> list:
    found = []
    for group in GROUPS:
        if group.detail:
            continue
        for workload in workloads_of(results, group):
            for metric in group.metrics:
                change = ratio(workload, metric)
                control = metric.noisy and same_executable(workload)
                if change is not None and not control and wanted(change, metric):
                    found.append(Finding(group, workload, metric, change))
    return found


# An overview sets the typical speed-up of an area in bold from this factor on.
EMPHASIZED_GAIN = 1.1
# A gain below this factor is not listed among the largest ones.
NOTABLE_GAIN = 1.5
# A loss below this factor is not listed as a regression.
NOTABLE_LOSS = 1.05


def largest_gains(results: dict, limit: int = 6, per_group: int = 2) -> list:
    """The largest confirmed speed-ups, at most `per_group` for each group."""
    gains = findings(
        results,
        lambda change, metric:
            metric.time and improved(change, metric) and change.median <= 1 / NOTABLE_GAIN)
    gains.sort(key=lambda finding: finding.change.median)
    chosen, taken = [], {}
    for finding in gains:
        if taken.get(finding.group.key, 0) < per_group and len(chosen) < limit:
            chosen.append(finding)
            taken[finding.group.key] = taken.get(finding.group.key, 0) + 1
    return chosen


def regressions(results: dict) -> list:
    """The confirmed losses, in time or in memory, largest first."""
    losses = findings(
        results,
        lambda change, metric: worsened(change, metric) and change.median >= NOTABLE_LOSS)
    losses.sort(key=lambda finding: -finding.change.median)
    return losses


def describe_loss(finding: Finding) -> str:
    if finding.metric.time:
        return f"{finding.name}: {format_speed(finding.change.median)}"
    return f"{finding.name}: {format_saving(finding.change.median)} {finding.metric.noun}"


def typical_cell(time: Aggregate) -> str:
    """How an overview states the typical change in time of an area."""
    if time.controls == time.count:
        return "unchanged: identical code"
    if time.better == 0 and time.worse == 0:
        return "within noise"
    return format_speed(time.typical)


def memory_cell(memory: Aggregate | None) -> str:
    """How an overview states the typical change in memory of an area."""
    if memory is None:
        return "–"
    text = format_saving(memory.typical)
    if memory.best is not None and memory.typical - memory.best >= 0.10:
        text += f" (up to {round(100.0 * (1.0 - memory.best))}%)"
    return text


def overview_table(results: dict) -> list:
    """One row per area: the typical speed-up, the best one, and the memory saved."""
    rows = []
    for area in areas(results):
        typical = typical_cell(area.time)
        if area.time.better > 0 and area.time.typical <= 1 / EMPHASIZED_GAIN:
            typical = f"**{typical}**"
        best = "–" if area.time.best is None else format_speed(area.time.best)
        rows.append([area.group.area, typical, best, memory_cell(area.memory)])
    return table(["Area", "Speed: typical", "Speed: best case", "Memory"], rows, align_left=4)


def gains_table(results: dict) -> list:
    rows = [
        [finding.name, finding.before(), finding.after(),
         f"**{format_speed(finding.change.median)}**"]
        for finding in largest_gains(results)
    ]
    return table(["Largest gains", "Before", "After", ""], rows) if rows else []


def summary_table(results: dict) -> list:
    """One row per area, with the counts and ranges that the overview leaves out."""
    header = ["Area", "Workloads", "Typical change in time", "Best to worst workload",
              "Faster / within noise / slower / same executable", "Typical change in memory"]
    rows = []
    for area in areas(results):
        time = area.time
        if time.controls == time.count:
            typical, span = "same executables", "–"
        else:
            typical = format_speed(time.typical)
            span = f"{format_speed(time.low)} to {format_speed(time.high)}"
        memory = "–"
        if area.memory is not None:
            memory = f"{area.memory_metric.noun}: {format_pct(area.memory.typical)}"
            low, high = format_pct(area.memory.low), format_pct(area.memory.high)
            if low != high:
                memory += f" ({low} to {high})"
        rows.append([
            area.group.title, str(time.count), typical, span,
            f"{time.better} / {time.unclear} / {time.worse} / {time.controls}", memory,
        ])
    return table(header, rows)


# ------------------------------------------------------------------------------
# Noise.


def controls(results: dict) -> list:
    """What the workloads that run the same executable in both builds say about noise."""
    changes = []
    for workload in results["workloads"]:
        if same_executable(workload):
            change = ratio(workload, NS_PER_TOKEN)
            if change is not None:
                changes.append(change)
    if not changes:
        return []
    medians = sorted(abs(change.median - 1.0) for change in changes)
    fooled = sum(confirmed(change, NS_PER_TOKEN) for change in changes)
    count = "1 workload runs" if len(changes) == 1 else f"{len(changes)} workloads run"
    return [
        f"- Control: {count} the very same executable in both builds, so "
        "the candidate cannot differ from the baseline there, and what they show is the noise "
        "that every other row is subject to. Their per-pair ratios range from "
        f"{format_pct(min(c.low for c in changes))} to {format_pct(max(c.high for c in changes))}; "
        f"the median ratio of a workload is off by {100 * statistics.median(medians):.1f}% at "
        f"the median and by {100 * medians[-1]:.1f}% at worst; {fooled} of the {len(changes)} "
        "controls would have passed for a confirmed change."
    ]


def noise(results: dict) -> list:
    """The controls, then for every suite the run-to-run spread of each build's time samples."""
    lines = controls(results) if comparing(results) else []
    for suite in ("generator", "runtime", "rocq"):
        spreads = []
        for group in GROUPS:
            if group.key == "artifacts":
                continue
            for workload in workloads_of(results, group):
                if workload["suite"] != suite:
                    continue
                for name in results["builds"]:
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
    harness = results.get("harness") or {}
    if harness.get("commit"):
        lines.append(f"- **Benchmark suite:** {describe_build(harness)}")
    if method.get("only"):
        lines.append(
            f"- **Partial run:** only the workloads whose identifier matches `{method['only']}`")
    return lines


def complete(results: dict) -> bool:
    """Whether the results cover all suites and all of their workloads."""
    method = results["method"]
    return not method.get("only") and set(method["suites"]) == {"generator", "runtime", "rocq"}


def verified(results: dict) -> str:
    """What a report may say about the verification of the timed parses."""
    unverified = sorted({
        f"`{workload['parameters']['grammar']}`" for workload in results["workloads"]
        if (workload.get("verification") or {}).get("method", "").startswith("not verified")
    })
    text = (
        "Every timed parse is verified: its semantic value is compared with a reference that "
        "was itself checked, and the amount of input consumed is checked. A failed verification "
        "aborts the suite."
    )
    if unverified:
        text += (
            f" In this run, the reference of {', '.join(unverified)} was not checked against "
            "anything, because a single executable ran on its input."
        )
    return text


def reading(results: dict) -> list:
    """How the tables of the detailed report are to be read."""
    if not comparing(results):
        return [
            "- A cell shows the median of the samples and, in parentheses, the smallest and "
            "the largest sample.",
            "- Parser time is CPU time (user + system) spent in the timed parses, divided by "
            "the number of tokens consumed.",
            f"- {verified(results)}",
        ]
    runs = results["method"]["runs"]
    return [
        "- Both builds are measured with the same compiler, inputs and flags. The samples of a "
        "workload are taken in pairs, one build right after the other, and the order alternates "
        "from pair to pair.",
        "- A cell `a → b` shows the median of the baseline's samples, then the median of the "
        "candidate's.",
        "- A change is the median of the per-pair ratios of candidate to baseline, followed in "
        "parentheses by the smallest and the largest of these ratios. A change in time is "
        "written as a speed factor: `2.0× faster` means half the time. Any other change is a "
        "percentage: negative means that the candidate uses less.",
        "- **≈** marks a change whose pairs do not all agree on its direction, or that rests on "
        f"fewer than {MINIMUM_PAIRS} pairs. Such a change is within noise, so only the range of "
        "its per-pair ratios is shown. Conversely, two "
        "identical builds would escape this mark by chance with probability "
        f"2/2^{runs} = {100 * 2 / 2**runs:.1f}% per row if the samples were independent, so a "
        "small unmarked change is weak evidence on its own.",
        "- `same executable` means that both builds produced one and the same executable, byte "
        "for byte, so nothing can have changed. These workloads serve as controls.",
        "- In the summary, the typical change of an area is that of its median workload, where "
        "a control counts as no change.",
        "- Parser time is CPU time (user + system) spent in the timed parses, divided by the "
        "number of tokens consumed. Allocation is deterministic and carries no range when all "
        "pairs agree.",
        f"- {verified(results)}",
    ]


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
# The detailed report.


def summary(results: dict) -> list:
    lines = [
        "How each area changed from the baseline to the candidate. The sections below show "
        "every workload.",
        "",
    ]
    lines += summary_table(results)
    lines.append("")
    gains = gains_table(results)
    if gains:
        lines += gains + [""]
    losses = regressions(results)
    if losses:
        lines += ["Confirmed regressions:", ""]
        lines += [f"- {describe_loss(finding)}" for finding in losses]
        lines.append("")
    notes = identity_notes(results)
    if notes:
        lines += notes + [""]
    return lines


def group_section(results: dict, group: Group) -> list:
    workloads = workloads_of(results, group)
    if not workloads:
        return []
    lines = [f"## {group.title}", "", group.text, ""]
    if comparing(results):
        lines += comparison_table(workloads, group.metrics)
    else:
        lines += absolute_table(workloads, group.metrics)
    return lines + [""]


def render_report(results: dict) -> str:
    """The detailed report, as a Markdown document."""
    lines = ["# Menhir performance: detailed results", ""]
    lines += provenance(results)
    lines.append("")
    if comparing(results):
        lines += ["## Summary", ""] + summary(results)
    lines += ["## How to read this report", ""] + reading(results) + [""]
    for group in GROUPS:
        lines += group_section(results, group)
    spread = noise(results)
    if spread:
        lines += ["## Noise in this run", ""] + spread + [""]
    notes = [notes for notes in (verification_notes(results), input_notes(results)) if notes]
    if notes:
        lines += ["## Verification and inputs", ""]
        for block in notes:
            lines += block + [""]
    return "\n".join(lines).rstrip() + "\n"
