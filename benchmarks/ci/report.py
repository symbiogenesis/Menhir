"""Shared formatting helpers for CI performance benchmark reports."""


def format_seconds(seconds: float) -> str:
    """Format a duration in seconds with fixed millisecond precision."""
    return f"{seconds:.3f} s"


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


def format_pct(baseline: float, candidate: float) -> str:
    """Format the percentage change from baseline to candidate."""
    pct = 100.0 * (candidate / baseline - 1.0)
    if abs(pct) < 0.05:
        return "0.0%"
    return f"{pct:+.1f}%"


def format_speedup(baseline: float, candidate: float) -> str:
    """Format the speedup factor (baseline / candidate)."""
    ratio = baseline / candidate
    return f"{ratio:.1f}×" if ratio >= 10 else f"{ratio:.2f}×"


def format_time_change(baseline: float, candidate: float) -> str:
    """Format percentage change alongside speedup factor."""
    return f"{format_pct(baseline, candidate)} ({format_speedup(baseline, candidate)})"
