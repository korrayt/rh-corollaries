#!/usr/bin/env python3
"""Run empirical accuracy & performance benchmarks for the Certified Prime Bounds Engine."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "engine"))

from certified_prime_engine import (
    certified_interval_bounds,
    certified_min_prime_gap,
    certified_pi_bounds,
    exact_pi_sieve,
)

BENCHMARK_POINTS = [
    (2657, 384),
    (10**4, 1_229),
    (10**5, 9_592),
    (10**6, 78_498),
    (10**7, 664_579),
    (10**8, 5_761_455),
    (10**9, 50_847_534),
    (10**10, 455_052_511),
    (10**12, 37_607_912_018),
    (10**15, 29_844_570_422_669),
    (10**18, 24_739_954_287_740_860),
    (10**20, 2_220_819_602_560_918_840),
]


def main() -> None:
    pi_rows = []
    for x, exact in BENCHMARK_POINTS:
        res = certified_pi_bounds(x)
        ok = res.pi_lower_bound <= exact <= res.pi_upper_bound
        assert ok, f"Containment failed at x={x}!"
        pi_rows.append(
            {
                "x": x,
                "exact_pi": exact,
                "certified_lo": res.pi_lower_bound,
                "certified_hi": res.pi_upper_bound,
                "rel_half_width_pct": res.relative_half_width_pct,
                "elapsed_ms": res.elapsed_ms,
                "contained": ok,
            }
        )

    gap_rows = []
    for l in [2658, 10**4, 10**6, 10**9, 10**12, 10**18]:
        g = certified_min_prime_gap(l)
        if l <= 10**6:
            cnt = exact_pi_sieve(g["certified_u"]) - exact_pi_sieve(l - 1)
            g["empirical_primes_in_gap"] = cnt
            assert cnt > 0
        gap_rows.append(g)

    interval_rows = []
    for l, u in [(10**4, 10**5), (10**5, 10**6), (10**12, 10**12 + 10**9)]:
        r = certified_interval_bounds(l, u)
        row = {
            "l": l,
            "u": u,
            "count_lo": r.count_lower_bound,
            "count_hi": r.count_upper_bound,
            "prime_guaranteed": r.prime_guaranteed,
            "elapsed_ms": r.elapsed_ms,
        }
        if u <= 10**6:
            exact = exact_pi_sieve(u) - exact_pi_sieve(l - 1)
            row["exact_count"] = exact
            assert r.count_lower_bound <= exact <= r.count_upper_bound
        interval_rows.append(row)

    out_dir = ROOT / "benchmarks"
    out_dir.mkdir(exist_ok=True)
    payload = {
        "pi_benchmarks": pi_rows,
        "gap_benchmarks": gap_rows,
        "interval_benchmarks": interval_rows,
    }
    (out_dir / "results.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")

    lines = [
        "# Certified Prime Bounds Engine — Empirical Benchmark Report",
        "",
        "All enclosures computed with 80-digit directed-rounding `decimal` interval arithmetic",
        "(`ROUND_FLOOR` / `ROUND_CEILING`, convergent positive-term series for `TauCeti.Real.logIntegral`",
        "with rigorous geometric tail bound, cross-validated against independent Darboux sums).",
        "",
        "## 1. Certified $\\pi(x)$ Enclosures vs. Known Exact Values ($2657$ to $10^{20}$)",
        "",
        "| $x$ | Exact $\\pi(x)$ | Certified Lower | Certified Upper | Rel. Half-Width | Time (ms) | Pass |",
        "|---:|---:|---:|---:|---:|---:|:---:|",
    ]
    for r in pi_rows:
        lines.append(
            f"| `{r['x']:,}` | `{r['exact_pi']:,}` | `{r['certified_lo']:,}` | `{r['certified_hi']:,}` "
            f"| `{r['rel_half_width_pct']:.8f}%` | {r['elapsed_ms']} | PASS |"
        )
    lines += [
        "",
        "## 2. Certified Short-Interval Prime Existence (`exists_prime_in_Icc_of_schoenfeld`)",
        "",
        "| Start $l$ | Certified Upper $u$ | Guaranteed Width $u - l$ | Empirical Primes in $[l, u]$ | Time (ms) |",
        "|---:|---:|---:|---:|---:|",
    ]
    for g in gap_rows:
        emp = f"`{g['empirical_primes_in_gap']}`" if "empirical_primes_in_gap" in g else "—"
        lines.append(
            f"| `{g['l']:,}` | `{g['certified_u']:,}` | `{g['certified_gap_width']:,}` | {emp} | {g['elapsed_ms']} |"
        )
    lines += [
        "",
        "## 3. Certified Interval Prime Counts (`abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld`)",
        "",
        "| Interval $[l, u]$ | Exact Count | Certified Lower | Certified Upper | Guaranteed $\\ge 1$ | Time (ms) |",
        "|---|---:|---:|---:|:---:|---:|",
    ]
    for r in interval_rows:
        ex = f"`{r['exact_count']:,}`" if "exact_count" in r else "—"
        lines.append(
            f"| `[{r['l']:,}, {r['u']:,}]` | {ex} | `{r['count_lo']:,}` | `{r['count_hi']:,}` "
            f"| {'YES' if r['prime_guaranteed'] else 'NO'} | {r['elapsed_ms']} |"
        )

    (out_dir / "BENCHMARK_REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("Benchmarks complete! Wrote benchmarks/BENCHMARK_REPORT.md and benchmarks/results.json")


if __name__ == "__main__":
    main()
