#!/usr/bin/env python3
"""
P3a Independent Benchmark: Deterministic Miller-Rabin (Bach 1990 + Dirichlet GRH)
================================================================================

Strictly separates:
  1. EXACT results (trial division / sieve / explicit composite Miller-Rabin witness),
  2. CONDITIONAL ANALYTIC results (primes certified under Bach 1990 Theorem 2
     constant `a < 2 (ln n)^2` combined with Lean-verified Dirichlet GRH).

Outputs both human-readable tables and JSON-ready metrics so results are
never conflated between exact and conditional categories.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.miller_rabin import bach_bound_hi, is_prime_miller_rabin_bach


def is_prime_exact_trial(n: int) -> bool:
    """Exact deterministic O(sqrt(n)) trial division for reference comparison."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    step = 2
    limit = math.isqrt(n)
    while d <= limit:
        if n % d == 0:
            return False
        d += step
        step = 6 - step
    return True


def run_benchmark() -> dict:
    # 1. Cross-check against exact trial division on moderate inputs
    exact_cases = [
        ("Small prime", 104729),
        ("Carmichael #1", 561),
        ("Carmichael (large)", 172081),
        ("Strong pseudoprime (bases 2..19)", 3825123056546413051),
        ("Prime ~10^12", 1000000000039),
        ("Semiprime ~10^12", 1000003 * 1000033),
    ]

    exact_comparison = []
    for label, n in exact_cases:
        t0 = time.perf_counter()
        mr = is_prime_miller_rabin_bach(n)
        t_mr_ms = (time.perf_counter() - t0) * 1000.0

        # Exact trial division only feasible up to ~10^13 in milliseconds
        if n <= 10**13:
            t1 = time.perf_counter()
            exact_ans = is_prime_exact_trial(n)
            t_trial_ms = (time.perf_counter() - t1) * 1000.0
            assert exact_ans == mr.is_prime, f"Mismatch on {n}!"
            speedup = t_trial_ms / t_mr_ms if t_mr_ms > 0 else float("inf")
        else:
            exact_ans = None
            t_trial_ms = None
            speedup = None

        exact_comparison.append(
            {
                "label": label,
                "n": str(n),
                "bits": n.bit_length(),
                "is_prime": mr.is_prime,
                "certification_status": mr.certification_status,
                "bases_tested": mr.bases_tested,
                "bach_bound_upper": mr.bach_bound_upper,
                "witness_base": mr.witness,
                "mr_time_ms": round(t_mr_ms, 4),
                "exact_trial_time_ms": round(t_trial_ms, 4) if t_trial_ms is not None else None,
                "exact_trial_matches": (exact_ans == mr.is_prime) if exact_ans is not None else "skipped_infeasible",
                "speedup_vs_trial": round(speedup, 2) if speedup is not None else None,
            }
        )

    # 2. High-bit-width scaling benchmark (cryptographic / large primes & composites)
    large_cases = [
        ("61-bit Mersenne prime (2^61 - 1)", (1 << 61) - 1),
        ("89-bit Mersenne prime (2^89 - 1)", (1 << 89) - 1),
        ("107-bit Mersenne prime (2^107 - 1)", (1 << 107) - 1),
        ("127-bit Mersenne prime (2^127 - 1)", (1 << 127) - 1),
        ("128-bit strong-looking composite (M61 * M67-factor)", ((1 << 61) - 1) * 193707721),
        ("254-bit composite (M127^2)", ((1 << 127) - 1) ** 2),
        ("255-bit prime (2^255 - 19, Curve25519)", (1 << 255) - 19),
        ("521-bit Mersenne prime (2^521 - 1)", (1 << 521) - 1),
    ]

    scaling_rows = []
    for label, n in large_cases:
        t0 = time.perf_counter()
        mr = is_prime_miller_rabin_bach(n)
        t_mr_ms = (time.perf_counter() - t0) * 1000.0
        scaling_rows.append(
            {
                "label": label,
                "bits": n.bit_length(),
                "is_prime": mr.is_prime,
                "certification_status": mr.certification_status,
                "bases_tested": mr.bases_tested,
                "bach_bound_upper": mr.bach_bound_upper,
                "witness_base": mr.witness,
                "mr_time_ms": round(t_mr_ms, 4),
                "category": "EXACT_COMPOSITE_WITNESS" if not mr.is_prime else "CONDITIONAL_BACH_1990_PLUS_LEAN_GRH",
            }
        )

    return {
        "benchmark": "p3a_miller_rabin_bach",
        "exact_vs_mr": exact_comparison,
        "large_bitwidth_scaling": scaling_rows,
    }


def main() -> None:
    report = run_benchmark()
    print("=== P3a BENCHMARK: EXACT TRIAL DIVISION VS MILLER-RABIN (BACH + GRH) ===")
    for row in report["exact_vs_mr"]:
        print(
            f"  [{row['label']:34s}] bits={row['bits']:3d} prime={str(row['is_prime']):5s} "
            f"MR={row['mr_time_ms']:8.3f}ms trial={str(row['exact_trial_time_ms']):>9s}ms "
            f"bases={row['bases_tested']:4d}/{row['bach_bound_upper']:4d} status={row['certification_status']}"
        )
    print("\n=== P3a BENCHMARK: LARGE BIT-WIDTH SCALING (EXACT WITNESS VS CONDITIONAL BACH) ===")
    for row in report["large_bitwidth_scaling"]:
        print(
            f"  [{row['label']:48s}] bits={row['bits']:3d} prime={str(row['is_prime']):5s} "
            f"MR={row['mr_time_ms']:9.3f}ms bases={row['bases_tested']:6d}/{row['bach_bound_upper']:6d} "
            f"cat={row['category']}"
        )
    out_path = ROOT / "verification_logs" / "p3a_benchmark.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved JSON report -> {out_path}")


if __name__ == "__main__":
    main()
