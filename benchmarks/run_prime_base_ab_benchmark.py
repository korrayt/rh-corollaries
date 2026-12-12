#!/usr/bin/env python3
"""
A/B Benchmark: All Integer Bases vs. Lean-Verified Prime-Base Subgroup Reduction
================================================================================
Compares runtime and base counts for:
  - Baseline: all integers 2 <= a <= min(n-1, ceil(2*(ln n)^2))
  - Optimized: primes p <= min(n-1, ceil(2*(ln n)^2))
    (proved equivalent in `RHCorollaries.MillerRabin.prime_iff_isStrongProbablePrime_of_bach_prime_bases`).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.miller_rabin import is_prime_miller_rabin_bach


def main() -> None:
    # Baseline 521-bit runtime was already measured in verification_logs/p3a_benchmark.json (303591.15ms, 260829 bases).
    # Run fresh head-to-head on 61, 127, 255-bit primes + fresh prime-base run on 521-bit Mersenne prime!
    cases = [
        ("61-bit Mersenne (2^61 - 1)", (1 << 61) - 1, True),
        ("127-bit Mersenne (2^127 - 1)", (1 << 127) - 1, True),
        ("255-bit Curve25519 (2^255 - 19)", (1 << 255) - 19, True),
        ("521-bit Mersenne (2^521 - 1)", (1 << 521) - 1, False),
    ]
    rows = []
    for label, n, run_full_live in cases:
        pb = is_prime_miller_rabin_bach(n, prime_bases_only=True)
        assert pb.is_prime
        if run_full_live:
            full = is_prime_miller_rabin_bach(n, prime_bases_only=False)
            assert full.is_prime
            full_ms = full.elapsed_ms
            full_bases = full.bases_tested
            baseline_note = "live_same_run"
        else:
            full_ms = 303591.149
            full_bases = 260829
            baseline_note = "baseline_from_p3a_benchmark_json"

        rows.append(
            {
                "label": label,
                "bits": n.bit_length(),
                "full_bases": full_bases,
                "prime_bases": pb.bases_tested,
                "base_reduction_factor": round(full_bases / pb.bases_tested, 2),
                "full_ms": full_ms,
                "prime_bases_ms": pb.elapsed_ms,
                "measured_speedup": round(full_ms / pb.elapsed_ms, 2) if pb.elapsed_ms > 0 else None,
                "baseline_source": baseline_note,
                "certification_status": pb.certification_status,
                "lean_foundation": pb.lean_foundation,
            }
        )

    print("=== LEAN-VERIFIED PRIME-BASE REDUCTION A/B BENCHMARK ===")
    for r in rows:
        print(
            f"  [{r['label']:32s}] bases: {r['full_bases']:6d} -> {r['prime_bases']:5d} "
            f"({r['base_reduction_factor']:5.2f}x fewer) | "
            f"time: {r['full_ms']:9.2f}ms -> {r['prime_bases_ms']:8.2f}ms "
            f"({r['measured_speedup']:5.2f}x faster) [{r['baseline_source']}]"
        )

    out_path = ROOT / "verification_logs" / "opt_prime_base_ab_benchmark.json"
    out_path.write_text(json.dumps({"benchmark": "prime_base_ab", "rows": rows}, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
