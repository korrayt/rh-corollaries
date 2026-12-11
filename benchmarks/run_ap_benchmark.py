#!/usr/bin/env python3
"""
P3b Independent Benchmark: Primes in Arithmetic Progressions & NTT Prime Generation
===================================================================================
Strictly separates:
  1. EXACT sieved counts (up to x = 1,000,000),
  2. CONDITIONAL certified enclosures under Ernvall-Hytonen & Palojarvi (2022) + Lean Dirichlet GRH,
  3. Productizable ZK-SNARK / NTT prime certification & discovery timings.
"""

from __future__ import annotations

import json
import sys
import time
from dataclasses import asdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.arithmetic_progressions import (
    certified_primes_in_ap_count,
    exact_primes_in_ap_sieve,
    find_certified_ntt_prime,
)


def main() -> None:
    sieve_vs_cert = []
    for q, a, x in [(4, 1, 100_000), (4, 3, 1_000_000), (16, 1, 1_000_000), (100, 37, 1_000_000)]:
        t0 = time.perf_counter()
        exact = exact_primes_in_ap_sieve(q, a, x)
        t_exact_ms = round((time.perf_counter() - t0) * 1000.0, 3)

        cert = certified_primes_in_ap_count(q, a, x)
        assert cert.pi_ap_lower_int <= exact <= cert.pi_ap_upper_int
        sieve_vs_cert.append(
            {
                "q": q,
                "a": a,
                "x": x,
                "exact_pi_ap": exact,
                "exact_sieve_ms": t_exact_ms,
                "cert_lower": cert.pi_ap_lower_int,
                "cert_upper": cert.pi_ap_upper_int,
                "cert_ms": cert.elapsed_ms,
                "contained": True,
                "category": "EXACT_SIEVE_VS_CONDITIONAL_EHP2022",
            }
        )

    high_scale = []
    for q, a, x in [(4, 1, 10**14), (4, 3, 10**18), (256, 1, 10**20), (1024, 1, 10**22)]:
        cert = certified_primes_in_ap_count(q, a, x)
        high_scale.append(
            {
                "q": q,
                "a": a,
                "x": str(x),
                "phi_q": cert.phi_q,
                "cert_lower": cert.pi_ap_lower_int,
                "cert_upper": cert.pi_ap_upper_int,
                "rel_half_width_pct": cert.relative_half_width_pct,
                "cert_ms": cert.elapsed_ms,
                "category": "CONDITIONAL_EHP2022_PLUS_LEAN_GRH",
            }
        )

    ntt_certs = []
    for m, bits in [(12, 48), (16, 64), (20, 64), (24, 96)]:
        c = find_certified_ntt_prime(m=m, bit_width=bits, search_prime=(bits <= 64))
        ntt_certs.append(asdict(c))

    report = {
        "benchmark": "p3b_arithmetic_progressions_and_ntt",
        "exact_sieve_vs_certified": sieve_vs_cert,
        "high_scale_certified_enclosures": high_scale,
        "ntt_prime_certificates": ntt_certs,
    }

    print("=== P3b BENCHMARK: EXACT SIEVE VS CERTIFIED AP ENCLOSURE ===")
    for r in sieve_vs_cert:
        print(
            f"  q={r['q']:3d} a={r['a']:2d} x={r['x']:9d} | exact={r['exact_pi_ap']:7d} ({r['exact_sieve_ms']:6.2f}ms) "
            f"| cert=[{r['cert_lower']}, {r['cert_upper']}] ({r['cert_ms']:5.2f}ms)"
        )
    print("\n=== P3b BENCHMARK: HIGH-SCALE CERTIFIED AP ENCLOSURES (CONDITIONAL EHP2022 + LEAN GRH) ===")
    for r in high_scale:
        print(
            f"  q={r['q']:4d} a={r['a']:2d} x={r['x']:>23s} | rel_half_width={r['rel_half_width_pct']:10.6f}% "
            f"({r['cert_ms']:5.2f}ms)"
        )
    print("\n=== P3b BENCHMARK: CRYPTOGRAPHIC / ZK-SNARK NTT-FRIENDLY PRIMES ===")
    for r in ntt_certs:
        print(
            f"  m={r['m']:2d} (q=2^{r['m']}) {r['target_bits']:2d}-bit | guaranteed={r['interval_existence_guaranteed']} "
            f"width={r['guaranteed_interval_high'] - r['guaranteed_interval_low']} "
            f"found_prime={r['found_prime']} ({r['elapsed_ms']:.2f}ms)"
        )

    out_path = ROOT / "verification_logs" / "p3b_benchmark.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved JSON report -> {out_path}")


if __name__ == "__main__":
    main()
