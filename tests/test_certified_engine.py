#!/usr/bin/env python3
"""Unit tests for the Certified Prime Bounds Engine (P2)."""
import sys
import unittest
from decimal import Decimal
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engine"))

from certified_prime_engine import (
    CTX_HI,
    CTX_LO,
    certified_interval_bounds,
    certified_min_prime_gap,
    certified_pi_bounds,
    exact_pi_sieve,
    ln_enclosure,
    log_integral_diff_darboux,
    log_integral_diff_enclosure,
    sqrt_enclosure,
)

# Exact published values of pi(x) (OEIS A006880 + direct sieve verification)
KNOWN_EXACT_PI = {
    2657: 384,
    10_000: 1_229,
    100_000: 9_592,
    1_000_000: 78_498,
    10_000_000: 664_579,
    100_000_000: 5_761_455,
    1_000_000_000: 50_847_534,
    10_000_000_000: 455_052_511,
    1_000_000_000_000: 37_607_912_018,
    10**15: 29_844_570_422_669,
    10**18: 24_739_954_287_740_860,
    10**20: 2_220_819_602_560_918_840,
}


class TestCertifiedPrimeEngine(unittest.TestCase):
    def test_sqrt_enclosure_invariants(self):
        for n in [2, 3, 2657, 10**6, 10**18 + 7]:
            d = Decimal(n)
            lo, hi = sqrt_enclosure(d)
            self.assertLessEqual(lo * lo, d)
            self.assertGreaterEqual(hi * hi, d)
            self.assertLessEqual(lo, hi)

    def test_ln_enclosure_monotone(self):
        lo2, hi2 = ln_enclosure(Decimal(2))
        self.assertGreater(lo2, Decimal("0.6931471805"))
        self.assertLess(hi2, Decimal("0.6931471806"))

    def test_series_matches_independent_darboux(self):
        for a, b in [(2, 2657), (2, 10**6), (10**4, 10**9), (10**12, 10**15)]:
            s_lo, s_hi = log_integral_diff_enclosure(Decimal(a), Decimal(b))
            d_lo, d_hi = log_integral_diff_darboux(Decimal(a), Decimal(b), steps=1000)
            self.assertLessEqual(s_lo, s_hi)
            # Series interval must lie inside independent Darboux enclosure
            self.assertGreaterEqual(s_lo, d_lo)
            self.assertLessEqual(s_hi, d_hi)

    def test_log_integral_additivity(self):
        lo_ab, hi_ab = log_integral_diff_enclosure(Decimal(2), Decimal(10000))
        lo_a, hi_a = log_integral_diff_enclosure(Decimal(2), Decimal(1000))
        lo_b, hi_b = log_integral_diff_enclosure(Decimal(1000), Decimal(10000))
        self.assertLessEqual(lo_ab, CTX_HI.add(hi_a, hi_b))
        self.assertLessEqual(CTX_LO.add(lo_a, lo_b), hi_ab)

    def test_exact_sieve_matches_published(self):
        for x in [2657, 10_000, 100_000, 1_000_000]:
            self.assertEqual(exact_pi_sieve(x), KNOWN_EXACT_PI[x])

    def test_certified_pi_containment_up_to_1e20(self):
        for x, exact in KNOWN_EXACT_PI.items():
            res = certified_pi_bounds(x)
            self.assertLessEqual(
                res.pi_lower_bound,
                exact,
                f"Lower bound failed at x={x}: {res.pi_lower_bound} > {exact}",
            )
            self.assertGreaterEqual(
                res.pi_upper_bound,
                exact,
                f"Upper bound failed at x={x}: {res.pi_upper_bound} < {exact}",
            )

    def test_certified_interval_containment(self):
        cases = [(2658, 10_000), (10_000, 100_000), (500_000, 1_000_000)]
        for l, u in cases:
            exact = exact_pi_sieve(u) - exact_pi_sieve(l - 1)
            res = certified_interval_bounds(l, u)
            self.assertLessEqual(res.count_lower_bound, exact)
            self.assertGreaterEqual(res.count_upper_bound, exact)
            self.assertTrue(res.prime_guaranteed)

    def test_certified_min_prime_gap_actually_contains_prime(self):
        for l in [2658, 10_000, 100_000]:
            gap = certified_min_prime_gap(l)
            u = gap["certified_u"]
            exact_cnt = exact_pi_sieve(u) - exact_pi_sieve(l - 1)
            self.assertGreater(exact_cnt, 0, f"No prime found in certified [{l}, {u}]")


if __name__ == "__main__":
    unittest.main(verbosity=2)
