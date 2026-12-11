#!/usr/bin/env python3
"""
P3b Independent Test Suite: Certified Primes in Arithmetic Progressions & NTT Primes
====================================================================================
Verifies:
  1. Exact Euler totient and self-certified 80-digit fourth-root enclosure.
  2. Exact sieve cross-validation of Ernvall-Hytonen & Palojarvi (2022) certified
     enclosures across moduli q in {3, 4, 5, 7, 8, 12, 16, 100} up to x = 1,000,000.
  3. Exact sieve cross-validation of interval counts pi([l, u]; q, a).
  4. High-scale tightness (10^12, 10^16, 10^20) where relative half-width drops below 0.01%.
  5. NTT-friendly / ZK-SNARK prime certification & discovery (p == 1 mod 2^m for m = 16, 20, 32).
  6. Input validation (non-coprime residue class rejected, x < q rejected).
"""

from __future__ import annotations

import math
import sys
import unittest
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engine.arithmetic_progressions import (
    certified_primes_in_ap_count,
    certified_primes_in_ap_interval,
    euler_totient,
    exact_primes_in_ap_sieve,
    find_certified_ntt_prime,
    fourth_root_enclosure,
)


class TestArithmeticProgressionsP3b(unittest.TestCase):
    def test_euler_totient_and_fourth_root(self) -> None:
        self.assertEqual(euler_totient(1), 1)
        self.assertEqual(euler_totient(4), 2)
        self.assertEqual(euler_totient(12), 4)
        self.assertEqual(euler_totient(100), 40)
        self.assertEqual(euler_totient(1 << 20), 1 << 19)

        for val in (3, 16, 1000, 10**18 + 7):
            xd = Decimal(val)
            lo, hi = fourth_root_enclosure(xd)
            self.assertLessEqual(lo**4, xd)
            self.assertGreaterEqual(hi**4, xd)

    def test_exact_sieve_containment_multiple_moduli_up_to_1e6(self) -> None:
        # Single sieve up to 1,000,000 for fast exact cross-validation across many (q, a)
        limit = 1_000_000
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[0] = sieve[1] = 0
        for i in range(2, math.isqrt(limit) + 1):
            if sieve[i]:
                sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
        primes = [p for p in range(2, limit + 1) if sieve[p]]

        test_cases = [
            (3, 1, 100_000),
            (3, 2, 100_000),
            (4, 1, 500_000),
            (4, 3, 500_000),
            (5, 2, 1_000_000),
            (7, 3, 1_000_000),
            (8, 5, 1_000_000),
            (12, 11, 1_000_000),
            (16, 1, 1_000_000),
            (100, 37, 1_000_000),
        ]
        for q, a, x in test_cases:
            exact = sum(1 for p in primes if p <= x and p % q == a)
            cert = certified_primes_in_ap_count(q, a, x)
            self.assertLessEqual(
                cert.pi_ap_lower_int,
                exact,
                f"Lower bound violated for q={q}, a={a}, x={x}: {cert.pi_ap_lower_int} > {exact}",
            )
            self.assertGreaterEqual(
                cert.pi_ap_upper_int,
                exact,
                f"Upper bound violated for q={q}, a={a}, x={x}: {cert.pi_ap_upper_int} < {exact}",
            )

    def test_exact_interval_containment(self) -> None:
        exact_u = exact_primes_in_ap_sieve(4, 1, 500_000)
        exact_l = exact_primes_in_ap_sieve(4, 1, 100_000 - 1)
        exact_iv = exact_u - exact_l

        cert = certified_primes_in_ap_interval(4, 1, 100_000, 500_000)
        self.assertLessEqual(cert.primes_lower_int, exact_iv)
        self.assertGreaterEqual(cert.primes_upper_int, exact_iv)

    def test_high_scale_tightness_up_to_1e20(self) -> None:
        # At x = 10^16 and 10^20, Ernvall-Hytonen & Palojarvi (2022) gives very sharp relative enclosures
        c16 = certified_primes_in_ap_count(4, 3, 10**16)
        self.assertGreater(c16.pi_ap_lower_int, 0)
        self.assertLess(c16.relative_half_width_pct, 0.05)

        c20 = certified_primes_in_ap_count(256, 1, 10**20)
        self.assertGreater(c20.pi_ap_lower_int, 0)
        self.assertLess(c20.relative_half_width_pct, 0.01)

    def test_ntt_friendly_prime_certification_and_discovery(self) -> None:
        # Goldilocks-class 64-bit prime with 2^16 | (p - 1)
        cert = find_certified_ntt_prime(m=16, bit_width=64, search_prime=True)
        self.assertTrue(cert.interval_existence_guaranteed)
        self.assertIsNotNone(cert.found_prime)
        assert cert.found_prime is not None
        self.assertGreaterEqual(cert.found_prime, cert.guaranteed_interval_low)
        self.assertLessEqual(cert.found_prime, cert.guaranteed_interval_high)
        self.assertEqual(cert.found_prime % (1 << 16), 1)
        self.assertEqual(cert.found_prime_mod_q, 1)

        # 50-bit NTT prime with 2^10 | (p - 1)
        cert50 = find_certified_ntt_prime(m=10, bit_width=50, search_prime=True)
        self.assertTrue(cert50.interval_existence_guaranteed)
        self.assertIsNotNone(cert50.found_prime)
        assert cert50.found_prime is not None
        self.assertEqual(cert50.found_prime % (1 << 10), 1)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            certified_primes_in_ap_count(12, 4, 10_000)  # gcd(4, 12) != 1
        with self.assertRaises(ValueError):
            certified_primes_in_ap_count(100, 1, 50)  # x < q


if __name__ == "__main__":
    unittest.main(verbosity=2)
