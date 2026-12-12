#!/usr/bin/env python3
"""Adversarial unit tests for P3a Deterministic Miller-Rabin (Bach 1990)."""
import math
import sys
import unittest
from decimal import Decimal
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engine"))

from miller_rabin import (
    bach_bound_hi,
    exp_enclosure_strict,
    is_prime_miller_rabin_bach,
    is_strong_probable_prime,
    ln_enclosure_certified,
)


def trial_is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


class TestMillerRabinP3a(unittest.TestCase):
    def test_exp_and_ln_self_certification(self):
        for n in [2, 3, 17, 2657, 10**6, 10**18, 2**127 - 1]:
            d = Decimal(n)
            lo, hi = ln_enclosure_certified(d)
            self.assertLessEqual(lo, hi)
            self.assertLessEqual(exp_enclosure_strict(lo)[1], d)
            self.assertGreaterEqual(exp_enclosure_strict(hi)[0], d)

    def test_bach_bound_outward_rounding(self):
        for n in [3, 10, 561, 10**6, 10**18, 2**127 - 1]:
            b = bach_bound_hi(n)
            exact_float = 2.0 * (math.log(n) ** 2)
            self.assertGreaterEqual(b, math.floor(exact_float))

    def test_exhaustive_small_integers(self):
        for n in range(0, 5000):
            res = is_prime_miller_rabin_bach(n)
            expected = trial_is_prime(n)
            self.assertEqual(res.is_prime, expected, f"Mismatch at n={n}")
            if not expected and n >= 3 and n % 2 == 1:
                self.assertIsNotNone(res.witness)
                self.assertFalse(is_strong_probable_prime(n, res.witness))

    def test_carmichael_numbers(self):
        carmichaels = [
            561,
            1105,
            1729,
            2465,
            2821,
            6601,
            8911,
            10585,
            15841,
            29341,
            41041,
            46657,
            52633,
            62745,
            63973,
            75361,
            172081,
            341550071728321,
        ]
        for c in carmichaels:
            res = is_prime_miller_rabin_bach(c)
            self.assertFalse(res.is_prime, f"Carmichael number {c} falsely passed!")
            self.assertIsNotNone(res.witness)
            self.assertEqual(res.certification_status, "unconditional_composite_witness")

    def test_strong_pseudoprimes_to_consecutive_prime_bases(self):
        # Famous smallest strong pseudoprimes to first k prime bases (OEIS A014233)
        strong_psps = [
            (2047, [2]),
            (1373653, [2, 3]),
            (25326001, [2, 3, 5]),
            (3215031751, [2, 3, 5, 7]),
            (2152302898747, [2, 3, 5, 7, 11]),
            (3474749660383, [2, 3, 5, 7, 11, 13]),
            (341550071728321, [2, 3, 5, 7, 11, 13, 17]),
            (3825123056546413051, [2, 3, 5, 7, 11, 13, 17, 19, 23]),
            (318665857834031151167461, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]),
        ]
        for n, fooling_bases in strong_psps:
            for b in fooling_bases:
                self.assertTrue(is_strong_probable_prime(n, b), f"{n} should fool base {b}")
            res = is_prime_miller_rabin_bach(n)
            self.assertFalse(res.is_prime, f"Strong PSP {n} falsely passed Bach test!")
            self.assertIsNotNone(res.witness)
            self.assertLessEqual(res.witness, res.bach_bound_upper)

    def test_large_primes_and_large_composites(self):
        # Known Mersenne primes: 2^61-1, 2^89-1, 2^107-1, 2^127-1
        p61 = (1 << 61) - 1
        p89 = (1 << 89) - 1
        p107 = (1 << 107) - 1
        p127 = (1 << 127) - 1
        for p in [p61, p89, p107, p127]:
            res = is_prime_miller_rabin_bach(p)
            self.assertTrue(res.is_prime, f"Mersenne prime {p} falsely rejected!")
        # Large 122-bit, 150-bit, 216-bit, and 254-bit composites
        for comp in [p61 * p61, p61 * p89, p89 * p127, p127 * p127, (1 << 256) - 1]:
            res = is_prime_miller_rabin_bach(comp)
            self.assertFalse(res.is_prime, f"Large composite {comp} falsely passed!")
            self.assertIsNotNone(res.witness)

    def test_prime_base_reduction_equivalence(self):
        # Verify exact agreement with full integer-base mode across primes, Carmichael numbers,
        # strong pseudoprimes (up to 318665857834031151167461), and 127-bit Mersenne prime
        samples = [
            0, 1, 2, 3, 4, 9, 15, 561, 1105, 1729, 104729,
            3825123056546413051, 318665857834031151167461,
            (1 << 61) - 1, (1 << 127) - 1, ((1 << 61) - 1) ** 2,
        ]
        for n in samples:
            full_res = is_prime_miller_rabin_bach(n, prime_bases_only=False)
            pb_res = is_prime_miller_rabin_bach(n, prime_bases_only=True)
            self.assertEqual(full_res.is_prime, pb_res.is_prime, f"Disagreement on {n}")
            if pb_res.is_prime and n >= 1000:
                self.assertLess(pb_res.bases_tested, full_res.bases_tested)
                self.assertIn("prime_bases", pb_res.lean_foundation)


if __name__ == "__main__":
    unittest.main(verbosity=2)
