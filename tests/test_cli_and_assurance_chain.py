#!/usr/bin/env python3
"""
P3c End-to-End CLI & Assurance Chain Verification Tests
=======================================================
"""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_cli(*args: str) -> dict:
    proc = subprocess.run(
        [sys.executable, "-m", "engine.cli", *args],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


class TestCLIChainP3c(unittest.TestCase):
    def test_count_and_interval_cli(self) -> None:
        c = run_cli("count", "1000000", "--normalization", "li")
        self.assertLessEqual(c["pi_lower_bound"], 78498)
        self.assertGreaterEqual(c["pi_upper_bound"], 78498)
        self.assertEqual(c["normalization"], "li")

        iv = run_cli("interval", "100000", "200000")
        self.assertTrue(iv["prime_guaranteed"])
        self.assertLessEqual(iv["count_lower_bound"], 8392)
        self.assertGreaterEqual(iv["count_upper_bound"], 8392)

    def test_is_prime_cli(self) -> None:
        c_carm = run_cli("is-prime", "561")
        self.assertFalse(c_carm["is_prime"])
        self.assertEqual(c_carm["certification_status"], "unconditional_composite_witness")

        c_prime = run_cli("is-prime", "104729")
        self.assertTrue(c_prime["is_prime"])
        self.assertIn("conditional_on_Bach_1990", c_prime["certification_status"])

    def test_ap_and_ntt_cli(self) -> None:
        ap = run_cli("ap-count", "4", "3", "10000000000000000")
        self.assertGreater(ap["pi_ap_lower_int"], 0)
        self.assertIn("ErnvallHytonenPalojarvi_2022", ap["certification_status"])

        ntt = run_cli("ntt-prime", "--m", "12", "--bits", "48")
        self.assertTrue(ntt["interval_existence_guaranteed"])
        self.assertEqual(ntt["found_prime_mod_q"], 1)

    def test_audit_chain_cli(self) -> None:
        audit = run_cli("audit-chain")
        self.assertEqual(audit["package"], "rh-corollaries")
        self.assertEqual(len(audit["assurance_chain"]), 4)

    def test_dashboard_html_integrity(self) -> None:
        html_path = ROOT / "web" / "certified_prime_dashboard.html"
        self.assertTrue(html_path.exists(), "Dashboard HTML must exist")
        text = html_path.read_text(encoding="utf-8")
        # Must clearly distinguish exact vs conditional and disclaim JS float precision
        self.assertIn("EXACT", text)
        self.assertIn("CONDITIONAL", text)
        self.assertIn("IEEE-754", text)
        self.assertIn("Ernvall-Hytönen", text)
        self.assertIn("Bach (1990)", text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
