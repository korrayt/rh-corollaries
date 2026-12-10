#!/usr/bin/env python3
"""Strict Lean 4 axiom gate for CI and local verification."""
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: check_axioms.py <lean_file> [min_checked]", file=sys.stderr)
        return 2
    lean_file = sys.argv[1]
    min_checked = int(sys.argv[2]) if len(sys.argv) >= 3 else 1

    proc = subprocess.run(
        ["lake", "env", "lean", lean_file],
        capture_output=True,
        text=True,
    )
    output = proc.stdout + "\n" + proc.stderr
    print(output.strip())
    if proc.returncode != 0:
        print(f"FAIL: `lake env lean {lean_file}` exited with {proc.returncode}", file=sys.stderr)
        return 1

    if "sorryAx" in output or "uses `sorry`" in output:
        print("FAIL: `sorry` / `sorryAx` detected in verification output!", file=sys.stderr)
        return 1

    pattern = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
    matches = pattern.findall(output)
    if len(matches) < min_checked:
        print(
            f"FAIL: expected at least {min_checked} axiom checks, found {len(matches)}",
            file=sys.stderr,
        )
        return 1

    bad = []
    for name, raw in matches:
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        disallowed = axioms - ALLOWED
        if disallowed:
            bad.append((name, sorted(disallowed)))

    if bad:
        for name, dis in bad:
            print(f"FAIL: {name} uses disallowed axioms: {dis}", file=sys.stderr)
        return 1

    print(
        f"PASS: Verified {len(matches)} declaration(s) in {lean_file}; "
        f"only standard axioms {sorted(ALLOWED)} used."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
