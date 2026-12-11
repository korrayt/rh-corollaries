# Mathematical Assurance Chain Audit (Lean 4 ↔ Python Runtime)

**Repository:** `korrayt/rh-corollaries`  
**Audit Date:** 2026-12-12  
**Upstream Proof Base:** `leanprover-community/riemann-hypothesis` (`b658792497a`)

This audit explicitly documents the boundary between:
1. **Unconditionally Proved in Lean 4** (0 `sorry`, verified on `[propext, Classical.choice, Quot.sound]`),
2. **Explicit Analytic Literature Hypotheses** (formally typed as Lean `Prop` predicates, NOT claimed as Lean-proved), and
3. **Runtime Numerical Soundness** (Python 80-digit directed-rounding interval arithmetic + exact witnesses).

---

## 1. Theorem-to-Code Assurance Matrix

| Layer | Lean 4 Declarations | Axioms & `sorry` | Python Implementation | Numerical Rounding / Verification Guarantee | Remaining Unformalized Analytic Step |
|---|---|---|---|---|---|
| **Core RH & Dirichlet GRH** | `RHCorollaries.Basic` (12 decls), `CertifiedPrimeBounds.tauCeti_dirichletGRH` | Standard 3 only, 0 `sorry` | Discharges GRH premises for P2, P3a, P3b | N/A (symbolic) | None (beyond upstream `Main` proof) |
| **P2 Prime Counting & Gaps** | `SchoenfeldTransfer` (10 decls), `abs_pi_sub_offset_Li_lt_of_unshifted_li_bound` | Standard 3 only, 0 `sorry` | `engine/certified_prime_engine.py` | 80-digit `ROUND_FLOOR`/`ROUND_CEILING`; self-certified `exp`/`ln`/`sqrt`; positive-term `Li` series + geometric tail; Ramanujan–Soldner `li(2)` | Schoenfeld (1976) Cor. 1 constant `1/(8π)` (`SchoenfeldPiBound`) |
| **P3a Deterministic Miller–Rabin** | `MillerRabin` (5 decls) + `prime_iff_isStrongProbablePrime_of_bach_unconditional_grh` | Standard 3 only, 0 `sorry` | `engine/miller_rabin.py` | Outward-rounded `ceil(2 (ln n)²)` via self-certified `ln_enclosure`; composite witnesses are **100% unconditional exact certificates** | Prime verdicts depend on Bach (1990) Thm 2 constant `2` (`BachLeastNonResidueBound`); Dirichlet GRH premise is Lean-discharged |
| **P3b Primes in AP & NTT Primes** | `ArithmeticProgressions` (7 decls) + `continuousOn_LFunctionResidueClassAux_of_half_lt_re`, `no_siegel_zero_all_chars_mod` | Standard 3 only, 0 `sorry` | `engine/arithmetic_progressions.py` | 80-digit outward rounding of verbatim Ernvall-Hytönen & Palojärvi (2022) Theorem & Corollary (`arXiv:2003.01925v4`); cross-checked vs exact sieve up to `10^6` | Explicit constants in `E_EHP2022(q, x)` (`DirichletAPBound`); Dirichlet GRH & Siegel-zero absence are Lean-discharged |

---

## 2. Explicit Scope Boundaries & Non-Claims

1. **Dirichlet GRH ≠ General Automorphic/Artin GRH:**
   The upstream Lean proof covers `ζ(s)` and all Dirichlet `L`-functions `L(s, χ)`. Every theorem in `rh-corollaries` (including Bach 1990 Theorem 2 via `exists_nonprincipal_dirichletChar_eq_one_on_strongLiars` and Ernvall-Hytönen & Palojärvi 2022 via characters mod `q`) uses **strictly Dirichlet GRH**, never Dedekind/Artin/automorphic GRH.
2. **Known Formalizations vs. Original Research:**
   - Formalizing Miller–Rabin strong-liar subgroup structure, Schoenfeld's transfer chain, and `LFunctionResidueClassAux` half-plane continuity are **engineering & formalization contributions** built on known analytic number theory, NOT new mathematical theorems.
   - Potential original research directions (e.g., prime-base subgroup reduction `~11.4x` speedup, tighter power-of-two modulus `q = 2^m` explicit constants for ZK-SNARK NTT primes) are tracked separately in `RESEARCH_OPPORTUNITIES.md`.
3. **Python Runtime vs. Formal Extraction:**
   Python code is audited against the Lean specifications and self-certifies `exp`, `ln`, `sqrt`, and `x^{1/4}` enclosures at runtime using only directed-rounding `{+, -, *, /}`, but is not auto-extracted from Lean's kernel. A future Lean `native_decide` / verified interval kernel would close the final compiler-trust gap.
