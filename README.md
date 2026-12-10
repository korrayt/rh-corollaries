# RHCorollaries — Formalized Unconditional Corollaries of RH & Dirichlet GRH in Lean 4

Machine-verified Lean 4 formalizations of classical analytic number theory consequences derived directly from `leanprover-community/riemann-hypothesis` (`Main`), using **zero `sorry`** and strictly Lean's 3 standard axioms (`[propext, Classical.choice, Quot.sound]`).

> **Scope & Academic Note:**
> - Here **GRH** refers specifically to the Generalized Riemann Hypothesis for **Dirichlet $L$-functions** $L(\chi, s)$ (not general automorphic $L$-functions).
> - The theorems below are **formalizations of well-known classical consequences** of RH and Dirichlet GRH (such as the absence of Landau–Siegel zeros and the holomorphicity of $\zeta'/\zeta$ and $L'/L$ on $\mathrm{Re}(s) > 1/2$), not new mathematical discoveries.

## Formalized Unconditional Theorems ([`RHCorollaries/Basic.lean`](RHCorollaries/Basic.lean))

1. **`riemannZeta_ne_zero_of_half_lt_re`**: $\zeta(s) \neq 0$ for all $\mathrm{Re}(s) > 1/2$, $s \neq 1$.
2. **`riemannZeta_ne_zero_of_pos_of_lt_half`**: $\zeta(s) \neq 0$ for $0 < \mathrm{Re}(s) < 1/2$.
3. **`riemannZeta_ne_zero_of_re_ne_half`**: $\zeta(s) \neq 0$ in the critical strip off $\mathrm{Re}(s) = 1/2$.
4. **`riemannZeta_eq_zero_imp_trivial_or_re_half`**: Complete classification of all zeros of $\zeta(s)$ ($s \neq 1$).
5. **`LFunction_ne_zero_of_pos_of_lt_half`** & **`LFunction_ne_zero_of_re_ne_half`**: Zero-free critical strip off $\mathrm{Re}(s) = 1/2$ for every Dirichlet $L$-function.
6. **`no_siegel_zero`** & **`no_real_zero_off_half`**: Absence of Landau–Siegel zeros for all moduli $N \ge 1$ and all Dirichlet characters $\chi$.
7. **`entireL_ne_zero_of_half_lt_re`**: Nonvanishing of `New.entireL χ` on the entire half-plane $\mathrm{Re}(s) > 1/2$ (including $s = 1$).
8. **`differentiableAt_logDeriv_entireL_of_half_lt_re`**, **`differentiableAt_logDeriv_riemannZeta_of_half_lt_re`**, **`differentiableAt_logDeriv_LFunction_of_half_lt_re`**: Holomorphicity of $\zeta'/\zeta$ and $L'/L$ on $\mathrm{Re}(s) > 1/2$.

## Certified Prime Bounds & TauCeti GRH Bridge ([`RHCorollaries/CertifiedPrimeBounds.lean`](RHCorollaries/CertifiedPrimeBounds.lean))

9. **`tauCeti_dirichletGRH`**, **`tauCeti_zeroFreeRightOf_half`**, **`tauCeti_dirichletGRH_primitive`**: Unconditional discharge of `TauCeti.DirichletGRH` and `TauCeti.ZeroFreeRightOf (1 / 2)` from `Main`, unlocking TauCeti's GRH-conditional API.
10. **`SchoenfeldPsiBound`**, **`SchoenfeldThetaBound`**, **`SchoenfeldPiBound`**: Formal predicates for Schoenfeld (1976) explicit bounds using `TauCeti.Real.logIntegral` ($\mathrm{Li}(x) = \int_2^x (\ln t)^{-1}\,dt$).
11. **`pi_sub_logIntegral_eq_theta_remainder`**: Exact remainder identity $\pi(x) - \mathrm{Li}(x) = \frac{\theta(x) - x}{\ln x} + \int_2^x \frac{\theta(t) - t}{t \ln^2 t}\,dt + \frac{2}{\ln 2}$.
12. **`abs_primes_in_Icc_sub_logIntegral_le`** & **`abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld`**: Certified prime count error bounds on arbitrary intervals $[l, u]$.
13. **`unconditional_psi_sub_theta_bound`**: Explicit bound on $\psi(x) - \theta(x)$ for all $x \ge 0$.

## P1b: Explicit Schoenfeld (1976) Transfer Chain ([`RHCorollaries/SchoenfeldTransfer.lean`](RHCorollaries/SchoenfeldTransfer.lean))

14. **`psi_sub_theta_le_fourteen_sqrt`**: Unconditional explicit bound $\psi(x) - \theta(x) \le 14\sqrt{x}$ for all $x \ge 1$ (via `log_mul_cbrt_le_six_sqrt`).
15. **`theta_sub_self_lt_of_schoenfeldPsi`**: Zero-loss upper transfer — `SchoenfeldPsiBound` implies $\theta(x) - x < \frac{\sqrt{x}\ln^2 x}{8\pi}$ for all $x \ge 73.2$.
16. **`abs_theta_sub_self_le_of_psi_bound`** & **`abs_theta_sub_self_lt_of_sharp_psi_bound`**: Explicit two-sided $\psi \to \theta$ transfer and sharp constant absorption once $\ln^2 x > 14/\delta$.
17. **`abs_primeCounting_sub_logIntegral_le_of_theta_sqrt_log_sq`**: Exact $\ln^2 t$ cancellation in Abel summation — $|\theta(t) - t| \le C\sqrt{t}\ln^2 t$ on $[x_0, x]$ implies
    $$|\pi(x) - \mathrm{Li}(x)| \le \left|\pi(x_0) - \mathrm{Li}(x_0) - \frac{\theta(x_0) - x_0}{\ln x_0}\right| + C\sqrt{x}\ln x + 2C(\sqrt{x} - \sqrt{x_0}).$$
18. **`abs_primeCounting_sub_logIntegral_le_of_schoenfeldTheta`** & **`schoenfeldPi_of_sharp_theta_bound`**: Direct $\theta \to (\pi - \mathrm{Li})$ specialization yielding the exact Schoenfeld inequality $|\pi(x) - \mathrm{Li}(x)| < \frac{\sqrt{x}\ln x}{8\pi}$ from any sharp $\theta$-bound with margin $\delta \in (0, 1)$ once $\ln x \ge 4/\delta$.
19. **`exists_prime_in_Icc_of_schoenfeld`**: Certified prime existence in short intervals $[l, u]$ ($2658 \le l \le u$) whenever $\frac{u - (l - 1)}{\ln u} > \frac{\sqrt{u}\ln u + \sqrt{l-1}\ln(l-1)}{8\pi}$.

## P2: Certified Prime Bounds Computation Engine ([`engine/certified_prime_engine.py`](engine/certified_prime_engine.py))

Zero-dependency Python 3 engine using **80-digit directed-rounding `decimal` interval arithmetic** (`ROUND_FLOOR` / `ROUND_CEILING`) and the monotone positive-term series for `TauCeti.Real.logIntegral` ($\mathrm{Li}(b) - \mathrm{Li}(a) = \ln(\ln b / \ln a) + \sum_{k=1}^{\infty} \frac{\ln^k b - \ln^k a}{k\cdot k!}$) with a rigorous geometric tail bound, cross-validated against independent Darboux sums:

```bash
# Certified enclosure for pi(10^12)
python3 engine/certified_prime_engine.py count 1000000000000

# Certified prime count in [l, u]
python3 engine/certified_prime_engine.py interval 1000000000000 1001000000000

# Smallest certified u >= l guaranteed to contain a prime
python3 engine/certified_prime_engine.py gap 1000000000000

# Run unit tests (8 tests) & benchmark suite (2657 up to 10^20)
python3 tests/test_certified_engine.py
python3 benchmarks/run_benchmarks.py
```

Highlights from [`benchmarks/BENCHMARK_REPORT.md`](benchmarks/BENCHMARK_REPORT.md):
- **100% containment** against exact published $\pi(x)$ values from $x = 2657$ up to $x = 10^{20}$ (`0.00000083%` relative half-width at $10^{20}$ in **`1.98 ms`**).
- Certified short-interval prime guarantees computed in **`~1–3 ms`** up to $l = 10^{18}$.

## Verification (Strict Axiom Gate + Engine Tests)

```bash
lake build
python3 scripts/check_axioms.py VerifyCorollaries.lean 29
python3 tests/test_certified_engine.py
```

`scripts/check_axioms.py` automatically fails with a non-zero exit code if any `sorry` / `sorryAx` or any axiom outside `{propext, Classical.choice, Quot.sound}` is detected.

## Next Research Milestone (P1 — Certified Prime Bounds)

- **Schoenfeld (1976) explicit bound** under RH:
  $$|\pi(x) - \mathrm{li}(x)| < \frac{\sqrt{x}\ln x}{8\pi} \quad (x \ge 2657)$$
- Followed by explicit bounds in arithmetic progressions, deterministic Miller–Rabin primality, and prime gap bounds.

## License

Apache 2.0 (matching `leanprover-community/riemann-hypothesis`).
