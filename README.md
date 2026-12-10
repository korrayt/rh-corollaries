# RHCorollaries — Unconditional Corollaries of the Riemann Hypothesis & GRH in Lean 4

Machine-verified unconditional consequences derived directly from `leanprover-community/riemann-hypothesis` (`Main`), using **zero `sorry`** and strictly Lean's 3 standard axioms (`[propext, Classical.choice, Quot.sound]`).

## Proved Unconditional Theorems ([`RHCorollaries/Basic.lean`](RHCorollaries/Basic.lean))

1. **`riemannZeta_ne_zero_of_half_lt_re`**: $\zeta(s) \neq 0$ for all $\operatorname{Re}(s) > 1/2$, $s \neq 1$.
2. **`riemannZeta_ne_zero_of_pos_of_lt_half`**: $\zeta(s) \neq 0$ for $0 < \operatorname{Re}(s) < 1/2$.
3. **`riemannZeta_ne_zero_of_re_ne_half`**: $\zeta(s) \neq 0$ in the critical strip off $\operatorname{Re}(s) = 1/2$.
4. **`riemannZeta_eq_zero_imp_trivial_or_re_half`**: Complete classification of all zeros of $\zeta(s)$ ($s \neq 1$).
5. **`LFunction_ne_zero_of_pos_of_lt_half`** & **`LFunction_ne_zero_of_re_ne_half`**: Zero-free critical strip off $\operatorname{Re}(s) = 1/2$ for every Dirichlet $L$-function.
6. **`no_siegel_zero`** & **`no_real_zero_off_half`**: **Unconditional absence of Landau–Siegel zeros** for all moduli $N \ge 1$ and all Dirichlet characters $\chi$.
7. **`entireL_ne_zero_of_half_lt_re`**: Nonvanishing of `New.entireL χ` on the entire half-plane $\operatorname{Re}(s) > 1/2$ (including $s = 1$).
8. **`differentiableAt_logDeriv_entireL_of_half_lt_re`**, **`differentiableAt_logDeriv_riemannZeta_of_half_lt_re`**, **`differentiableAt_logDeriv_LFunction_of_half_lt_re`**: Unconditional holomorphicity of $\zeta'/\zeta$ and $L'/L$ on $\operatorname{Re}(s) > 1/2$.

## Verification

```bash
lake build
lake env lean VerifyCorollaries.lean
```

## License

Apache 2.0 (matching `leanprover-community/riemann-hypothesis`).
