module

public import Main
public import RHCorollaries.Basic
public import RHCorollaries.SchoenfeldTransfer
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH

/-!
# Certified Prime Bounds — TauCeti GRH Bridge & Re-exported Schoenfeld Pipeline

Bridges `leanprover-community/riemann-hypothesis` (`Main`) unconditionally to `TauCeti.DirichletGRH`
and re-exports the explicit Schoenfeld (1976) transfer pipeline from
`RHCorollaries.SchoenfeldTransfer`.
-/

@[expose] public section

open Complex Real Filter MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace RHCorollaries.CertifiedPrimeBounds

/-- Unconditional `TauCeti.DirichletGRH χ` for every modulus `N ≥ 1` and Dirichlet character `χ`. -/
theorem tauCeti_dirichletGRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TauCeti.DirichletGRH χ := by
  rw [DirichletCharacter.dirichletGRH_iff_LFunction_ne_zero]
  intro s hs hne
  exact LFunction_ne_zero_of_half_lt_re N χ s hs hne

/-- Unconditional `TauCeti.ZeroFreeRightOf (1 / 2) χ.LFunction` in meromorphic-order form. -/
theorem tauCeti_zeroFreeRightOf_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TauCeti.ZeroFreeRightOf (1 / 2) χ.LFunction :=
  (DirichletCharacter.dirichletGRH_iff_zeroFreeRightOf χ).mp (tauCeti_dirichletGRH χ)

/-- Unconditional `TauCeti.DirichletGRH` for all primitive Dirichlet characters. -/
theorem tauCeti_dirichletGRH_primitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TauCeti.DirichletGRH χ.primitiveCharacter :=
  (DirichletCharacter.dirichletGRH_primitiveCharacter_iff χ).mpr (tauCeti_dirichletGRH χ)

export RHCorollaries.SchoenfeldTransfer (
  SchoenfeldPsiBound
  SchoenfeldThetaBound
  SchoenfeldPiBound
  abs_primes_in_Icc_sub_logIntegral_le
  abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld
)

/-- Exact certified remainder identity relating `π(x) - Li(x)` to `θ(t) - t` for all `x > 1`. -/
theorem pi_sub_logIntegral_eq_theta_remainder {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 :=
  Chebyshev.primeCounting_sub_logIntegral_eq hx

/-- Unconditional explicit upper bound on `ψ(x) - θ(x)` via `Chebyshev.psi_sub_theta_le_log_four_mul`. -/
theorem unconditional_psi_sub_theta_bound {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x ≤ Real.log 4 * (Real.sqrt x + max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  Chebyshev.psi_sub_theta_le_log_four_mul hx

end RHCorollaries.CertifiedPrimeBounds
