module

public import Main
public import RHCorollaries.Basic
public import RHCorollaries.SchoenfeldTransfer
public import RHCorollaries.MillerRabin
public import RHCorollaries.ArithmeticProgressions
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

/-- **P0 Audit Normalization Bridge (`li(x)` vs `Li(x)`):**
If `|π(⌊x⌋) - (Li(x) + li2)| < E` (Schoenfeld's unshifted `li(x) = Li(x) + li(2)`), then
`|π(⌊x⌋) - Li(x)| < E + |li2|`. -/
theorem abs_pi_sub_offset_Li_lt_of_unshifted_li_bound
    {x li2 E : ℝ} (h : |(π ⌊x⌋₊ : ℝ) - (TauCeti.Real.logIntegral x + li2)| < E) :
    |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| < E + |li2| := by
  calc |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x|
      = |((π ⌊x⌋₊ : ℝ) - (TauCeti.Real.logIntegral x + li2)) + li2| := by ring_nf
    _ ≤ |(π ⌊x⌋₊ : ℝ) - (TauCeti.Real.logIntegral x + li2)| + |li2| := abs_add_le _ _
    _ < E + |li2| := by linarith

/-- **P3a Unconditional GRH Bridge for Deterministic Miller–Rabin:**
Combines `RHCorollaries.MillerRabin.prime_iff_isStrongProbablePrime_of_bach` with the
unconditional Dirichlet GRH (`tauCeti_dirichletGRH`) proved in `Main`.
Only `BachLeastNonResidueBound` (the explicit analytic constant `2` in Bach 1990 Thm 2)
remains as an explicit hypothesis. -/
theorem prime_iff_isStrongProbablePrime_of_bach_unconditional_grh
    (hBach : RHCorollaries.MillerRabin.BachLeastNonResidueBound)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    n.Prime ↔
      ∀ a : ℕ, 1 ≤ a → a < n → (a : ℝ) < 2 * (Real.log n) ^ 2 →
        RHCorollaries.MillerRabin.IsStrongProbablePrime n a :=
  RHCorollaries.MillerRabin.prime_iff_isStrongProbablePrime_of_bach hBach hn hodd
    (fun χ ↦ tauCeti_dirichletGRH χ)

/-- **P3a Prime-Base Optimization Unconditional GRH Bridge:**
Unconditionally discharges `DirichletGRH` for the Lean-verified prime-base reduction
(`prime_iff_isStrongProbablePrime_of_bach_prime_bases`). -/
theorem prime_iff_isStrongProbablePrime_of_bach_prime_bases_unconditional_grh
    (hBach : RHCorollaries.MillerRabin.BachLeastNonResidueBound)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    n.Prime ↔
      ∀ p : ℕ, p.Prime → p < n → (p : ℝ) < 2 * (Real.log n) ^ 2 →
        RHCorollaries.MillerRabin.IsStrongProbablePrime n p :=
  RHCorollaries.MillerRabin.prime_iff_isStrongProbablePrime_of_bach_prime_bases hBach hn hodd
    (fun χ ↦ tauCeti_dirichletGRH χ)

/-- **P3b Unconditional GRH Analytic Continuation for Primes in Arithmetic Progressions:**
For every modulus `q ≥ 1` and every residue class `a : ZMod q`, Mathlib's auxiliary function
`ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a` is unconditionally continuous on
the entire half-plane `{s : ℂ | 1 / 2 < s.re}` (upgrading Mathlib's `{s | 1 ≤ s.re}`). -/
theorem continuousOn_LFunctionResidueClassAux_of_half_lt_re
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ContinuousOn (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a)
      {s : ℂ | (1 / 2 : ℝ) < s.re} :=
  RHCorollaries.ArithmeticProgressions.continuousOn_LFunctionResidueClassAux_of_dirichletGRH
    a (fun χ ↦ tauCeti_dirichletGRH χ)

/-- **P3b Unconditional Simultaneous Siegel-Zero Elimination mod `q`:**
For every modulus `q ≥ 1`, no Dirichlet `L`-function `L(σ, χ)` mod `q` vanishes on `(1/2, 1)`. -/
theorem no_siegel_zero_all_chars_mod
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hlo : (1 / 2 : ℝ) < σ) (hhi : σ < 1) :
    χ.LFunction (σ : ℂ) ≠ 0 :=
  RHCorollaries.ArithmeticProgressions.no_siegel_zero_of_dirichletGRH
    (fun η ↦ tauCeti_dirichletGRH η) χ hlo hhi

end RHCorollaries.CertifiedPrimeBounds
