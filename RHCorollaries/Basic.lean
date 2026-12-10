module

public import Main
public import Lib.Analytic.EntireLFunction

/-!
# Unconditional Corollaries of the Riemann Hypothesis and GRH

This module derives unconditional analytic number theory consequences directly from the formally
verified `Main` theorems (`riemannHypothesis`, `riemannZeta_eq_zero_re`,
`LFunction_ne_zero_of_half_lt_re`, and `LFunction_eq_zero_re`) in
`leanprover-community/riemann-hypothesis`.

## Main Unconditional Results

* `riemannZeta_ne_zero_of_half_lt_re`: `ζ(s) ≠ 0` for all `s` with `Re s > 1/2` and `s ≠ 1`.
* `riemannZeta_ne_zero_of_pos_of_lt_half`: `ζ(s) ≠ 0` on the left half of the critical strip
  `0 < Re s < 1/2`.
* `riemannZeta_ne_zero_of_re_ne_half`: `ζ(s) ≠ 0` anywhere in the critical strip `0 < Re s < 1`
  off the critical line `Re s = 1/2`.
* `riemannZeta_eq_zero_iff_trivial_or_re_half`: every zero of `ζ(s)` (`s ≠ 1`) is either a trivial
  zero `-2(n+1)` or lies on `Re s = 1/2`.
* `LFunction_ne_zero_of_pos_of_lt_half`: every Dirichlet `L`-function `L(χ, s)` is nonvanishing on
  `0 < Re s < 1/2`.
* `no_siegel_zero`: **Unconditional absence of Landau–Siegel zeros** — no Dirichlet `L`-function
  has a real zero `σ ∈ (1/2, 1)` (nor in `(0, 1/2)`).
* `entireL_ne_zero_of_half_lt_re`: the completed/entire `L`-function `New.entireL χ` has no zeros
  anywhere in the open half-plane `Re s > 1/2` (including `s = 1`).
* `differentiableAt_logDeriv_riemannZeta_of_half_lt_re`: `ζ'/ζ` is holomorphic on
  `{s | 1/2 < Re s} \ {1}`.
* `differentiableAt_logDeriv_LFunction_of_half_lt_re`: `L'(χ, s) / L(χ, s)` is holomorphic on
  `{s | 1/2 < Re s}` for non-principal `χ`, and on `{s | 1/2 < Re s} \ {1}` for principal `χ`.
* `differentiableAt_logDeriv_entireL_of_half_lt_re`: `logDeriv (New.entireL χ)` is holomorphic on
  the entire open half-plane `Re s > 1/2`.
-/

@[expose] public section

open Complex DirichletCharacter

namespace RHCorollaries

/-! ### 1. Zero-Free Regions for the Riemann Zeta Function -/

/-- Unconditional zero-free half-plane for `ζ(s)`: `ζ(s) ≠ 0` whenever `Re s > 1/2` and `s ≠ 1`. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhalf := riemannZeta_eq_zero_re s hz htriv hne
  linarith

/-- Unconditional zero-free left half of the critical strip for `ζ(s)`:
`ζ(s) ≠ 0` whenever `0 < Re s < 1/2`. -/
theorem riemannZeta_ne_zero_of_pos_of_lt_half {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : s ≠ 1 := by
    intro h
    subst h
    norm_num at h1
  have hhalf := riemannZeta_eq_zero_re s hz htriv hne
  linarith

/-- Unconditional nonvanishing of `ζ(s)` in the critical strip off the critical line `Re s = 1/2`. -/
theorem riemannZeta_ne_zero_of_re_ne_half {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hne : s.re ≠ 1 / 2) : riemannZeta s ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact riemannZeta_ne_zero_of_pos_of_lt_half h0 hlt
  · refine riemannZeta_ne_zero_of_half_lt_re hgt ?_
    intro h
    subst h
    norm_num at h1

/-- Complete classification of zeros of `ζ(s)` away from `s = 1`: every zero is either a trivial
zero `-2(n+1)` or lies on the critical line `Re s = 1/2`. -/
theorem riemannZeta_eq_zero_imp_trivial_or_re_half {s : ℂ} (hz : riemannZeta s = 0) (hne : s ≠ 1) :
    (∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∨ s.re = 1 / 2 := by
  by_cases htriv : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)
  · exact Or.inl htriv
  · exact Or.inr (riemannZeta_eq_zero_re s hz htriv hne)

/-! ### 2. Unconditional Absence of Landau–Siegel Zeros & GRH Zero-Free Regions -/

/-- Unconditional nonvanishing of every Dirichlet `L`-function on the left half of the critical
strip `0 < Re s < 1/2`. -/
theorem LFunction_ne_zero_of_pos_of_lt_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  have hhalf := LFunction_eq_zero_re N χ s h0 (by linarith) hz
  linarith

/-- Unconditional nonvanishing of `L(χ, s)` anywhere in the critical strip `0 < Re s < 1`
off the critical line `Re s = 1/2`. -/
theorem LFunction_ne_zero_of_re_ne_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hne : s.re ≠ 1 / 2) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  exact hne (LFunction_eq_zero_re N χ s h0 h1 hz)

/-- **Unconditional absence of Landau–Siegel zeros:** for every modulus `N ≥ 1`, every Dirichlet
character `χ` mod `N`, and every real `σ ∈ (1/2, 1)`, `L(χ, σ) ≠ 0`. -/
theorem no_siegel_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ}
    (h1 : 1 / 2 < σ) (h2 : σ < 1) :
    DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  refine LFunction_ne_zero_of_half_lt_re N χ (σ : ℂ) (by simpa using h1) (Or.inr ?_)
  intro h
  have : σ = 1 := by simpa using congrArg Complex.re h
  linarith

/-- Unconditional absence of real zeros of `L(χ, σ)` anywhere in `(0, 1) \ {1/2}`. -/
theorem no_real_zero_off_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ}
    (h0 : 0 < σ) (h1 : σ < 1) (hne : σ ≠ 1 / 2) :
    DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
  LFunction_ne_zero_of_re_ne_half χ (by simpa using h0) (by simpa using h1) (by simpa using hne)

/-- Unconditional nonvanishing of `New.entireL χ` on the entire open half-plane `Re s > 1/2`,
including at `s = 1` for principal characters. -/
theorem entireL_ne_zero_of_half_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    New.entireL χ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact New.entireL_ne_zero χ le_rfl
  · rw [New.entireL_ne_zero_iff χ h1]
    exact LFunction_ne_zero_of_half_lt_re N χ s hs (Or.inr h1)

/-! ### 3. Holomorphicity of Logarithmic Derivatives on `Re s > 1/2` -/

/-- Unconditional holomorphicity of `logDeriv (New.entireL χ)` on the entire open half-plane
`Re s > 1/2`. This is the analytic gateway to explicit formulas with `O(x^{1/2} log x)` error. -/
theorem differentiableAt_logDeriv_entireL_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (logDeriv (New.entireL χ)) s := by
  have h_an : AnalyticAt ℂ (New.entireL χ) s := New.analyticAt_entireL χ s
  have h_ne : New.entireL χ s ≠ 0 := entireL_ne_zero_of_half_lt_re χ hs
  have h_eq : logDeriv (New.entireL χ) = fun z ↦ deriv (New.entireL χ) z / New.entireL χ z := rfl
  rw [h_eq]
  exact h_an.deriv.differentiableAt.div h_an.differentiableAt h_ne

/-- Unconditional holomorphicity of `ζ'/ζ` on `{s : ℂ | 1/2 < s.re} \ {1}`. -/
theorem differentiableAt_logDeriv_riemannZeta_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re)
    (hne : s ≠ 1) :
    DifferentiableAt ℂ (logDeriv riemannZeta) s := by
  have h_diff_nhds : ∀ᶠ z in nhds s, DifferentiableAt ℂ riemannZeta z := by
    filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hne] with z hz
    exact differentiableAt_riemannZeta hz
  have h_an : AnalyticAt ℂ riemannZeta s :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 h_diff_nhds
  have h_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hs hne
  have h_eq : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := rfl
  rw [h_eq]
  exact h_an.deriv.differentiableAt.div h_an.differentiableAt h_ne

/-- Unconditional holomorphicity of `L'(χ, s) / L(χ, s)` on `Re s > 1/2` (away from `s = 1`
for principal `χ`). -/
theorem differentiableAt_logDeriv_LFunction_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    DifferentiableAt ℂ (logDeriv (DirichletCharacter.LFunction χ)) s := by
  have h_diff_nhds : ∀ᶠ z in nhds s, DifferentiableAt ℂ (DirichletCharacter.LFunction χ) z := by
    rcases h with hχ | hne
    · exact Filter.Eventually.of_forall fun z ↦
        DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
    · filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hne] with z hz
      exact DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)
  have h_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 h_diff_nhds
  have h_ne : DirichletCharacter.LFunction χ s ≠ 0 :=
    LFunction_ne_zero_of_half_lt_re N χ s hs h
  have h_eq : logDeriv (DirichletCharacter.LFunction χ) =
      fun z ↦ deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z := rfl
  rw [h_eq]
  exact h_an.deriv.differentiableAt.div h_an.differentiableAt h_ne

end RHCorollaries
