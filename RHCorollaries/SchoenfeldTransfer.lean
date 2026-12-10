module

public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
public import TauCeti.NumberTheory.Chebyshev.PsiSubTheta
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# P1b: Explicit Schoenfeld (1976) Transfer Theorems (`ψ → θ → π - Li → Prime Gaps`)

This module proves the complete explicit analytic transfer chain behind Schoenfeld's (1976)
prime-counting bounds, with **zero `sorry`** and strictly standard Lean axioms:

1. **Schoenfeld (1976) Target Predicates:** `SchoenfeldPsiBound`, `SchoenfeldThetaBound`,
   `SchoenfeldPiBound` (using `TauCeti.Real.logIntegral`, `Li x = ∫ t in 2..x, (log t)⁻¹`).
2. **Unconditional `ψ - θ ≤ 14 √x` (`psi_sub_theta_le_fourteen_sqrt`):**
   Using `x^{1/6} = exp(log x / 6) ≥ log x / 6`, the cube-root tail in
   `Chebyshev.psi_sub_theta_le_log_four_mul` collapses to `ψ(x) - θ(x) ≤ 14 √x` for all `x ≥ 1`.
3. **Explicit `ψ → θ` Transfers:**
   * `theta_sub_self_lt_of_schoenfeldPsi`: **zero-loss upper half** — `SchoenfeldPsiBound` implies
     `θ(x) - x < √x · (ln x)² / (8π)` for all `x ≥ 73.2`.
   * `abs_theta_sub_self_le_of_psi_bound`: `|ψ(x) - x| ≤ C √x ln² x` implies
     `|θ(x) - x| ≤ C √x ln² x + 14 √x` for all `x ≥ 1`.
   * `abs_theta_sub_self_lt_of_sharp_psi_bound`: with any margin `δ > 0`,
     `|ψ(x) - x| ≤ (C - δ) √x ln² x` implies `|θ(x) - x| < C √x ln² x` once `ln² x > 14 / δ`.
4. **Exact `θ → (π - Li)` Cancellation Transfer (`abs_primeCounting_sub_logIntegral_le_of_theta_sqrt_log_sq`):**
   When `|θ(t) - t| ≤ C √t ln² t` on `[x₀, x]`, the `ln² t` factor in
   `Chebyshev.abs_primeCounting_sub_logIntegral_le_combined` cancels **identically**, leaving
   `∫_{x₀}^x C t^{-1/2} dt = 2 C (√x - √x₀)`.
5. **Schoenfeld `π - Li` Corollary & Certified Short-Interval Prime Existence:**
   * `abs_primeCounting_sub_logIntegral_le_of_schoenfeldTheta`
   * `schoenfeldPi_of_sharp_theta_bound`
   * `abs_primes_in_Icc_sub_logIntegral_le`, `abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld`
   * `exists_prime_in_Icc_of_schoenfeld`
-/

@[expose] public section

open Real Filter MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace RHCorollaries.SchoenfeldTransfer

/-! ### 1. Schoenfeld (1976) Target Predicates -/

/-- **Schoenfeld (1976) explicit bound for `ψ(x)`** (Theorem 10):
`|ψ(x) - x| < √x · (ln x)² / (8 π)` for all `x ≥ 73.2`. -/
def SchoenfeldPsiBound : Prop :=
  ∀ x : ℝ, (73.2 : ℝ) ≤ x → |ψ x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

/-- **Schoenfeld (1976) explicit bound for `θ(x)`** (Theorem 10):
`|θ(x) - x| < √x · (ln x)² / (8 π)` for all `x ≥ 599`. -/
def SchoenfeldThetaBound : Prop :=
  ∀ x : ℝ, (599 : ℝ) ≤ x → |θ x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

/-- **Schoenfeld (1976) explicit bound for `π(x) - Li(x)`** (Corollary 1):
`|π(x) - Li(x)| < √x · ln x / (8 π)` for all `x ≥ 2657`, where `Li x = ∫ t in 2..x, (log t)⁻¹`. -/
def SchoenfeldPiBound : Prop :=
  ∀ x : ℝ, (2657 : ℝ) ≤ x →
    |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| <
      Real.sqrt x * Real.log x / (8 * Real.pi)

/-! ### 2. Elementary Calculus & `ψ - θ` Lemmas -/

/-- Exact integral `∫ t in a..b, (Real.sqrt t)⁻¹ = 2 * (√b - √a)` for `0 < a ≤ b`. -/
theorem integral_inv_sqrt_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.sqrt t)⁻¹ = 2 * (Real.sqrt b - Real.sqrt a) := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt u) (Real.sqrt t)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have h1 := (Real.hasDerivAt_sqrt ht_pos.ne').const_mul 2
    convert h1 using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact ((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.mpr ht_pos).ne').continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt t)⁻¹) volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- For every `x ≥ 1`, `log x * x ^ (1/3) ≤ 6 * √x`, via `log x / 6 ≤ exp (log x / 6) = x ^ (1/6)`. -/
theorem log_mul_cbrt_le_six_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x * x ^ ((1 : ℝ) / 3) ≤ 6 * Real.sqrt x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hexp : Real.log x / 6 ≤ Real.exp (Real.log x / 6) := by
    linarith [Real.add_one_le_exp (Real.log x / 6)]
  have hx16 : Real.exp (Real.log x / 6) = x ^ ((1 : ℝ) / 6) := by
    rw [Real.rpow_def_of_pos hx_pos]
    ring_nf
  rw [hx16] at hexp
  have hL_le : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by linarith
  have hmul : Real.log x * x ^ ((1 : ℝ) / 3) ≤ (6 * x ^ ((1 : ℝ) / 6)) * x ^ ((1 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right hL_le (Real.rpow_nonneg hx_pos.le _)
  have hpow : x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 3) = Real.sqrt x := by
    rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
    norm_num
  linarith [show (6 * x ^ ((1 : ℝ) / 6)) * x ^ ((1 : ℝ) / 3) = 6 * Real.sqrt x by
    rw [mul_assoc, hpow]]

/-- **Unconditional linear-in-`√x` bound on `ψ(x) - θ(x)`:**
for every `x ≥ 1`, `ψ(x) - θ(x) ≤ 14 * √x`. -/
theorem psi_sub_theta_le_fourteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    ψ x - θ x ≤ 14 * Real.sqrt x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hbase := Chebyshev.psi_sub_theta_le_log_four_mul hx_pos.le
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4_lt : Real.log 4 < (1.4 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hmax_le : max (Real.log x / Real.log 2 - 2) 0 ≤ Real.log x / Real.log 2 := by
    refine max_le (by linarith) (div_nonneg hlogx_nonneg (by linarith))
  have hterm : max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3) ≤ 9 * Real.sqrt x := by
    calc max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)
        ≤ (Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg hx_pos.le _)
      _ = (Real.log x * x ^ ((1 : ℝ) / 3)) / Real.log 2 := by ring
      _ ≤ (6 * Real.sqrt x) / Real.log 2 :=
          div_le_div_of_nonneg_right (log_mul_cbrt_le_six_sqrt hx) (by linarith)
      _ ≤ 9 * Real.sqrt x := by
          rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
          have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          nlinarith
  have hsum : Real.sqrt x + max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3) ≤
      10 * Real.sqrt x := by linarith
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc ψ x - θ x
      ≤ Real.log 4 * (Real.sqrt x + max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) := hbase
    _ ≤ Real.log 4 * (10 * Real.sqrt x) := mul_le_mul_of_nonneg_left hsum hlog4_pos
    _ ≤ 1.4 * (10 * Real.sqrt x) := by nlinarith [Real.sqrt_nonneg x]
    _ = 14 * Real.sqrt x := by ring

/-! ### 3. Explicit `ψ → θ` Transfers -/

/-- **Zero-loss upper half of `ψ → θ`:** `SchoenfeldPsiBound` immediately implies the upper
Schoenfeld inequality `θ(x) - x < √x · (ln x)² / (8π)` for all `x ≥ 73.2`. -/
theorem theta_sub_self_lt_of_schoenfeldPsi (hPsi : SchoenfeldPsiBound) {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    θ x - x < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have hle : θ x ≤ ψ x := Chebyshev.theta_le_psi x
  have hlt : ψ x - x < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
    (le_abs_self _).trans_lt (hPsi x hx)
  linarith

/-- **Explicit two-sided `ψ → θ` transfer:** for any `x ≥ 1` and `C`, if
`|ψ(x) - x| ≤ C * √x * (ln x)²`, then `|θ(x) - x| ≤ C * √x * (ln x)² + 14 * √x`. -/
theorem abs_theta_sub_self_le_of_psi_bound {C x : ℝ} (hx : 1 ≤ x)
    (hpsi : |ψ x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2) :
    |θ x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 + 14 * Real.sqrt x := by
  have hdiff_nonneg : 0 ≤ ψ x - θ x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hdiff_le : ψ x - θ x ≤ 14 * Real.sqrt x := psi_sub_theta_le_fourteen_sqrt hx
  have hrew : θ x - x = (ψ x - x) - (ψ x - θ x) := by ring
  rw [hrew]
  calc |(ψ x - x) - (ψ x - θ x)|
      ≤ |ψ x - x| + |ψ x - θ x| := abs_sub _ _
    _ = |ψ x - x| + (ψ x - θ x) := by rw [abs_of_nonneg hdiff_nonneg]
    _ ≤ C * Real.sqrt x * (Real.log x) ^ 2 + 14 * Real.sqrt x := add_le_add hpsi hdiff_le

/-- **Sharp `ψ → θ` constant absorption:** if `|ψ(x) - x| ≤ (C - δ) * √x * (ln x)²` with `δ > 0`
and `(ln x)² > 14 / δ` (for `x ≥ 1`), then `|θ(x) - x| < C * √x * (ln x)²`. -/
theorem abs_theta_sub_self_lt_of_sharp_psi_bound {C δ x : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ)
    (hlog : 14 / δ < (Real.log x) ^ 2)
    (hpsi : |ψ x - x| ≤ (C - δ) * Real.sqrt x * (Real.log x) ^ 2) :
    |θ x - x| < C * Real.sqrt x * (Real.log x) ^ 2 := by
  have htr := abs_theta_sub_self_le_of_psi_bound hx hpsi
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)
  have h14 : 14 < δ * (Real.log x) ^ 2 := by linarith [(div_lt_iff₀ hδ).mp hlog]
  have h14s : 14 * Real.sqrt x < δ * Real.sqrt x * (Real.log x) ^ 2 := by
    have := mul_lt_mul_of_pos_right h14 hsqrt_pos
    linarith
  linarith

/-! ### 4. Exact `θ → (π - Li)` Cancellation Transfer -/

/-- **Exact `θ → (π - Li)` transfer for `C √t ln² t` bounds:**
If `1 < x₀ ≤ x`, `0 ≤ C`, and `|θ(t) - t| ≤ C * √t * (ln t)²` on `[x₀, x]`, then the `(ln t)²`
factors cancel identically in the Abel-summation integral, giving:
`|π(x) - Li(x)| ≤ |π(x₀) - Li(x₀) - (θ(x₀) - x₀) / ln x₀| + C √x ln x + 2 C (√x - √x₀)`. -/
theorem abs_primeCounting_sub_logIntegral_le_of_theta_sqrt_log_sq {C x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x)
    (hθ : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ C * Real.sqrt t * (Real.log t) ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - TauCeti.Real.logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| +
        C * Real.sqrt x * Real.log x + 2 * C * (Real.sqrt x - Real.sqrt x₀) := by
  let ε : ℝ → ℝ := fun t ↦ C * (Real.log t) ^ 2 / Real.sqrt t
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀
  have hx_pos : 0 < x := hx₀_pos.trans_le hx₀x
  have hε_cont : ContinuousOn ε (uIcc x₀ x) := by
    rw [uIcc_of_le hx₀x]
    intro t ht
    have ht_pos : 0 < t := hx₀_pos.trans_le ht.1
    have h1 : ContinuousAt (fun u : ℝ ↦ C * (Real.log u) ^ 2) t :=
      continuousAt_const.mul ((Real.continuousAt_log ht_pos.ne').pow 2)
    have h2 : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
    exact (h1.div h2 (Real.sqrt_pos.mpr ht_pos).ne').continuousWithinAt
  have hε_int : IntervalIntegrable ε volume x₀ x := hε_cont.intervalIntegrable
  have hθ' : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t := by
    intro t ht
    have ht_pos : 0 < t := hx₀_pos.trans_le ht.1
    have hteq : t * ε t = C * Real.sqrt t * (Real.log t) ^ 2 := by
      dsimp only [ε]
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      rw [mul_div_assoc', div_eq_iff hne]
      calc t * (C * Real.log t ^ 2)
          = C * (Real.sqrt t * Real.sqrt t) * Real.log t ^ 2 := by rw [hsq]; ring
        _ = C * Real.sqrt t * Real.log t ^ 2 * Real.sqrt t := by ring
    rw [hteq]
    exact hθ t ht
  have hcomb := Chebyshev.abs_primeCounting_sub_logIntegral_le_combined hx₀ hx₀x hε_int hθ'
  have hbx : x * ε x / Real.log x = C * Real.sqrt x * Real.log x := by
    dsimp only [ε]
    have hne_s : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hne_l : Real.log x ≠ 0 := (Real.log_pos (hx₀.trans_le hx₀x)).ne'
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    rw [div_eq_iff hne_l, mul_div_assoc', div_eq_iff hne_s]
    calc x * (C * Real.log x ^ 2)
        = C * (Real.sqrt x * Real.sqrt x) * Real.log x ^ 2 := by rw [hsq]; ring
      _ = C * Real.sqrt x * Real.log x * Real.log x * Real.sqrt x := by ring
  have hint_eq : ∫ t in x₀..x, ε t / (Real.log t) ^ 2 = 2 * C * (Real.sqrt x - Real.sqrt x₀) := by
    have hcongr : EqOn (fun t : ℝ ↦ ε t / (Real.log t) ^ 2)
        (fun t : ℝ ↦ C * (Real.sqrt t)⁻¹) (uIcc x₀ x) := by
      intro t ht
      rw [uIcc_of_le hx₀x] at ht
      have hne_l : Real.log t ≠ 0 := (Real.log_pos (hx₀.trans_le ht.1)).ne'
      dsimp only [ε]
      field_simp [hne_l]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_inv_sqrt_eq hx₀_pos hx₀x]
    ring
  rw [hbx, hint_eq] at hcomb
  exact hcomb

/-- Direct specialization of the exact cancellation transfer to `SchoenfeldThetaBound` (`x₀ = 599`). -/
theorem abs_primeCounting_sub_logIntegral_le_of_schoenfeldTheta (hΘ : SchoenfeldThetaBound)
    {x : ℝ} (hx : (599 : ℝ) ≤ x) :
    |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| ≤
      |(π ⌊(599 : ℝ)⌋₊ : ℝ) - TauCeti.Real.logIntegral 599 - (θ 599 - 599) / Real.log 599| +
        Real.sqrt x * Real.log x / (8 * Real.pi) +
        2 * (Real.sqrt x - Real.sqrt 599) / (8 * Real.pi) := by
  have hθ : ∀ t ∈ Icc (599 : ℝ) x, |θ t - t| ≤ (1 / (8 * Real.pi)) * Real.sqrt t * (Real.log t) ^ 2 := by
    intro t ht
    have h := (hΘ t ht.1).le
    linarith [show (1 / (8 * Real.pi)) * Real.sqrt t * (Real.log t) ^ 2 =
      Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) by ring]
  have htr := abs_primeCounting_sub_logIntegral_le_of_theta_sqrt_log_sq
    (by norm_num : (1 : ℝ) < 599) hx hθ
  convert htr using 1
  ring

/-- **Exact Schoenfeld `π - Li` inequality from any sharp `θ`-bound:**
Suppose `|θ(t) - t| ≤ ((1 - δ) / (8π)) * √t * (ln t)²` on `[x₀, x]` with `1 < x₀ ≤ x` and
`0 < δ < 1`. Once `4 / δ ≤ ln x` and the base-point constant satisfies
`|π(x₀) - Li(x₀) - (θ(x₀) - x₀) / ln x₀| < (δ / (16π)) * √x * ln x`, we obtain the exact
Schoenfeld (1976) inequality `|π(x) - Li(x)| < √x * ln x / (8π)`. -/
theorem schoenfeldPi_of_sharp_theta_bound {δ x₀ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x)
    (hlog : 4 / δ ≤ Real.log x)
    (hK : |(π ⌊x₀⌋₊ : ℝ) - TauCeti.Real.logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| <
      δ * Real.sqrt x * Real.log x / (16 * Real.pi))
    (hθ : ∀ t ∈ Icc x₀ x,
      |θ t - t| ≤ ((1 - δ) / (8 * Real.pi)) * Real.sqrt t * (Real.log t) ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| < Real.sqrt x * Real.log x / (8 * Real.pi) := by
  have htr := abs_primeCounting_sub_logIntegral_le_of_theta_sqrt_log_sq hx₀ hx₀x hθ
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr (zero_lt_one.trans (hx₀.trans_le hx₀x))
  have hsqrt_x₀ : 0 ≤ Real.sqrt x₀ := Real.sqrt_nonneg x₀
  have h4 : 4 ≤ δ * Real.log x := by linarith [(div_le_iff₀ hδ0).mp hlog]
  have h2C : 2 * ((1 - δ) / (8 * Real.pi)) * (Real.sqrt x - Real.sqrt x₀) ≤
      δ * Real.sqrt x * Real.log x / (16 * Real.pi) := by
    have hstep1 : 2 * ((1 - δ) / (8 * Real.pi)) * (Real.sqrt x - Real.sqrt x₀) ≤
        2 * (1 / (8 * Real.pi)) * Real.sqrt x := by
      have hC0 : 0 ≤ (1 - δ) / (8 * Real.pi) := div_nonneg (by linarith) h8pi.le
      have h1 : (1 - δ) / (8 * Real.pi) ≤ 1 / (8 * Real.pi) :=
        div_le_div_of_nonneg_right (by linarith) h8pi.le
      have h2 : Real.sqrt x - Real.sqrt x₀ ≤ Real.sqrt x := by linarith
      have h3 : 0 ≤ Real.sqrt x - Real.sqrt x₀ := sub_nonneg.mpr (Real.sqrt_le_sqrt hx₀x)
      nlinarith
    have hstep2 : 2 * (1 / (8 * Real.pi)) * Real.sqrt x ≤
        δ * Real.sqrt x * Real.log x / (16 * Real.pi) := by
      have h4s : 4 * Real.sqrt x ≤ δ * Real.sqrt x * Real.log x := by nlinarith
      have h16 : (0 : ℝ) < 16 * Real.pi := by positivity
      calc 2 * (1 / (8 * Real.pi)) * Real.sqrt x
          = (4 * Real.sqrt x) / (16 * Real.pi) := by ring
        _ ≤ (δ * Real.sqrt x * Real.log x) / (16 * Real.pi) :=
            div_le_div_of_nonneg_right h4s h16.le
    exact hstep1.trans hstep2
  have hmain : ((1 - δ) / (8 * Real.pi)) * Real.sqrt x * Real.log x +
      δ * Real.sqrt x * Real.log x / (16 * Real.pi) +
      δ * Real.sqrt x * Real.log x / (16 * Real.pi) =
      Real.sqrt x * Real.log x / (8 * Real.pi) := by ring
  linarith

/-! ### 5. Certified Prime Existence in Short Intervals -/

/-- Certified prime-count interval bound: if `|π(n) - Li(n)| ≤ E(n)` holds at endpoints `l - 1`
and `u`, then the exact number of primes in `[l, u]` (for `1 ≤ l ≤ u`) differs from
`Li(u) - Li(l - 1)` by at most `E(u) + E(l - 1)`. -/
theorem abs_primes_in_Icc_sub_logIntegral_le {l u : ℕ} {Eu El : ℝ}
    (hl : 1 ≤ l) (hlu : l ≤ u)
    (hu_err : |(π u : ℝ) - TauCeti.Real.logIntegral (u : ℝ)| ≤ Eu)
    (hl_err : |(π (l - 1) : ℝ) - TauCeti.Real.logIntegral ((l - 1 : ℕ) : ℝ)| ≤ El) :
    |((Finset.Icc l u).filter Nat.Prime).card -
      (TauCeti.Real.logIntegral (u : ℝ) - TauCeti.Real.logIntegral ((l - 1 : ℕ) : ℝ))| ≤
      Eu + El := by
  have hcard_nat : ((Finset.Icc l u).filter Nat.Prime).card = π u - π (l - 1) := by
    rw [Nat.card_filter_Icc_prime]
    have hprev : Nat.primeCounting' l = π (l - 1) := by
      cases l with
      | zero => omega
      | succ k => simp [Nat.primeCounting]
    rw [hprev]
  have hmono : π (l - 1) ≤ π u := Nat.monotone_primeCounting (by omega)
  have hcard : (((Finset.Icc l u).filter Nat.Prime).card : ℝ) = (π u : ℝ) - (π (l - 1) : ℝ) := by
    rw [hcard_nat, Nat.cast_sub hmono]
  rw [hcard]
  have hsplit :
      ((π u : ℝ) - (π (l - 1) : ℝ)) -
        (TauCeti.Real.logIntegral (u : ℝ) - TauCeti.Real.logIntegral ((l - 1 : ℕ) : ℝ)) =
      ((π u : ℝ) - TauCeti.Real.logIntegral (u : ℝ)) -
        ((π (l - 1) : ℝ) - TauCeti.Real.logIntegral ((l - 1 : ℕ) : ℝ)) := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add hu_err hl_err)

/-- Certified interval prime count under Schoenfeld's bound: for `2658 ≤ l ≤ u`, the exact count
of primes in `[l, u]` is within `(√u ln u + √(l-1) ln(l-1)) / (8π)` of `Li(u) - Li(l-1)`. -/
theorem abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld (hS : SchoenfeldPiBound)
    {l u : ℕ} (hl : 2658 ≤ l) (hlu : l ≤ u) :
    |((Finset.Icc l u).filter Nat.Prime).card -
      (TauCeti.Real.logIntegral (u : ℝ) - TauCeti.Real.logIntegral ((l - 1 : ℕ) : ℝ))| ≤
      Real.sqrt u * Real.log u / (8 * Real.pi) +
        Real.sqrt ((l - 1 : ℕ) : ℝ) * Real.log ((l - 1 : ℕ) : ℝ) / (8 * Real.pi) := by
  have hu_ge : (2657 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 2657 ≤ u)
  have hl_ge : (2657 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2657 ≤ l - 1)
  have hu_err := (hS (u : ℝ) hu_ge).le
  have hl_err := (hS ((l - 1 : ℕ) : ℝ) hl_ge).le
  rw [Nat.floor_natCast] at hu_err hl_err
  exact abs_primes_in_Icc_sub_logIntegral_le (by omega) hlu hu_err hl_err

/-- Elementary lower bound on the logarithmic integral increment:
for `1 < a ≤ b`, `(b - a) / ln b ≤ Li(b) - Li(a)`. -/
theorem sub_div_log_le_logIntegral_sub {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ TauCeti.Real.logIntegral b - TauCeti.Real.logIntegral a := by
  have hb : 1 < b := ha.trans_le hab
  rw [TauCeti.Real.logIntegral_sub_logIntegral_eq_integral_inv_log ha hb]
  have hconst : (b - a) / Real.log b = ∫ _t in a..b, (Real.log b)⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (by
      have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (uIcc a b) := by
        rw [uIcc_of_le hab]
        intro t ht
        exact ((Real.continuousAt_log (zero_lt_one.trans (ha.trans_le ht.1)).ne').inv₀
          (Real.log_pos (ha.trans_le ht.1)).ne').continuousWithinAt
      exact hcont.intervalIntegrable)
    fun t ht ↦ ?_
  have ht_pos : 0 < Real.log t := Real.log_pos (ha.trans_le ht.1)
  have hle : Real.log t ≤ Real.log b := Real.log_le_log (zero_lt_one.trans (ha.trans_le ht.1)) ht.2
  exact inv_anti₀ ht_pos hle

/-- **Certified prime existence in `[l, u]` under Schoenfeld's bound:**
For `2658 ≤ l ≤ u`, whenever `(u - (l - 1)) / ln u > (√u ln u + √(l - 1) ln(l - 1)) / (8π)`,
there exists a prime `p` with `l ≤ p ≤ u`. -/
theorem exists_prime_in_Icc_of_schoenfeld (hS : SchoenfeldPiBound) {l u : ℕ}
    (hl : 2658 ≤ l) (hlu : l ≤ u)
    (hgap :
      Real.sqrt u * Real.log u / (8 * Real.pi) +
        Real.sqrt ((l - 1 : ℕ) : ℝ) * Real.log ((l - 1 : ℕ) : ℝ) / (8 * Real.pi) <
      ((u : ℝ) - ((l - 1 : ℕ) : ℝ)) / Real.log (u : ℝ)) :
    ∃ p : ℕ, l ≤ p ∧ p ≤ u ∧ Nat.Prime p := by
  have ha : (1 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < l - 1)
  have hab : ((l - 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : l - 1 ≤ u)
  have hLi := sub_div_log_le_logIntegral_sub ha hab
  have herr := abs_primes_in_Icc_sub_logIntegral_lt_of_schoenfeld hS hl hlu
  have hlow : 0 < (((Finset.Icc l u).filter Nat.Prime).card : ℝ) := by
    have h1 := (abs_le.mp herr).1
    linarith
  have hcard_pos : 0 < ((Finset.Icc l u).filter Nat.Prime).card := by exact_mod_cast hlow
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨p, hp.1.1, hp.1.2, hp.2⟩

end RHCorollaries.SchoenfeldTransfer
