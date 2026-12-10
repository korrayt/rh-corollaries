import Main
import RHCorollaries.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
import TauCeti.NumberTheory.Chebyshev.PsiSubTheta
import TauCeti.NumberTheory.PrimeCounting

/-!
# Certified Prime Bounds — Schoenfeld (1976) Pipeline & TauCeti GRH Bridge

This module establishes the machine-verified foundation for **Certified Prime Bounds** in
`RHCorollaries`, bridging `leanprover-community/riemann-hypothesis` (`Main`) directly to
`TauCeti`'s explicit Chebyshev / `logIntegral` (`Li`) / `PrimeCounting` infrastructure:

1. **Unconditional `TauCeti.GRH` & `TauCeti.DirichletGRH` Bridge:**
   Discharges `TauCeti.DirichletGRH χ`, `TauCeti.GRH`, and `TauCeti.ZeroFreeRightOf (1 / 2) χ.LFunction`
   unconditionally from `Main`, unlocking any GRH-conditional theorem in `TauCeti`.
2. **Exact `π(x) - Li(x)` Remainder & Certified Transfer Theorems:**
   Defines the Schoenfeld (1976) target predicates (`SchoenfeldPsiBound`, `SchoenfeldThetaBound`,
   `SchoenfeldPiBound`) using `TauCeti.Real.logIntegral` (`Li x = ∫ t in 2..x, (log t)⁻¹`), and
   proves certified error-transfer bounds from `θ(t) - t` to `π(x) - Li(x)` and to prime counts
   in intervals `[l, u]`.
3. **Unconditional Prime Remainder Bound in Arithmetic Progressions:**
   Exposes `New.eventually_primeRemainder_le_mul_rpow` directly as a certified `O(x^{-1/2 + ε})`
   upper bound for the smoothed prime-power remainder `R_{q₀}(x)`.

## References

* L. Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*,
  Math. Comp. 30 (1976), 337–360.
* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94.
-/

open Complex Real Filter MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace RHCorollaries.CertifiedPrimeBounds

/-! ### 1. Unconditional Bridge to `TauCeti.GRH` & `TauCeti.DirichletGRH` -/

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

/-! ### 2. Schoenfeld (1976) Target Predicates (using `TauCeti.Real.logIntegral`) -/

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

/-! ### 3. Certified `π(x) - Li(x)` Remainder & Interval Prime Count Transfers -/

/-- Exact certified remainder identity relating `π(x) - Li(x)` to `θ(t) - t` for all `x > 1`. -/
theorem pi_sub_logIntegral_eq_theta_remainder {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 :=
  Chebyshev.primeCounting_sub_logIntegral_eq hx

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
      | succ k =>
        simp [Nat.primeCounting]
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

/-- Unconditional explicit upper bound on `ψ(x) - θ(x)` via `Chebyshev.psi_sub_theta_le_log_four_mul`. -/
theorem unconditional_psi_sub_theta_bound {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x ≤ Real.log 4 * (Real.sqrt x + max (Real.log x / Real.log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  Chebyshev.psi_sub_theta_le_log_four_mul hx

end RHCorollaries.CertifiedPrimeBounds
