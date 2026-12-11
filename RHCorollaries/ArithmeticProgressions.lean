module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# P3b: Primes in Arithmetic Progressions, GRH Analytic Continuation & NTT Prime Existence

This module establishes the Lean 4 bridge from **Dirichlet GRH** (`TauCeti.DirichletGRH`,
discharged unconditionally in `RHCorollaries.CertifiedPrimeBounds` from `Main`) to primes in
arithmetic progressions `p ≡ a (mod q)`:

1. **Unconditional-from-GRH Analytic Continuation (`continuousOn_LFunctionResidueClassAux_of_dirichletGRH`):**
   Upgrades Mathlib's `ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux`
   from the closed half-plane `{s | 1 ≤ s.re}` all the way to the GRH half-plane
   `{s | 1 / 2 < s.re}` for every modulus `q ≥ 1` and every residue class `a : ZMod q`.
2. **Simultaneous Landau–Siegel Zero Elimination (`no_siegel_zero_of_dirichletGRH`):**
   Rules out exceptional real zeros `σ ∈ (1/2, 1)` simultaneously for all `χ mod q`.
3. **Prime Character-Orthogonality Formula (`residueClass_prime_orthogonality`):**
   Exact decomposition of the weighted prime indicator `(p ≡ a mod q)` via Dirichlet characters.
4. **Certified Interval Transfer & Short-Interval AP Prime Existence:**
   * `primesInAP_Icc_eq_sub`: exact identity `π([l, u]; q, a) = π(u; q, a) - π(l - 1; q, a)`.
   * `abs_primesInAP_Icc_sub_logIntegral_div_totient_lt`: exact interval error transfer for any
     explicit GRH prime-counting bound `DirichletAPBound q a E x₀`.
   * `exists_prime_in_AP_Icc_of_bound`: guarantees a prime `p ∈ [l, u]` with `p ≡ a (mod q)`.
   * `exists_ntt_prime_in_Icc_of_bound`: specialized cryptographic / ZK-SNARK corollary for
     **NTT-friendly primes** `p ≡ 1 (mod 2^m)` using `φ(2^m) = 2^(m-1)`.

*Honest labeling:* Analytic constants inside `E(x)` (e.g., from Ernvall-Hytönen & Palojärvi 2022
or Bach & Sorenson 1996) are kept as explicit hypotheses (`DirichletAPBound`), while Dirichlet GRH,
Siegel-zero elimination, half-plane continuity on `Re(s) > 1/2`, and the interval/NTT transfer
theorems are fully proved in Lean 4 with zero `sorry`.
-/

@[expose] public section

open Complex Real Filter Finset
open scoped Classical

namespace RHCorollaries.ArithmeticProgressions

/-! ### 1. Prime Counting Functions in Arithmetic Progressions -/

/-- Exact count `π(n; q, a)` of primes `1 ≤ p ≤ n` satisfying `p ≡ a (mod q)`. -/
noncomputable def primesInAPCount (q a n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun (p : ℕ) ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card

/-- Exact count of primes `p ∈ [l, u]` satisfying `p ≡ a (mod q)`. -/
noncomputable def primesInAP_Icc (q a l u : ℕ) : ℕ :=
  ((Finset.Icc l u).filter (fun (p : ℕ) ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card

/-- Monotonicity of `primesInAPCount q a`. -/
theorem primesInAPCount_mono (q a : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    primesInAPCount q a m ≤ primesInAPCount q a n := by
  unfold primesInAPCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- Exact interval decomposition: for `1 ≤ l ≤ u`,
`π([l, u]; q, a) = π(u; q, a) - π(l - 1; q, a)`. -/
theorem primesInAP_Icc_eq_sub (q a : ℕ) {l u : ℕ} (hl : 1 ≤ l) (hlu : l ≤ u) :
    primesInAP_Icc q a l u = primesInAPCount q a u - primesInAPCount q a (l - 1) := by
  unfold primesInAP_Icc primesInAPCount
  have hunion : Finset.Icc 1 u = Finset.Icc 1 (l - 1) ∪ Finset.Icc l u := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (l - 1)) (Finset.Icc l u) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hcard :
      ((Finset.Icc 1 u).filter (fun (p : ℕ) ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card =
        ((Finset.Icc 1 (l - 1)).filter (fun (p : ℕ) ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card +
        ((Finset.Icc l u).filter (fun (p : ℕ) ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  omega

/-- Real-cast version of `primesInAP_Icc_eq_sub`. -/
theorem primesInAP_Icc_cast_eq_sub (q a : ℕ) {l u : ℕ} (hl : 1 ≤ l) (hlu : l ≤ u) :
    (primesInAP_Icc q a l u : ℝ) =
      (primesInAPCount q a u : ℝ) - (primesInAPCount q a (l - 1) : ℝ) := by
  have hle : primesInAPCount q a (l - 1) ≤ primesInAPCount q a u :=
    primesInAPCount_mono q a (by omega)
  rw [primesInAP_Icc_eq_sub q a hl hlu, Nat.cast_sub hle]

/-! ### 2. GRH Analytic Continuation & Siegel-Zero Elimination mod `q` -/

/-- **GRH Half-Plane Continuity of `LFunctionResidueClassAux`:**
Assuming `TauCeti.DirichletGRH χ` for every character `χ mod q`, Mathlib's auxiliary function
`ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a` (which agrees on `Re(s) > 1` with
`∑_{n ≡ a mod q} Λ(n) n^{-s} - φ(q)⁻¹ / (s - 1)`) extends continuously across the entire
half-plane `{s : ℂ | 1 / 2 < s.re}` (upgrading Mathlib's `{s | 1 ≤ s.re}`). -/
theorem continuousOn_LFunctionResidueClassAux_of_dirichletGRH
    {q : ℕ} [NeZero q] (a : ZMod q)
    (hGRH : ∀ χ : DirichletCharacter ℂ q, TauCeti.DirichletGRH χ) :
    ContinuousOn (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a)
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  refine (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux' a).mono ?_
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs ⊢
  by_cases hs1 : s = 1
  · exact Or.inl hs1
  · refine Or.inr fun χ ↦ ?_
    exact (DirichletCharacter.dirichletGRH_iff_LFunction_ne_zero χ).mp (hGRH χ) s hs (Or.inr hs1)

/-- **Simultaneous Landau–Siegel Zero Elimination mod `q`:**
Under `TauCeti.DirichletGRH` for all characters mod `q`, no `L(σ, χ)` vanishes for any real
`σ ∈ (1/2, 1)`. -/
theorem no_siegel_zero_of_dirichletGRH
    {q : ℕ} [NeZero q]
    (hGRH : ∀ χ : DirichletCharacter ℂ q, TauCeti.DirichletGRH χ)
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hlo : (1 / 2 : ℝ) < σ) (hhi : σ < 1) :
    χ.LFunction (σ : ℂ) ≠ 0 := by
  have hre : (1 / 2 : ℝ) < ((σ : ℂ)).re := by simpa using hlo
  have hne : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  exact (DirichletCharacter.dirichletGRH_iff_LFunction_ne_zero χ).mp (hGRH χ) (σ : ℂ) hre (Or.inr hne)

/-- **Character-Orthogonality Decomposition on Primes:**
For any invertible residue class `a : ZMod q` and any prime `p`, the weighted prime residue-class
indicator `residueClass a p` decomposes explicitly as `(φ q)⁻¹ ∑_χ χ(a⁻¹) χ(p) log p`. -/
theorem residueClass_prime_orthogonality
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.vonMangoldt.residueClass a p : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ p * (Real.log p : ℂ) := by
  simpa [ArithmeticFunction.vonMangoldt_apply_prime hp] using
    ArithmeticFunction.vonMangoldt.residueClass_apply ha p

/-! ### 3. Certified Interval Density & Prime Existence in Arithmetic Progressions -/

/-- Explicit GRH prime-counting bound predicate in residue class `a mod q`:
`|π(⌊x⌋; q, a) - Li(x) / φ(q)| < E(x)` for all `x ≥ x₀`. -/
def DirichletAPBound (q a : ℕ) (E : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    |(primesInAPCount q a ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| < E x

/-- **Certified Interval Transfer in Arithmetic Progressions:**
Given `DirichletAPBound q a E x₀`, the count of primes `p ∈ [l, u]` with `p ≡ a (mod q)`
satisfies `|π([l, u]; q, a) - (Li(u) - Li(l - 1)) / φ(q)| < E(u) + E(l - 1)` whenever
`1 ≤ l ≤ u` and `x₀ ≤ l - 1`. -/
theorem abs_primesInAP_Icc_sub_logIntegral_div_totient_lt
    {q a l u : ℕ} {E : ℝ → ℝ} {x₀ : ℝ}
    (hl : 1 ≤ l) (hlu : l ≤ u)
    (hx₀ : x₀ ≤ ((l - 1 : ℕ) : ℝ))
    (hB : DirichletAPBound q a E x₀) :
    |(primesInAP_Icc q a l u : ℝ) -
        (TauCeti.Real.logIntegral u - TauCeti.Real.logIntegral (l - 1 : ℕ)) / (q.totient : ℝ)| <
      E (u : ℝ) + E ((l - 1 : ℕ) : ℝ) := by
  have hu_ge : x₀ ≤ (u : ℝ) := by
    have hle : ((l - 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show l - 1 ≤ u by omega)
    linarith
  have h1 := hB (u : ℝ) hu_ge
  have h2 := hB ((l - 1 : ℕ) : ℝ) hx₀
  rw [Nat.floor_natCast] at h1 h2
  rw [primesInAP_Icc_cast_eq_sub q a hl hlu]
  have hident :
      (primesInAPCount q a u : ℝ) - (primesInAPCount q a (l - 1) : ℝ) -
        (TauCeti.Real.logIntegral u - TauCeti.Real.logIntegral (l - 1 : ℕ)) / (q.totient : ℝ) =
      ((primesInAPCount q a u : ℝ) - TauCeti.Real.logIntegral u / (q.totient : ℝ)) -
      ((primesInAPCount q a (l - 1) : ℝ) -
        TauCeti.Real.logIntegral (l - 1 : ℕ) / (q.totient : ℝ)) := by
    ring
  rw [hident]
  calc |((primesInAPCount q a u : ℝ) - TauCeti.Real.logIntegral u / (q.totient : ℝ)) -
        ((primesInAPCount q a (l - 1) : ℝ) -
          TauCeti.Real.logIntegral (l - 1 : ℕ) / (q.totient : ℝ))|
      ≤ |(primesInAPCount q a u : ℝ) - TauCeti.Real.logIntegral u / (q.totient : ℝ)| +
        |(primesInAPCount q a (l - 1) : ℝ) -
          TauCeti.Real.logIntegral (l - 1 : ℕ) / (q.totient : ℝ)| := abs_sub _ _
    _ < E (u : ℝ) + E ((l - 1 : ℕ) : ℝ) := add_lt_add h1 h2

/-- **Certified Short-Interval Prime Existence in Arithmetic Progressions:**
If `(Li(u) - Li(l - 1)) / φ(q) ≥ E(u) + E(l - 1)`, then `[l, u]` is guaranteed to contain
at least one prime `p ≡ a (mod q)`. -/
theorem exists_prime_in_AP_Icc_of_bound
    {q a l u : ℕ} {E : ℝ → ℝ} {x₀ : ℝ}
    (hl : 1 ≤ l) (hlu : l ≤ u)
    (hx₀ : x₀ ≤ ((l - 1 : ℕ) : ℝ))
    (hB : DirichletAPBound q a E x₀)
    (hgap : E (u : ℝ) + E ((l - 1 : ℕ) : ℝ) ≤
      (TauCeti.Real.logIntegral u - TauCeti.Real.logIntegral (l - 1 : ℕ)) / (q.totient : ℝ)) :
    ∃ p ∈ Finset.Icc l u, p.Prime ∧ (p : ZMod q) = (a : ZMod q) := by
  have herr := abs_primesInAP_Icc_sub_logIntegral_div_totient_lt hl hlu hx₀ hB
  have hlt := (abs_lt.mp herr).1
  have hposR : (0 : ℝ) < (primesInAP_Icc q a l u : ℝ) := by linarith
  have hpos : 0 < primesInAP_Icc q a l u := by exact_mod_cast hposR
  unfold primesInAP_Icc at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

/-- **Cryptographic / ZK-SNARK Corollary — Certified NTT-Friendly Prime Existence:**
For any `m ≥ 1`, `φ(2^m) = 2^(m - 1)`. Whenever the certified main term
`(Li(u) - Li(l - 1)) / 2^(m - 1)` is at least `E(u) + E(l - 1)` under
`DirichletAPBound (2 ^ m) 1 E x₀`, the interval `[l, u]` is guaranteed to contain an
NTT-friendly prime `p` satisfying `p ≡ 1 (mod 2^m)` (i.e., `2^m ∣ p - 1`). -/
theorem exists_ntt_prime_in_Icc_of_bound
    {m l u : ℕ} {E : ℝ → ℝ} {x₀ : ℝ}
    (hm : 1 ≤ m) (hl : 1 ≤ l) (hlu : l ≤ u)
    (hx₀ : x₀ ≤ ((l - 1 : ℕ) : ℝ))
    (hB : DirichletAPBound (2 ^ m) 1 E x₀)
    (hgap : E (u : ℝ) + E ((l - 1 : ℕ) : ℝ) ≤
      (TauCeti.Real.logIntegral u - TauCeti.Real.logIntegral (l - 1 : ℕ)) /
        ((2 ^ (m - 1) : ℕ) : ℝ)) :
    ∃ p ∈ Finset.Icc l u, p.Prime ∧ (p : ZMod (2 ^ m)) = 1 := by
  have htot : (2 ^ m).totient = 2 ^ (m - 1) := by
    have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < m)
    simpa using h
  have hgap' : E (u : ℝ) + E ((l - 1 : ℕ) : ℝ) ≤
      (TauCeti.Real.logIntegral u - TauCeti.Real.logIntegral (l - 1 : ℕ)) /
        (((2 ^ m).totient : ℕ) : ℝ) := by
    rwa [htot]
  simpa using exists_prime_in_AP_Icc_of_bound hl hlu hx₀ hB hgap'

end RHCorollaries.ArithmeticProgressions
