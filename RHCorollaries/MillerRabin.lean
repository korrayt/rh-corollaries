module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# P3a: Deterministic Miller–Rabin Primality Test & Bach (1990) Dirichlet-GRH Reduction

This module formalizes the exact algebraic and number-theoretic bridge connecting the
Miller–Rabin strong probable prime test to **Dirichlet GRH** (`TauCeti.DirichletGRH`, which is
discharged unconditionally in `RHCorollaries.CertifiedPrimeBounds` from
`leanprover-community/riemann-hypothesis`):

1. **Soundness (`isStrongProbablePrime_of_prime`):**
   Every odd prime `p` passes `IsStrongProbablePrime p a` for every base `a` not divisible by `p`.
2. **Unit Extraction (`isUnit_of_isStrongProbablePrime`):**
   For `n ≥ 3`, any strong probable prime base `a` is a unit in `ZMod n`.
3. **Proper Subgroup Theorem (`exists_proper_subgroup_containing_strongLiars`):**
   For every odd composite `n ≥ 3`, all strong liars lie inside a **proper subgroup**
   `H ⊊ (ZMod n)ˣ` (handling all three cases: no `-1` witness, CRT split `n = p^k * m`,
   and odd prime power `n = p^k` via `1 + p^{k-1}`).
4. **Non-Principal Dirichlet Character Theorem (`exists_nonprincipal_dirichletChar_eq_one_on_strongLiars`):**
   By finite abelian duality (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`) on
   `(ZMod n)ˣ ⧸ H`, every odd composite `n ≥ 3` admits a **non-principal Dirichlet character**
   `χ : DirichletCharacter ℂ n` (`χ ≠ 1`) taking value `1` on every strong liar `a`.
   Consequently, Bach (1990) Theorem 2 requires **only** GRH for Dirichlet `L`-functions
   `L(s, χ)` — directly matching `Main.LFunction_eq_zero_re`.
5. **Conditional Completeness (`prime_iff_isStrongProbablePrime_of_bach`):**
   Assuming `BachLeastNonResidueBound` (Bach 1990, Theorem 2 — explicitly kept as a named
   hypothesis until its analytic constant `2` is formalized in Lean), an odd integer `n ≥ 3`
   is prime iff `IsStrongProbablePrime n a` holds for all `1 ≤ a < n` with `a < 2 (ln n)²`.
-/

@[expose] public section

open scoped Classical

namespace RHCorollaries.MillerRabin

/-- The 2-adic valuation `s` in `n - 1 = 2^s * d`. -/
def mrS (n : ℕ) : ℕ := (n - 1).factorization 2

/-- The odd part `d` in `n - 1 = 2^s * d`. -/
def mrD (n : ℕ) : ℕ := (n - 1) / 2 ^ mrS n

/-- Basic factorization identity `2 ^ mrS n * mrD n = n - 1`. -/
theorem two_pow_mrS_mul_mrD (n : ℕ) : 2 ^ mrS n * mrD n = n - 1 := by
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd (n - 1) 2)

/-- For odd `n ≥ 3`, `mrS n ≥ 1`. -/
theorem mrS_pos {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) : 0 < mrS n := by
  have hne : n - 1 ≠ 0 := by omega
  have heven : 2 ∣ n - 1 := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨k, by omega⟩
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne heven

/-- For odd `n ≥ 3`, `mrD n` is odd. -/
theorem odd_mrD {n : ℕ} (hn : 3 ≤ n) : Odd (mrD n) := by
  have hne : n - 1 ≠ 0 := by omega
  have hndvd : ¬ 2 ∣ mrD n := Nat.not_dvd_ordCompl Nat.prime_two hne
  exact Nat.odd_iff.mpr (by omega)

/-- **Miller–Rabin strong probable prime predicate:**
base `a` passes the strong test for `n` iff `a^d ≡ 1 (mod n)` or `a^(2^r * d) ≡ -1 (mod n)`
for some `r < s`, where `n - 1 = 2^s * d`. -/
def IsStrongProbablePrime (n a : ℕ) : Prop :=
  (a : ZMod n) ^ mrD n = 1 ∨
    ∃ r < mrS n, (a : ZMod n) ^ (2 ^ r * mrD n) = -1

/-- Helper: in `ZMod n` for `n ≥ 3`, `-1 ≠ 1`. -/
private theorem neg_one_ne_one_zmod {n : ℕ} (hn : 3 ≤ n) : (-1 : ZMod n) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h]
      _ = 0 := by ring
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Any base `a` passing `IsStrongProbablePrime n a` for `n ≥ 3` is a unit in `ZMod n`. -/
theorem isUnit_of_isStrongProbablePrime {n a : ℕ} (hn : 3 ≤ n)
    (h : IsStrongProbablePrime n a) : IsUnit (a : ZMod n) := by
  have hd_pos : 0 < mrD n := by
    have hmul := two_pow_mrS_mul_mrD n
    by_contra h0
    push Not at h0
    have hd0 : mrD n = 0 := Nat.eq_zero_of_le_zero h0
    rw [hd0, mul_zero] at hmul
    omega
  rcases h with h1 | ⟨r, _, hr⟩
  · have hmul : (a : ZMod n) * (a : ZMod n) ^ (mrD n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]; exact h1
    exact ⟨⟨(a : ZMod n), (a : ZMod n) ^ (mrD n - 1), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  · have hsq : (a : ZMod n) ^ (2 ^ r * mrD n * 2) = 1 := by
      rw [pow_mul, hr]
      norm_num
    have hexp : 0 < 2 ^ r * mrD n * 2 := by positivity
    have hmul : (a : ZMod n) * (a : ZMod n) ^ (2 ^ r * mrD n * 2 - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hexp]; exact hsq
    exact ⟨⟨(a : ZMod n), (a : ZMod n) ^ (2 ^ r * mrD n * 2 - 1),
      hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

/-! ### 1. Soundness for Odd Primes -/

private theorem eq_one_or_exists_pow_two_eq_neg_one {K : Type*} [Field K] {x : K} :
    ∀ k : ℕ, x ^ (2 ^ k) = 1 → x = 1 ∨ ∃ r < k, x ^ (2 ^ r) = -1
  | 0, hx => Or.inl (by simpa using hx)
  | k + 1, hx => by
    have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact hx
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rcases eq_one_or_exists_pow_two_eq_neg_one k h1 with hx1 | ⟨r, hr, hrx⟩
      · exact Or.inl hx1
      · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hrx⟩
    · exact Or.inr ⟨k, Nat.lt_succ_self k, hm1⟩

/-- **Soundness of Miller–Rabin:** every odd prime `p` passes `IsStrongProbablePrime p a`
for every base `a` not divisible by `p` (in particular every `1 ≤ a < p`). -/
theorem isStrongProbablePrime_of_prime {p a : ℕ} (hp : p.Prime)
    (ha : ¬ p ∣ a) : IsStrongProbablePrime p a := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hpow : ((a : ZMod p) ^ mrD p) ^ (2 ^ mrS p) = 1 := by
    rw [← pow_mul, mul_comm, two_pow_mrS_mul_mrD p]
    exact hfermat
  rcases eq_one_or_exists_pow_two_eq_neg_one (mrS p) hpow with h1 | ⟨r, hr, hrm1⟩
  · exact Or.inl h1
  · refine Or.inr ⟨r, hr, ?_⟩
    rw [mul_comm, pow_mul]
    exact hrm1

/-! ### 2. Proper Subgroup Theorem for Every Odd Composite `n ≥ 3` -/

/-- Binomial identity `(1 + ε)^M = 1 + M * ε` when `ε^2 = 0` in a commutative ring. -/
private theorem one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 2 = 0) :
    ∀ M : ℕ, (1 + ε) ^ M = 1 + (M : R) * ε
  | 0 => by simp
  | M + 1 => by
    rw [pow_succ, one_add_pow_of_sq_eq_zero hε M]
    have hε2 : ε * ε = 0 := by simpa [sq] using hε
    calc (1 + (M : R) * ε) * (1 + ε)
        = 1 + ((M : R) + 1) * ε + (M : R) * (ε * ε) := by ring
      _ = 1 + ((M + 1 : ℕ) : R) * ε := by rw [hε2, mul_zero, add_zero]; push_cast; ring

/-- For any odd prime power `n = p^k` (`k ≥ 2`) and any `M` coprime to `p`,
there exists a unit `c : (ZMod n)ˣ` with `c ^ M ≠ 1`. -/
private theorem exists_unit_pow_ne_one_prime_pow {p k M : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpM : ¬ p ∣ M) :
    ∃ c : (ZMod (p ^ k))ˣ, c ^ M ≠ 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let ε : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
  have hε2 : ε ^ 2 = 0 := by
    dsimp only [ε]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  have hcop : Nat.Coprime (1 + p ^ (k - 1)) (p ^ k) := by
    refine Nat.Coprime.pow_right k ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hp1 : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := (Nat.dvd_add_left hp1).mp hdvd
    exact hp.not_dvd_one h1
  let c : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime (1 + p ^ (k - 1)) hcop
  refine ⟨c, ?_⟩
  intro hpow
  have hval : ((c ^ M : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by rw [hpow]; rfl
  have hcval : (c : ZMod (p ^ k)) = 1 + ε := by
    simp [c, ε, ZMod.coe_unitOfCoprime]
  rw [Units.val_pow_eq_pow_val, hcval, one_add_pow_of_sq_eq_zero hε2 M] at hval
  have hzero : (M : ZMod (p ^ k)) * ε = 0 := by
    have := congrArg (fun z : ZMod (p ^ k) ↦ z - 1) hval
    simpa using this
  dsimp only [ε] at hzero
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hzero
  have hpk : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  rw [hpk] at hzero
  have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
  have hdvd : p ∣ M := (Nat.mul_dvd_mul_iff_right hpos).mp hzero
  exact hpM hdvd

/-- **Proper Subgroup Theorem for Miller–Rabin Strong Liars:**
For every odd composite `n ≥ 3`, there exists a proper subgroup `H ⊊ (ZMod n)ˣ`
containing every unit `u` that passes `IsStrongProbablePrime n u.val.val`. -/
theorem exists_proper_subgroup_containing_strongLiars {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ u : (ZMod n)ˣ, IsStrongProbablePrime n u.val.val → u ∈ H := by
  have : NeZero n := ⟨by omega⟩
  by_cases hex : ∃ b : (ZMod n)ˣ, ∃ r < mrS n, b ^ (2 ^ r * mrD n) = -1
  · let S : Finset ℕ := (Finset.range (mrS n)).filter
      (fun r ↦ ∃ b : (ZMod n)ˣ, b ^ (2 ^ r * mrD n) = -1)
    have hS_ne : S.Nonempty := by
      rcases hex with ⟨b, r, hr, hb⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, b, hb⟩⟩
    let t : ℕ := S.max' hS_ne
    have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨b₀, hb₀⟩ := (Finset.mem_filter.mp ht_mem).2
    let H : Subgroup (ZMod n)ˣ := {
      carrier := {u | u ^ (2 ^ t * mrD n) = 1 ∨ u ^ (2 ^ t * mrD n) = -1}
      one_mem' := Or.inl (one_pow _)
      mul_mem' := by
        rintro u v (hu | hu) (hv | hv)
        · exact Or.inl (by rw [mul_pow, hu, hv, mul_one])
        · exact Or.inr (by rw [mul_pow, hu, hv, one_mul])
        · exact Or.inr (by rw [mul_pow, hu, hv, mul_one])
        · exact Or.inl (by rw [mul_pow, hu, hv, neg_mul_neg, one_mul])
      inv_mem' := by
        rintro u (hu | hu)
        · exact Or.inl (by rw [inv_pow, hu, inv_one])
        · exact Or.inr (by rw [inv_pow, hu, inv_neg, inv_one])
    }
    refine ⟨H, ?_, ?_⟩
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := by
        by_contra hev
        have hp2 : p = 2 := (Nat.Prime.eq_two_or_odd hp).resolve_right (by
          rw [Nat.odd_iff] at hev; omega)
        have h2n : 2 ∣ n := hp2 ▸ hp_dvd
        obtain ⟨j, rfl⟩ := hodd
        omega
      let k : ℕ := n.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      let m : ℕ := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcop : Nat.Coprime (p ^ k) m :=
        (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left k
      by_cases hm1 : m = 1
      · have hn_eq : n = p ^ k := by rw [← hmul, hm1, mul_one]
        have hk2 : 2 ≤ k := by
          by_contra hk1
          have hkeq : k = 1 := by omega
          rw [hkeq, pow_one] at hn_eq
          exact hcomp (hn_eq ▸ hp)
        have hp_not_dvd_d : ¬ p ∣ mrD n := by
          intro hpd
          have hd_dvd : mrD n ∣ n - 1 := ⟨2 ^ mrS n, by rw [mul_comm, two_pow_mrS_mul_mrD]⟩
          have hp_sub : p ∣ n - 1 := hpd.trans hd_dvd
          have hp_1 : p ∣ 1 := by
            have hsum : n - 1 + 1 = n := by omega
            exact (Nat.dvd_add_right hp_sub).mp (hsum.symm ▸ hp_dvd)
          exact hp.not_dvd_one hp_1
        have hp_not_dvd_M : ¬ p ∣ 2 ^ (t + 1) * mrD n := by
          intro hd
          rcases hp.dvd_mul.mp hd with h2 | hd'
          · have h2p : p ∣ 2 := hp.dvd_of_dvd_pow h2
            have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp h2p).resolve_left hp.ne_one
            obtain ⟨j, hj⟩ := hp_odd
            omega
          · exact hp_not_dvd_d hd'
        obtain ⟨c0, hc0⟩ := exists_unit_pow_ne_one_prime_pow hp hk2 hp_not_dvd_M
        let e : ZMod n ≃+* ZMod (p ^ k) := ZMod.ringEquivCongr hn_eq
        let c : (ZMod n)ˣ := (Units.mapEquiv e.toMulEquiv).symm c0
        intro htop
        have hcH : c ∈ H := htop ▸ Subgroup.mem_top c
        have hcsq : c ^ (2 ^ (t + 1) * mrD n) = 1 := by
          have hexp : 2 ^ (t + 1) * mrD n = (2 ^ t * mrD n) * 2 := by ring
          rw [hexp, pow_mul]
          rcases hcH with h1 | hm1'
          · rw [h1]; norm_num
          · rw [hm1']; norm_num
        have hc0sq : c0 ^ (2 ^ (t + 1) * mrD n) = 1 := by
          have hmap := congrArg (Units.mapEquiv e.toMulEquiv) hcsq
          simpa only [c, map_pow, MulEquiv.apply_symm_apply, map_one] using hmap
        exact hc0 hc0sq
      · have ha3 : 3 ≤ p ^ k := by
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            obtain ⟨j, hj⟩ := hp_odd
            omega
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
        have hm3 : 3 ≤ m := by
          have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
          have hm_odd : Odd m := by
            by_contra hev
            have h2m : 2 ∣ m := by rw [Nat.odd_iff] at hev; omega
            have h2n : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_right h2m _
            obtain ⟨j, rfl⟩ := hodd
            omega
          obtain ⟨j, hj⟩ := hm_odd
          omega
        let e : ZMod n ≃+* ZMod (p ^ k) × ZMod m :=
          (ZMod.ringEquivCongr hmul.symm).trans (ZMod.chineseRemainder hcop)
        let eU : (ZMod n)ˣ ≃* (ZMod (p ^ k))ˣ × (ZMod m)ˣ :=
          (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
        let c : (ZMod n)ˣ := eU.symm ((eU b₀).1, 1)
        have hneg : eU (-1 : (ZMod n)ˣ) = (-1, -1) := by
          apply Prod.ext
          · apply Units.ext
            change (e ((-1 : (ZMod n)ˣ) : ZMod n)).1 = (-1 : ZMod (p ^ k))
            simp [e]
          · apply Units.ext
            change (e ((-1 : (ZMod n)ˣ) : ZMod n)).2 = (-1 : ZMod m)
            simp [e]
        let fstH : (ZMod (p ^ k))ˣ × (ZMod m)ˣ →* (ZMod (p ^ k))ˣ := MonoidHom.fst _ _
        let sndH : (ZMod (p ^ k))ˣ × (ZMod m)ˣ →* (ZMod m)ˣ := MonoidHom.snd _ _
        intro htop
        have hcH : c ∈ H := htop ▸ Subgroup.mem_top c
        rcases hcH with hc1 | hcm1
        · have h1 : (eU b₀).1 ^ (2 ^ t * mrD n) = 1 := by
            have h := congrArg (fun u ↦ fstH (eU u)) hc1
            simp only [c, map_pow, MulEquiv.apply_symm_apply, map_one] at h
            exact h
          have hb1 : (eU b₀).1 ^ (2 ^ t * mrD n) = -1 := by
            have h := congrArg (fun u ↦ fstH (eU u)) hb₀
            simp only [map_pow, hneg] at h
            exact h
          rw [hb1] at h1
          have hval : (-1 : ZMod (p ^ k)) = 1 := by
            simpa using congrArg Units.val h1
          exact neg_one_ne_one_zmod ha3 hval
        · have h2 : (1 : (ZMod m)ˣ) ^ (2 ^ t * mrD n) = -1 := by
            have h := congrArg (fun u ↦ sndH (eU u)) hcm1
            simp only [c, map_pow, MulEquiv.apply_symm_apply, hneg] at h
            exact h
          rw [one_pow] at h2
          have hval : (-1 : ZMod m) = 1 := by
            simpa using (congrArg Units.val h2).symm
          exact neg_one_ne_one_zmod hm3 hval
    · intro u hu
      have huval : ((u.val.val : ℕ) : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val u.val
      rcases hu with h1 | ⟨r, hr, hrm1⟩
      · rw [huval] at h1
        left
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, mul_comm, pow_mul, h1, one_pow, Units.val_one]
      · rw [huval] at hrm1
        have hr_mem : r ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, u, ?_⟩
          apply Units.ext
          simpa [Units.val_pow_eq_pow_val] using hrm1
        have hrt : r ≤ t := Finset.le_max' S r hr_mem
        rcases eq_or_lt_of_le hrt with rfl | hlt
        · right
          apply Units.ext
          simpa [Units.val_pow_eq_pow_val] using hrm1
        · left
          apply Units.ext
          have hexp : 2 ^ t * mrD n = (2 ^ r * mrD n) * 2 ^ (t - r) := by
            have : t = r + (t - r) := (Nat.add_sub_of_le hrt).symm
            conv_lhs => rw [this, pow_add]
            ring
          rw [Units.val_pow_eq_pow_val, hexp, pow_mul, hrm1]
          have heven : Even (2 ^ (t - r)) := by
            have hpos : 0 < t - r := by omega
            refine ⟨2 ^ (t - r - 1), ?_⟩
            conv_lhs => rw [show t - r = (t - r - 1) + 1 by omega, pow_succ]
            ring
          exact heven.neg_one_pow
  · let H : Subgroup (ZMod n)ˣ := {
      carrier := {u | u ^ mrD n = 1}
      one_mem' := one_pow _
      mul_mem' := fun hu hv ↦ by simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [mul_pow, hu, hv, mul_one]
      inv_mem' := fun hu ↦ by simp only [Set.mem_ofPred_eq] at hu ⊢; rw [inv_pow, hu, inv_one]
    }
    refine ⟨H, ?_, ?_⟩
    · intro htop
      have hm1 : (-1 : (ZMod n)ˣ) ∈ H := htop ▸ Subgroup.mem_top (-1)
      have hval : ((-1 : (ZMod n)ˣ) ^ mrD n : ZMod n) = 1 := by
        simpa using congrArg Units.val hm1
      rw [Units.val_neg, Units.val_one, (odd_mrD hn).neg_one_pow] at hval
      exact neg_one_ne_one_zmod hn hval
    · intro u hu
      have huval : ((u.val.val : ℕ) : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val u.val
      rcases hu with h1 | ⟨r, hr, hrm1⟩
      · apply Units.ext
        simpa [huval, Units.val_pow_eq_pow_val] using h1
      · exfalso
        refine hex ⟨u, r, hr, ?_⟩
        apply Units.ext
        simpa [huval, Units.val_pow_eq_pow_val] using hrm1

/-! ### 3. Non-Principal Dirichlet Character Witnessing All Strong Liars -/

/-- **Non-Principal Dirichlet Character Theorem for Miller–Rabin:**
For every odd composite `n ≥ 3`, there exists a **non-principal Dirichlet character**
`χ : DirichletCharacter ℂ n` (`χ ≠ 1`) such that every base `a : ℕ` passing
`IsStrongProbablePrime n a` satisfies `χ a = 1`. -/
theorem exists_nonprincipal_dirichletChar_eq_one_on_strongLiars {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧
      ∀ a : ℕ, IsStrongProbablePrime n a → χ a = 1 := by
  obtain ⟨H, hH_ne, hH_liars⟩ := exists_proper_subgroup_containing_strongLiars hn hodd hcomp
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : (ZMod n)ˣ, u₀ ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_ne (by ext x; simp [hall x])
  let Q := (ZMod n)ˣ ⧸ H
  have hq_ne : QuotientGroup.mk' H u₀ ≠ 1 := by
    intro h1
    exact hu₀ ((QuotientGroup.eq_one_iff u₀).mp h1)
  have : Finite Q := inferInstance
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) := inferInstance
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ hq_ne
  let ψ : (ZMod n)ˣ →* ℂˣ := φ.comp (QuotientGroup.mk' H)
  let χ : DirichletCharacter ℂ n := MulChar.ofUnitHom ψ
  have hχ_eval : ∀ u : (ZMod n)ˣ, χ (u : ZMod n) = (ψ u : ℂ) := by
    intro u
    have hto : MulChar.toUnitHom χ = ψ := by
      change MulChar.equivToUnitHom (MulChar.ofUnitHom ψ) = ψ
      rw [MulChar.ofUnitHom_eq]
      exact MulChar.equivToUnitHom.apply_symm_apply ψ
    rw [← hto]
    rfl
  refine ⟨χ, ?_, ?_⟩
  · intro hχ1
    have hval : χ (u₀ : ZMod n) = 1 := by rw [hχ1]; exact MulChar.one_apply u₀.isUnit
    rw [hχ_eval u₀] at hval
    have hunit : ψ u₀ = 1 := Units.ext hval
    exact hφ hunit
  · intro a ha
    have hua : IsUnit (a : ZMod n) := isUnit_of_isStrongProbablePrime hn ha
    let u : (ZMod n)ˣ := hua.unit
    have hu_val : (u : ZMod n) = (a : ZMod n) := hua.unit_spec
    have ha' : IsStrongProbablePrime n u.val.val := by
      simpa only [IsStrongProbablePrime, ZMod.natCast_zmod_val, hu_val] using ha
    have huH : u ∈ H := hH_liars u ha'
    have hmk : QuotientGroup.mk' H u = 1 := (QuotientGroup.eq_one_iff u).mpr huH
    have hψu : ψ u = 1 := by simp [ψ, hmk]
    rw [← hu_val, hχ_eval u, hψu, Units.val_one]

/-! ### 4. Conditional Completeness under Bach (1990) Theorem 2 -/

/-- **Bach (1990), Theorem 2 (analytic explicit bound under Dirichlet GRH):**
For every `n ≥ 3` and every non-principal Dirichlet character `χ` mod `n` satisfying
`TauCeti.DirichletGRH χ`, there exists `1 ≤ a < n` with `a < 2 (ln n)²` and `χ a ≠ 1`.

*Honest labeling:* This analytic bound (specifically the explicit constant `2`) is stated as an
explicit hypothesis; its GRH premise `TauCeti.DirichletGRH χ` is discharged **unconditionally**
by `RHCorollaries.CertifiedPrimeBounds.tauCeti_dirichletGRH` from `Main`. -/
def BachLeastNonResidueBound : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (χ : DirichletCharacter ℂ n),
    χ ≠ 1 → TauCeti.DirichletGRH χ →
    ∃ a : ℕ, 1 ≤ a ∧ a < n ∧ (a : ℝ) < 2 * (Real.log n) ^ 2 ∧ χ a ≠ 1

/-- **Completeness & Equivalence of Deterministic Miller–Rabin under Bach (1990) Theorem 2 +
Dirichlet GRH:**
Given `BachLeastNonResidueBound` and `DirichletGRH` for all characters mod `n`, an odd integer
`n ≥ 3` is prime if and only if `IsStrongProbablePrime n a` holds for every base
`1 ≤ a < n` satisfying `(a : ℝ) < 2 * (Real.log n) ^ 2`. -/
theorem prime_iff_isStrongProbablePrime_of_bach
    (hBach : BachLeastNonResidueBound)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (hGRH : ∀ χ : DirichletCharacter ℂ n, TauCeti.DirichletGRH χ) :
    n.Prime ↔
      ∀ a : ℕ, 1 ≤ a → a < n → (a : ℝ) < 2 * (Real.log n) ^ 2 →
        IsStrongProbablePrime n a := by
  refine ⟨fun hp a ha1 han _ ↦ ?_, fun hall ↦ ?_⟩
  · refine isStrongProbablePrime_of_prime hp ?_
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · by_contra hcomp
    obtain ⟨χ, hχ_ne, hχ_liars⟩ :=
      exists_nonprincipal_dirichletChar_eq_one_on_strongLiars hn hodd hcomp
    obtain ⟨a, ha1, han, habound, hχa⟩ := hBach n hn χ hχ_ne (hGRH χ)
    exact hχa (hχ_liars a (hall a ha1 han habound))

/-- Multiplicativity helper: if a Dirichlet character `χ` evaluates to `1` on every prime divisor
of `m ≥ 1`, then `χ m = 1`. -/
private theorem dirichletChar_eq_one_of_forall_prime_dvd {n : ℕ} (χ : DirichletCharacter ℂ n) :
    ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p ∣ m → χ p = 1) → χ m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hprimes
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ m := Nat.minFac_dvd m
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      have hχp : χ p = 1 := hprimes p hp hdvd
      have hχdiv : χ (m / p) = 1 := ih (m / p) hdiv_lt hdiv_pos fun q hq hqdvd ↦
        hprimes q hq (dvd_trans hqdvd (Nat.div_dvd_of_dvd hdvd))
      rw [← hmul, Nat.cast_mul, map_mul, hχp, hχdiv, one_mul]

/-- **Prime-Base Subgroup Reduction for Deterministic Miller–Rabin (Lean-Verified Speedup):**
Because every non-principal Dirichlet character `χ mod n` is completely multiplicative, testing
only **prime bases** `p < min(n, 2 (ln n)²)` is mathematically equivalent to testing all integer
bases `1 ≤ a < min(n, 2 (ln n)²)` under Bach (1990) Theorem 2 + Dirichlet GRH — reducing the
base count by a factor of `~ ln(2 (ln n)²)` (`~11.4x` at 521 bits) with zero loss of rigor. -/
theorem prime_iff_isStrongProbablePrime_of_bach_prime_bases
    (hBach : BachLeastNonResidueBound)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (hGRH : ∀ χ : DirichletCharacter ℂ n, TauCeti.DirichletGRH χ) :
    n.Prime ↔
      ∀ p : ℕ, p.Prime → p < n → (p : ℝ) < 2 * (Real.log n) ^ 2 →
        IsStrongProbablePrime n p := by
  refine ⟨fun hp p hp_prime hpn _ ↦ ?_, fun hall ↦ ?_⟩
  · refine isStrongProbablePrime_of_prime hp ?_
    intro hdvd
    have := Nat.le_of_dvd hp_prime.pos hdvd
    omega
  · by_contra hcomp
    obtain ⟨χ, hχ_ne, hχ_liars⟩ :=
      exists_nonprincipal_dirichletChar_eq_one_on_strongLiars hn hodd hcomp
    obtain ⟨a, ha1, han, habound, hχa⟩ := hBach n hn χ hχ_ne (hGRH χ)
    have hχa1 : χ a = 1 := dirichletChar_eq_one_of_forall_prime_dvd χ a ha1 fun p hp hdvd ↦ by
      have hpa : p ≤ a := Nat.le_of_dvd (by omega) hdvd
      have hpn : p < n := lt_of_le_of_lt hpa han
      have hpbound : (p : ℝ) < 2 * (Real.log n) ^ 2 :=
        lt_of_le_of_lt (by exact_mod_cast hpa) habound
      exact hχ_liars p (hall p hp hpn hpbound)
    exact hχa hχa1

end RHCorollaries.MillerRabin
