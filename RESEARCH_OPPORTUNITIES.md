# Research Opportunities & Original Frontier Dossier (RH + Dirichlet GRH)

> **Epistemic Discipline:** We strictly separate:
> 1. **Formalization of known conditional results** (e.g., Schoenfeld 1976, Bach 1990, no Landau–Siegel zeros) — valuable engineering and machine certification, *not* new mathematical discoveries.
> 2. **Genuinely open / improvable mathematical & algorithmic frontiers** made newly attackable by the 2026 Lean 4 proof of RH and Dirichlet GRH (`leanprover-community/riemann-hypothesis`).

---

## 1. Frontier A — Sharpening Bach's (1990) Constant `2` in Deterministic Miller–Rabin

- **Known status:** Bach (1990, Theorem 2) proved under Dirichlet GRH that every proper subgroup $H \subsetneq (\mathbb{Z}/n\mathbb{Z})^\times$ omits some integer $a < 2 (\ln n)^2$. Lamzouri–Li–Soundararajan (2015) improved the constant for quadratic non-residues to $(\ln n)^2$ for large $n$ and $0.9999(\ln n)^2$ asymptotically, and Sorenson–Webster (2017) computationally pushed deterministic small-base tables past $3.3 \times 10^{24}$.
- **Original research opportunity:**
  - Can we **formally optimize the explicit kernel / test function** in the Weil explicit formula (using `TauCeti`'s existing `DirichletCharacter/LFunction/ExplicitFormula` + `ExplicitBounds/ZeroFree/AdmissibleCosinePolynomial` infrastructure + LP/SDP optimization over trigonometric/Beurling–Selberg kernels) to prove a **machine-certified constant $c < 2$** (e.g. $c \le 1.5$ or $c \le 1.2$ for $n \ge n_0$) **directly in Lean 4**?
  - **Why this is genuinely valuable:** Even a formally certified $c < 2$ (say $c = 1.4$ for $n \ge 10^{12}$) would be both a **first-ever machine-verified explicit Bach-type constant in Lean 4** and a **directly faster certified deterministic primality engine** (cutting bases tested by 30%+!).
- **Key bottleneck:** Requires formalizing the explicit von Mangoldt / Weil explicit formula with explicit zero-sum truncation error (`∑_ρ 1/|ρ|` bounds over $L(s, \chi)$) — `TauCeti` already has `Dyadic.lean`, `HalfInterval.lean`, and `ZeroCounting/ZetaArgument.lean` as building blocks!

---

## 2. Frontier B — Machine-Certified Schoenfeld (1976) Constant Without Unchecked Numerical Tables

- **Known status:** Schoenfeld (1976) proved $|\pi(x) - \mathrm{li}(x)| < \frac{\sqrt{x}\ln x}{8\pi}$ ($x \ge 2657$) under RH using a combination of analytic explicit-formula bounds and finite numerical computations up to $x \approx 10^8$.
- **Original research opportunity:**
  - Our `RHCorollaries/SchoenfeldTransfer.lean` already formally proves the exact transfer $\psi \to \theta \to (\pi - \mathrm{Li})$ and short-interval prime existence.
  - Bridging the remaining gap (**formalizing the RH explicit formula for $\psi(x) - x$ in Lean 4** + certifying the finite base interval via `norm_num` / verified interval arithmetic / Platt's verified zero counts) would yield the **first end-to-end machine-certified explicit prime-counting error bound $|\pi(x) - \mathrm{li}(x)| < C \sqrt{x}\ln x$** with zero external hypotheses!
  - Even better: with modern verified zero heights ($H = 3 \times 10^{12}$, Platt–Trudgian 2021) combined with unconditional RH, one can investigate whether the constant $\frac{1}{8\pi} \approx 0.03979$ can be sharpened for large $x$ (say $x \ge 10^{15}$) in a fully certified way!

---

## 3. Frontier C — Explicit Siegel-Zero-Free Arithmetic Progressions & Linnik-Type Constants

- **Known status:** Unconditional explicit bounds for $\pi(x; q, a)$ and Linnik's least prime $p(q, a) \ll q^L$ historically suffered massively from potential Landau–Siegel zeros (forcing "exceptional modulus" case splits in Page, Siegel–Walfisz, Bombieri–Vinogradov, and Bennett–Martin–O'Bryant–Rechnitzer 2018).
- **Original research opportunity:**
  - We already proved **`RHCorollaries.no_siegel_zero`** unconditionally in Lean 4 for all moduli $N \ge 1$ and all Dirichlet characters $\chi$.
  - Under Dirichlet GRH, the least prime in an arithmetic progression $a \pmod q$ ($\gcd(a, q) = 1$) satisfies $p(q, a) \le (1 + o(1))(\varphi(q)\ln q)^2$ (and explicitly $p(q, a) \le (\varphi(q)\ln q)^2$ for large $q$, Bach–Sorenson 1996: $2(q \ln q)^2$).
  - **Productizable / Cryptographic impact:** Certified prime-in-progression generators (e.g., generating safe primes or primes $p \equiv 1 \pmod q$ for Schnorr/DSA/ZK-SNARK NTT-friendly fields $p = k \cdot 2^m + 1$ with **mathematically certified upper bounds on search time**!).

---

## 4. Frontier D — Assurance Chain Audit: Bridging Lean 4 Proofs and Executable Python/Rust Code

- **Known gap (explicitly flagged by ChatGPT in NIGHT-001):**
  - Right now, Lean 4 proves the mathematical theorems on `ℝ`, while Python (`certified_prime_engine.py`, `miller_rabin.py`) executes 80-digit directed-rounding `decimal` arithmetic.
  - **How to close the trust gap:**
    1. Keep every transcendental operation verified by pure `{+, -, *, /}` directed-rounding series (`exp_enclosure_strict`, `sqrt_enclosure`, `log_integral_diff_enclosure`) — done in `feat/p3a-miller-rabin`!
    2. **Next research step:** Implement a **Lean 4 computable certificate verifier** (using `Rat` / dyadic intervals in Lean 4, or exporting JSON certificates from Python that a small Lean 4 checker verifies via `decide` / `norm_num`!) so individual numeric claims (`pi(10^12) ∈ [lo, hi]`, `p` composite witness `a`) can be **kernel-checked by Lean 4 itself**!

---

## 5. Recorded Bottlenecks & Failed/Slow Experiments

- **Cold-cache `lean VerifyCorollaries.lean` latency on HDD:** Because `Main` transitively pulls in 807 `.olean` modules from `riemann-hypothesis`, non-`module` Lean files importing `Main` incur heavy disk I/O on cold cache. Mitigation: mark every library file `module` with `@[expose] public section` (reduced `SchoenfeldTransfer.lean` compile time from `769s` → `3.6s` — a **213x speedup**!), and isolate algebraic proofs (`MillerRabin.lean`) from `Main` so they compile in `<5s` while only the thin bridge file imports `Main`.
- **GitHub Actions billing lock (`korrayt` account):** CI runs do not start (`steps: []`, billing lock). Mitigation: run strict local `scripts/check_axioms.py` + `unittest` + archive timestamped verification logs in `verification_logs/` and Google Drive.
- **`li(x)` vs `Li(x)` normalization discrepancy (caught in NIGHT-001 audit):** Fixed in `feat/p3a-miller-rabin` by adding certified 80-digit `li(2)` (`LI2_LO`, `LI2_HI`) and supporting both exact Schoenfeld unshifted `li(x)` and offset `Li(x)` with explicit `li(2)` safety cushion.

---

## Empirical Bottleneck & Optimization Opportunity Discovered in P3a Benchmark (2026-12-12)

### Measured Bottleneck (`verification_logs/p3a_benchmark.json`)
- **255-bit Curve25519 prime (`2^255 - 19`)**: `62,482` integer bases (`15.44 s` in pure Python).
- **521-bit Mersenne prime (`2^521 - 1`)**: `260,829` integer bases (`303.59 s` in pure Python).
- **Composite rejection (`M127^2`, 254-bit)**: `0.91 ms` (1 base, exact unconditional composite witness).

### Prime-Base Subgroup Reduction (`~11.4x` algorithmic speedup, Lean-formalizable)
Because `RHCorollaries.MillerRabin.exists_proper_subgroup_containing_strongLiars` proves that the strong liars of any odd composite `n` lie in a **multiplicatively closed proper subgroup** `H ⊊ (ZMod n)ˣ`, if `H` contained every prime `p < B`, then by unique factorization `H` would contain every integer `1 ≤ a < B` coprime to `n`. Consequently:
- Testing only **prime bases** `p < 2 (ln n)^2` is mathematically equivalent to testing all integer bases `a < 2 (ln n)^2` (reducing 521-bit base count from `260,829` to `π(260830) = 22,906` bases, an ~`11.4x` reduction with zero loss of rigor).
- Note: a composite base `a` could still hit `gcd(a, n) > 1` only if one of its prime factors `p ≤ a` already divides `n`, in which case that prime base `p` already fails `IsStrongProbablePrime n p`!
- Candidate follow-up theorem for Lean 4: `prime_iff_isStrongProbablePrime_of_bach_prime_bases`.

---

## Empirical Bottleneck & Research Opportunity Discovered in P3b Benchmark (2026-12-12)

### Measured Regime Transition (`verification_logs/p3b_benchmark.json`)
- **Moderate regime (`x = 10^6`, `q = 4, 16, 100`)**: Ernvall-Hytönen & Palojärvi (2022) lower-order terms (`11605.056 √x / ln³ x`, `1731.270 √x / ln² x`, `939.260 x^{1/4}`) yield conservative enclosures (`[0, 112506]` vs exact `39,322` at `x = 10^6, q = 4`).
- **Asymptotic regime (`x ≥ 10^{14}`)**: Relative half-width collapses dramatically while staying sub-10 ms:
  - `q = 4, x = 10^{14}`: `±0.0118%` (`8.42 ms`)
  - `q = 4, x = 10^{18}`: `±0.000138%` (`7.55 ms`)
  - `q = 256, x = 10^{20}`: `±0.001014%` (`8.80 ms`)
  - `q = 1024, x = 10^{22}`: `±0.000450%` (`7.96 ms`)

### Research Frontier #5: Tightening Explicit GRH AP Constants for Cryptographic / NTT Prime Synthesis
For 64-bit ZK-SNARK / NTT primes (`p ≡ 1 mod 2^{20}`), our engine finds concrete primes (`9223372036863164417`) in ~`0.68 s` inside a certified guaranteed existence interval, but the certified interval width (`~3.33 × 10^{18}` for `q = 2^{20}`) is inflated by the `O(√x / ln³ x)` constants in Ernvall-Hytönen & Palojärvi (2022).
- **Open Research Direction:** Combine unconditional Dirichlet GRH (proved in Lean 4) with a sharper smoothed kernel (e.g., Gaussian / Fejér-type mollifier in the explicit formula for `ψ(x; q, a)`) to prove a **Lean-formalizable, tighter explicit AP error bound** specifically for power-of-two moduli `q = 2^m` (where every character mod `2^m` is real or a simple 2-adic character with explicit conductor `2^k`), potentially tightening certified NTT-prime existence intervals by 1–2 orders of magnitude.
