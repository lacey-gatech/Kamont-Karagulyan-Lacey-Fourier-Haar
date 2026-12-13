# Blueprint — Phase 3 (Section 3 of the paper), 2026-12-12

Status: plan, not a record of results. It contains proofs to be formalized and
claims to be checked; nothing here counts as proved until Lean accepts it.

Refereed in BLUEPRINT-REVIEW-PHASE3-2026-12-12.md: sections 1-5 and 7 pass; section
6 is incomplete for infinite arrays and for the convergence of `B_𝐡`. Where the two
differ, the repaired version in the review is the plan.

Targets: Proposition P1 (tex:523-535), Theorem T2 (tex:571-586), Corollary
C-smooth (tex:652-667).

## 0. What differs from the paper's proofs

The paper's proofs cite four classical facts: Fefferman-Stein (u41), Haar
Littlewood-Paley (y21), a vector-valued Calderon-Zygmund bound (y27), and the
equivalent norm of `L^{p,∞}`. The plan below needs none of them as an input:

- (u41) is replaced by the scalar maximal theorem and weighted duality (§3);
- (y21) is proved from scratch (§4);
- (y27) follows from §3 and §4, **without hypothesis K6)** (§7);
- the weak-type sum uses a weighted union bound (§6).

Price: the decay rate of P1 is `γ^{1/2}` in terms of the explicit `γ` of Lemma
2.3, not `γ`. T2 only uses that the rate is geometric.

Notation. `E_n` = `haarAverage n`, `D_n = E_n - E_{n-1}`, `I_n(x)` the dyadic
interval. `sq(g)(x) = (Σ_i |g_i(x)|²)^{1/2}` for a finite family. `M_q` the
uncentred maximal function, `M = M_1`. Constants never depend on the number of
indices. `H` is a complex Hilbert space; constants never depend on `H`.

## 1. The scalar maximal theorem

For `0 < q < s`: `∫ (M_q φ)^s ≤ C(q,s) ∫ φ^s` for measurable `φ : ℝ → [0,∞]`.
`M_q φ = (M φ^q)^{1/q}`, so take `q = 1`, `s > 1`. Weak type (1,1) by a covering
lemma for intervals; then split `φ = φ 1_{φ>λ/2} + φ 1_{φ≤λ/2}` and integrate
`s λ^{s-1} |{Mφ > λ}| ≤ s λ^{s-1} (C/λ) ∫_{φ>λ/2} φ`.

## 2. Square functions of positive kernels

Let `k_i(x,t) ≥ 0` be measurable, `P_i φ(x) = ∫ k_i(x,t) φ(t) dt`, `φ_i ≥ 0`.
Assume: rows `∫ k_i(x,t) dt ≤ a`; columns `∫ k_i(x,t) dx ≤ a'`; and, for
`s = (p/2)'`, an operator `N` with `∫ k_i(x,t) w(x) dx ≤ b N w(t)` and
`∫ (N w)^s ≤ c ∫ w^s`.

**2a, `p > 2`.** `∫ (Σ (P_i φ_i)²)^{p/2} ≤ (ab)^{p/2} c^{p/2-1} ∫ (Σ φ_i²)^{p/2}`.
Proof. By Cauchy-Schwarz `(P_i φ_i)² ≤ a ∫ k_i(x,t) φ_i(t)² dt`. Put
`F = Σ (P_i φ_i)²`, `Φ = Σ φ_i²`, `r = p/2`, `w = F^{r-1}`. Then
`∫ F^r = ∫ F w ≤ a Σ ∫ φ_i(t)² ∫ k_i(x,t) w(x) dx dt ≤ ab ∫ Φ · N w
≤ ab ‖Φ‖_r c^{1/s} (∫ F^r)^{1/s}`. Divide; `∫ F^r < ∞` when `∫ Φ^r < ∞` by
Schur's test (rows `a`, columns `a'`) and the finiteness of the family.

**2b, `p = 2`.** `∫ Σ (P_i φ_i)² ≤ a a' ∫ Σ φ_i²`, directly.

**2c, `1 < p < 2`.** If the transposed family satisfies the bound at `p' > 2` with
constant `D`, then `P` satisfies it at `p` with constant `D^{p/p'}`: pair
`P_i φ_i` with `ψ_i = P_i φ_i · F^{p/2-1}`, for which
`Σ ψ_i P_i φ_i = F^{p/2}` and `(Σ ψ_i²)^{p'/2} = F^{p/2}`.

## 3. Vector bounds for `T_{h,n}` in one dimension

Claim. For `1 < p < ∞` and `δ > 0` there is `c > 0`, and for every `μ` a constant
`C`, such that for every adapted family, every finite family of indices
`n_i ∈ ℤ` (repetitions allowed), `h ∈ ℤ` and `φ_i ≥ 0`,

    ∫ (Σ_i (∫ |K_{h,n_i}(x,t)| φ_i(t) dt)²)^{p/2} dx ≤ C 2^{-c|h|} ∫ (Σ φ_i²)^{p/2},

and the same with `K_{h,n_i}(t,x)` in place of `K_{h,n_i}(x,t)`.

Facts used, all uniform in `n`:
- (row) `∫ |K_{h,n}(x,t)| dt ≤ C γ^{|h|}`: Lemma 2.3 with `g = 1`, `M_q 1 = 1`;
- (col) `∫ |K_{h,n}(x,t)| dx ≤ C`: averages preserve integrals, then K1);
- (point) `∫ |K_{h,n}(x,t)| w(t) dt ≤ C γ^{|h|} M_q w(x)`: Lemma 2.3;
- (copoint) `∫ |K_{h,n}(x,t)| w(x) dx ≤ C M(Mw)(t)`:
  `∫ E_n[|K(·,t)|] w = ∫ |K(u,t)| E_n w(u) du ≤ C ∫ |K(u,t)| M w(u) du`, then K1)
  in the variable `u` and the approximate-identity bound.

Direct kernel, `p > 2`: §2a with `a = C γ^{|h|}`, `N = M∘M`, `s = (p/2)' > 1`.
Transposed kernel, `p > 2`: its rows are (col), so `a = C`; its domination is
(point), so `b = C γ^{|h|}`, `N = M_q` with `1 < q < s` and `2(q-1) ≤ δq`, which
holds for `q` close to 1. `p = 2`: §2b, `a a' ≤ C γ^{|h|}`. `p < 2`: §2c.

## 4. Haar Littlewood-Paley in one dimension, `H`-valued

**4a. Stein's inequality.** `‖sq(E_{n_i} g_i)‖_p ≤ C_p ‖sq(g)‖_p`, `1 < p < ∞`:
§2 with `k_i(x,t) = 2^{n_i} 1_{I_{n_i}(x)}(t)`, symmetric, rows 1, `N = C M`.
Hence the same for `D_{n_i}`.

**4b. Upper bound, `1 < p ≤ 2`.** `‖(Σ_{n∈F} |D_n G|²)^{1/2}‖_p ≤ C_p ‖G‖_p`.
Two-point inequality in `H`: for `1 < p ≤ 2`,
`(|a+d|^p + |a-d|^p)/2 - |a|^p ≥ c_p |d|² (|a|+|d|)^{p-2}` (zero if `a = d = 0`).
On an interval of generation `n-1`, `E_n G = a ± d` on the two halves with
`a = E_{n-1}G`, `|d| = |D_n G|`. Let `m = sup |E_n G|` over the finitely many `n`
used; `|a| + |d| ≤ 3m` at every point. Since `p - 2 ≤ 0`, averaging gives
`∫|E_n G|^p - ∫|E_{n-1} G|^p ≥ c ∫ |D_n G|² m^{p-2}`. Sum over `n` and telescope:
`∫ S² m^{p-2} ≤ C ∫ |G|^p`. Then Hölder with exponents `2/p` and `2/(2-p)`:
`∫ S^p = ∫ (S² m^{p-2})^{p/2} m^{p(2-p)/2} ≤ C (∫|G|^p)^{p/2} (∫ m^p)^{(2-p)/2}`,
and `∫ m^p ≤ C ∫ |G|^p` by §1.

**4c. Lower bound, `1 < p ≤ 2`.** For `d_n = D_n G_n`, `n ∈ F`:
`‖Σ d_n‖_p ≤ C_p ‖(Σ |d_n|²)^{1/2}‖_p`. Let `S_n² = Σ_{m≤n} |d_m|²`,
`θ = (2-p)/2`. Since `|d_n|` is constant on intervals of generation `n-1`, so is
`S_n`; hence `e_n = S_n^{-θ} d_n` (0 where `S_n = 0`) satisfies `D_n e_n = e_n`,
and `∫ |Σ_{n≤k} e_n|² = Σ ∫ S_n^{p-2}|d_n|² ≤ (2/p) ∫ S^p`, because
`S_n^p - S_{n-1}^p ≥ (p/2) S_n^{p-2}(S_n² - S_{n-1}²)`. With `W_k = Σ_{n≤k} e_n = E_k W`
and Abel summation, `|Σ d_n| = |Σ S_n^θ (W_n - W_{n-1})| ≤ 2 S^θ sup_k |W_k|`. Hölder
with exponents `2/(2-p)` and `2/p`, and §1 at exponent 2, give
`∫ |Σ d_n|^p ≤ C ∫ S^p`. (`p = 2` is orthogonality.)

**4d. All exponents.** Lower bound in the form
`‖Σ D_n G_n‖_p ≤ C_p ‖sq(G)‖_p`, `1 < p < ∞`: for `p ≤ 2` from 4c and 4a; for
`p > 2` by duality from 4b at `p'`. Upper bound for `p > 2`: by duality from the
lower bound at `p'`. The duality is for finite families with values in `H`, with
the explicit extremizer `G |G|^{p-2}`.

## 5. Dimension `d`

Every bound in §3 and §4 is for `ℓ²`-valued functions with constants independent
of the index set, so it can be applied in one coordinate with the others frozen,
then integrated. With `ΔH_𝐧` the composition of the coordinate operators and
`T_{𝐡,𝐧} = ΔH_𝐧 ∘ U_{𝐧+𝐡}`, iterating over the `d` coordinates gives

- `‖sq(T_{𝐡,𝐧_i} g_i)‖_p ≤ C 2^{-c‖𝐡‖₁} ‖sq(g)‖_p`, and the transposed form;
- `‖Σ_{𝐧∈F} ΔH_𝐧 g_𝐧‖_p ≤ C ‖sq(g)‖_p` and `‖sq(ΔH_𝐧 f)‖_p ≤ C ‖f‖_p`.

Also `P_N f = Σ_{‖𝐧‖_∞ ≤ N} ΔH_𝐧 f → f` in `L^p`, `1 < p < ∞`: in one coordinate
`Σ_{|n|≤N} D_n = E_N - E_{-N-1}`, `E_N → I` and `E_{-N} → 0` strongly (the second
needs `p > 1`).

## 6. P1 and T2

**P1.** For finite `F`, `ΔH_𝐧 = ΔH_𝐧 ΔH_𝐧` and §5 give
`‖Σ_{𝐧∈F} ΔH_𝐧 S_{𝐧+𝐡} f‖_p ≤ C ‖sq(ΔH_𝐧 S_{𝐧+𝐡} f)‖_p`. By (S1)
`ΔH_𝐧 S_{𝐧+𝐡} f = Σ_{‖𝐣‖_∞≤ν} T_{𝐡+𝐣,𝐧}(S_{𝐧+𝐡} f)`, and §5 with (S2) at `r = p` gives
`≤ C 2^{-c‖𝐡‖₁} ‖f‖_p`. Convergence of the full series: the tails of
`sq(ΔH_𝐧 S_{𝐧+𝐡} f)` tend to 0 in `L^p`. For `B_𝐡`, transpose: the family `S*` on
`L^{p'}` with the transposed kernels, using (S2) for `S*` at `r = p'`.

Only (S2) for `S` at `r = p` and for `S*` at `r = p'` is used.

**T2, forward.** Finite array `Λ`. By `P_N → I`,
`S*_Λ f ≤ liminf Σ_𝐡 sup_k |Σ_𝐧 λ_k(𝐧) ΔH_{𝐧-𝐡} S_𝐧 f|` along a subsequence, and each
term is `ℋ*_{Λ_𝐡}(A_𝐡 f)` with `A_𝐡` restricted to a finite set. The norm of
`ℋ*_{Λ_𝐡}` equals that of `ℋ*_Λ` by dilation. Sum the geometric series.

**Weak type.** `|{Σ F_𝐡 > λ}| ≤ Σ |{F_𝐡 > c_𝐡 λ}|` with `c_𝐡 = 2^{-c‖𝐡‖₁/2}/Z`,
`Σ c_𝐡 = 1`; then `Σ_𝐡 (2^{-c‖𝐡‖₁} A/(c_𝐡 λ))^p < ∞`.

**T2, reverse.** The same with `B_𝐡` and `S_𝐦 S_𝐧 = δ_{𝐦𝐧} S_𝐧`, `Σ S_𝐧 = I`, dilation
covariance.

## 7. C-smooth without K6)

Claim: K1)-K4) imply `‖(Σ_n |U_n f|²)^{1/2}‖_p ≤ C ‖f‖_p`, `1 < p < ∞`. For `f` a
finite sum `Σ_m D_m f`, `U_n f = Σ_h U_n D_{n-h} D_{n-h} f`, and `U_n D_m` has the
kernel `K^T_{n-m,m}(t,x)`, where `K^T` is the transposed family. By the
transposed half of §3, `‖(Σ_n |U_n D_{n-h}(D_{n-h} f)|²)^{1/2}‖_p ≤ C 2^{-c|h|}
‖(Σ_m |D_m f|²)^{1/2}‖_p ≤ C 2^{-c|h|} ‖f‖_p`. Sum over `h`; general `f` by density
and Fatou. In particular K6) follows from K1)-K4) (case `p = 2`), so the corollary
holds under K1)-K5).
