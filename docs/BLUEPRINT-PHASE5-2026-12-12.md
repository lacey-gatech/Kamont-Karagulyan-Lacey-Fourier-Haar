# Blueprint: Phase 5, Theorem T3 (tex:734-741, proof tex:743-1006)

Written 2026-12-12. Nothing here is frozen. The plan uses no external input. It is not the
paper's proof: T3 is deduced from Theorem T1 on `ℝ^d` (Phase 4) by comparing maximal operators on
`𝕋^d` and on `ℝ^d`, in both directions and on both sides. Section 7 lists what the paper does
instead. `d` is fixed, `1 < p < ∞`, `C` depends on `d` and `p` only and changes from line to line.

Notation: `e(t) = exp(2πi t)`, `Q = [0,1)^d`, `⌊ξ⌋` coordinatewise, `Δ_0 = {0}`,
`Δ_n = {j : 2^{n-1} ≤ |j| < 2^n}`, `D_n = {ξ : 2^n < |ξ| ≤ 2^{n+1}}` (the block of Phase 4), `n^+ = max(n,0)`.
For `a : ℤ^d → ℂ` the **step symbol** is `M_a(ξ) = a(⌊ξ⌋)`. `ν(j)` is the index with `j ∈ Δ_{ν(j)}`.
Every estimate below is for `sup_k`, in `L^p` ("strong") and in weak `L^p` ("weak").

## 1. The chain

Let `|λ_k(𝐧)| ≤ 1`, `𝐧 ∈ ℕ^d`, `Λ~(𝐧) = λ(𝐧^+)` and `Λ'(𝐧) = Λ~(𝐧+𝟏)` for `𝐧 ∈ ℤ^d`.

    ‖ℋ*_Λ‖ on 𝕋^d  =  ‖ℋ*_{Λ~}‖ on ℝ^d      (section 2)
                   =  ‖ℋ*_{Λ'}‖ on ℝ^d      (dilation by 2 on ℝ^d, Phase 3)
                   ~  ‖𝒯*_{Λ'}‖ on ℝ^d      (Theorem T1)
                   ~  ‖𝒯*_Λ‖ on 𝕋^d         (sections 3-6)

The frequencies of the line operator `∑_𝐧 Λ'(𝐧) 𝒯_𝐧` see `λ(𝐧)` on `2^{n_j-1} < |ξ_j| ≤ 2^{n_j}`
(`n_j ≥ 1`) and on `0 < |ξ_j| ≤ 1` (`n_j = 0`). For `ξ > 0` and `j = ⌊ξ⌋`, off the integers, this is the
condition `j ∈ Δ_n`. So for positive frequencies the line multiplier is the step symbol of the
torus multiplier. For `ξ < 0`, `j = ⌊ξ⌋ ≤ -1`, it is the condition `j + 1 ∈ Δ_n`.

## 2. The Haar side

For `F ∈ L^p(ℝ^d)` let `U_𝐧 F` be the product operator with factors `ΔH_{n_j}` if `n_j ≥ 1` and
`H_0` if `n_j = 0`. Since `H_0 ΔH_m = ΔH_m` for `m ≤ 0` and `= 0` for `m ≥ 1`, and `F = ∑_𝐦 ΔH_𝐦 F`,
we get `U_𝐧 F = ∑_{𝐦^+ = 𝐧} ΔH_𝐦 F` and `∑_𝐧 λ(𝐧) U_𝐧 F = ∑_𝐦 λ(𝐦^+) ΔH_𝐦 F`.
The kernel of `U_𝐧` lives on the union of the cubes `(𝐥+Q) × (𝐥+Q)` and is invariant under translation
by `𝐥`. On `Q` it is the kernel of `ΔH_𝐧` on `𝕋^d`. Hence, for `x ∈ Q`, with
`F_𝐥(x) = F(x+𝐥)` as a function on `𝕋^d`: `ℋ*_{Λ~}F(x+𝐥) = ℋ*_Λ F_𝐥(x)`. Summation over `𝐥` of `p`-th powers of norms
(strong), or of the measures of level sets (weak), gives the same constant on `ℝ^d` as on `𝕋^d`. The converse
uses `F = f` on `Q` and `0` elsewhere.

## 3. Reduction to step symbols

For `σ ∈ {+,-}^d` let `1_σ(𝐣)` be the indicator of `j_i ≥ 0` (`σ_i = +`), `j_i < 0` (`σ_i = -`). The line operator `P_σ` with
symbol `M_{1_σ}` is bounded: it is a reflected orthant projection (Phase 4). Modulation by an
integer vector `𝐥` translates a step symbol: `M_a(ξ-𝐥) = M_{a(·-𝐥)}(ξ)`. With `c(𝐣)` the index of the open cube `𝐣+(0,1)^d`:
`c(j) = ν(j)` for `j ≥ 0` and `c(j-1) = ν(j)` for `j < 0`. So with `τ_i = 0` or `-1` as `σ_i = +` or `-`,

    λ(ν(𝐣)) = ∑_σ λ(c(𝐣+τ_σ)) 1_σ(𝐣),    λ(c(𝐣)) = ∑_σ λ(ν(𝐣-τ_σ)) 1_σ(𝐣).

Modulations do not change absolute values. From `ℝ^d` to `𝕋^d`: section 4 is applied, for each `σ`, to the line
operators with symbols `M_{λ(c(·+τ_σ)) 1_σ}`, which are modulated and cut by `P_σ`; then sum over `σ`. From `𝕋^d` to `ℝ^d`:
section 5 is applied once, to `a_k = λ_k∘ν` (truncated, section 6); the resulting line operators are modulated and cut by `P_σ` on
`ℝ^d`, and summed. No projection on `𝕋^d` is needed. Together: `‖𝒯*_Λ‖_{𝕋^d} ~ ‖𝒯*_{Λ'}‖_{ℝ^d}`.

## 4. From `ℝ^d` to `𝕋^d`

Claim: if `R_k` has symbol `M_{a_k}` and `‖sup_k |R_k f|‖ ≤ A‖f‖_p`, then
`‖sup_k |∑ a_k(𝐣) c_𝐣 e(𝐣·x)|‖_{𝕋^d} ≤ C A ‖∑ c_𝐣 e(𝐣·x)‖_{L^p(𝕋^d)}` for trigonometric polynomials.

Let `η` be a Schwartz function with `η^` supported in `(-1/2,1/2)^d` and `|η| ≥ c > 0` on `Q`. For
`g = ∑ c_𝐣 e(𝐣·x)` put `f(x) = g(x) e(x·(1/2,…,1/2)) η(x)`. The Fourier transform of the `𝐣`-th term is supported
in the interior of `𝐣+Q`, so **exactly** `R_k f = e(x·(1/2,…,1/2)) η(x) ∑ a_k(𝐣)c_𝐣 e(𝐣·x)`. Then
`‖f‖_p^p = ∫_Q |g|^p ∑_𝐥 |η(x+𝐥)|^p ≤ C‖g‖^p`, and on `Q` the maximal functions compare with the factor `c`.

## 5. From `𝕋^d` to `ℝ^d`

Claim: if `a_k` is supported in one finite set and the operators `R_k g = ∑ a_k(𝐣) g^(𝐣) e(𝐣·x)` on `𝕋^d`
satisfy `‖sup_k |R_k g|‖ ≤ A‖g‖`, then the line operators `W_k` with symbol `M_{a_k}` satisfy
`‖sup_k |W_k f|‖ ≤ C A‖f‖`.

Let `f` be a Schwartz function. Put `G_x(θ) = ∑_𝐥 f(x+𝐥) e(-(x+𝐥)·θ)` and `u(x,y) = ∫_Q G_x(θ) e(y·θ) dθ`, periodic in `x`.

(a) *Coefficients.* For fixed `y` the `𝐣`-th Fourier coefficient of `u(·,y)` is `v_𝐣(y) = ∫_Q f^(𝐣+θ) e(y·θ) dθ`
(Fubini and tiling).

(b) *Size.* `∫_Q ∫_{ℝ^d} |u(x,y)|^p dy dx ≤ C‖f‖_p^p`. For fixed `x`, let `ψ` be a Schwartz function with `ψ^ = 1` on `[0,1]^d`
and `h_x(y) = ∑_𝐥 f(x+𝐥) ψ(y-x-𝐥)`. Then `u(x,·)` is the projection of `h_x` to the frequencies in `Q`. This
projection is bounded, as a finite combination of modulated orthant projections. And
`‖h_x‖_p^p ≤ C ∑_𝐥 |f(x+𝐥)|^p` by Hölder, because `∑_𝐥 |ψ(y-𝐥)| ≤ C`.

(c) *Diagonal.* Let `V_k(x,y) = ∑ a_k(𝐣) e(𝐣·x) v_𝐣(y)`, which is `R_k u(·,y)` at `x`. Then `W_k f(x) = V_k(x,x)`, and since `v_𝐣`
has frequencies in `Q`, `V_k(x,x) = ∫ ψ(z) V_k(x,x-z) dz`. With `S = sup_k |V_k|`: `sup_k |W_k f(x)| ≤ ∫ |ψ(z)| S(x,x-z) dz`.

(d) *Averaging.* For `H ≥ 0` periodic in `x`, `∫_{ℝ^d} ∫ |ψ(z)| H(x,x-z) dz dx ≤ C ∫_Q ∫ H(x,y) dy dx`. With `H = S^p` and Hölder:
`‖sup_k |W_k f|‖_p ≤ C‖S‖_{L^p(Q×ℝ^d)}`. Weak: for `t > 0` put `s = t/(2‖ψ‖_1)`; then `{∫|ψ|S > t} ⊂ {∫|ψ|(S-s)^+ ≥ t/2}`, and
`∫∫ (S-s)^+ = ∫_s^∞ |{S>r}| dr ≤ C N^p s^{1-p}`, `N` the weak norm of `S`. This uses `p > 1`.

(e) By the hypothesis for each `y`, and (b): `‖S‖_{L^p(Q×ℝ^d)}^p ≤ A^p ∫ ‖u(·,y)‖^p dy ≤ C A^p‖f‖^p`; the weak norm is treated in the same way, by
Tonelli for level sets. General `f`: density, and Fatou for the maximal function.

## 6. Series

*Line.* For `|c(𝐧)| ≤ 1` the sum `∑ c(𝐧) 𝒯_𝐧 f` converges unconditionally (Phase 4) and defines an operator, bounded uniformly in `c`,
whose symbol is `c(𝐧)` on `D_𝐧`.

*Torus.* Sections 3 and 4 for a single operator bound `∑_{𝐧∈E} c(𝐧)𝒯_𝐧` on `𝕋^d` uniformly in `E` and `c`. With density of trigonometric
polynomials this gives unconditional convergence and `∑ 𝒯_𝐧 f = f`. The Haar analogue follows from section 2.

*Truncation.* Section 5 needs finite arrays. Let `E_N = {𝐧 : n_i ≤ N}`, `Λ_N = Λ 1_{E_N}`. On `𝕋^d`, `𝒯*_{Λ_N} g = 𝒯*_Λ(∑_{𝐧∈E_N} 𝒯_𝐧 g)`, so
`‖𝒯*_{Λ_N}‖ ≤ C‖𝒯*_Λ‖`. On `ℝ^d` the operators for `Λ_N'` converge to those for `Λ'` at every `f`, for every `k`. Fatou.

## 7. Differences from the paper

- tex:747-802: no kernels on `𝕋`, no de la Vallée Poussin kernels, no periodic Littlewood-Paley inequality (tex:798-800) and
  no periodic Riesz projections (tex:908-909) are used.
- tex:804-1006: the shift lemmas (`haarshift`, `down`, `up`) and the bootstrap are not used in the proof of T3. Shifts are
  dilations on `ℝ^d`. The three lemmas are stated in the paper; whether they are formalized too is a question of scope.
- There is no `+1`: T3 is proved as `‖𝒯*_Λ‖ ≤ C‖ℋ*_Λ‖` and conversely, without the normalization (geq1).
