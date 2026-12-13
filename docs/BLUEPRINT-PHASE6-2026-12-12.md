# Blueprint — Phase 6: Theorems T4, T5, T8 (Section 6, tex:1014-1195)

Refereed in [BLUEPRINT-REVIEW-PHASE6-2026-12-12.md](BLUEPRINT-REVIEW-PHASE6-2026-12-12.md) (PASS WITH FINDINGS, all minor; applied).

Goal: T4 (tex:248-255), T8 (tex:1028-1033), Lemma `ell2smooth` (tex:1060-1070) and T5 (tex:1072-1077) with **no
external input**. The paper cites four results; here they are treated as follows.

| Cited in the paper | Here |
|---|---|
| (bdg), Zorin-Kranich, tex:1053-1059 | proved for `1 < p < ∞` without the maximal function, Section 3 |
| Ball-Carlen-Lieb: `ℓ^q` is `√(q-1)`-smooth, tex:1051-1053 | proved for even `q`, Section 2; that suffices |
| product Littlewood-Paley inequality for martingales, tex:1127-1128 | proved, Section 4 |
| Nikishin-Ul'yanov for `p = 2`, and Marcinkiewicz interpolation, tex:1147-1172 | not needed, Section 8 |

Throughout `(Ω, μ)` is a measure space, `ℱ = (ℱ_n)_{n∈ℤ}` a filtration, `E` a Banach
space. It is not assumed that `μ` is σ-finite on `ℱ_n` (statement audit, F1). `(g_n)` is a *martingale difference sequence* (MD) if `g_n` is `ℱ_n`-measurable and, for every `A ∈ ℱ_{n-1}` with
`μ(A) < ∞`, `g_n` is integrable over `A` with `∫_A g_n = 0`. (Not `E[g_n | ℱ_{n-1}] = 0`: an `L^p` function on a space of infinite
measure need not be integrable, and Mathlib's conditional expectation of a non-integrable function is `0`.)
Sums are over a finite set `s ⊂ ℤ`; they are built by adding an index `a` larger than all earlier ones. Then
`M = ∑_{n<a} g_n` and `S² = ∑_{n<a} ‖g_n‖²` are `ℱ_{a-1}`-measurable. All `g_n ∈ L^p`, so all integrals below are finite.

## 1. Two tools

**Lemma J (conditional Jensen, weighted).** Let `ℱ₀` be a σ-algebra, `u` and `w ≥ 0` `ℱ₀`-measurable, `u = 0` a.e. off a countable
union `U` of sets of `ℱ₀` of finite measure (so it is if `u ∈ L^q` for some `q < ∞`, with the sets `{‖u‖^q ≥ 1/k}`),
`∫_A g = 0` for `A ∈ ℱ₀`, `μ(A) < ∞`, `r ≥ 1`. Then `∫ w‖u‖^r ≤ ∫ w‖u+g‖^r`.
*Proof.* Replace `μ` by its restriction to `U`: the left side does not change, and the right side does not increase. So let `μ` be
σ-finite on `ℱ₀`. For `A ∈ ℱ₀` with `μ(A) < ∞` on which `u` is bounded, `u 1_A = E[(u+g) 1_A | ℱ₀]`, so `‖u‖^r 1_A ≤ E[‖u+g‖^r 1_A | ℱ₀]` if
the right side is integrable (Mathlib: `Integrable.norm_condExp_rpow_le`), and `∫_A ‖u‖^r ≤ ∫_A ‖u+g‖^r`; this is trivial if the right
side is infinite. Such `A` exhaust `Ω`, so it holds for every `A ∈ ℱ₀`. Hence the measure `‖u‖^r μ` is at most `‖u+g‖^r μ` on `ℱ₀`; integrate `w`.

**Doob.** For `1 < p < ∞`, `∫ sup_b ‖∑_{n∈s, n≤b} g_n‖^p ≤ C_p ∫ ‖∑_{n∈s} g_n‖^p`. *Proof.* Put `M_b = ∑_{n ≤ b}`, `M = ∑_{n∈s}`, `M^* = sup`. For `λ > 0`
let `A_b` be the set where `b` is the first index of `s` with `‖M_b‖ > λ`; `A_b ∈ ℱ_b`. Lemma J with `r = 1`, `w = 1_{A_b}`, applied once for each
later index, gives `λ μ(A_b) ≤ ∫_{A_b} ‖M_b‖ ≤ ∫_{A_b} ‖M‖`. Sum over `b`: `λ μ(M^* > λ) ≤ ∫_{M^*>λ} ‖M‖`. Multiply by `pλ^{p-2}`, integrate, and use Hölder:
`∫ (M^*)^p ≤ p/(p-1) ∫ ‖M‖ (M^*)^{p-1} ≤ p/(p-1) ‖M‖_p ‖M^*‖_p^{p-1}`, and `‖M^*‖_p < ∞`, because Lemma J with `w = 1`,
`r = p` gives `∫ ‖M_b‖^p ≤ ∫ ‖M‖^p` (if the last integral is infinite there is nothing to prove). Lemma J is applied to partial
sums of the `g_n ∈ L^p`.

## 2. Smooth spaces

**`ell2smooth`.** Add (Dsmooth) over the coordinates (tex:1064-1070). The same for finite index sets (`PiLp 2`).
A Hilbert space is 1-smooth. Conversely, in a 1-smooth space the parallelogram law holds: apply the inequality to `x+y`, `x-y`. If `X ≠ 0` is
`D`-smooth, `D ≥ 0`, then `D ≥ 1` (take `x = 0`).

**`ℓ^{2m}` is `√(2m-1)`-smooth**, `m ≥ 1`. (i) For `x, y ∈ ℂ`: `(|x+y|^{2m} + |x-y|^{2m})/2 ≤ (|x|² + (2m-1)|y|²)^m`. With `a = |x|²+|y|²`, `t = 2 Re x ȳ`, the left side
is `((a+t)^m + (a-t)^m)/2`, a polynomial in `t²` with coefficients `≥ 0`, and `|t| ≤ 2|x||y|`; so it is at most
`((|x|+|y|)^{2m} + (|x|-|y|)^{2m})/2 = ∑_j C(2m,2j) |x|^{2m-2j} |y|^{2j}`, and `C(2m,2j) ≤ C(m,j)(2m-1)^j`, because
`C(2m,2j)/C(m,j) = (2m-1)(2m-3)⋯(2m-2j+1) / (1·3⋯(2j-1))`.
(ii) For `x, y ∈ ℓ^{2m}`, by the power mean inequality, (i), and Minkowski's inequality in `ℓ^m`,
`(‖x+y‖² + ‖x-y‖²)/2 ≤ ((‖x+y‖^{2m} + ‖x-y‖^{2m})/2)^{1/m} ≤ (∑_i (|x_i|² + (2m-1)|y_i|²)^m)^{1/m} ≤ ‖x‖² + (2m-1)‖y‖²`.

## 3. Theorem A (replaces (bdg))

Let `X` be `D`-smooth, `D ≥ 0`. Then `∫ ‖∑ g_n‖^p ≤ C_p D^p ∫ (∑ ‖g_n‖²)^{p/2}`.

**Case `1 ≤ p ≤ 2`.** Write `r = p/2 ≤ 1`, `g = g_a`, `N² = ‖M‖² + D²S²`, `S'² = S² + ‖g‖²`,
`F_± = (‖M±g‖² + D²S'²)^r`. Since `t ↦ t^r` is concave and `X` is `D`-smooth,
`F_+ + F_- ≤ 2(N² + 2D²‖g‖²)^r ≤ 2N^p + 2[(D²S² + 2D²‖g‖²)^r - (D²S²)^r] ≤ 2N^p + 4D^p[S'^p - S^p]`;
the second step holds because `(v+h)^r - v^r` decreases in `v` and `N² ≥ D²S²`, the third because `t ↦ (v+t)^r - v^r` is concave and vanishes at 0.
Lemma J in the space `X ⊕₂ ℝ`, for `u = (M, DS)` and the difference `(-g, 0)`, gives `∫ N^p ≤ ∫ (‖M-g‖² + D²S²)^r ≤ ∫ F_-`. So
`∫ F_+ + 4D^p ∫ S^p ≤ ∫ N^p + 4D^p ∫ S'^p`. By induction `∫ N^p ≤ 4D^p ∫ S^p`; in particular `∫ ‖∑ g_n‖^p ≤ 4D^p ∫ (∑‖g_n‖²)^{p/2}`.

**Case `p ≥ 2`.** Now `r = p/2 ≥ 1`. (i) *Pointwise:* `(‖x+g‖^p + ‖x-g‖^p)/2 ≤ ‖x‖^p + K_p D²‖g‖²(‖x‖+D‖g‖)^{p-2}`. With `a = ‖x+g‖`, `b = ‖x-g‖`,
`m = (a²+b²)/2 ≤ ‖x‖² + D²‖g‖²`, `δ = (a²-b²)/2`: `|δ| ≤ m` and `|δ| ≤ (a+b)‖g‖ ≤ 2√m ‖g‖`. For `|v| ≤ 1`, `((1+v)^r + (1-v)^r)/2 ≤ 1 + c_r v²`
(for `r ≥ 2` the derivative of the left side is `(r/2)((1+v)^{r-1} - (1-v)^{r-1}) ≤ c v`; for `1 ≤ r ≤ 2` the left side is at most `(1+v²)^{r/2} ≤ 1+v²`). So the left side is at most `m^r + c_r m^{r-1} δ²/m ≤ m^r + 4c_r m^{r-1}‖g‖²`, and
`m^r ≤ ‖x‖^p + r D²‖g‖² (‖x‖²+D²‖g‖²)^{r-1}`. If `g ≠ 0` then `D ≥ 1`, so `‖g‖² ≤ D²‖g‖²`.
(ii) Lemma J: `∫ ‖M‖^p ≤ ∫ ‖M-g‖^p`. Hence `∫ ‖M+g‖^p ≤ ∫ ‖M‖^p + 2K_p D² ∫ ‖g‖²(‖M‖+D‖g‖)^{p-2}`. Sum over the steps; with `M^*` the maximal partial sum and
`S² = ∑‖g_n‖²`: `∫ ‖∑ g_n‖^p ≤ 2K_p D² ∫ S²(M^*+DS)^{p-2}`.
(iii) By Hölder (or Young) and Doob, `A = ‖∑ g_n‖_p` and `B = D‖S‖_p` satisfy `A^p ≤ C B²(A+B)^{p-2}`, so `A ≤ C' B`, since `A < ∞`.

## 4. Theorem B (square function)

Let `H` be 1-smooth, that is, a Hilbert space. Then, for `1 < p < ∞`, `∫ (∑ ‖g_n‖²)^{p/2} ≤ C_p ∫ ‖∑ g_n‖^p`.

**Case `1 < p ≤ 2`.** Two-point inequality (in the library for complex Hilbert spaces, `two_point_norm`; its proof uses the parallelogram law only; or apply it
to complex numbers with the same four norms):
`(‖a+h‖^p + ‖a-h‖^p)/2 ≥ ‖a‖^p + c_p ‖h‖²(‖a‖+‖h‖)^{p-2}`, `c_p = p(p-1)/4`. Take `a = M + g/2`, `h = g/2`: then `a+h = M+g`, `a-h = M`, and Lemma J gives
`∫ ‖a‖^p ≥ ∫ ‖M‖^p`. So `∫ ‖M+g‖^p ≥ ∫ ‖M‖^p + c ∫ ‖g‖²(‖M‖+‖g‖)^{p-2}`. As `‖M‖+‖g‖ ≤ 3M^*` and `p-2 ≤ 0`, summation gives
`∫ S²(M^*)^{p-2} ≤ C ∫ ‖∑ g_n‖^p`. Where `M^* = 0` also `S = 0`. Hölder with exponents `2/p`, `2/(2-p)`:
`∫ S^p = ∫ (S²(M^*)^{p-2})^{p/2} (M^*)^{p(2-p)/2} ≤ (∫ S²(M^*)^{p-2})^{p/2} (∫ (M^*)^p)^{(2-p)/2}`, and Doob.

**Case `p ≥ 2`.** (i) For `w ≥ 0` `ℱ_j`-measurable, `∫ w ∑_{n>j} ‖g_n‖² ≤ 2 ∫ w ‖∑_{n>j} g_n‖²`: with `M' = ∑_{j<n<a} g_n`, the parallelogram law for `M'+g/2` and `g/2`, and
Lemma J with `r = 2`, give `∫ w‖M'+g‖² ≥ ∫ w‖M'‖² + ½ ∫ w‖g‖²`. (ii) With `S_n² = ∑_{m≤n} ‖g_m‖²`, `S_n^p - S_{n-1}^p ≤ (p/2) S_n^{p-2} ‖g_n‖²`. Put `w_j = S_j^{p-2} - S_{j-1}^{p-2} ≥ 0`
(`w_j = S_j^{p-2}` for the first index). Then `S_n^{p-2} = ∑_{j≤n} w_j`, and
`∫ S^p ≤ (p/2) ∑_j ∫ w_j ∑_{n≥j} ‖g_n‖² ≤ (p/2) ∑_j ∫ w_j (‖g_j‖² + 2‖M - M_j‖²) ≤ C ∫ S^{p-2}(M^*)²`. (iii) Hölder and Doob; `∫ S^p < ∞`.

## 5. Several parameters, no product structure (replaces tex:1078-1129)

Let `𝒢_1, …, 𝒢_d` be filtrations on `Ω`. `(G_𝐧)_{𝐧∈ℤ^d}` is a *multi-parameter* MD if for every `j` and fixed other indices it is an MD in `n_j` for
`𝒢_j`. No relation between the filtrations is assumed. Let `I = I_1×…×I_d` be a finite box.

**(A_d)** If `X` is `D`-smooth and the `G_𝐧` are `X`-valued, `∫ ‖∑_{𝐧∈I} G_𝐧‖^p ≤ C^d D^{dp} ∫ (∑_{𝐧∈I} ‖G_𝐧‖²)^{p/2}`. *Proof by induction on `d`, for all `X` at once.*
Theorem A in `n_1` for the differences `∑_{𝐧'} G_{(n_1,𝐧')}` bounds the left side by `C D^p ∫ (∑_{n_1} ‖∑_{𝐧'} G_{(n_1,𝐧')}‖²)^{p/2} = C D^p ∫ ‖∑_{𝐧'} H_{𝐧'}‖^p`, where
`H_{𝐧'} = (G_{(n_1,𝐧')})_{n_1∈I_1}` is a multi-parameter MD in `d-1` indices with values in `ℓ²(I_1; X)`, which is `D`-smooth by `ell2smooth`. Use `(A_{d-1})`.
**(B_d)** If `H` is 1-smooth, `∫ (∑_{𝐧∈I} ‖G_𝐧‖²)^{p/2} ≤ C^d ∫ ‖∑_{𝐧∈I} G_𝐧‖^p`: the same induction in the opposite order, `(B_{d-1})` for `H_{𝐧'}` and then Theorem B in `n_1`.

**T5 for finite boxes.** For scalar `G_𝐧` and `‖c_𝐧‖ ≤ 1`, apply `(A_d)` to `G_𝐧 c_𝐧`, then `‖G_𝐧 c_𝐧‖ ≤ |G_𝐧|`, then `(B_d)`:
`∫ ‖∑_I c_𝐧 G_𝐧‖^p ≤ C D^{dp} ∫ |∑_I G_𝐧|^p`.
**T8 for finite boxes.** Let `m = max(1, ⌈(log N)/2⌉)`; then `2m-1 ≤ 1 + log N` and `N^{1/2m} ≤ e`. Take `X = ℓ^{2m}_N`, `c_𝐧 = e^{-1}(λ_k(𝐧))_{k<N}`, `D = √(2m-1)`;
`max_k |v_k| ≤ ‖v‖_{ℓ^{2m}}`.

## 6. T5 and T8 as printed

For the filtration `ℱ_j` on `ℝ` let `𝒢_j` on `ℝ^d` be generated by `ℱ_j` in the variable `x_j` and all Borel sets in the other variables. Then `g_𝐧 = ∏_j g^{(j)}_{n_j}(x_j)`
is a multi-parameter MD: for `A ∈ 𝒢_{j,n_j-1}`, `μ(A) < ∞`, almost every section of `A` in the variable `x_j` is in `ℱ_{j,n_j-1}` and has finite measure, so Fubini gives `∫_A g_𝐧 = 0`.
*Limits.* Let `f = lim_N ∑_{[-N,N]^d} g_𝐧` in `L^p`. For a finite `s ⊂ ℤ^d` disjoint from `Q_N = [-N,N]^d` and contained in `Q_L`, Section 5 for the family `1_{𝐧∉Q_N} g_𝐧` and the
coefficients `1_s c_𝐧` gives `‖∑_s c_𝐧 g_𝐧‖_p ≤ C D^d ‖∑_{Q_L} g_𝐧 - ∑_{Q_N} g_𝐧‖_p`, which tends to 0 as `N → ∞`. So `∑ c_𝐧 g_𝐧` is unconditionally
Cauchy, and its limit `F` satisfies the bound by passing to the limit along the cubes. For T8 do this for each row, and pass to the limit in the maximum of finitely many rows.

## 7. Upper bound of T4 (tex:1017-1021)

`(ΔH_𝐧 f)_𝐧` is a multi-parameter MD for **every** `f ∈ L^p(ℝ^d)`, for the dyadic filtration in each variable: by `haarBlock_ae_eq_tsum_haarFunction`
it is a locally finite sum of multiples of the functions `h_{𝐧-𝟏,𝐤}`, or by density of finite sums of products. This is the point where T8 as printed does not suffice: it
speaks of product systems (t2), and `ΔH_𝐧 f` is a product only if `f` is one. Section 5 applies. So
`‖max_k |∑_{𝐧∈I} λ_k(𝐧) ΔH_𝐧 f|‖_p ≤ C(1+log N)^{d/2}‖∑_{𝐧∈I} ΔH_𝐧 f‖_p` for boxes `I`; let `I ↑ ℤ^d`, for finitely many rows: the right side tends to `C(1+log N)^{d/2}‖f‖_p`. The bound for `𝒯*_Λ` follows from T1.

## 8. Lower bound of T4 (replaces tex:1147-1195)

Let `r_n`, `n ≥ 1`, be the Rademacher functions on `[0,1)`: `r_n = ±1`, constant on dyadic intervals of length `2^{-n}`, with mean 0 on those of length `2^{-n+1}`; `r_n = 0` off `[0,1)`.
Then `ΔH_n r_l = δ_{nl} r_l`. Let `F = r_1 + … + r_m`. By Theorem A for `X = ℝ`, `D = 1` (Khintchine's inequality), `‖F‖_p ≤ C_p √m`. (The Lean proof takes this bound from the Haar Littlewood–Paley inequality of Phase 3, `lintegral_haar_sum_le`.) Let the `2^m` rows `η` run over
`{0,1}^{\{1,…,m\}}`. At every `x ∈ [0,1)`, `max_η |∑_n η(n) r_n(x)| = max(#{n : r_n(x) = 1}, #{n : r_n(x) = -1}) ≥ m/2`. So
`‖max_η |∑_n η(n) ΔH_n F|‖_p ≥ m/2 ≥ c_p √m ‖F‖_p`, **for every `1 < p < ∞`**, with `N_1 = 2^m` rows: neither the theorem of Nikishin and Ul'yanov nor interpolation is needed.
*`d` variables* (as tex:1173-1195): `f = F(x_1)⋯F(x_d)`, rows `λ_𝐢(𝐧) = η_{i_1}(n_1)⋯η_{i_d}(n_d)`; the maximum factorizes, and the ratio is at least `(c_p √m)^d`. For `N ≥ 2^d` take
`m = ⌊(log₂ N)/d⌋ ≥ 1`; then `2^{md} ≤ N` and `1 + log N ≤ C_d m`. For `2 ≤ N < 2^d`, and for `d = 0`, take one row `≡ 1`: `ℋ*_Λ f = |f|`, and `1 + log N ≤ C_d`.
For `𝒯*_Λ` with the same `Λ`: if `‖𝒯*_Λ f‖_p ≤ A‖f‖_p` for all `f`, then `‖ℋ*_Λ f‖_p ≤ CA‖f‖_p` by T1, so `(1+log N)^{d/2} ≤ C'A`.

## 9. Modules

| Tag | Module | Content |
|---|---|---|
| — | `Frozen/IsSmoothSpace`, `Frozen/IsMartingaleDifference`, `Frozen/ProductSystem`, `Frozen/BoundedArrays` | the four definitions (frozen 2026-12-12; before that in `SmoothDefs`) |
| 6A, 6B | `MartingaleDifference`, `MartingaleMaximal` | Section 1 and closure properties of MDs |
| 6C | `SmoothSpace` | Section 2 |
| 6D | `SmoothMartingale`, `SmoothMartingaleLarge` | Section 3, `p ≤ 2` and `p ≥ 2` |
| 6E | `MartingaleSquareFunction` | Section 4 |
| 6F | `MultiMartingale` | Section 5 |
| 6G, 6H | `ProductFiltration`, `ProductMartingale` | Section 6 |
| 6I, 6J | `HaarMartingale`, `LogUpperBound` | Section 7 |
| 6K | `RademacherExample` | Section 8, for `ℋ*_Λ` |
| — | `LogBound` | T4: Sections 7 and 8 put together, and `𝒯*_Λ` by T1 |
| — | `Internal/SmoothSpaceLpTwo`, `Internal/ProductSystemSmooth`, `Internal/ProductSystemMaximal`, `Internal/LogarithmicBound` | providers of the four frozen theorems |
