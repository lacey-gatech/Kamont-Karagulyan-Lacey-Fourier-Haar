**Verdict: PASS WITH FINDINGS. No step of `BLUEPRINT-PHASE6-2026-12-12.md` is false, every statement in `Stubs7.lean` is true as written, and the interface suffices for the four proposed theorems. No stub must change. The findings are minor: three places where the written proof is too short for the statement, and two simplifications. The gap at tex:1147 (ruling R41) is real.**

Referee REF6, 2026-12-12. Reviewed: the blueprint, the pinned interface `stub/Stubs7.lean`, `SmoothDefs.lean`, the proposal, and the paper
tex:182-262, 1012-1205 (sha256 `b09c996f…`, as pinned). Scratch files are in
`<scratch>/workers/REF6/` (called `REF6/` below).

How each part was checked:

- **Blueprint:** every inequality derived again by hand, with its constants. The pointwise inequalities were also tested numerically.
- **Stubs:** all of them elaborate. Their truth was checked by hand only; none was proved in Lean.
- **Sufficiency of the interface:** in Lean. `REF6/J7.lean` is `Stubs7.lean`, unchanged, followed by proofs of T5, T8, T4, `ell2smooth` and target 6J.

## A. The blueprint, section by section

| Section | Result | Remarks |
|---|---|---|
| 1. Lemma J | PASS | Correct for `r ≥ 1`, infinite measure, `w` unbounded or `∞`, and `∫ w‖u+g‖^r = ∞`. The exhausting sets are `{‖u‖ ≤ n}` intersected with sets of finite measure in `ℱ₀`. |
| 1. Doob | PASS with finding 1 | The weak inequality, the layer-cake step and the constant `(p/(p-1))^p` are right. Stub 6B is more general than the text. |
| 2. `ell2smooth`, Hilbert, `D ≥ 1` | PASS | `D ≥ 1` needs some `y ≠ 0`, as stated. |
| 2. `ℓ^{2m}` | PASS | The formula for `C(2m,2j)/C(m,j)` is right, and each factor is at most `2m-1`. The power mean step and Minkowski's inequality in `ℓ^m` hold for every `m ≥ 1`. |
| 3. `1 ≤ p ≤ 2` | PASS | All concavity steps go in the stated direction. The constant `4D^p` is right, also for `p = 1`, `D = 0` and `X = 0`. Lemma J in `X ⊕₂ ℝ` is used correctly: `(M, DS)` is `ℱ_{a-1}`-measurable and the exponent is `p ≥ 1`. |
| 3. `p ≥ 2` | PASS with finding 2 | `\|δ\| ≤ (a+b)‖g‖ ≤ 2√m‖g‖` is right, and `K_p = r + 4c_r` works. If `m = 0`, both sides are `0`. `D ≥ 1` is used only where `g ≠ 0`. |
| 4. `1 < p ≤ 2` | PASS with finding 3 | `a = M + g/2`, `h = g/2` gives `∫‖M+g‖^p ≥ ∫‖M‖^p + (c_p/2)∫‖g‖²(‖M‖+‖g‖)^{p-2}`. `‖M‖+‖g‖ ≤ 3M^*` is right. Where `M^* = 0`, also `S = 0`, and `0·∞ = 0` gives the correct value. `p = 2` has no Hölder step. |
| 4. `p ≥ 2` | PASS | The weighted orthogonality also holds when `∫ w‖M'‖² = ∞`. Summation by parts gives `∫ S^p ≤ 6p ∫ S^{p-2}(M^*)²`. For `p = 2` the weights are `1, 0, 0, …`, with `0^0 = 1`. |
| 5. `(A_d)`, `(B_d)` | PASS | See below. |
| 5. T5, T8 for boxes | PASS | `2m-1 ≤ 1 + log N` and `N^{1/2m} ≤ e` for every `N ≥ 1`. For `d = 0`, `D^0 = 1`, also for `D = 0`. |
| 6. Sections, limits | PASS | The cut-off family `1_{𝐧∉Q_N} g_𝐧` is again a multi-parameter MD. Checked in Lean, with any finite set in place of `Q_N`. |
| 7. Upper bound of T4 | PASS with finding 4 | The shift is right: `ΔH_n f` is `ℱ_n`-measurable with mean 0 on the intervals of length `2^{-n+1}`. |
| 8. Lower bound of T4 | PASS | See below. |

**Commutation of the filtrations.** It is not needed. Theorems A and B are applied in one index `n_j` at a time, with the other indices fixed, and they use
only that the family is an MD in `n_j` for `𝒢_j`. The family `H_{𝐧'} = (G_{(n_1,𝐧')})_{n_1}` is an MD in each remaining index, because measurability and the
integrals over sets of `𝒢_j` can be checked in each coordinate of `ℓ²(I_1; X)`. No conditional expectation is applied to another.

**Nikishin-Ul'yanov and interpolation.** They are not needed. `ΔH_n r_l = δ_{nl} r_l` holds for every `n ∈ ℤ`; for `n ≤ 0` because `r_l` has integral 0. The larger of the two
counts is at least `m/2` at every point of `[0,1)`. Theorem A with `X = ℝ`, `D = 1` gives `‖F‖_p ≤ C_p √m` for every `1 < p < ∞`. For `N ≥ 2^d`, `log₂ N < d(m+1) ≤ 2dm`, so
`1 + log N ≤ (1 + 2d log 2)m`. The cases `2 ≤ N < 2^d` and `d = 0` are right with one row `≡ 1`.

**Numerical tests** (`REF6/num.py`, `num2.py`, `mart.py`, `noncomm.py`). No violation was found.

- Binomial inequality: exact, for `m ≤ 120`.
- Smoothness of `ℓ^{2m}`, the pointwise steps of Section 3 and the two-point inequality: random samples. One ratio of `1.0003` in double precision was rounding; with 40 digits the maximum is below `1`.
- Theorem A for `p ≤ 2`, the weighted inequalities of Section 4, and Doob: random martingales on trees with unequal weights.
- Section 8: exact ratios for `p = 1.1, 2, 6` and `m ≤ 80` stay bounded below after division by `(1 + log 2^m)^{1/2}`.
- Non-commuting filtrations: the random search produced only one example with two nonzero terms. This is not evidence; the claim rests on the proof.

## B. The stubs

TRUE means true as stated, including measurability hypotheses, `ENNReal` conventions, order of quantifiers, empty index sets and `d = 0`.

| Worker | Stubs | Result | Remarks |
|---|---|---|---|
| 6A | `lintegral_mul_enorm_rpow_le_add` | TRUE | `w` is measurable for `μ.trim hm`. A null set of the trimmed measure is a null set of `μ`, so `w` may be replaced by a measurable function on both sides. |
| 6A | 5 closure properties, `IsMultiMartingaleDifference` | TRUE | Without completeness the Bochner integral is `0`, so `finset_sum` needs no `CompleteSpace`. |
| 6B | `exists_lintegral_iSup_partialSum_le` | TRUE | It has no hypothesis `g_n ∈ L^p`; see finding 1. |
| 6C | 7 theorems | TRUE | `2 * m - 1` is a real number in the statement, not a truncated one. |
| 6D, 6D2 | 2 theorems | TRUE | `p = 2` is covered by both. `D = 0` forces `X = 0`, and both sides are `0`. |
| 6E | 2 theorems | TRUE | See finding 3 for the library lemma. |
| 6F | 2 theorems | TRUE | `C` is chosen before `Ω`, `X`, `D`, the filtrations, `I` and `N`. The exponents `d * p` and `d * p / 2` are real. |
| 6G | `coordFiltration`, 3 theorems | TRUE | `p = ∞` is allowed and true. `memLp_productSystem` for `d = 0` is the constant `1` on one point. |
| 6I | `dyadicFiltration`, 2 theorems | TRUE | `⌊2^i x⌋ = ⌊⌊2^j x⌋ / 2^{j-i}⌋` for `i ≤ j` gives monotonicity; the members are the intervals of `dyadicInterval n`. |
| 6J, 6K | 2 theorems | TRUE | `maximalSum` is a.e. measurable, so the value `⊤` of `eLpNorm` for non-measurable functions does not occur in 6K. |

**Sufficiency.** `REF6/J7.lean` compiles. Its `sorry`s are the stubs and nothing else. It proves:

- `exists_productSystem_smooth_le`, `exists_productSystem_maximal_le`, `maximalSum_boundedArrays_equiv_log`, with statements textually equal to the Lean block of the proposal (compared by script);
- `isSmoothSpace_lp_two`, as the term `fun _ h => h.lp_two`;
- target 6J, from 6F, 6G, 6I and the frozen `hasSum_haarBlock`.

T4 uses 6J, 6K and the frozen Theorem T1. Its proof is the one in `workers/6Z/T4.lean`, which I compiled. The file can serve as a first version of `ProductMartingale` and `LogUpperBound`.

## Findings

No critical or major finding.

1. **Minor, Section 1, Doob.** The text assumes `g_n ∈ L^p` and uses `‖M^*‖_p < ∞`. Stub 6B has no such hypothesis. It is still true.
   *Addition:* if the right side is infinite, take `C ≥ 1`. Otherwise Lemma J with `w = 1` and `r = p`, applied once for each later index, gives `∫‖M_b‖^p ≤ ∫‖M‖^p < ∞` for every `b`, so `M^* ∈ L^p`.
2. **Minor, Section 3, constant `c_r`.** For `1 < r < 2` the bound `(1+v)^{r-1} - (1-v)^{r-1} ≤ cv` is true, but not by a Lipschitz estimate: the derivative of `t^{r-1}` is unbounded at `0`.
   *Simpler, without derivatives:* for `1 ≤ r ≤ 2`, concavity of `t^{r/2}` gives `((1+v)^r + (1-v)^r)/2 ≤ (1+v²)^{r/2} ≤ 1 + v²`, so `c_r = 1`. For `r ≥ 2` the text is right, with `c_r = r(r-1)2^{r-2}/2`.
3. **Minor, Section 4, two-point inequality.** `two_point_norm` is stated for `InnerProductSpace ℂ H`, while the stub gives only `NormedSpace ℝ H` and `IsSmoothSpace 1 H`. The proof does use only the parallelogram law, but its
   lemmas `two_point_real`, `concave_pair` and `sq_rpow_half` are `private`.
   *Repair without copying them:* for `a, h ≠ 0` there is `z ∈ ℂ` with `|z| = ‖h‖` and `|‖a‖ + z| = ‖a+h‖`, because `|‖a‖-‖h‖| ≤ ‖a+h‖ ≤ ‖a‖+‖h‖`. By the parallelogram law `|‖a‖ - z| = ‖a-h‖`. Apply `two_point_norm` in `ℂ`.
4. **Remark, Section 7.** The uniform bound for `∑_{𝐧∈I} ΔH_𝐧 f` is not needed. Take cubes and let both sides converge: `‖∑_{Q_L} ΔH_𝐧 f‖_p → ‖f‖_p`. The constant is then that of 6F. This is the proof in `J7.lean`.
5. **Remark, ruling R36.** The σ-finiteness of the filtration is a real restriction if one reads the paper literally; see source remark 5.

## Third question: the gap at tex:1147

The gap is real for `d ≥ 2`. Theorem T8 is stated for the product systems (t2). If `(ΔH_𝐧 f)_𝐧` is such a system, then `f` is an `L^p` limit of products `f_1(x_1)⋯f_d(x_d)`, hence itself a product. So T8 as
printed gives (t4) only for such `f`. A bound on products does not extend to `L^p(ℝ^d)` by linearity and density: the trace on `ℓ² ⊗ ℓ²` has modulus at most `1` on products of unit vectors, and it is `√n` on `n^{-1/2} I_n`. For `d = 1` there is no gap.

The proof of T5 closes it. It uses only that, for fixed other variables, the sum is a martingale in `x_j`, and this holds for `ΔH_𝐧 f` with every `f ∈ L^p(ℝ^d)`. *Repair in the paper:* state T5 and T8 for every family
`(g_𝐧)` that is a martingale difference sequence in each `n_j` separately, or add a sentence to this effect at tex:1147. Ruling R41 describes this correctly.

## Source remarks

None of these affects the truth of T4, T5 or T8. All are by hand. They are not yet in `SOURCE-FINDINGS.md`.

1. **tex:1147.** The gap described above.
2. **tex:1122-1127**, last display of the proof of T5. The last line lacks the factor `D^d`. The `=` before `D^d‖(∑|g_𝐧|²)^{1/2}‖` should be `≤`, as the text after the display says; there `g_𝐧²` should be `|g_𝐧|²` if complex values are allowed.
3. **tex:1137.** T5 is applied to vectors with `‖λ̄_𝐧‖ ≤ e`, but it assumes norm at most `1`. Apply it to `e^{-1}λ̄_𝐧`.
4. **tex:1145.** `q - 1 < 1 + log N` is an equality for `N = 1`, which T8 allows; write `≤`. Otherwise the choice `q = max{2, log N}` is right: `N^{1/q} ≤ e` because `q ≥ log N`.
5. **tex:1108.** "The filtration generated by `{g^{(j)}_n}`" is in general not σ-finite on `ℝ`: before the first nonzero `g_n` it is trivial, and then the conditional expectation is not defined. One Haar function is an example. A filtration should be part of the hypothesis.
6. **tex:1023-1033, 1072-1077.** The sense of the infinite sums is not stated. The proof of T5 needs finite sums first, so that `G` takes values in `W` and the norms are finite, and then a limit.
7. **tex:1147**, lower bound for `p = 2`. As I remember it, the inequality of Nikishin and Ul'yanov concerns rearranged series of single Haar functions, while the rows `η_i(n)` of (onefactor) must be constant on each block. I could not consult the two references. If so, a step is missing. It can be supplied: replace `h_I` by
   `r_{m(I)} 1_{E_I}`, with `m(I)` increasing along the tree and `E_I` defined by the earlier signs; this keeps the joint distribution and puts each function in its own block. The Rademacher example of Section 8 avoids the question.
8. **tex:1153-1169.** The interpolation argument is correct, but not needed: the Rademacher example gives (onefactor) for every `1 < p < ∞` directly.
9. **tex:1148.** For `N = 2^d` the bound `log N_1 > (1/d)log N - log 2` gives only `log N_1 > 0`. The conclusion `log N_1 ≳ 1 + log N` also needs `N_1 ≥ 2`, which is stated before. The other steps of the lower bound, including the factorization, are right.
10. **tex:1199-1203**, Remark `dsharp`. For `d = 2` the common value in (t4) is comparable to `log N`, so it does not exceed the Menshov-Rademacher bound. "For `d ≥ 2`" should be "for `d ≥ 3`".
11. **tex:248-255.** That the maxima in (t3) are attained is not proved. For `ℋ*_Λ` it is true: take almost extremal pairs `(Λ^i, f_i)` with `f_i` a finite sum of blocks, move them by dilations to disjoint sets of indices, and combine the `Λ^i` into one array. Ruling R40 does not claim it.
12. **Misprints.** tex:1036: `ℓ^p_N` should be `ℓ^q_N`, twice. tex:1064-1069: `Z` should be `X`. tex:1135: `\bar\lambda_n` should be `\bar\lambda_\n`.

## Not checked

- No stub was proved in Lean. I did not review the workers' files, apart from compiling `6Z/T4.lean`.
- The cited results themselves: (bdg) with a constant linear in `D`, the smoothness of `ℓ^q` for all `q ≥ 2`, the theorem of Nikishin and Ul'yanov, and the attributions. The blueprint uses none of them.
- Whether the definitions of the proposal are the right ones to freeze. I found no discrepancy with the paper, but this was not a statement audit.
- The paper after tex:1205.
