PASS WITH FINDINGS

# Independent statement audit, Phase 6 proposal (2026-12-12)

- Object: `docs/PROPOSAL-PHASE6-2026-12-12.md`, sha256 `dc6c6264c52b0c8025e9bf86fe266c7bb529c996c004be0fe25c920892259054`; its one Lean block has
  sha256 `5c939b5ce86363b18487b0c5aaa4e7a237fadf4e02ba6ae62777d400e82dd7b2`, the value stated in the proposal. `phase6/Block.lean` is this block with
  ` := by sorry` added to the four theorems, and the four definitions in `SmoothDefs.lean` have the same bytes (script).
- Source: `Fourier_Haar_Multiplers.tex`, sha256 `b09c996f…a0b1f2`, matches the pin. Read: tex:131-262, 1008-1290, 1309-1366. Every `tex:` pin of the
  proposal was compared with the numbered source.
- Also read: AGENTS.md, the Phase 6 blueprint, the Phase 5 audit, SOURCE.md, SOURCE-FINDINGS.md, the frozen files that T4 uses, and Mathlib's
  `Filtration`, `SigmaFiniteFiltration`, `eLpNorm`.
- Method: the block elaborates with only the four `sorry` warnings, with the imports `FourierHaarMultipliers`,
  `Mathlib.Probability.Process.Filtration`, `Mathlib.Analysis.Normed.Lp.lpSpace`. Casts, instances and binders were read off `#check` and `#print`.
- "Lean" below means: proved in scratch files in `…/scratchpad/workers/AUD6/` (`Chk1`-`Chk4`), axioms `propext, Classical.choice, Quot.sound` only.
  "Lean, from item n" means: proved from item n taken with its `sorry`. These files are evidence for this audit, not repository results. "Hand" means
  an argument.

**Result.** No type or body is false, vacuous or ill-typed, and no theorem has a hypothesis that is neither in the paper nor in a ruling. T4 in the
form of R40 is (t3). R41 is right for `d ≥ 2`, and the paper's proof does cover the general case. Nothing is blocking. Two things are for the author
to decide: the σ-finiteness in R36, which is not needed and excludes the filtration that the paper itself uses (F1), and whether T4 should say that
the extremal array has entries 0 and 1 (F5). To fix before the freeze: the state of the proofs (F2), four docstrings (F3), four rulings (F4).

## Items

**1. `IsSmoothSpace`: PASS.** (Dsmooth), letter by letter. `D` is any real number and `X` any normed group; completeness is asked for in T5, where the
limit has to exist. Lean: if `D² < 1` then `X = 0`, so `D = 0` in T5 makes `X` trivial and nothing else; a real or complex scalar field is 1-smooth.

**2. `IsMartingaleDifference`: PASS; F1, F3.**
- Lean: the measurability is with respect to `ℱ n` and the sets are those of `ℱ (n-1)`. `AEStronglyMeasurable[ℱ n]` means: equal almost everywhere to
  an `ℱ n`-measurable function.
- For `g_n ∈ L^p` the clause `IntegrableOn` is automatic. If `μ` is σ-finite on `ℱ_{n-1}`, the condition is `E[g_n | ℱ_{n-1}] = 0`.
- R36 is right not to use Mathlib's `condExp`: it is `0` for a function that is not integrable.
- Not vacuous. Lean: a filtration that is σ-finite, and a sequence with one non-zero member, the Haar function, that satisfies the definition; the
  cube sums of its product system are `h(x_1)⋯h(x_d)` for `N ≥ 1`, for every `d`.

**3. `productSystem`: PASS.** It is (t2), with all `d` factors; for `d = 0` it is the constant 1.

**4. `boundedArrays`: PASS; F4.** Rows `0,…,N-1`, entries complex, `|λ| ≤ 1`, rows `k ≥ N` equal to 0. These rows contribute 0 to the supremum.

**5. `isSmoothSpace_lp_two`: PASS.** Proved in this audit (Lean, a few lines). Any index set, no completeness, any real `D`: more than the paper
states.

**6. `exists_productSystem_smooth_le` (T5): PASS; F1, F3, F4.**
- *Quantifiers.* `d`, `p`, then `C`, then everything else. So `C` depends on `d` and `p` only, and `D^d` is explicit. (Formally `C` may also depend on
  the universes of `𝕜` and `X`. This is harmless.)
- *Does the limit over cubes give unconditional convergence with coefficients?* Yes (hand). For a finite `s` that is disjoint from `Q_N` and contained
  in `Q_L`, the finite form for the family `1_{𝐧∉Q_N} g_𝐧` gives `‖∑_s λ_𝐧 g_𝐧‖ ≤ C D^d ‖∑_{Q_L} g_𝐧 - ∑_{Q_N} g_𝐧‖`. This family is no longer a
  product system, so T5 for products would not be enough here, but it is a martingale difference sequence in each index, and that is all the proof
  uses. The bound for `F` follows along the cubes.
- *Nothing is lost in R37.* Lean, from item 6: with `X = 𝕜`, `D = 1`, `λ ≡ 1` it says that convergence along the cubes implies unconditional
  convergence to the same `f`. Convergence over rectangles and unconditional convergence both imply convergence along the cubes. So the weakest of
  these readings is the hypothesis, and the strongest one is the conclusion.
- *Degenerate cases.* `d = 0`: proved with `C = 1`, for every `D` (Lean; `D^0 = 1`). `D = 0`, `d ≥ 1`: `X = 0` and `F = 0`. One factor sequence equal
  to 0: `f = 0`, `F = 0`. A constant filtration, for example all Borel sets: every `g_n = 0`. Very coarse or not generating filtrations: no change.
- *Junk values.* In this Mathlib `eLpNorm` of a function that is not a.e.-strongly measurable is `∞`. So the hypothesis cannot hold, nor the
  conclusion be satisfied, by a non-measurable function. `C`, `D^d` and `‖f‖_p` are finite, so no product `0·∞` occurs.
- *`g^{(j)}_n ∈ L^p(ℝ)`* is not in the paper (R36). It costs nothing: the cube sums are products `∏_j M^{(j)}_N(x_j)`, so if they are in `L^p` and no
  factor vanishes, every `M^{(j)}_N` is in `L^p`, and so is every `g^{(j)}_n` with `|n| ≤ N` (hand). `MemLp f` also follows from the other hypotheses.
- *The range `1 < p < ∞`* is not in the text of T5 and T8: F4. It is necessary (`X = ℝ`, `d = 1`, `p = 1` is false).

**7. `exists_productSystem_maximal_le` (T8): PASS; F1, F3.** `F k` is the sum of row `k`. It is determined up to a null set, and there are countably
many rows, so the choice does not matter; `⨆ k` is the maximum over `k < N` almost everywhere. `N = 1`: `log 1 = 0`, the factor is 1. `d = 0`: `f =
1`, both sides are trivial. It is T8 as printed, for product systems.

**8. `maximalSum_boundedArrays_equiv_log` (T4): PASS; F3, F4, F5.**
- *It is (t3).* Let `‖M‖` be the least `A ∈ [0,∞]` with `‖M f‖_p ≤ A‖f‖_p`. Lean, from item 8: there is `C ≠ 0`, depending on `d` and `p` only, with
  `C^{-1} L ≤ sup_Λ ‖ℋ*_Λ‖ ≤ C L` and `C^{-1} L ≤ sup_Λ ‖𝒯*_Λ‖ ≤ C L`, where `L = (1+log N)^{d/2}`. So both parts of (t3) hold, with the constant `C²`
  between the two suprema. One `Λ` for both operators is more than the paper states.
- *Not vacuous.* The operators `T` exist and are unique by `exists_unique_blockMultiplier`. The last clause for `A = ∞` forces `C ≠ 0`, so it is not
  satisfied by a degenerate constant (Lean).
- *No junk value.* The `tsum` in `maximalSum` would be 0 for a divergent family. All these families are summable for `|λ| ≤ 1`, by the sealed T1. Item
  8 does not repeat this: F4.
- *True.* Upper bound: blueprint, Sections 5 and 7 (hand: I checked the induction, the constants `2m-1 ≤ 1+log N` and `N^{1/2m} ≤ e`, and the passage
  to the limit). Lower bound: blueprint, Section 8 (hand); it is correct for every `1 < p < ∞`, for `d = 0` and for `2 ≤ N < 2^d`.

Binders of items 5-8: typing (`d`, `p`, `𝕜`, `X`, `ι`, the instances, `Fact (1 ≤ p)`); source (`D`-smooth, martingale difference, product system, `‖λ‖
≤ 1`, `N ≥ 2`, `1 < p < ∞` in T4); ruled (`SigmaFiniteFiltration`, `MemLp (g j n)`: R36; `f` and the limit: R37; `𝕜`, `D ≥ 0`: R38; `N ≥ 1`: R39; `A`,
`T`: R19, R24, R40). In excess: none, but one ruled hypothesis is superfluous (F1), and the range of `p` in T5 and T8 needs a ruling (F4).

## R41 and the paper's proof

- *The claim is right for `d ≥ 2`.* tex:1017-1021 reduces T4 to (t4) for every `f`, and tex:1021 and 1147 take it from T8. T8 is about (t2), products
  of functions of one variable each. With `h` the Haar function, let `f(x_1,x_2) = h(x_1)h(x_2) + h(x_1-1)h(x_2-1)`. Then `ΔH_{(1,1)} f = f`, which is
  1 on `[0,½)²` and on `[1,3/2)²` and 0 on `[0,½)×[1,3/2)`, so it is not a product `a(x_1)b(x_2)`. T8 gives (t4) for `f = f_1⊗⋯⊗f_d` only, and for a
  sublinear operator a bound on such `f` does not imply one on `L^p(ℝ^d)`. For `d = 1` every family is a "product", and T8 does give (t4): F4.
- *The paper's proof covers the general case.* It uses the product only at tex:1107-1108, to see that for fixed other variables the `n_j`-th term is a
  martingale difference in `x_j`. For `ΔH_𝐧 f`, `f ∈ L^p(ℝ^d)`, this is true for another reason: `ΔH_𝐧 f` is constant in `x_j` on the dyadic intervals
  of length `2^{-n_j}` and has mean 0 on those of length `2^{-n_j+1}`. The rest (Lemma `ell2smooth`, (bdg) in `x_j`, integration in the other
  variables, the `d`-parameter Littlewood-Paley inequality at tex:1128) does not use the product. tex:1130-1145 uses T5 only. So one sentence repairs
  the paper: state T5 and T8 for families that are, for each `j`, a martingale difference sequence in `n_j` as functions of `x_j`.
- Item 8 is stated for every `f ∈ L^p(ℝ^d)`, so the gap does not touch the batch.

## Rulings

| Ruling | Judgement |
|---|---|
| R36 | The definition is right. "The paper fixes no filtration" is not: tex:1108 names one. σ-finiteness can be dropped: F1. |
| R37 | Correct, and nothing is lost (item 6). |
| R38 | Correct. Add the range of `p`: F4. |
| R39 | Restricting to finite `N` is honest, since `N = ∞` follows; but the reason given covers only the right side. The periodic arrays are not mentioned: F4. |
| R40 | Correct. Add why there is no convergence clause: F4. "Attained is not claimed" is honest; the maximum is attained, see F7. |
| R41 | Correct for `d ≥ 2`: F4. The sentence about the paper's proof is right. |
| R42 | Correct (`d = 0`: Lean for item 6, hand for items 7 and 8). Its last sentence needs F2. |

## Findings

**F1 (should decide, coverage). σ-finiteness in R36, T5 and T8.**
- *It excludes the paper's own filtration.* tex:1108 takes "the filtration generated by `{g^{(j)}_n}`". If all `g_m`, `m ≤ n`, vanish outside a set of
  finite measure, then the set where they are all 0 has infinite measure and is an atom of `ℱ_n`, so Lebesgue measure is not σ-finite on `ℱ_n`. This
  is so for every `n` already for the Rademacher functions on `[0,1)`.
- *Passing to a larger filtration does not always help* (hand). Let `E_i`, `i ≥ 1`, be disjoint intervals in `[1,∞)` with `|E_i| = 2^i`. Let `g_2 = 1`
  on `[0,1)`, `-4^{-i}` on `E_i`, 0 elsewhere; `g_{2+k} = r_k` (Rademacher on `[0,1)`), `k ≥ 1`; `g_n = 0` for `n ≤ 1`. All are in `L^1 ∩ L^∞`, `∫ g_2 =
  0`, and this is a martingale difference sequence for its own filtration in every sense of the word. Suppose that it is one for a filtration `𝒢` on
  which Lebesgue measure is σ-finite. A set `A ∈ 𝒢_1` of finite measure is in `𝒢_2`, so `1_A` is orthogonal to all Walsh functions on `[0,1)` except
  the constant; hence, up to null sets, `A ⊇ [0,1)` or `A ∩ [0,1) = ∅`. Some such `A` contains `[0,1)`, and `∫_A g_2 = 0` gives `∑ 4^{-i}|A ∩ E_i| = 1 =
  ∑ 4^{-i} 2^i`. So `A` contains all `E_i`, and `|A| = ∞`, a contradiction.
- *The hypothesis is not needed.* In the proof it is used only for Lemma J of the blueprint. That lemma holds without it when `u ∈ L^p`: the sets
  `{‖u‖ > ε}` are in `ℱ₀` and have finite measure, they exhaust `{u ≠ 0}`, and elsewhere the left side is 0. Lean, for indicator weights and `u, g ∈
  L^r`: `Chk3.lean`. Every use of Lemma J has `u ∈ L^p` (hand: Doob, Sections 3 and 4, and the filtrations of Section 6). The definition stays as it
  is: it asks for sets of finite measure only.

*Recommended:* delete the line `(∀ j, SigmaFiniteFiltration volume (ℱ j)) →` in items 6 and 7 (the block then still elaborates), and replace R36 by:
"**R36 — martingale differences.** The statement at tex:1023 fixes no filtration and no measurability; the proof of T5 uses the filtration generated
by the sequence (tex:1108). Here, for each `j`, `(g^{(j)}_n)_{n∈ℤ}` is a sequence of functions in `L^p(ℝ)` and `ℱ_j` any filtration of the Borel sets
of `ℝ`, indexed by `ℤ`. "Difference sequence" means: `g_n` is `ℱ_n`-measurable up to a null set, and `∫_A g_n = 0` for every `A ∈ ℱ_{n-1}` of finite
measure. If Lebesgue measure is σ-finite on `ℱ_{n-1}`, this is `E[g_n | ℱ_{n-1}] = 0` in the form that makes sense for functions of `L^p(ℝ)`, which
need not be integrable. σ-finiteness is not assumed: it fails for the generated filtration if, for example, the functions vanish off `[0,1)`. On the
part of `ℝ` where it fails for `ℱ_{n-1}`, all `g_m` with `m < n` are 0, and nothing is asked of `g_n`. Mathlib's conditional expectation is not used,
because it is `0` by convention for a function that is not integrable, and the condition would then say nothing."

*If the hypothesis is kept,* the statements are correct, and R36 has to say what is excluded. Replace its first sentence by "The statement at tex:1023
fixes no filtration and no measurability.", replace "`ℱ_n`-measurable" by "`ℱ_n`-measurable up to a null set", and add at the end: "The proof of T5 in
the paper uses the filtration generated by the sequence (tex:1108). Lebesgue measure is in general not σ-finite on it, for example if the functions
vanish off `[0,1)`. One then has to take a larger filtration, and there are sequences for which no σ-finite one exists (AUDIT-PHASE6-2026-12-12.md,
F1). T5 and T8 hold for them too, but this is not stated."

**F2 (should fix, status).** The proposal does not say whether items 5-8 are proved; "items 5-8 frozen theorems" and the last sentence of R42 read as
if they were. When this audit ended the proofs were in progress. Add after the first paragraph, and correct on the day of approval: "The proofs of
items 5-8 are in progress. An item is frozen as a theorem only if it is proved by then with the exact wording below, without `sorry`; otherwise it is
a quarantined `DRAFT_SORRY` anchor (AGENTS.md, "Drafts")." In R42 replace "is proved in the library" by "is to be proved in the library".

**F3 (should fix, docstrings; frozen bytes).** Four docstring lines are longer than 100 characters (T5: 101, 101; T4: 102, 104); no line in `Frozen/`
is. Item 2 says "`ℱ_n`-measurable" without "up to a null set". Item 8 speaks of "the largest norm", while R40 does not claim that there is one. Item 7
does not say what `f` and `F` are. Replace the docstrings of items 2, 6, 7, 8 by, in this order (item 2 also in `SmoothDefs.lean`):

```lean
/-- `(g_n)_{n ∈ ℤ}` is a martingale difference sequence for the filtration `ℱ` (tex:1023): `g_n` is
`ℱ_n`-measurable up to a null set, and integrable with integral `0` over every set of `ℱ_{n-1}` of
finite measure. -/

/-- Theorem T5 (tex:1072-1077): `‖∑ λ_𝐧 g_𝐧‖_{L^p(ℝ^d, X)} ≲ D^d ‖∑ g_𝐧‖_{L^p(ℝ^d)}` for a
`D`-smooth Banach space `X`, a product martingale difference system `(g_𝐧)` and `λ_𝐧 ∈ X`,
`‖λ_𝐧‖ ≤ 1`. The sum `f = ∑ g_𝐧` is the limit in `L^p` of the sums over the cubes `[-N,N]^d`; the
sum `F = ∑ λ_𝐧 g_𝐧` then converges unconditionally in `L^p`. The constant `C` depends on `d` and
`p` only. -/

/-- Theorem T8 (tex:1028-1033): `‖max_{k≤N} |∑ λ_k(𝐧) g_𝐧|‖_p ≲ (1 + log N)^{d/2} ‖∑ g_𝐧‖_p` for a
product martingale difference system and `Λ ∈ 𝕃_N^d`. Here `f = ∑ g_𝐧` and `F k = ∑ λ_k(𝐧) g_𝐧`,
understood as in `exists_productSystem_smooth_le`. The constant `C` depends on `d` and `p` only. -/

/-- Theorem T4 (tex:248-255): for `N ≥ 2` the suprema over `Λ ∈ 𝕃_N^d` of the norms of `ℋ*_Λ` and
of `𝒯*_Λ` on `L^p(ℝ^d)` are both comparable to `(1 + log N)^{d/2}`, with a constant `C` that
depends on `d` and `p` only. The first two clauses are the upper bounds for every `Λ`; the last one
gives one `Λ`, with entries `0` and `1`, for which both norms are that large. All sums converge, by
`maximalSum_blockMultiplier_equiv_haar`. -/
```
If F5 is not adopted, delete ", with entries `0` and `1`," in the last one. The block with F1, F3 and F5 applied elaborates with only the four `sorry`
warnings, and no line is longer than 100 characters.

**F4 (should fix, ruling texts).**
- *R38.* T5 and T8 are printed without a range for `p`. Add: "`1 < p < ∞`, as in T4; the text of T5 and T8 does not give the range, and for `p = 1`
  and `p = ∞` both are false for `d ≥ 1`."
- *R39.* For `N = ∞` the left side of T4 has to be infinite too. It is: Lean, from item 8, for `d ≥ 1` there is one array with infinitely many rows
  for which neither operator is bounded. Replace the third sentence of R39 by: "For `N = ∞`, which the paper admits in the definition of `𝕃_N^d`, and
  `d ≥ 1`, the right sides of T4 and T8 are infinite. T8 then says nothing. T4 says that both suprema are infinite, and this follows from the case of
  finite `N`: put the rows of the extremal arrays for all `N` into one array." Add at the end: "The index `𝐧` runs over `ℤ^d`. The arrays over `ℕ_0^d`
  of the periodic case (tex:246-247) and the periodic version of T4, which the paper mentions (tex:1021) but does not state, are not part of the
  batch."
- *R40.* Add: "The sums in `ℋ*_Λ` and `𝒯*_Λ` converge unconditionally in `L^p` for every `Λ ∈ 𝕃_N^d`, by the sealed T1 (R18); T4 does not repeat
  this."
- *R41.* Replace "but for a general `f ∈ L^p(ℝ^d)` the functions" by "but for `d ≥ 2` and a general `f ∈ L^p(ℝ^d)` the functions", and "that is a
  martingale difference sequence in each index `n_j` separately" by "that is, for each `j`, a martingale difference sequence in the index `n_j` as a
  function of `x_j`, for a filtration that does not depend on the other indices".

**F5 (recommended, author's decision). The entries of the extremal array.** The last clause of T4 gives some `Λ` with complex entries. The paper does
not say whether the `λ_k(𝐧)` are real or complex, and its abstract claims the sharp bound for "`N` dyadic block multipliers" (tex:138-139), which
there are projections onto unions `G_k` of dyadic rectangles, that is `λ_k(𝐧) ∈ {0,1}` (tex:132-134, 233-234). The extremal arrays of the paper
(tex:1148-1149, 1173) and of the blueprint have entries 0 and 1. (Hand: the case of 0 and 1 also follows from item 8 with another constant, since a
complex array is a combination of four arrays with entries in `[0,1]`, these are averages of arrays with entries 0 and 1, and T1 passes from `ℋ*_Λ` to
`𝒯*_Λ`.) Replace in item 8 the line `∃ Λ ∈ boundedArrays N d, ∀ A : ℝ≥0∞,` by
```lean
        ∃ Λ ∈ boundedArrays N d, (∀ k n, Λ k n = 0 ∨ Λ k n = 1) ∧ ∀ A : ℝ≥0∞,
```
and add to R40: "The array can be taken with entries 0 and 1, so the lower bound also holds for the projections of the abstract (tex:131-140)."

**F6 (note, pins).** All pins of the table, the docstrings and the rulings are right. Two wordings: T4 is stated in Section 1 and proved in Section 6,
so "Scope: Section 6, that is Theorem T4" should be "Scope: Section 6 and Theorem T4, which is proved there"; in the blueprint, the pin in the title
of Section 7 should be tex:1017-1021 instead of tex:1015-1018.

**F7 (note, for SOURCE-FINDINGS.md; no change of the batch).**
- tex:1021, 1147: T8 as stated gives (t4) only for `f = f_1⊗⋯⊗f_d` if `d ≥ 2`; see "R41 and the paper's proof" for the repair.
- tex:1108: the generated filtration is in general not σ-finite for Lebesgue measure, so "martingale" needs a definition there; see F1.
- tex:1126: the last line of the display lost the factor `D^d`.
- tex:1147-1172: `F = r_1+⋯+r_m`, with the `2^m` rows of entries in `{0,1}` on `{1,…,m}`, proves (onefactor) for every `1 < p < ∞`, without
  Nikishin-Ul'yanov and without interpolation (blueprint, Section 8; hand).
- tex:251-252: that the maxima are attained is not proved in the paper. It is true for `d ≥ 1` (hand): take nearly extremal `Λ^{(i)}` and test
  functions that are finite sums of blocks, cut `Λ^{(i)}` to the box used, move the boxes apart by dyadic dilations, and add the arrays.
- Misprints: tex:1036 `ℓ^p_N` (twice) for `ℓ^q_N`; tex:1064-1068 `Z` for `X`; tex:1145 `<` should be `≤` if `N = 1` is allowed; tex:1199, 1201 "(t4)"
  for (t3), the two-sided statement.

## Not checked

Items 6-8 are not proved in this audit, except item 6 for `d = 0`; their truth rests on the blueprint, whose Sections 1-8 I checked by hand only. The
removal of σ-finiteness (F1) is checked in Lean for the Jensen step with indicator weights; the rest is by hand. The example in F1, the truth of the
clause in F5 and the attained maximum in F7 are by hand. The library modules of Phase 6 other than `SmoothDefs.lean`, which were being written during
this audit, were not read. The results cited by the paper (Ball-Carlen-Lieb, Zorin-Kranich, Nikishin-Ul'yanov) were not compared with their sources.

## Recheck

**Verdict: PASS WITH FINDINGS.** The Lean block is right as it stands and needs no change. The four theorems are proved under F1 and F5. The findings G1-G5
concern text only; G1 and G2 should be settled before the author reads the batch.

Proposal read: sha256 `4e1fcff6bbb2b12b3216d913a37856dbb3afa50774caa52c6d7ba6f8402a2729`; Lean block
`707cd608120a310917d27ce317480e404e407ec58acc6f9471ee96146a1cf6b5`, as stated there. Source unchanged (`b09c996f…`). Scratch files: `AUD6/` as above.

### 1. Comparison with the audited text

- *Lean block* (script): the audited block with the replacements of F1, F3 and F5, and no other difference.
- *R36-R42* (script, word by word): the audited text with my additions and replacements, and no other difference. In R42 the words "is proved in
  the library" were kept; I had asked for "is to be proved". They are true now.
- *New text:* the head paragraph and the status paragraph after the table; see G3. F2-F6 are applied, F7 only in part; see G1 and G4.

### 2. The proofs

- `Chk5.lean`, generated by script from the proposal: the four definitions, copied into another namespace, equal those of `SmoothDefs.lean` by `rfl`
  (their texts also agree, apart from `@[expose]`). The four statements, cut from the proposal, are proved by the library theorems
  `IsSmoothSpace.lp_two`, `productSystem_smooth_bound`, `productSystem_maximal_bound` and `maximalSum_boundedArrays_log_bounds`.
- Axioms of all four: `propext`, `Classical.choice`, `Quot.sound`. A traversal of all constants that the proofs use finds no other axiom.
- For items 6-8 the docstring and the statement in the library are the text of the proposal with another name (script). As Lean expressions, items 5 and
  6 are identical; items 7 and 8 differ in one instance path for the ring structure of `ℂ`, chosen according to the imports, and agree by definition.
- `leanchecker` (kernel replay) accepts the 14 Phase 6 modules. The compiled files are up to date with the sources (`lake build --no-build`).

### 3. F1 on a filtration that is not σ-finite (`Chk7.lean`, no `sorry`, the three standard axioms)

- *Example A.* `g_1 = 1` for `|x| ≤ 1`, `-1` for `1 < |x| ≤ 2`, 0 elsewhere; `g_2 = sgn(x)` for `|x| ≤ 2`, 0 elsewhere; `g_n = 0` otherwise; `ℱ` is the filtration
  generated by `(g_n)`. Proved: Lebesgue measure is σ-finite on no `ℱ_n`; `(g_n)` satisfies `IsMartingaleDifference`; all other hypotheses of T5 and T8 hold
  for every `d` and `1 < p < ∞`, with `f = ∏_j (g_1+g_2)(x_j)`; `‖f‖_p ≠ 0`; and the library theorems T5 (with `X = ℂ`) and T8 apply. Both functions
  have integral 0, so this is an ordinary martingale difference sequence, which the old statement with its own filtration excluded.
- *Example B.* `g_0 = 1_{[0,1]}`, `g_n = 0` otherwise. Proved: it satisfies the definition for its generated filtration, and for no filtration on which
  Lebesgue measure is σ-finite. So the new statements cover strictly more sequences. Here `∫ g_0 = 1`; see G2.
- A general lemma is proved for every sequence: if all `g_j`, `j ≤ n`, vanish on a set of infinite measure, Lebesgue measure is not σ-finite on the generated `ℱ_n`.
  This contains the Rademacher functions on `[0,1)`. That they satisfy the definition is by hand (they have integral 0 on the atoms of `ℱ_{n-1}` in `[0,1)`).

### 4. The library lemmas

Read: `HasSigmaFiniteSupport`, `lintegral_mul_enorm_rpow_le_add`, `IsMartingaleDifference.hasSigmaFiniteSupport`, `exists_lintegral_iSup_partialSum_le`. Nothing is
assumed that should not be.

- The support condition is a hypothesis only of the weighted Jensen inequality, and it is necessary there: for the trivial σ-algebra, `μ(Ω) = ∞`, `u = 1`,
  `g = -1`, the other hypotheses hold and the conclusion fails. It is not passed on: `hasSigmaFiniteSupport` derives it from `g_n ∈ L^p`.
- Doob's inequality assumes `p > 1`, completeness of `E`, the definition, and `g_n ∈ L^p`. Its constant is chosen before the space, `E`, the filtration and `g`.
  It asks for `g_n ∈ L^p` for all `n`, although only `n ∈ s` matters; T5 and T8 have this hypothesis anyway.
- No Phase 6 module contains `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `SigmaFiniteFiltration` (grep).

### Findings

**G1 (should change; `docs/SOURCE-FINDINGS.md`, row 17).** The row tells the author that "a filtration on which Lebesgue measure is σ-finite should be part
of the hypotheses". That is the opposite of R36 and of what is now proved. Replace from "and then the conditional expectation" to the end of the cell by:
"and then the conditional expectation is not defined. Repair: call `(g_n)` a difference sequence for `ℱ` if `g_n` is `ℱ_n`-measurable and `∫_A g_n = 0` for every
`A ∈ ℱ_{n-1}` of finite measure. With this definition T5 and T8 hold for every filtration, and σ-finiteness need not be assumed (PROPOSAL-PHASE6, R36)."

**G2 (should change; R36).** The sentence "On the part of `ℝ` where it fails …, all `g_m` with `m < n` are 0, and nothing is asked of `g_n`" is my own wording and is too
loose: it holds almost everywhere, measurability and `g_n ∈ L^p` are still asked, and the reader is not told the consequence, that `g_n` may have a nonzero mean
there (example B). The theorems are stronger for it, not weaker, but the author should see it. Replace the sentence by:
"On the part of `ℝ` where it fails for `ℱ_{n-1}`, all `g_m` with `m < n` are 0 almost everywhere, and the condition on integrals says nothing about `g_n`. So the
definition admits more than the usual one: for example, the sequence whose only nonzero member is `1_{[0,1]}` is a difference sequence for the
filtration that it generates, although its integral is 1. T5 and T8 are proved for all these sequences."

**G3 (wording; head and status paragraphs).** "Exactly the wording below" is not exact: the names differ, and item 5 is written with its hypotheses as
arguments. The audit named in the head is of the earlier text. Replace "All four theorems are proved … (item 8)." by:
"All four theorems are proved in the library without `sorry`, under working names; they depend on the axioms `propext`, `Classical.choice` and `Quot.sound` only.
The proofs are `IsSmoothSpace.lp_two` in `SmoothSpace.lean` (item 5, the same statement with `D`, `X` and the hypothesis as arguments), `productSystem_smooth_bound`
and `productSystem_maximal_bound` in `ProductMartingale.lean` (items 6 and 7) and `maximalSum_boundedArrays_log_bounds` in `LogBound.lean` (item 8); items 6-8 have
the wording below." In the head, after "as recommended", add: "; the revised text and the proofs were checked again (same file, section Recheck)".

**G4 (note; F7).** Two points of F7 are not in `docs/SOURCE-FINDINGS.md`: tex:251-252, the paper does not prove that the maxima over `Λ` are attained (R40 does not
claim it); tex:1199 and 1201, "(t4)" is the upper bound, and (t3), the two-sided statement, is meant. Row 19 repeats "(t4)". Either add them or say in the head of
the proposal "all findings on the batch are applied".

**G5 (note; at freezing).** The root module `FourierHaarMultipliers.lean` does not import the Phase 6 modules; they are built through the `globs` of the lakefile. The
header of `SmoothDefs.lean` says "Draft definitions … Proposed, not frozen", which is right until approval.

### Not checked in the recheck

I did not read the proofs of the 14 modules line by line; that they prove the statements rests on Lean's kernel. I did not rebuild them from the sources. By
hand only: the Rademacher functions as a difference sequence, the claim "0 almost everywhere" in G2, and the hand arguments of the first audit (F1, the `Λ`
with entries 0 and 1 for the projections of the abstract, the attained maximum). The earlier example in F1 is not formalized; example B takes its place
for the formal definition, but its `g_0` has integral 1. The handoff and the dependency graph were not audited.
