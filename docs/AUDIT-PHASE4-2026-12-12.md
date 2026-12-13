PASS WITH FINDINGS

# Independent statement audit, Phase 4 proposal (2026-12-12)

- Object: `docs/PROPOSAL-PHASE4-2026-12-12.md`, sha256
  `c5a003ff347cdadef5e809634af1c03ea6aba0f71bc3c306a86a1eb494a49fa6`; its one Lean block has sha256
  `eb5ee137902315854a88e3c8d0c736af30d649875f4a747051024f146ac4a593`.
- Source: `Fourier_Haar_Multiplers.tex`, sha256 `b09c996f…a0b1f2`, matches the pin. Read: tex:130-262, 286-295,
  396-400, 470-741. Every `tex:` pin of the proposal was compared with the numbered source; all are right, up to F4.
- Also read: AGENTS.md, the proposals and audits of Phases 1-3 (rulings R1-R22), SOURCE.md, the Phase 4 blueprint, the
  frozen files `LpSpace`, `LpFamily`, `HaarBlock`, `TensorHaarDifference`, `HaarDifference`, `HaarAverage`, `DyadicInterval`,
  `MaximalSum`, `WeakLpNorm`, `SquareFunction`, `IsSubordinate`, `IsDilationCovariant`, `HaarResolution`, `TransferenceForward`,
  `TransferenceReverse`.
- Method: the block was extracted by script, never retyped, and is the tail of the compiled `Statements.lean`. It elaborates
  against the root module with only the three `sorry` warnings. Casts, instances and binders were read off `#print` and
  `#check`; no theorem picks up an extra argument from `variable {d : ℕ}`.
- "Lean" below means: proved in scratch files in `…/scratchpad/workers/AUD4/` (`Chk1`-`Chk4`, `Haar`, `Revised`), axioms `propext,
  Classical.choice, Quot.sound` only, unless stated otherwise. They are evidence for this audit, not repository results.
  "Hand" means an argument, not a Lean proof.

**Result.** No type or body is false, vacuous or ill-typed. All definitions say what the paper says. Items 4-6 are true as
stated. Nothing is blocking. Three things should be settled before the freeze: the Haar side of T1 is not the object defined at
tex:201-202 until one more (easy) theorem is stated (F1); "mutually orthogonal projections" in item 4 is weaker than it looks
(F2); two sentences about the proof status can be misread (F3).

## Items

**1. `dyadicRectangle`: PASS.** The exponents are integers (`zpow`) and `n j + 1` is an integer sum. The endpoints are those of (Dn):
`2^{n_j} < |ξ_j| ≤ 2^{n_j+1}`. Lean, every `d`: the sets are measurable, of finite volume, pairwise disjoint, and their union is
exactly `{ξ : ξ_j ≠ 0 for all j}`.

**2. `fourierTransform`: PASS; F6.** The exponent elaborates to `-(2 * ↑π * I * ∑ j, ↑(x j) * ↑(ξ j))`, so the sum ends inside the
exponential. Lean: for every `f` it equals Mathlib's `𝓕` on `EuclideanSpace ℝ (Fin d)` after the coordinate identification. For
integrable `f` it is continuous. For non-integrable `f` it has the value 0, but item 3 never uses it there.

**3. `IsBlockMultiplier`: PASS.**
- *No junk values.* Lean: for `f ∈ L^1`, every `n` and every `x`, the integrand is integrable on `D_𝐧`.
- *Uniqueness.* Lean: for `1 ≤ p < ∞` at most one `T` has the property (simple functions are dense).
- *`p = 2`.* Lean, every `d` and `n`: `T` has the property if and only if, for **every** `f ∈ L^2`, the Plancherel transform of `T f` is
  `1_{D_𝐧}` times that of `f`. This is (sharpblock) literally. The operator exists, so the definition is not vacuous.
- *`1 < p < ∞`.* (Hand) On `L^1 ∩ L^2 ∩ L^p` the operators on `L^p` and on `L^2` are given by the same integral, so they agree on `L^p ∩ L^2`.
- *Sign and `2π`.* Both are right: with the opposite sign, or without a `2π`, the sum over `𝐧` would not be `f`. Numerically, `d = 1`,
  `f = 1_{[0,1]}`, `-30 ≤ n < 10`: the sum is 1.000 at `x = 0.3, 0.7` and 0.000 at `x = -0.4, 1.6`; with the wrong sign it is `f(-x)`.
- For `p = 1`, `d ≥ 1` no such `T` exists, and for `p = ∞` uniqueness is not clear. The definition can be formed there; the theorems do not.

**4. `exists_unique_blockMultiplier`: true; F2.**
- `d = 0`, every `p`: Lean, the property holds exactly for `T = I`. All clauses are then trivial.
- `p = 2`, every `d`: existence, uniqueness and `𝒯_𝐦𝒯_𝐧 = δ_{𝐦𝐧}𝒯_𝐧` in Lean. `∑ 𝒯_𝐧 f = f` by hand: the functions `1_{D_𝐧} f^` are orthogonal and
  sum to `f^` off a null set.
- General `p` (hand, classical): `1_{D_𝐧}` is a finite combination of indicators of translated orthants, each bounded on `L^p`. The algebra
  passes from `L^2` by density; note that it does not follow from the definition alone, since `𝒯_𝐧 f` need not be in `L^1`. Convergence follows
  from item 5 and its dual.

**5. `blockMultiplier_squareFunction_equiv` ((sharpLP)): PASS.** Both inequalities; `C` is chosen after `d`, `p` and before `T`, `f`. The paper
states it for all `r`; here `p` is arbitrary in `(1,∞)`, which is the same. For values in `[0,∞]`, `‖·‖ₑ` is the identity. Lean: for `0 < p < ∞` and
measurable `F`, `eLpNorm F p = (∫ F^p)^{1/p}`. In this Mathlib `eLpNorm` is `⊤` for a function that is not a.e. strongly measurable
(`eLpNorm_of_not_aestronglyMeasurable`); Lean: `squareFunction` and `maximalSum` of families in `L^p` are always a.e. strongly measurable, so this
value never occurs.

**6. `maximalSum_blockMultiplier_equiv_haar` (T1): PASS as a statement about `haarBlock`; F1, F4.**
- *Quantifiers.* `d, p`, then `C`, then `T`, `Λ`, then `A`. So `C` depends on `d` and `p` only, and both operators are compared for the same `Λ`
  (tex:215-220). The order strong `ℋ→𝒯`, strong `𝒯→ℋ`, weak `ℋ→𝒯`, weak `𝒯→ℋ` is complete.
- *Operator norms.* Put `‖N‖ = sup_f ‖N f‖/‖f‖_p` in `[0,∞]`. Lean: "`‖N f‖ ≤ A‖f‖` for all `f`" is equivalent to `‖N‖ ≤ A`, for every `A ∈ [0,∞]`,
  for all four operators. Lean, taking item 6 with its `sorry`: `‖𝒯*_Λ‖ ≤ C‖ℋ*_Λ‖` and `‖ℋ*_Λ‖ ≤ C‖𝒯*_Λ‖`, strong and weak. So item 6 is exactly
  (T1-strong) and (T1-weak) for each fixed array, and it includes "one norm is infinite if and only if the other is".
- *`A = 0`, `A = ∞`.* `A = 0` forces `λ_k(𝐧) = 0` for all `k, 𝐧` on either side, since no `ΔH_𝐧` and no `𝒯_𝐧` is 0. For `A = ∞` the hypothesis holds
  for every `Λ`; the conclusion is true since `C` can be taken positive and both maximal functions of `f = 0` vanish a.e. (Lean).
- *Sums.* The two `Summable` clauses, for all `k` and `f`, remove the value 0 that `tsum` gives to a divergent family. `maximalSum` uses the same
  sum in the same space.
- *Index `k`.* `k ∈ ℕ = {0,1,…}` in place of `k ≥ 1` is a relabelling. A finite range is `Λ k = 0` for large `k`.
- *Scalars.* `L^p` is complex (R2, R13). Writing `f = u + iv` shows that restricting to real `f` changes the norms by a factor at most 2
  (strong) or 4 (weak), so the paper's `∼` is not affected (hand).
- *True.* Lean: item 6 follows from item 4, both frozen parts of T2 and `hasSum_haarBlock`, if the family is subordinate to one kernel family with
  a constant depending on `d, p` only, and dilation covariant. (That file uses item 4 with its `sorry`.) These two facts by hand, as in
  tex:677-711: `1_{D_𝐧}` is even, `D_{𝐧+𝐡} = 2^𝐡 D_𝐧`, the kernel has `δ = 1`, `ν = 0`, and (S2) is item 5 at `p` and `p'`.

## Attempts to refute

By uniqueness there is only one family to test. `d = 0`: both operators are `sup_k|λ_k| |f|`. One nonzero `λ_k(𝐧_0)`: both norms are finite, positive and
independent of `𝐧_0` (dilations), so the index shift `𝐧 - 𝟏` of tex:202 cannot matter. `λ ≡ 1`: both norms are 1. `p = 2`, one row: both norms are
`sup_𝐧 |λ(𝐧)|`. `λ_k = 1_{n ≤ k}` (`d = 1`): the martingale maximal function against maximal lacunary partial integrals, both bounded. All sign
patterns: `sup` behaves like `∑|ΔH_𝐧 f|` and `∑|𝒯_𝐧 f|`, both norms infinite. No clause fails.

## Rulings

| Ruling | Judgement |
|---|---|
| R23 | Correct (hand). Without `2π` the operator has symbol `1_{D_𝐧}(2πξ)` and equals `δ^{-1} 𝒯_𝐧 δ`, `δ f(x) = f(2πx)`. `δ` multiplies the `L^p` and the `L^{p,∞}` norm of every function by one constant, so the operator norms are equal, not only equivalent. Wording: F5. The first `2π` in the paper is tex:728, on the torus. |
| R24 | Correct. Complete for `p = 2` as well (item 3 above). |
| R25 | Correct; wording in F4. |
| R26 | Correct. It also settles the entry of (sharpLP) in the list of external inputs in SOURCE.md. |

Choices that the proposal makes without naming them: the Haar side (F1); R21 used in a conclusion (F2); `k` from 0 (F4).

## Findings

**F1 (should fix, coverage). The Haar side of T1.** T1 is about `ΔH_𝐧` as defined at tex:201-202: the orthogonal projection of `L^2` onto the closed span
of `{h_{𝐧-𝟏,𝐤}}`. Item 6 uses `haarBlock`, the composition of the differences `H_n - H_{n-1}` (R14, which says that the agreement "is not claimed"). The
Phase 3 audit recorded: "still owed before T1 is called formalized". The proposal does not mention it. The theorem is easy: Lean, the statement below is
proved for every `d` (scratch file `Haar.lean`, about 100 lines, ready to be moved to the library). Add before item 6:

```lean
/-- The Haar function `h` of the real line (tex:182-191). -/
noncomputable def haarMother (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0

/-- The Haar functions `h_{𝐧,𝐤}(𝐱) = ∏_j 2^{n_j/2} h(2^{n_j} x_j - k_j)` (tex:193-200). -/
noncomputable def haarFunction (n k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, (2 : ℝ) ^ ((n j : ℝ) / 2) * haarMother ((2 : ℝ) ^ n j * x j - k j)

/-- `ΔH_𝐧` is the projection onto the Haar block `{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}` (tex:201-202). At each
`𝐱` at most one term of the sum is not zero. -/
theorem haarBlock_ae_eq_tsum_haarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℤ) (f : LpSpace d p),
      haarBlock n f =ᵐ[volume] fun x => ∑' k : Fin d → ℤ,
        (∫ y, (haarFunction (n - 1) k y : ℂ) * f y) * haarFunction (n - 1) k x := by sorry
```
and the ruling: "**R27 — the Haar side of T1.** tex:201-202 defines `ΔH_𝐧` as the orthogonal projection of `L^2` onto the closed span of
`{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}`; `haarBlock` is the composition of one-dimensional differences (R14). Item 7 says that they agree:
`ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤}` for `f ∈ L^p`. These Haar functions are orthonormal, so for `p = 2` this is that projection."
If the author does not want more anchors, the three declarations can be ordinary library declarations, and the last sentences of R27 become: "That they agree is
the ordinary theorem `haarBlock_ae_eq_tsum_haarFunction`, not part of item 6."

**F2 (should fix, docstring and ruling; frozen bytes). Item 4 says less than "mutually orthogonal projections".** In T2, R21 is a hypothesis, so leaving
out self-adjointness made the theorem stronger. In item 4 it is a conclusion, so leaving it out makes it weaker: `T_𝐦T_𝐧 = δ_{𝐦𝐧}T_𝐧` and `∑ T_𝐧 = I` also hold
for oblique projections. Nothing is false: item 3 determines `𝒯_𝐧`, and its self-adjointness for `p = 2` is proved (Lean). Also, tex:211-213 speaks of both
families, item 4 only of `{𝒯_𝐧}`. Replace the docstring of item 4 by:
"/-- The multipliers `𝒯_𝐧` exist on `L^p`, `1 < p < ∞`, and are unique; `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and
`∑_𝐧 𝒯_𝐧 f = f` unconditionally in `L^p` (tex:204-214, the statements about `𝒯_𝐧`). -/"
and, in "Rulings requested", "R21 (orthogonal projections)" by: "R21 (orthogonal projections: `𝒯_𝐦𝒯_𝐧 = δ_{𝐦𝐧}𝒯_𝐧` and `∑ 𝒯_𝐧 f = f`. In item 4 this is a
conclusion, and it does not say that `𝒯_𝐧` is self-adjoint on `L^2`, tex:704; that follows from item 3, because `1_{D_𝐧}` is real. Of the statements about
`{ΔH_𝐧}` at tex:211-213, `∑ ΔH_𝐧 = I` is frozen (`hasSum_haarBlock`); `ΔH_𝐦ΔH_𝐧 = δ_{𝐦𝐧}ΔH_𝐧` is the ordinary theorem `haarL_haarL`)".
If the author prefers to have it in the statement, this form elaborates and is true for `1 < p < ∞` (Lean for `p = 2`, hand otherwise); as a clause of item 4, placed before the
`HasSum` clause and with `open scoped ComplexConjugate`, it reads:
```lean
      (∀ n (f g : LpSpace d p), MemLp f 2 volume → MemLp g 2 volume →
        ∫ x, T n f x * conj (g x) = ∫ x, f x * conj (T n g x)) ∧
```

**F3 (should fix, status).** "It uses no external input: (sharpLP), which the paper cites from Zygmund and Stein, is proved." reads as if a proof existed. When this
audit ended, the proof modules of Phase 4 were being written: `SharpTransference` did not exist and the root module imported none of them. Replace by: "The plan uses no external input: it contains a proof of
(sharpLP), which the paper cites from Zygmund and Stein. No proof of items 4-6 is in the library yet." And replace "items 4-6 frozen theorems" by: "items 4-6
quarantined `DRAFT_SORRY` anchors, until proved" (AGENTS.md, "Drafts"; same wording as in Phase 3). If the proofs are complete at the time of approval, say that instead.

**F4 (note, ruling). R25.** The paper states the dependence of the constants at tex:215-217; tex:217-220 stresses something else, that the array is fixed.
Replace R25 by: "**R25 — `∼` in T1** is four implications, one for each direction of (T1-strong) and (T1-weak), with one constant `C`. It depends on `d` and `p`
only, not on `Λ` (tex:215-217). Each implication compares `𝒯*_Λ` and `ℋ*_Λ` for the same `Λ` (tex:217-220). The index `k` runs over `{0,1,…}` in place of
`k ≥ 1`, which is a relabelling."

**F5 (note, ruling). R23.** A dilation does change the norm of a function. Replace "which changes none of the norms in T1" by: "which multiplies the `L^p` and the
`L^{p,∞}` norm of every function by the same constant, so the operator norms in T1 do not change".

**F6 (note, docstring; frozen bytes). Item 2 has no pin.** Replace its docstring by:
"/-- The Fourier transform `∫ e^{-2πi x·ξ} f(x) dx` of an integrable function on `ℝ^d` (used in
tex:204-206; the normalization is ruling R23). -/"
and add to R23: "It is not Mathlib's `𝓕`, which needs an inner product space; the two agree on `EuclideanSpace ℝ (Fin d)`."

The block with F1, F2 (docstring) and F6 applied elaborates against the root module with only the four `sorry` warnings, and no line is longer than 100 characters.

## Not checked

Items 4-6 are not proved in Lean for `p ≠ 2`, `d ≥ 1`; their truth there rests on classical theorems, the hand arguments above and the paper. By hand only:
`∑ 𝒯_𝐧 f = f` for `p = 2`, the dilation argument of R23, self-adjointness for `p ≠ 2`, subordination and covariance of `{𝒯_𝐧}`. The blueprint was read
for consistency, not refereed. The modules that other workers are writing were not read, apart from the first lines of `FourierSymbol.lean`.

## Second look (2026-12-12)

**PASS, with one docstring to complete (S1).** Object: the revised proposal, sha256
`7668801a0bc26ef326bd523af1cee70739282b7af2a0a452d5183e0bb88fbc0a`; its Lean block is byte for byte `scratchpad/phase4/block.lean`, sha256
`6d52b7461b2b17f9a67cb89367398b15663bafae1c3d25f4fd69e36ed276c056`. It elaborates against the root module with only the four `sorry` warnings.
The items are renumbered: the old 4, 5, 6 are now 6, 7, 8; the Haar functions are item 4 and their theorem is item 5.

- *Differences.* Compared by script with the audited version. In the Lean block only these changed: `open scoped ComplexConjugate`, the docstrings of items 2
  and 6, items 4 and 5 (the text of F1, unchanged), and the new clause of item 6. Items 1, 3, 7, 8 and the body of item 2 are unchanged.
- *New clause of item 6.* Bound correctly: `∀ n (f g : LpSpace d p)` covers the two hypotheses and the equation only; the clause is a conjunct about the same `T`,
  and `∀ f, HasSum …` follows as a separate conjunct. `conj` is complex conjugation.
- *It is true.* New in Lean (`Chk5.lean`, no `sorry`), for every `d` and `1 ≤ p < ∞`, and every `T` with the property of item 3: on `L^p ∩ L^2`, `T f` is the Plancherel
  multiplier of `f`, so `T f ∈ L^2`; the new clause holds, with both integrals convergent; and `𝒯_𝐦𝒯_𝐧 = δ_{𝐦𝐧}𝒯_𝐧`. This replaces the hand arguments above for
  `p ≠ 2`. Of item 6 only existence for `p ≠ 2` and `∑ 𝒯_𝐧 f = f` still rest on hand arguments.
- *R23, R25, R27*: as proposed in F5, F6, F4, F1; correct. *R24*, last sentence: accurate. The Lean check is for every `d`, every `𝐧` and every `f ∈ L^2`, with Mathlib's
  transform of `L^2` on `EuclideanSpace ℝ (Fin d)`.
- *R28*: true. S2 makes it complete.
- *Status.* The marker `@@PROOFS@@` is still in the text. Filling it in, and "items 5-8 frozen theorems", must agree with the state of the proofs on the day of approval.

**S1 (should fix, docstring of item 6; frozen bytes).** `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` is written without the class of `f`, `g` and without saying what `⟨·,·⟩` is. A reader may
take it for the pairing of `L^p` with `L^{p'}`, which is not what the clause says. Replace the docstring by:
"/-- The multipliers `𝒯_𝐧` exist on `L^p`, `1 < p < ∞`, and are unique. They are mutually
orthogonal projections: `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for
`f, g ∈ L^p ∩ L^2`, where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover
`∑_𝐧 𝒯_𝐧 f = f` unconditionally in `L^p` (tex:204-214, the statements about `𝒯_𝐧`). -/"

**S2 (note, R28).** After "for `f, g ∈ L^p ∩ L^2`" add: "(then `𝒯_𝐧 f ∈ L^2`, so both integrals converge; checked in Lean by the auditor, not part of the
batch)". At the end add: "tex:212 also says that both families satisfy the Littlewood-Paley inequalities: for `{𝒯_𝐧}` this is item 7; for `{ΔH_𝐧}` it is (y21), proved in
the library (`TensorLittlewoodPaley.lean`) and not frozen."
