# Third reading of 11 Phase 3 records and one coverage item (2026-12-12)

Reader: reader-phase3-2026-12-12. I wrote none of the graph. I did not run git, lake or lean, and I edited no
other repo file. The only text I have produced is this file.

## What I read

- The frozen snapshot `DEPGRAPH.md` and `DEPGRAPH_COVERAGE.md` in the READ3 scratch directory (header and rulings
  R1-R22, then the 11 records and the coverage item; also the records they point to: d-lp-family, d-lp-space,
  d-is-subordinate, d-haar-block, d-band-operator, d-tensor-kernel-operator, d-tensor-kernel, d-transition-kernel,
  s-p1-forward, s-tk-vector-bound, s-tk-row-point, s-haar-lp-upper/-lower, s-haar-lp-bounds, s-haar-band-decay,
  s-lp-square-calculus, s-lp-sums, s-dyadic-avg-enn, s-dyadic-avg-hilbert, s-max-theorem, c-haar-resolution,
  t-t2-forward, t-t2-reverse).
- `Fourier_Haar_Multiplers.tex` (sha256 b09c996f... equals the CORPUS line): lines 195-215, 263-267, 385-402,
  455-470, and 470-670 in full. I checked every tex locator of the 12 items by line number.
- The Lean source in `FourierHaarMultipliers/`: Frozen/HaarBlockDecay, IsSubordinate, LpFamily, HaarBlock,
  HaarResolution, TransferenceForward, TransferenceReverse, TensorTransitionKernel, TensorKernelOperator,
  BandOperator, TensorHaarDifference, PointwiseLemma; Internal/HaarBlockDecay (all), TransferenceForward (all),
  TransferenceReverse (all), HaarResolution; TensorOperator (statements, Schur test, tensorL, calculus lemmas),
  TensorHaarKernel (definitions and all theorems after line 270), TensorVectorBound (all statements and both
  main proofs), TransitionVectorBound (statements, rate, admissibility lemmas, the three p-cases),
  TensorLittlewoodPaley (helpers, step lemmas, both main theorems), HaarPartialSums (kernel, Schur bound, domination,
  main theorem), TransferenceSeries (all), KernelSquareFunction (from line 260), LpSums and LpSquareFunction
  (statement lists only).
- docs/frozen-anchors.json (entry p1_v1), docs/SOURCE-FINDINGS.md, docs/BLUEPRINT-PHASE3-RD-2026-12-12.md,
  docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md section 6 and the source-statement list.
- I formed my verdicts before opening the two reviews. Afterwards I read the "Findings", "Replacements" and node
  table of GLOBAL-REVIEW-PHASE3 and the records' sections of GRAPH-SLICE-REVIEW-PHASE3 (not every line of either).

## Verdicts

"Yes" means: every line of the record, as it stands in the snapshot, is true or only loosely worded, and I would
sign it as REVIEWED by reader-phase3-2026-12-12 now. "Hold" means a line states something the Lean proof does not
do, or the statement is incomplete; see the corrections.

| Record | May be REVIEWED by me now? | What I checked |
|---|---|---|
| p-p1 | Yes (one wording point, W1) | Statement against `exists_haarBlock_sum_decay`: quantifier order (γ after δ,p,p'; before d, μ, ν; C before K,B,S,S',h; A,A' after h), HasSum for A f and A' f, bound `C*B*γ^∑|h_j|`, hypotheses of IsSubordinate. Manifest entry p1_v1 (id, path, export, contract, abi hash string equal to the record; I did not recompute the hash). Provider proof: A from `exists_left` (uses `square_le`, `band_left`), A' from `exists_right` (uses `integral_mul_eq`, `band_right`, `adjoint_square_le_conj`), γ = 2^-min(c1,c2). NOTE claim "only (S2) for S at p and S' at p'" holds. DEPS/EDGEs: s-p1-forward, s-p1-dual, d-is-subordinate, d-haar-block, d-kernel-conditions, d-lp-family are all used; nothing direct is missing (d-lp-space is reached through d-lp-family). tex locators L523-535, 524-525, 526-528, 537-540, 541-562 hold. |
| s-tensor-operator | Yes (W2) | (a)-(c) against `IsSchurKernel.transpose/kernelComp/sum`, `memLp_tensorIntegral`, private `ae_lintegral_kernel_lt_top`, `coeFn_tensorL`, `tensorIntegral_congr_ae`, `tensorIntegral_congr_kernel`. Schur class (one constant a for rows and columns) matches. The null-set clause is stated with nested a.e. x, a.e. y in Lean; the record's parenthesis says so. Norm is the product of the per-coordinate constants (`exists_prod_bound`). The one edge (d-lp-space) is the only graph prerequisite; the Lean imports of StrongMaximalFunctionAPI are for `measurePreserving_finCons` only (no graph content). LEAN_NOTE names all exist. |
| s-kernel-band-ops | **Hold** (C1, C2, C3) | (a)-(e) against `coeFn_kernelL`, `coeFn_bandL`, `integral_bandL_mul`, `haarL_kernelL`, `kernelL_haarL`, `isSchurKernel_transitionKernel`; argument order n+h, transposed family, no conjugation: all match. Defects: haarL occurs in (c), (d) but is not defined in SOURCE_HYPOTHESES; two edge reasons name facts this record's proof does not use. |
| s-tensor-vector-bound | Yes | Statement against `lintegral_sum_sq_tensorTransition_le` and `_transpose_le`: c before d (so c depends on (δ,p) only), C after d and μ (C ≠ ⊤), φ measurable into [0,∞], `2^(-c*∑|h_j|)`, direct and transposed forms with x and t exchanged correctly. Proof is `tensor_abstract` (Tonelli, induction on d via `Fin.cons`) on top of the one-dimensional bound. Edges s-tk-vector-bound, d-transition-kernel (joint measurability), d-dyadic-interval (`setIntegral_dyadic_eq`), d-kernel-conditions are used. The edge to d-tensor-kernel is a statement-level link (the Lean statement writes the product out and does not use `tensorTransitionKernel`); this differs from s-kernel-band-ops, which says it has no such edge, but both NOTEs explain their choice, so I accept both. |
| s-tensor-lp-square | Yes | Statement against `lintegral_tensorHaar_square_le` and `lintegral_tensorHaar_sum_le` (strongly measurable f, g_n; C ≠ ⊤; C^d from the one-dimensional constant, so C depends on (p,d)). tex L396-400 contains item 7 and the d-dimensional sentence; L400 is the "analogue over n in Z^d" line. All seven DEPS are used: s-haar-lp-upper/-lower (`SqB`, `SumB`, via `exists_constants`), s-dyadic-avg-hilbert (`dyadicAverage`, `dyadicDifference`, local integrability), d-haar-difference (`lineHaar`, `dyadicDifference_apply`), d-haar-average (`stronglyMeasurable_lineAvg`), d-dyadic-interval (`measurableSet_cell`), d-tensor-haar-difference. |
| s-haar-partial-sums | **Hold** (C4) | Statement against `tendsto_sum_box_haarL` (box [-N,N]^d, `haarL`, L^p convergence, 1<p<∞). tex L211-214 contains "mutually orthogonal projections summing to the identity". Dominating function m∏4M1 is right (`eNorm_Tn_sub_le_bound`, two averages each ≤ 2M by `eDyadicAverage_le_eMaximalFunction`); e_{-N-1} ≤ 2^{-N-1}. The uniform bound 2^d is a Schur test (`lintegral_rpow_Tn_le`, `schur_pi'`), not (iv)/(vi) of s-dyadic-avg-enn. |
| s-p1-dual | Yes (W3) | Statement against private `exists_right`: rate c from `eLpNorm_squareFunction_haarL_band_le` at p' (so "(δ,p) only"), C = C3*C2 depends on (d,μ,δ,p,ν), `HasSum (S (n+h) (haarBlock n f)) (A f)`, `‖A‖ ≤ C*B*2^(-c*∑|h|)`; proof pairs with g in L^p', uses `band_right`, `integral_mul_eq`, `adjoint_square_le_conj` (S2 for S' at p' only), `integral_bandL_mul`, `integral_haarL_mul`, `haarL_haarL`, `enorm_sum_integral_mul_le`, `enorm_le_of_forall_integral_mul_le`, `tendsto_eLpNorm_squareFunction_tail`. All nine DEPS are used. NOTE agrees with BLUEPRINT-REVIEW section 6 (uniform bounds on adjoint partial sums alone do not give convergence) and SOURCE-FINDINGS 8. |
| s-forward-series | Yes (W4, W5) | Against `forward_core`, `exists_haarL_decay_operators`, `hasSum_tsum_of_dominated`, `summable_and_norm_sum_le_shift`, and the step `hfwd` in Internal/TransferenceForward. (i) norm bound is the third component of `forward_core` (constant Cm*C1*∑γ^|h|, depends on (d,μ,δ,p,ν)), and it is used again as `hCS` in the reverse provider. (ii) is the second component; `hF1` is ΔH_m(A_h f)=ΔH_m(S_{m+h} f). All seven DEPS used (c-haar-resolution through `hasSum_haarL`, which is the content of its provider). tex L595-608, 604-605, 609-617, 573-574 hold. |
| s-reverse-series | Yes | Against `reverse_core` (A' = B_h), step `hF1` (S_m(A' h f) = S_m(haarL (m-h) f)), `hrev` in Internal/TransferenceReverse. Statement has no constant (right). Hypotheses `hSS`, `hres`, uniform bound `hCS` from forward. DEPS p-p1, s-forward-series, s-haar-block-ops, s-lp-sums, d-is-subordinate, d-kernel-conditions all used; c-haar-resolution and dilation covariance are not needed here and are not listed. tex L626-643 locators hold. |
| s-kernel-square-function | Yes | Against `eLpNorm_squareFunction_tensorKernelOperator_le` (MemLp f, ∃C:ℝ≥0 after d, μ, δ, p; no K5, K6). Proof: Haar expansion via frozen `hasSum_haarBlock` (c-haar-resolution), Minkowski (`eLpNorm_squareFunction_le_tsum`), shift (`squareFunction_comp_add`), `kernelL_haarL`, `coeFn_tensorL` for the pointwise domination, `lintegral_sum_sq_tensorTransition_transpose_le` applied to K^T with `hK.transpose`, `tsum_two_rpow_neg_abs_ne_top`. All 12 DEPS used. The NOTE about (u2) is right: e-y12 uses u2 with β=δ/2 and lies below l-pointwise, which s-tensor-vector-bound reaches through s-tk-row-point. |
| s-k5-tensorize | Yes (W6) | Against `bandL_kernelL_of_forall`: hypothesis is exactly the one-dimensional K5 on L^p(ℝ) for kernelOperator (both identities, all n, all MemLp f), conclusion both orders in L^p(ℝ^d); proof via `ae_ae_sum_kernelComp_left/right` (rational interval argument), `tensorL_comp`, `sum_piFinset_tensorL`, `tensorL_congr`, `hK.isSchurKernel`. DEPS used: d-kernel-operator, d-kernel-conditions, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d, s-kernel-band-ops (for the definitions kernelL, bandL). tex L649, 659 hold. |
| cov-remark-2-4-gammap-qchoice | Yes | tex L460-467 is Remark gammap with (qchoice) at L463-465 and the existence claim at L466. The disposition node exists. `exists_admissible` gives 1 < q < p/(p-2) = (p/2)' and 2(q-1) ≤ δq for p>2; the rate is `min(δ/2, min 1 ((q-1)/q))` times p/2, a function of (δ,p); p=2 uses q=1+δ/4, p<2 goes by duality. The REASON is true as written (it speaks of p>2 only and says "in a changed form"). The paper's own γ=γ(δ,p) clause is modelled by p-p1 (ruling R20, and the coverage item at line 729 of the coverage file). |

## Wrong lines and exact replacements

Required (the record should not be marked until these are applied).

**C1. s-kernel-band-ops, SOURCE_HYPOTHESES.** Items (c) and (d) use `haarL`, which this field does not define.
Replace the line with:

```
SOURCE_HYPOTHESES: 1 < p < ∞ with p' conjugate; d ∈ ℕ; δ > 0; K satisfies K1)-K4) with (μ,δ); ν ∈ ℕ; 𝐧, 𝐡 ∈ ℤ^d; f ∈ L^p, g ∈ L^{p'}; haarL p 𝐧 = tensorL p (haarKernel n_j)_j (s-haar-block-ops); kernelL p K 𝐧 = tensorL p (K_{n_j})_j; bandL p K ν 𝐧 = ∑_{𝐢 ∈ {-ν,…,ν}^d} kernelL p K (𝐧+𝐢)
```

**C2. s-kernel-band-ops, EDGE s-tensor-calculus.** "sums over a box" is not used here: `sum_piFinset_tensorL` is
used only in HaarPartialSums and KernelSquareFunction. `bandL` is handled summand by summand (`coeFn_bandL`,
`integral_bandL_mul`). Replace with:

```
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L480-L483 | (a) composition of tensor operators (items (c), (d)) and (b) the adjoint with transposed kernels (item (b)); the finite sum in bandL is treated term by term
```

**C3. s-kernel-band-ops, EDGE s-haar-kernel-1d.** "K^T adapted" is not used: the identities (v) are proved
for K alone (`kernelComp_haarKernel_left/right`), and the transposed transition kernel is only a definition applied
to K^T. What is used is (i), (iv), (v), (vi). Replace with:

```
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L480-L486 | (i), (iv), (v), (vi): haarKernel and K_n are Schur, and haarKernel n ∘ K_{n+h} and K_{n+h} ∘ haarKernel n are the transition kernels of K and of K^T, which are Schur
```

**C4. s-haar-partial-sums, EDGE s-dyadic-avg-enn.** The reason says that (iv) and (vi) give the uniform bound 2^d.
The Lean proof does not use them: `lintegral_eK_mul` unfolds the definition of `eDyadicAverage` to show that rows and
columns of e_n integrate to 1, and `lintegral_rpow_Tn_le` is a Schur test with constant 2 per variable
(`schur_pi'`). Only (vii) (`eDyadicAverage_le_eMaximalFunction`) and the definition are used. (The contraction
claim is true mathematics and would give the same 2^d, but the formal proof is not built that way, and the header
asks for edges the proof uses.) Replace with:

```
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S3@L595-L599 | (vii): the averages e_N, e_{-N-1} of the indicator are ≤ 2M of it; the definition E_nφ = 2^n ∫_{I_n(x)}φ gives the kernels e_n whose rows and columns integrate to 1, so the uniform bound 2^d of the box sums is a Schur test for ∏_j(e_N+e_{-N-1}), not a use of (iv) or (vi)
```

Wording points (not wrong enough to hold a record; apply or leave).

**W1. p-p1, NOTE, first sentence.** s-p1-dual and s-p1-forward reach the vector bound through s-haar-band-decay and
s-tensor-vector-bound; p-p1 has no edge to s-tk-vector-bound. Suggested first sentence:

```
NOTE: Differs from the paper's proof on purpose: no Fefferman-Stein (u41) and no cited (y21); the d-dimensional vector bound s-tensor-vector-bound (iterated from s-tk-vector-bound, entering through s-haar-band-decay) and the proved Haar Littlewood-Paley bounds s-haar-lp-bounds replace them (blueprint docs/BLUEPRINT-PHASE3-RD-2026-12-12.md, section 5).
```

(the rest of the NOTE stays).

**W2. s-tensor-operator, CONSTANT_SCOPE.** The Lean bound is the product of the Schur constants, `∏ j, a j`:

```
CONSTANT_SCOPE: the operator norm is bounded by the product of the Schur constants a_j of the k_j (not tracked in the statement); no constant of the paper is involved
```

**W3. s-p1-dual, EDGE s-haar-lp-bounds.** Item (i) gives finiteness; the vanishing of tails is
s-lp-square-calculus (d), which has its own edge:

```
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S3@L542-L546 | (i): ‖sq(ΔH_𝐧 f)‖_p ≤ C‖f‖_p, so the square function of ΔH_𝐧 f is finite (that its tails vanish is s-lp-square-calculus (d))
```

**W4. s-forward-series, NOTE, parenthesis.** "review section 6, Lemma R and its repair: truncate in 𝐡, not in 𝐦"
describes the review's repair, not what is proved: the Lean proof keeps all 𝐡 and truncates in 𝐧 (finite sets E of
n-indices, `hasSum_tsum_of_dominated`). Suggested: replace "(blueprint RD section 6; review section 6, Lemma R and
its repair: truncate in 𝐡, not in 𝐦)" by "(blueprint RD section 6: ∑_{𝐧∈E}λ(𝐧)S_𝐧 f = ∑_𝐡 R^E_𝐡 with every 𝐡 kept)".

**W5. s-forward-series and s-reverse-series, EDGE s-lp-sums.** "domination of the series over 𝐡" is read correctly
only as "the dominating weights are summable"; the used item is (a). Optional tightening: end the reason with
"(a): the weights C B γ^{‖𝐡‖₁} of the dominated convergence are summable".

**W6. s-k5-tensorize, EDGE s-kernel-band-ops.** The proof uses the definitions of kernelL and bandL, not their
a.e. identification (a):

```
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L659-L659 | kernelL and bandL, defined there, are the operators of the conclusion; their a.e. identification (a) with 𝒰_𝐧 and 𝒰^±_𝐧 is what lets a consumer read the conclusion for the paper's operators, and is not used in this proof
```

Convention I did not treat as an error. Edges to d-kernel-conditions are located at the line where the paper uses
the kernels (L523-525, L480-483, L552-557, L573-574, L659-666), but "K satisfies K1)-K4)" is stated at
L471-472 and L265-276; the edge from s-tensor-operator to d-lp-space cites L479-483, where the paper does not
mention L^p. This is the use-site convention of the whole graph (already-reviewed nodes such as s-tk-vector-bound do
the same), so I left it.

## Independence note

If my replacement lines are applied, those lines become mine. The final wording of s-kernel-band-ops and
s-haar-partial-sums would then contain lines I wrote (C1-C4), so I could not be their independent reviewer; another
reader must confirm those lines, or the director may word the fix and then ask me to read it again. The same holds for
any of W1-W6 that is applied verbatim. If W1-W6 are not applied, the nine records marked Yes, and the coverage
item, may name me.

## Comparison with the two reviews (read after my verdicts)

- I did not find the point in C4 in either review. The slice review wrote the (iv)/(vi) reason and said "it follows
  from s-dyadic-avg-enn (iv) and (vi)"; the global review said it checked each line. Mathematically it does follow;
  the Lean proof just does not go that way.
- I did not find C1-C3 in either review. The global review's finding 3 (the NOTE of s-kernel-band-ops contradicting
  (c)) is repaired in the snapshot; C1-C3 are different lines of the same record.
- The global review's finding 5 (min{2,p,p'} in (qchoice), factor 4M) and finding 9 are repaired in the snapshot, and I
  agree with the repaired lines. I agree with both reviews on the DEPS additions they made
  (d-kernel-conditions in s-forward-series, s-tensor-operator in s-kernel-square-function and s-k5-tensorize, etc.);
  each is used in Lean.
- I agree with the global review that `forward_core` and `reverse_core` are abstract and that the node statements
  are only proved together with the providers `hfwd`, `hrev`; the LEAN_NOTEs now say so correctly.

## What I did not check

- That any file builds, is free of `sorry`, or passes the axiom audit. I only grepped: no `sorry`, `admit` or
  `axiom` appears in the 12 records' Lean files. I relied on the records' "orchestrator-verified" notes for the rest.
- The ABI hashes. For p1_v1 I compared the string in the record with the manifest entry; I did not recompute any hash.
- The Lean proofs line by line. I read all statements and the proofs of Internal/HaarBlockDecay,
  Internal/TransferenceForward/Reverse, TransferenceSeries, TensorVectorBound and the glue of TensorLittlewoodPaley,
  HaarPartialSums, KernelSquareFunction; I did not read the bodies of the Schur-test lemmas in TensorOperator, the
  separate-variables induction (lines 726-921), the kernel computations in TensorHaarKernel before line 270, the
  positive-kernel theorems, or the one-dimensional LP and maximal theorems.
- Records outside the list (for example s-tk-vector-bound, s-haar-band-decay, s-haar-lp-bounds, s-lp-square-calculus,
  s-max-theorem, t-t2-*, cor-c-smooth) beyond reading their statements, edges and notes where my records cite them.
- The generated dashboard block, the frozen-anchors manifest hash, the other 114 coverage items, and the linter.
- Side observation, outside my scope: `FourierHaarMultipliers/Frozen/PointwiseLemma.lean` still says in its header
  (lines 7-9) and docstring that the theorem is "UNPROVED (DRAFT_SORRY)", while its body is
  `by exact FourierHaarMultipliers.Internal.transitionKernel_lintegral_le` and the Internal file has no `sorry`.
  p-p1 depends on this lemma through s-tk-row-point, so the stale comment could mislead a reader; it is not a defect
  of any record.

## Second look (2026-12-12)

I re-read the changed lines in workers/READ3b (refreshed snapshot, after the "|" fix in the two s-lp-sums edges) against changes.diff, the tex and the Lean. The lines are the coordinator's own wording. I did not re-check the REVIEWED marks or the dashboard.

| Record | Changed line(s) | Verdict |
|---|---|---|
| s-kernel-band-ops | SOURCE_HYPOTHESES now defines haarL as tensorL of haarKernel n_j, as in s-haar-block-ops; EDGE s-tensor-calculus (composition for (c),(d); adjoint with transposed kernels for (b); applied to each band term); EDGE s-haar-kernel-1d ((i),(iv),(vi) Schur class of haarKernel n, K_n, K_{h,n}; (v) the two compositions are transition kernels of K and K^T) | Yes. All three are true against the Lean (`coeFn_bandL` and `integral_bandL_mul` go term by term; `kernelComp_haarKernel_left/right`; `isSchurKernel_transitionKernel`) and match the item numbers of s-haar-kernel-1d as written in the graph. |
| s-haar-partial-sums | EDGE s-dyadic-avg-enn: (vii), plus the definition of E_n whose kernel has row and column integrals 1, giving 2^d by a Schur test for ∏_j(e_N+e_{-N-1}) | Yes. This is what `lintegral_eK_mul` and `lintegral_rpow_Tn_le` do; (iv), (vi) are no longer claimed. |
| p-p1 | NOTE: vector bound s-tensor-vector-bound enters through s-haar-band-decay; Haar bounds s-haar-lp-bounds | Yes. Both nodes are named in the graph on the route (p-p1 to s-p1-forward and s-p1-dual to those nodes); s-haar-band-decay has the edge to s-tensor-vector-bound; s-p1-forward uses s-haar-lp-bounds. The NOTE is prose about the route, so no new DEPS entry is needed. |
| s-tensor-operator | CONSTANT_SCOPE: at most the product of the Schur constants of the k_j; not recorded; no paper constant | Yes (`exists_prod_bound`). |
| s-p1-dual | EDGE s-haar-lp-bounds: (i) gives finite L^p norm at most C‖f‖_p; tails vanish by s-lp-square-calculus (d) | Yes. |
| s-forward-series | NOTE: proof truncates in 𝐧 to a finite set E and keeps every 𝐡; EDGE s-lp-sums: only (a), weights constant times γ^{‖𝐡‖₁} summable | Yes. This is `hasSum_tsum_of_dominated` with the summable weights from `exists_haarL_decay_operators`. |
| s-reverse-series | EDGE s-lp-sums, same wording | Yes. |
| s-k5-tensorize | EDGE s-kernel-band-ops: the definitions of kernelL and bandL; item (a) is needed only to read the conclusion | Yes. The proof of `bandL_kernelL_of_forall` does not use `coeFn_kernelL`/`coeFn_bandL`. |

All eight may be marked REVIEWED with reader-phase3-2026-12-12 as reviewer. No line remains wrong. Not re-checked: the unchanged lines of these records (covered by the first reading), builds and axiom audits.
