FAIL

**Overall verdict: FAIL, repairable. 20 of 26 nodes and all 25 coverage items of the slice pass; 6 nodes need the replacements below.** No statement is false, and the five roots of the slice state exactly what the frozen theorems state. The defects are two missing direct edges, one superfluous edge, one wrong edge reason, and a definition (the product block Δ_𝐧) that stands in the wrong node. The header, the coverage items and `leanref5.json` need no change.

# Slice topology review, Phase 5, slice B

- Reviewer: reviewer-slice-phase5b-2026-12-12. Not the writer and not the extractor (`writer-phase5-2026-12-12`).
- Scope: 26 nodes (twelve definitions, the Haar side of the torus, the three shift lemmas and the steps they use), the 25 items `cov5-*` with source lines in tex:803-955, and the header and introduction of both files. The transference nodes, `c-torus-block-resolution`, `t-t3` and the other 35 items belong to the other reviewer.
- Source re-read: tex:713-1030.
- Lean read: the twelve frozen definitions, the five frozen theorems with their providers in `Internal/`, and, with all proofs, `TorusHaarKernel`, `TorusHaar`, `TorusHaarFunction`, `TorusShifts`, `TorusShiftsHaar`. Parts of `TorusFourier`, `TorusSeries`, `TorusMaximal`, `DyadicIndex`, `TransferenceSeries` and `HaarBlockEstimates`, as far as a node of the slice uses them. I ran no Lean.
- Reviewed bytes (sha256). The two graph files were equal to the live ones when I finished:
  - `DEPGRAPH.md` `a694d8ebc1ec7d5a682487a50845870efde4099bb263b51ed2554af1d018639a`
  - `DEPGRAPH_COVERAGE.md` `71ccd4a76a689cf95cab5e24e519c9cd21b8e930b4010eb0cd498f18770e6f38`
  - `leanref5.json` `2d69416b44a4d30fb88ef23bc0807c52c570b27eb29bf76fb983199710ffe442`
  - `depcheck.txt` `c0532a1c0330e4adf85e6aedda40519010b290032870b2d8377549fbc16552bd`
  - `uses.tsv` `b657ccd25d116eaa549211a5be8a057453df834ead751d1186b71da89737130a`
  - `Fourier_Haar_Multiplers.tex` `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`, the hash in CORPUS
  - `docs/PROPOSAL-PHASE5-2026-12-12.md` `56e7cda4bb53e5edaead493a52dc209f6e03995c1c63a49f8d7c0d22368e956f`
  - `docs/frozen-anchors.json` `be431dd17c5ee5944d5a1738b80a36f49149cf1687ba9cd3bce0393c100a6c6f`, the hash in FROZEN_MANIFEST
- Linter on the snapshot: exit 0 (163 nodes, 703 edges, 201 items). This includes the binding of every frozen node to `docs/frozen-anchors.json`.
- Linter on a scratch copy with every block below applied by script: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (163 nodes, 704 edges, 201 items; no cycle, every node reachable).
- Corrected copies, in `<scratch>/workers/GREV5B/`:
  - `DEPGRAPH.corrected.md` `bd538e686823279afe763e29be342d895d1938382b59c1d216f1f46d38cbf3d0`
  - `DEPGRAPH_COVERAGE.corrected.md` `71ccd4a76a689cf95cab5e24e519c9cd21b8e930b4010eb0cd498f18770e6f38` (unchanged copy)
  - `leanref5.corrected.json` `2d69416b44a4d30fb88ef23bc0807c52c570b27eb29bf76fb983199710ffe442` (unchanged copy)
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.

Severity: **A** = a field, locator, statement or edge reason is wrong or incomplete, or an edge is superfluous. **B** = a direct edge is missing.

Rules used (those of Phases 2 to 4):
- A definition gets a direct edge when the proof of the node opens it, or when it occurs in the node's own statement. A definition that is only carried in a type, or produced by one prerequisite and consumed by another, gets none.
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- SOURCE_CONCLUSION holds the statement; proof text goes to NOTE.

## Roots, compared word by word with Lean

| Root | Frozen theorem | Result |
|---|---|---|
| c-torus-haar-expansion | `torusHaarBlock_ae_eq_sum_torusHaarFunction` | agrees: 1 < p < ∞, all 𝐧 and f ∈ L^p, finite sum over k_j < 2^{n_j-1} (natural subtraction), a.e. equality |
| c-torus-haar-resolution | `torusHaarBlock_resolution` | agrees: four clauses in the same order, each with its own quantifiers |
| l-haarshift | `torusMaximalSum_haar_shiftArray_le` | agrees: C after p and before h ∈ ℤ, Λ, A; the bound on λ is a hypothesis; conclusion (A + C) |
| l-down | `torusMaximalSum_shiftArray_le_add_two` | agrees: h ∈ ℕ; the bound on λ; conclusion (A + 2) |
| l-up | `torusMaximalSum_shiftArray_neg_le` | agrees: C after p and before h ∈ ℕ, Λ, A; no bound on λ; conclusion C (A + 1) |

## Nodes

| Node | Verdict | Lines re-read | Reason |
|---|---|---|---|
| d-torus-measure | PASS | 721, 728 | agrees with Lean: the product of the normalized Haar measures of ℝ/ℤ; d = 0 allowed (R29) |
| d-torus-lp | PASS | 728-738 | agrees with Lean: `Lp ℂ p (torusMeasure d)` |
| d-frequency-block | FAIL A | 721-727 | the conclusion also defines the product Δ_𝐧, which is not in the frozen declaration |
| d-torus-block | FAIL A | 726-728 | agrees with Lean, but Δ_𝐧 is not explained; this is where Lean writes the product |
| d-torus-haar-average | PASS | 285-289, 728-730 | agrees with Lean: `haarAverage` of the periodic lift at the representative in [0,1) |
| d-torus-haar-difference | PASS | 728-730 | agrees with Lean; the NOTE says rightly that ΔH_0 integrates against the Haar measure of ℝ/ℤ itself, so no edge to d-torus-measure |
| d-torus-tensor-haar-difference | PASS | 730-731 | agrees with Lean: composition, first variable outermost |
| d-torus-haar-block | PASS | 728-731 | agrees with Lean; the value 0 in the second case is explained and does not occur for 1 < p < ∞ |
| d-torus-haar-function | PASS | 728-731 | agrees with Lean: real values, factor 2^{(n_j-1)/2}, the factor 1 for n_j = 0 |
| d-torus-maximal-sum | PASS | 224-226, 734-741 | agrees with Lean: supremum over k of the a.e. representative of the sum in L^p |
| d-torus-weak-lp-norm | PASS | 734-741 | agrees with Lean |
| d-shift-array | PASS | 804-807 | agrees with Lean; both remarks in NOTE are true |
| s-unit-haar-ops | PASS | 728-732 | (a), (b) agree with Lean; the DEPS are the ones the proof uses, two of them through the L^p operator form (below) |
| s-torus-haar-line | PASS | 728-732 | (a)-(d) agree with Lean; every hypothesis is discharged by the direct DEPS |
| s-torus-haar-norms | PASS | 734-741, 853-872 | both equivalences agree with Lean, same A on both sides; NOTE states the replacement of (loc) |
| s-torus-haar-kernel | PASS | 728-731 | (a)-(c) agree with Lean; NOTE is open about the second private copy of the kernel identity |
| s-torus-dilation | PASS | 835-851, 892-893 | (a)-(c) agree with Lean; the hypotheses on B_n are those of the abstract lemma |
| e-haardil | FAIL B | 835-842 | statement right; `d-torus-measure` is opened in the proof and missing |
| e-trigdil | FAIL A | 886-892 | statement right; the reason of the edge to `s-cell-index` names facts that this node proves itself |
| s-line-haar-shift-up | PASS | 853-872 | identity of arrays and the bound A + C agree with Lean; C is fixed before r, Λ, A |
| s-array-bound | FAIL A | 812-818 | statement right; the edge to `d-frequency-block` is superfluous |
| c-torus-haar-expansion | PASS | 728-731 | agrees word for word with the frozen theorem; finite sum, index set as in Lean |
| c-torus-haar-resolution | PASS | 728-732 | the four clauses agree with the frozen theorem; (iii) for all f, g ∈ L^p (R32) |
| l-haarshift | PASS | 827-873 | agrees with the frozen theorem; NOTE names the added hypothesis and the part of the proof that differs |
| l-down | PASS | 881-894 | agrees with the frozen theorem; the constant is the number 2 |
| l-up | FAIL B | 900-954 | statement right; `s-torus-multiplier` is used for A = ∞, f = 0 and missing |

### The mechanical dependency check

I looked at every hit of `depcheck.txt` for the slice. Two are findings: `e-haardil` ← d-torus-measure and `l-up` ← s-torus-multiplier. The superfluous edge of `s-array-bound` is not in the list, because the script also counts an occurrence of `frequencyBlock` in a type. The others need no edge, or the edge in the graph is right:

- `s-unit-haar-ops`, "c-haar-resolution and s-haar-block-ops not in Lean": Lean uses `hasSum_haarL`, the same sum for the operators `haarL`. The graph reaches it as c-haar-resolution together with haarBlock = haarL from s-haar-block-ops. Both edges are right.
- `s-torus-haar-line` ← d-dyadic-interval, d-dyadic-left: the intervals come through s-unit-haar-ops (a); only measurability is used besides.
- `s-torus-haar-norms` ← d-lp-space, d-torus-lp, d-torus-measure, s-tensor-operator, d-dyadic-interval: types, or the definition of `haarL`.
- `s-torus-haar-kernel` ← d-dyadic-interval: comes from the private second copy of the identity of s-haar-mother-kernel, which the NOTE mentions.
- `s-torus-dilation` ← s-torus-multiplier: only the name `torusChar` for the class of a character.
- `e-haardil` ← d-dyadic-left: the left end point of I_n(x) is part of the grid statement covered by d-dyadic-interval, as in the reviewed node s-dilation-shift. d-torus-lp: type.
- `e-trigdil` ← d-torus-lp, d-torus-measure: types.
- `s-line-haar-shift-up`, "s-haar-lp-bounds not in Lean": the private lemma `line_bound_neg` takes the constant as a hypothesis, and l-haarshift supplies it. The node states the result with this constant, so the edge is right, and l-haarshift needs none of its own.
- `c-torus-haar-resolution` ← d-torus-haar-function: passed from s-torus-haar-kernel to c-torus-haar-expansion, not opened.
- `l-haarshift` ← d-haar-block, d-maximal-sum, the weak norms: passed between prerequisites.
- `l-down` ← l-haarshift: three elementary lemmas on `shiftArray` and on the index type, listed under both nodes; they belong to d-shift-array and d-torus-maximal-sum.
- `l-up` ← d-frequency-block, d-torus-haar-block, d-torus-weak-lp-norm: types, or passed between prerequisites.

## Header

- Title and ROOTS: right. 19 roots, the 12 older ones and 7 new ones.
- CONVENTIONS R29 to R35: agree with `docs/PROPOSAL-PHASE5-2026-12-12.md`, section on rulings. One phrase in R35 could be better (optional wording).
- EXTERNAL_POLICY: right. tex:798-800 cites Zygmund for the periodic Littlewood-Paley inequality, tex:908-909 uses the Riesz projections, and neither enters the graph. The report of the linter shows no external leaf.
- Introduction of Phase 5: the counts agree (19 anchors and 25 intermediate nodes, 44 new records), all 17 modules and 7 providers exist, and the description of the proofs is right. "No older record was changed" is true: the 119 older nodes and 141 older items have the same text as the final Phase 4 copies, and only their review status and reviewer lines were filled in since then.
- Introduction of `DEPGRAPH_COVERAGE.md`: right. 60 new items; no older item changed.
- Coverage of tex:713-1006: every nonblank line lies in an item, except the six lines 834, 873, 885, 894, 954 and 1006, which contain only `\begin{proof}` or `\end{proof}`. The older part treats such lines in the same way. No change needed.

## Coverage

All 25 items pass. "Right" below means that the disposition, the listed nodes and the span agree with the source and the graph.

| Item | Verdict | Lines re-read | Reason |
|---|---|---|---|
| cov5-shift-definition | PASS | 804-807 | USED: convention λ_k(𝐦) = 0 off ℕ^d and both directions are in d-shift-array |
| cov5-shift-use-in-t2 | PASS | 807-810 | NOT NEEDED: motivation only; t-t3 has no edge to a shift lemma |
| cov5-normalization | PASS | 812-814 | NOT NEEDED: true; the bound on λ is a hypothesis of l-haarshift and l-down (source-findings 9) |
| cov5-geq1 | PASS | 813-818 | USED in part: the test on a character is s-array-bound; the test on a Haar function has no node |
| cov5-finite-arrays | PASS | 819-821 | REPLACED: the truncation to {0,…,N}^d is in the proof of s-line-maximal-from-torus, the limit is s-weak-norm (f) |
| cov5-one-coordinate | PASS | 823-825 | NOT NEEDED: the lemmas are stated for d = 1 (R34) |
| cov5-haarshift | PASS | 827-833 | USED: with the bound on λ |
| cov5-sigma-h | PASS | 835-837 | USED; the slip "m-h" for "m+h" is real (source-findings 13) |
| cov5-haardil | PASS | 838-842 | USED: three relations, e-haardil (a)-(c) |
| cov5-haarshift-down-proof | PASS | 842-851 | USED: s-torus-dilation (c) is this argument; the loss is 2 |
| cov5-loc | PASS | 853-861 | REPLACED: no localization in Lean |
| cov5-haarshift-up-integration | PASS | 862-870 | REPLACED; the lost factor is real (source-findings 10) |
| cov5-haarshift-up-last-term | PASS | 870-872 | REPLACED: the correction term is λ_k(0) 1_{n<r}, bounded by s-haar-lp-bounds (iii) |
| cov5-fwdper | PASS | 875-880 | REPLACED: first and third implication of t-t3 |
| cov5-down | PASS | 881-884 | USED: with the bound on λ |
| cov5-trigdil | PASS | 886-892 | USED: three relations, e-trigdil (a)-(c) |
| cov5-down-conclusion | PASS | 892-893 | USED: s-torus-dilation (c) again |
| cov5-decimation-idea | PASS | 896-899 | NOT NEEDED: no decimation in Lean |
| cov5-up | PASS | 900-906 | USED: every array, one constant for all h (R35) |
| cov5-riesz-projections | PASS | 907-911 | REPLACED: orthant projections on ℝ^d; the source gives no reference here, as the item says |
| cov5-decimation-operators | PASS | 913-919 | NOT NEEDED |
| cov5-decimation-identity | PASS | 921-935 | NOT NEEDED |
| cov5-up-conclusion | PASS | 937-946 | REPLACED: t-t3 twice and l-haarshift once, as in `torusBlock_shift_up` |
| cov5-up-remaining-terms | PASS | 947-952 | NOT NEEDED: belongs to the decimation |
| cov5-up-iteration | PASS | 952-953 | REPLACED: no iteration; one constant |

Optional wording, not failures. These are **not** in the corrected copies:
- R35 in CONVENTIONS: "one constant C(A+1) serves all h >= 0" should be "one constant C, in the bound C(A+1), serves all h >= 0".
- `s-unit-haar-ops`: the title announces U_𝐧 = ∑_{𝐚^+ = 𝐧} ΔH_𝐚. The conclusion gives it only as the case λ = indicator of 𝐧. NOTE could say that Lean uses the `haarL` form `hasSum_haarL` of c-haar-resolution. The quantifier field omits d and p.
- `s-torus-haar-kernel` (b): "so h_{𝐧,𝐤} f is integrable" is an inference; "and h_{𝐧,𝐤} f is integrable" would do.
- `s-line-haar-shift-up`, NOTE: ‖Λ‖ ≤ 1 is also used for the convergence of the series, not only for the correction term.
- `e-haardil`, NOTE and `cov5-sigma-h`: the slip in tex:836-837 is source-findings 13 and could be cited.
- `l-haarshift`, NOTE: by source-findings 14 the additive constant is not needed for h ≥ 0 (by hand, not in Lean).
- `cov5-finite-arrays`: "finite arrays occur only in s-line-maximal-from-torus" is meant for the reduction to finite arrays. s-torus-series bounds finite sums ∑_{𝐧∈E} λ(𝐧) 𝒯_𝐧 f as well.

For the other slice: `s-cell-index` (a) uses Δ_𝐧 and has d-frequency-block as its only prerequisite. After the first block below the product is explained there only in the NOTE. I suggest adding "Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d}" to the hypotheses of `s-cell-index`. I did not change that record.

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite, or is added when marked **ADD**. **DROP** removes the edge to the prerequisite that it names. The marks stand in the line before the block. Fields not shown stay.

### d-frequency-block
**A.** The conclusion has a clause that is not in the frozen declaration: `frequencyBlock` defines Δ_n for one integer n only. The product Δ_𝐧 stands at tex:726-727, outside STATEMENT_SOURCE (L721-L726), and in Lean it is written out inside `torusBlock`. The clause moves to NOTE.
```text
SOURCE_CONCLUSION: frequencyBlock n is the finite set of integers {0} for n = 0 and {j : -2^n < j < 2^n, 2^{n-1} ≤ ‖j‖} for n ≥ 1, ‖·‖ the absolute value
NOTE: These half-open blocks are closed at the end near 0, while the blocks D_𝐧 of Section 1 (d-dyadic-rectangle) are closed at the outer end. The two are compared, off the integers, in s-cell-index. The partition of ℤ is also proved there; the cardinality 2^n (tex:726) is not used. The product block Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d} (tex:726-727) is not a separate declaration; it is written out in d-torus-block as Fintype.piFinset (i ↦ frequencyBlock (n_i)).
```

### d-torus-block
**A**, goes with the previous block. The sum runs over Δ_𝐧, and neither this conclusion nor the hypotheses say what Δ_𝐧 is. This is the declaration that writes the product out.
```text
SOURCE_CONCLUSION: torusBlock 𝐧 f = ∑_{𝐣 ∈ Δ_𝐧} f^(𝐣) · e_𝐣 as an element of L^p(𝕋^d), a finite sum over the product block Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d} (Fintype.piFinset of the sets frequencyBlock (n_i)), where f^(𝐣) = ∫ e^{-2πi 𝐣·𝐱} f(𝐱) d𝐱 is the Fourier coefficient (UnitAddTorus.mFourierCoeff) and e_𝐣 is the class of the character e^{2πi 𝐣·𝐱}
```

### e-haardil
**B.** `measurePreserving_circleEmb` (TorusShiftsHaar.lean:42) opens `torusMeasure 1` as a product measure with one factor. The proof uses it in all four items: the slice of f is integrable (`integrable_circleSlice`), σ_h passes to slices (`circleSlice_dil`), and the mean of the slice is ∫ f over 𝕋^1 (`eLpNorm_torusHaarBlock_zero_le`). No prerequisite states this fact.

**ADD** the edge to `d-torus-measure`, with the new DEPS line.
```text
DEPS: s-torus-dilation, s-torus-haar-line, d-torus-haar-block, d-torus-tensor-haar-difference, d-torus-haar-difference, d-torus-haar-average, d-torus-measure, d-haar-average, d-dyadic-interval
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L838-L842 | opened for d = 1: it is the Haar measure of ℝ/ℤ, so f as a function on ℝ/ℤ is defined a.e. and integrable, and its mean there, ΔH_0 f, is the integral of f over 𝕋
```

### e-trigdil
**A.** The reason ascribes to s-cell-index two facts that it does not state. ν(2^h j) = ν(j) + h is the private lemma `freqIndex_two_pow_mul`, which the leanref entry of e-trigdil itself lists, and ν(j) ≥ 1 for j ≠ 0 is the private `one_le_freqIndex`. What is used from the prerequisite is item (a) and the definition of ν.
```text
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L887-L888 | (a): j ∈ Δ_n ⟺ ν(j) = n; from the definition of ν by binary digits this node proves ν(2^h j) = ν(j) + h for j ≠ 0, and ν(j) = 0 only for j = 0
```

### s-array-bound
**A** (superfluous edge). `enorm_array_le` never opens `frequencyBlock`. That Δ_n is not empty and that j ∈ Δ_m means ν(j) = m come from s-cell-index (a), and the membership goes to s-torus-multiplier (b). Δ_n does not occur in the statement of the node either.

**DROP** the edge to `d-frequency-block`, with the new DEPS line.
```text
DEPS: s-torus-multiplier, s-cell-index, d-torus-maximal-sum, d-torus-block, d-torus-measure
```

### l-up
**B.** For A = ∞ the node s-array-bound gives nothing. Then the claim is trivial unless f = 0, and for f = 0 `torusBlock_shift_up_of_all` (TorusShiftsHaar.lean:468-486) needs 𝒯_𝐧 0 = 0, which it takes from `torusBlock_eq_torusMultiplier`, that is, from s-torus-multiplier. The reason of the s-array-bound edge ("if A < ∞") shows that the case exists, but no edge covers it.

**ADD** the edge to `s-torus-multiplier`, with the new DEPS line.
```text
DEPS: d-shift-array, d-torus-maximal-sum, d-torus-block, d-torus-lp, d-torus-measure, t-t3, l-haarshift, s-array-bound, s-torus-multiplier
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L900-L906 | (a), (b): 𝒯_𝐧 is linear, so 𝒯_𝐧 0 = 0; this settles A = ∞, f = 0, the one case that s-array-bound does not reach and that is not trivial
```

## Coverage replacements

None.

## Corrected entries of leanref5.json

None. For each node of the slice `decl` and `also` together state the node, and every declaration exists in the named files. The notes on private declarations are right. A preference: the note of `c-torus-haar-resolution` could say that its other declarations are in TorusHaar.lean and TorusHaarFunction.lean.

```json
{}
```

## Not checked

- I ran no Lean and no build. That the sources compile, the axioms used, and the ABI hashes are taken from the manifest and the earlier audits.
- I did not review the nodes and items of the other slice. I read `t-t3`, `c-torus-block-resolution` and the transference nodes only as context.
- The statements of the older prerequisites (Phases 1 to 4) were taken as reviewed. I compared only their conclusions with the uses in this slice.
- `s-haar-lp-bounds` and `c-haar-resolution` in their Lean form were read as statements, not again as proofs.
- Source-findings 9, 10, 13 and 14 rest on arguments by hand. I checked 10, 13 and 14 by hand, but not the counterexamples in 9.
