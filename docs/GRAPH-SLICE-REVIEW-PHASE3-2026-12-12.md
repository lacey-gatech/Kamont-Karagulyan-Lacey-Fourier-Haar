FAIL

**Overall verdict: FAIL, repairable — 32 of 51 nodes and all 71 coverage items pass; 19 nodes need the replacements below.** All five roots state exactly what the frozen theorems state. One node statement is false as written, in one item (`s-dyadic-avg-enn` (v), a missing measurability hypothesis). The other defects are missing direct edges, wrong locators, facts that are used but not stated, and small misstatements of hypotheses or constants.

# Slice topology review, Phase 3

- Reviewer: reviewer-slice-phase3-2026-12-12. Not the writer and not the extractor (`writer-phase3-2026-12-12`).
- Scope: the 51 nodes and 71 coverage items with that extractor. The 40 older nodes were context only.
- Source re-read: tex:196-231, 381-400, 470-667; for context the rest of tex:180-469, in particular 263-309 and 405-414.
- Lean read: statements under `FourierHaarMultipliers/Frozen/` and of the library modules, including `HaarPartialSums`, `TransferenceSeries` and `KernelSquareFunction`, which landed during the review. Their theorems agree with the stub sections X, Z, A (`tendsto_sum_box_haarL` differs only in binding `d` explicitly). I also looked at a few proof bodies (the three late modules, `TransitionVectorBound`, `TensorOperator`, `LpDilation`, `Internal/TransferenceReverse`) to confirm which edges are direct. The verdicts rest on the statements and the mathematics; where a Lean proof decided between two routes, the text says so.
- Reviewed bytes: snapshot `DEPGRAPH.md` sha256 `babf9c4d0c3255d4…`, `DEPGRAPH_COVERAGE.md` sha256 `7398f2e9148ad3f9…`.
- Linter on the snapshot as given: exit 1, only because `docs/frozen-anchors.json` was resealed after the snapshot (`68fcff4891d2ba32…` now, `e2117070440c1052…` in the snapshot header). With that one hash updated in a scratch copy: exit 0 (91 nodes, 297 edges, 115 items). The live `DEPGRAPH.md` differs from the snapshot in this hash only.
- Linter on a scratch copy with every block below applied by script: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (91 nodes, 316 edges, 115 items, no cycle, every node reachable).
- The replacements are my text. Someone else (the global reviewer) should check them. I marked nothing REVIEWED.

Severity: **A** = a source field, locator, statement or premise discharge is wrong or incomplete. **B** = a direct edge is missing.

Rules used:
- A definition gets a direct edge when the proof of the node opens it, even if it is reachable another way (Phase 2 rule).
- An edge locator cites the place where the *target* uses the prerequisite. A locator that cites only the prerequisite's own definition is an A. Locators inside the target's theorem environment are accepted, so `t-t2-reverse` may cite tex:573-574 and 579.

## Roots, compared word by word with Lean

| Root | Frozen theorem | Result |
|---|---|---|
| c-haar-resolution | `hasSum_haarBlock` | agrees: clauses (a), (b), (c), `1 < p < ∞`, no constant |
| p-p1 | `exists_haarBlock_sum_decay` | agrees: γ after (δ,p,p′), before d, μ, ν; C before K, B, S, S′, 𝐡; `‖A‖ + ‖A′‖ ≤ C·B·γ^{‖𝐡‖₁}`. Only PROOF_SOURCE is wrong |
| t-t2-forward | `maximalSum_le_haar` | agrees: summability clause, then ∀ A ∈ [0,∞] strong and weak, `C·B·A`. One edge is missing |
| t-t2-reverse | `haar_le_maximalSum` | agrees: the three extra hypotheses come after `IsSubordinate`; C does not depend on S |
| cor-c-smooth | `exists_isSubordinate_tensorKernelOperator` | agrees: K5) at the one p, no K6), one constant C in both roles |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-lp-space | PASS | 498-499 | L^p(ℝ^d) for ℂ-valued functions |
| d-lp-family | PASS | 498-499 | bounded operators indexed by ℤ^d |
| d-tensor-haar-difference | PASS | 477-479 | composition, first variable outermost (R14) |
| d-haar-block | PASS | 201-202, 477-479 | the L^p element; departure from tex:201-202 is stated |
| d-tensor-kernel-operator | PASS | 472-477 | product kernel, integral in 𝐲 |
| d-band-operator | PASS | 493-497 | sum over ‖𝐣‖_∞ ≤ ν |
| d-square-function | PASS | 503-506 | [0,∞]-valued |
| d-is-subordinate | PASS | 498-508 | all seven fields agree with Lean; R15-R17 stated |
| d-dilation-covariant | PASS | 509-511 | a.e. form of σ_𝐡^{-1}S_{𝐧+𝐡}σ_𝐡 = S_𝐧 |
| d-maximal-sum | PASS | 579 | sup over k of the norms of the L^p sums |
| d-weak-lp-norm | PASS | 228-231 | quasi-norm of L^{p,∞} |
| c-haar-resolution | PASS | 211-214 | see roots |
| p-p1 | FAIL A | 523-569 | PROOF_SOURCE runs into the remark |
| t-t2-forward | FAIL B | 571-624 | `s-haar-block-ops` missing |
| t-t2-reverse | PASS | 580-585, 626-643 | see roots; all ten edges are direct |
| cor-c-smooth | PASS | 646-667 | see roots; all fourteen edges are direct |
| s-max-theorem | FAIL A | 381-394 | edge cites the definition's own site |
| s-positive-kernel-sq | PASS | 387-394, 556-561 | 2a, 2b, 2c with the constants of Lean |
| s-dyadic-avg-enn | FAIL A | 285-289 | (v) is false without measurability of φ; one locator |
| s-dyadic-avg-hilbert | PASS | 285-289, 542 | each item has its own hypotheses |
| s-stein | FAIL A+B | 387-400 | PROOF_SOURCE; `d-dyadic-interval` missing |
| s-two-point | PASS | 396-400 | statement and constant agree with Lean |
| s-haar-square-upper-le2 | PASS | 396-400 | as above |
| s-haar-sum-lower-le2 | PASS | 396-400 | as above |
| s-haar-lower-le2 | PASS | 396-400 | as above |
| s-haar-duality | PASS | 396-400 | as above |
| s-haar-lp-upper | PASS | 396-400 | 1 < p < ∞, C(p), Hilbert-valued |
| s-haar-lp-lower | PASS | 396-400 | as above |
| s-tk-row-point | PASS | 405-414, 552-557 | condition on q and the rate ρ(δ,q) agree |
| s-tk-col-copoint | FAIL B | 552-557 | `s-enn-transfer` and `s-max-theorem` missing |
| s-tk-vector-bound | PASS | 552-561 | c before μ, C before K; no dependence on ι |
| s-tensor-operator | FAIL A | 472-483 | absolute convergence is consumed but not concluded |
| s-tensor-calculus | PASS | 477-483 | provable from its one edge once that conclusion is added |
| s-haar-kernel-1d | FAIL A+B | 301-309, 477-486 | the kernel of ΔH_n is promised, not stated; μ > 0 is not needed |
| s-haar-block-ops | FAIL A | 477-480, 542 | the premise of `s-tensor-calculus` (e) is not discharged |
| s-kernel-band-ops | FAIL A | 472-486, 493-497, 547-550 | two edge locators, STATEMENT_SOURCE, μ > 0 |
| s-tensor-vector-bound | FAIL A+B | 483-491, 552-561 | two edges missing, one locator |
| s-tensor-lp-square | FAIL A | 396-400, 477-480, 542-546 | one edge locator |
| s-lp-square-calculus | FAIL A | 558-562 | (f) claims more than Lean |
| s-lp-sums | PASS | 615-624 | constants and exponents agree |
| s-haar-lp-bounds | PASS | 212-213, 542-546 | (i)-(iii) agree |
| s-haar-band-decay | PASS | 547-555 | c(δ,p), C(d,μ,δ,p,ν) |
| s-haar-partial-sums | FAIL B | 211-214, 595-599 | four edges missing; the bound 2^d has no source |
| s-dilation-shift | FAIL A+B | 509-515, 588-593 | one locator; the definitions opened in (i) |
| s-p1-forward | PASS | 523-562 | provable from its seven edges |
| s-p1-dual | FAIL A | 498-508, 523-540 | NOTE misreads the source; mathematics correct |
| s-maximal-shift-sum | PASS | 609-624 | same as `maximal_le_of_hasSum_shift` |
| s-forward-series | FAIL B | 595-617 | premise `d-kernel-conditions` missing |
| s-reverse-series | FAIL A+B | 626-643 | quantified constant that does not occur; one edge not direct, two missing |
| s-kernel-square-function | FAIL B | 659-666 | `s-tensor-operator` missing |
| s-k5-tensorize | PASS | 649-659 | one-dimensional K5) at the same p |

## Coverage

All 71 items pass. I compared the manifest line by line with tex:196-231, 381-400 and 470-667. Every theorem-like unit, reused display, citation and proof paragraph has exactly one disposition. The only lines without an item are `\begin`/`\end` lines, connecting words (tex:529, 600) and the heading tex:470.

| Items | Verdict | Reason |
|---|---|---|
| tex:196-232 (13 items) | PASS | T1 and the Fourier family 𝒯_𝐧 are needed by no root, so the EXCLUDED reasons are true; ΔH_𝐧, ∑ΔH_𝐧 = I, ℋ*_Λ and weak L^p map to the right nodes |
| tex:387-400 (2 items) | PASS | the graph has no external leaf for (u41) or (y21); the listed nodes do replace them |
| tex:472-483 (4 items) | PASS | prodker is `s-kernel-band-ops` (c) |
| tex:493-521 (13 items) | PASS | (S1), (S2), the adjoints, covariance, Fatou and the dense subspace have the right dispositions |
| tex:523-569 (13 items) | PASS | the remark tex:565-569 is correctly EXCLUDED |
| tex:571-643 (17 items) | PASS | forward and reverse displays map to the right series node |
| tex:646-667 (9 items) | PASS | the reasons for K6), (y27) and the citations are true |

Optional wording, not failures:
- `cov3-c-smooth-iterate-adjoints` names only the bound for (K^T, p′). `IsSubordinate` also needs (K^T, p) and (K, p′), on the intersection (R16).
- `cov3-k6` could add the reason inside the graph: K6) is the case d = 1, p = 2 of `s-kernel-square-function`.
- tex:470 is the only subsection heading of Section 3 without an item (tex:493 and 571 have one).

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite, or is added. An edge whose prerequisite is not in the new DEPS is deleted. Fields not shown stay.

### p-p1
The proof ends at tex:563. tex:565-569 is the remark, which has its own item `cov3-p1-remark`.
```text
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L536-L563
```

### t-t2-forward
ℋ*_Λ is stated with `haarBlock`, which is a map of L^p. `s-maximal-shift-sum` needs a family of bounded operators, and `s-dilation-shift` (i) is about `haarL`. The bridge haarBlock = haarL is `s-haar-block-ops` (a), and no edge records it.
```text
DEPS: p-p1, s-forward-series, s-maximal-shift-sum, s-dilation-shift, s-haar-block-ops, d-is-subordinate, d-maximal-sum, d-weak-lp-norm, d-haar-block, d-kernel-conditions
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L588-L592 | (a): haarBlock 𝐧 = haarL 𝐧, so the blocks of ℋ*_Λ form a family of bounded operators, to which s-maximal-shift-sum and the covariance of s-dilation-shift apply
```

### s-max-theorem
The edge cites tex:381-385, the definition's own site.
```text
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L387-L394 | M_q of a [0,∞]-valued φ is the maximal function (r24) with φ for ∣f∣ (ruling R7)
```

### s-dyadic-avg-enn
Lean assumes φ a.e.-measurable in (v) and (vi). The node does not.
- (v) is false without it. Split [0,1) into disjoint sets A_1, A_2, … such that every finite union has inner measure 0 (Vitali translates). Let φ = 1/n on A_n, let ψ = ∞ on [0,1), and take both to be 0 elsewhere. The integral is the lower integral, as in Lean. Then E_0φ = 0 on [0,1), so ψ·E_0φ = 0, but φψ = ∞ on [0,1) and E_0(φψ) = ∞.
- (vi) is true without it, but claims more than Lean.

The edge to `d-maximal-function` cites the definition's own site.
```text
SOURCE_CONCLUSION: (i) E_nφ is measurable for every φ; (ii) E_nφ(y) = E_nφ(x) for y ∈ I_n(x); (iii) ∫E_nφ·ψ = ∫φ·E_nψ for a.e.-measurable φ, ψ; (iv) ∫E_nφ = ∫φ for a.e.-measurable φ; (v) E_n(φψ) = ψ·E_nφ for a.e.-measurable φ if ψ is constant on the generation-n intervals; (vi) Jensen (E_nφ)^p ≤ E_n(φ^p) pointwise, for a.e.-measurable φ and p ≥ 1; (vii) E_nφ(x) ≤ 2 Mφ(x) pointwise for all n, x
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L285-L289 | (vii) compares E_n with the maximal function M = M_1 (enlarge [a,b) to an open interval)
```

### s-stein
PROOF_SOURCE cites (y21), tex:396-400, while the statement and all four edges cite (u41), tex:387-394, which this node replaces. The proof also opens I_n(x): it uses the symmetry of 2^n 1_{I_n(x)}(t), its joint measurability and |I_n(x)| = 2^{-n}.
```text
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
DEPS: s-positive-kernel-sq, s-max-theorem, s-dyadic-avg-enn, s-dyadic-avg-hilbert, d-dyadic-interval
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L387-L394 | the kernel 2^n 1_{I_n(x)}(t) is opened: t ∈ I_n(x) iff x ∈ I_n(t), joint measurability, and ∣I_n(x)∣ = 2^{-n} (rows and columns 1)
```

### s-tk-col-copoint
`s-approx-id` is stated for ℂ-valued g. It is applied to Mw, which is [0,∞]-valued and may be ∞. `s-enn-transfer` makes this step, as in `s-tk-row-point`, and it needs Mw measurable, which is the first clause of `s-max-theorem`. The `d-dyadic-interval` edge must also name the step E_lw ≤ c·Mw.
```text
DEPS: d-kernel-conditions, d-transition-kernel, d-dyadic-interval, s-approx-id, s-enn-transfer, s-max-theorem, d-maximal-function
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the two averages are over I_n(x) and I_{n-1}(x); Tonelli moves them onto w, and I_l(u) lies in an open interval of comparable length, so E_lw ≤ c·Mw
EDGE: s-enn-transfer | Fourier_Haar_Multiplers.tex#S3@L552-L555 | extends s-approx-id from ℂ-valued g to the [0,∞]-valued function Mw
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S3@L552-L555 | only its first clause: Mw is measurable, as s-enn-transfer requires
```

### s-tensor-operator
`s-tensor-calculus` has this node as its only prerequisite. Its Fubini arguments, (a), (b) and (e), need ∫∏|k_j||f| < ∞ for a.e. 𝐱. The node mentions this only in NOTE. Lean proves it (private lemma `ae_lintegral_kernel_lt_top`).
```text
SOURCE_CONCLUSION: (a) the transpose, the composition (k∘l)(x,z) = ∫k(x,y)l(y,z)dy and finite sums of Schur kernels are of Schur class; (b) for f ∈ L^p the integral ∫ (∏_j |k_j(x_j,y_j)|) |f(y)| dy is finite for a.e. x, the function x ↦ ∫ (∏_j k_j(x_j,y_j)) f(y) dy lies in L^p, and the map is a bounded linear operator tensorL p k of L^p(ℝ^d) that agrees a.e. with it; (c) the integral operator depends only on the a.e.-class of f (everywhere in x), and changing each k_j on a null set of ℝ^2 (a.e. x, a.e. y) changes it only a.e.
```

### s-haar-kernel-1d
1. The title promises "the kernel of ΔH_n", but no item says that haarKernel n represents ΔH_n. This is the premise of `s-tensor-calculus` (e) and no node discharges it. Lean has it as `integral_haarKernel_mul` and `integrableOn_of_integrable_haarKernel_mul`. It is item (vii) below, with the two definitions it opens.
2. "μ, δ > 0" should be "δ > 0". Lean needs only that, and `s-k5-tensorize` uses item (iv) without assuming μ > 0.
3. The `d-dyadic-interval` edge cited tex:477-479, where I_n(x) does not occur.
```text
SOURCE_HYPOTHESES: haarKernel n x y = 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y) ∈ ℂ; δ > 0 for items (iii)-(vi); K satisfies K1)-K4) with (μ,δ); h, n, m ∈ ℤ; K^T_n(x,y) = K_n(y,x); φ : ℝ → ℂ in item (vii)
SOURCE_CONCLUSION: (i) haarKernel n is of Schur class and symmetric; (ii) (haarKernel m ∘ haarKernel n)(x,z) = haarKernel n (x,z) if m = n and 0 otherwise; (iii) K^T satisfies K1)-K4) with the same (μ,δ); (iv) every K_n is of Schur class; (v) (haarKernel n ∘ K_{n+h})(x,t) = K_{h,n}(x,t) and (K_{n+h} ∘ haarKernel n)(x,t) = K^T_{h,n}(t,x), where K^T_{h,n} is the transition kernel of the family K^T; (vi) the transition kernels K_{h,n} are of Schur class; (vii) if s ↦ haarKernel n (x,s) φ(s) is integrable then φ is integrable on I_{n-1}(x) and ∫ haarKernel n (x,s) φ(s) ds = ΔH_nφ(x)
DEPS: s-tensor-operator, d-kernel-conditions, d-transition-kernel, d-dyadic-interval, d-haar-difference, d-haar-average
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L307-L308 | haarKernel n is written with I_n(x) and I_{n-1}(x); the proofs use their nesting, symmetry and lengths
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L307-L307 | item (vii): the two terms of haarKernel n are the terms H_n and H_{n-1} of ΔH_n
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L307-L307 | item (vii): H_n and H_{n-1} are opened to averages over I_n(x) and I_{n-1}(x)
```

### s-haar-block-ops
The `d-haar-difference` edge asserts that ΔH_{n_j} is the integral operator with kernel haarKernel, which no node proved. The fact is now `s-haar-kernel-1d` (vii), and the edges must say so.
```text
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L477-L480 | the operators O_j = ΔH_{n_j} to which s-tensor-calculus (e) is applied
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L477-L480 | (i), (ii): haarKernel is Schur, symmetric, and haarKernel m ∘ haarKernel n = δ_{mn} haarKernel n; (vii): haarKernel n represents ΔH_n, the premise of s-tensor-calculus (e)
```

### s-kernel-band-ops
1. Two edges cite the prerequisites' own definitions (tex:472-477, 493-497).
2. Item (c) is (prodker), tex:483-486, which STATEMENT_SOURCE leaves out.
3. "μ, δ > 0" should be "δ > 0", as in `s-haar-kernel-1d`.
```text
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L480-L486
SOURCE_HYPOTHESES: 1 < p < ∞ with p' conjugate; d ∈ ℕ; δ > 0; K satisfies K1)-K4) with (μ,δ); ν ∈ ℕ; 𝐧, 𝐡 ∈ ℤ^d; f ∈ L^p, g ∈ L^{p'}; kernelL p K 𝐧 = tensorL p (K_{n_j})_j; bandL p K ν 𝐧 = ∑_{𝐢 ∈ {-ν,…,ν}^d} kernelL p K (𝐧+𝐢)
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L480-L483 | (a): kernelL is the operator 𝒰_𝐧
EDGE: d-band-operator | Fourier_Haar_Multiplers.tex#S3@L547-L550 | (a), (b): bandL is the band sum 𝒰^±_𝐧
```

### s-tensor-vector-bound
K1)-K4) is a hypothesis of the node and the premise of `s-tk-vector-bound`, but there is no edge. Freezing the other coordinates uses the joint measurability of K_{h,n}, which opens its definition (Phase 2 ruling for `e-pointd`). The `d-tensor-kernel` edge cites the definition's own site.
```text
DEPS: s-tk-vector-bound, d-tensor-kernel, d-transition-kernel, d-kernel-conditions
EDGE: d-tensor-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L557 | ∏_j∣K_{h_j,n_j}(x_j,t_j)∣ is the absolute value of the product kernel K_{𝐡,𝐧} of (prodker)
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L557 | the factors K_{h_j,n_j} are jointly measurable, so Tonelli applies one coordinate at a time
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L552-L557 | premise: K satisfies K1)-K4)
```

### s-tensor-lp-square
The edge cites tex:477-480, the definition's own site.
```text
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S3@L542-L546 | the operators ΔH_𝐧 acting in the separate variables
```

### s-lp-square-calculus
Lean states (f) for F_𝐧 ∈ L^p and G_𝐧 ∈ L^{p′}. The node states it for all a.e.-measurable families. That is true, since an infinite right side is trivial, but it is more than Lean proves.
```text
SOURCE_CONCLUSION: (a) sq F is a.e.-measurable and sq(F_{·+𝐡}) = sq F; (b) ‖F_𝐧‖ ≤ ‖G_𝐧‖ a.e. for all 𝐧 gives ‖sq F‖_p ≤ ‖sq G‖_p; (c) if ∫(∑_{𝐧∈E}‖F_𝐧‖^2)^{p/2} ≤ B^p for every finite E then ‖sq F‖_p ≤ B, and ∫(∑_E ‖F_𝐧‖^2)^{p/2} = ‖sq(F·1_E)‖_p^p; (d) ‖sq F‖_p < ∞ implies ‖sq(F·1_{E^c})‖_p → 0 along the finite sets E; (e) Minkowski: ‖F_𝐧‖ ≤ ∑'_i ‖G_{i,𝐧}‖ a.e. for all 𝐧 gives ‖sq F‖_p ≤ ∑'_i ‖sq G_i‖_p over a countable family; (f) if F_𝐧 ∈ L^p and G_𝐧 ∈ L^{p'} for all 𝐧 then ‖∑_{𝐧∈E}∫F_𝐧G_𝐧‖ ≤ ‖sq(F·1_E)‖_p ‖sq G‖_{p'}; (g) for F ∈ L^p, if ‖∫Fg‖ ≤ A‖g‖_{p'} for all g ∈ L^{p'} then ‖F‖_p ≤ A
```

### s-haar-partial-sums
The box sum is the operator with kernel ∏_j(e_N − e_{−N−1}). This uses the formula of haarKernel and its Schur class (`s-haar-kernel-1d`), the box-sum identity (`s-tensor-calculus` (c)), the a.e. representation (`s-tensor-operator`) and e_N = 2^N 1_{I_N(x)} (`d-dyadic-interval`). The uniform bound 2^d, used in the density step, is in no edge text, and `s-tensor-operator` does not track norms. It follows from `s-dyadic-avg-enn` (iv) and (vi) in each variable.
```text
DEPS: s-haar-block-ops, s-haar-kernel-1d, s-tensor-calculus, s-tensor-operator, s-max-theorem, s-dyadic-avg-enn, d-dyadic-interval
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L595-L599 | ΔH_𝐧 is the L^p operator haarL 𝐧 = tensorL of the kernels haarKernel (n_j)
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L595-L599 | the formula haarKernel n = e_n - e_{n-1}, which telescopes to e_N - e_{-N-1}, and its Schur class
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L595-L599 | (c): the sum over the box is the tensorL of the one-variable sums of kernels
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L595-L599 | the a.e. representation of that tensorL by its kernel integral
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S3@L595-L599 | (vii): the averages e_N, e_{-N-1} of the indicator are ≤ 2M of it; (iv), (vi): each average is an L^p contraction in its variable, which gives the uniform bound 2^d
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L595-L599 | e_N(x,y) = 2^N 1_{I_N(x)}(y): for N → ∞ the intervals shrink to x, and e_{-N-1} ≤ 2^{-N-1}
```

### s-dilation-shift
The edge to `d-dilation-covariant` cites tex:509-511, the definition's own site. Item (i) is a scaling computation that opens ΔH_𝐧, ΔH_n, H_n and I_n(x) (Lean proof: through `tensorHaarDifference`, not through the kernel). The source's own argument at tex:512-513 is about the dyadic grid, but no edge leads to I_n(x).
```text
DEPS: d-dilation-covariant, d-maximal-sum, d-weak-lp-norm, s-haar-block-ops, d-tensor-haar-difference, d-haar-difference, d-haar-average, d-dyadic-interval
EDGE: d-dilation-covariant | Fourier_Haar_Multiplers.tex#S3@L588-L593 | (i) is this property for the Haar family; (ii) uses S_{𝐧+𝐡}σ_𝐡 = σ_𝐡S_𝐧
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): haarL 𝐧 f = tensorHaarDifference 𝐧 f a.e., so it is enough to scale the composition
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): the composition is scaled one variable at a time
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): ΔH_{n+h}(φ(2^h·))(x) = (ΔH_nφ)(2^h x), from the same identity for H_n and H_{n-1}
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): the averages H_n are opened and the variable is changed in the integral
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): 2^h I_{n+h}(x) = I_n(2^h x), the grid statement of the source
```

### s-p1-dual
The statement and the edges are right. The NOTE says the source's argument "would need (S2) for S^* at p'", as if that were missing. Definition subord requires it (tex:503-508, r ∈ {p,p′}, both families).
```text
NOTE: Differs from the paper on purpose. The source's argument (tex:538-540) is correct: B_𝐡^* = ∑ΔH_𝐧S^*_{𝐧+𝐡} is the operator A_𝐡 of the family {S^*_𝐧}, which is subordinate to {𝒰^*_𝐧} because (S1) and K4) pass to adjoints and (S2) is required for both families at r ∈ {p,p'} (tex:503-508). The formal proof argues directly with finite sums and the converse of Hölder (blueprint RD section 5), because convergence of the series B_𝐡 f (R18) does not follow from uniform bounds on its adjoint partial sums alone (blueprint review, section 6).
```

### s-forward-series
K1)-K4) is a premise of `p-p1`. The node lists `d-is-subordinate` in exactly this role but not `d-kernel-conditions`.
```text
DEPS: p-p1, c-haar-resolution, s-haar-lp-bounds, s-lp-sums, s-haar-block-ops, d-is-subordinate, d-kernel-conditions
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise of P1: K satisfies K1)-K4)
```

### s-reverse-series
1. SOURCE_QUANTIFIERS and CONSTANT_SCOPE speak of a constant C, but the conclusion is an identity without C.
2. `s-haar-lp-bounds` is not a direct prerequisite. The partial sums over 𝐧 are dominated by the multiplier bound for S, and the same argument gives the convergence of ∑Λ(k,𝐧)ΔH_𝐧f (Lean proof: `reverse_core` has no Haar bound among its hypotheses). The conclusion should therefore state this convergence.
3. Missing: `d-kernel-conditions`, as in `s-forward-series`, and `s-haar-block-ops`, since P1 is stated with haarBlock and the Lean series theorem with haarL.
```text
SOURCE_QUANTIFIERS: ∀ K, B, S, S', Λ, f, k as above; no constant occurs
SOURCE_CONCLUSION: the family (Λ(k,𝐧) ΔH_𝐧 f)_𝐧 is unconditionally summable in L^p, and HasSum (𝐡 ↦ ∑'_𝐦 Λ(k,𝐦-𝐡) S_𝐦(B_𝐡 f)) (∑'_𝐧 Λ(k,𝐧) ΔH_𝐧 f) in L^p, with S_𝐦(B_𝐡 f) = S_𝐦(ΔH_{𝐦-𝐡} f)
CONSTANT_SCOPE: none (an identity; the constants of P1 and of s-forward-series enter only the proof)
DEPS: p-p1, s-forward-series, s-haar-block-ops, s-lp-sums, d-is-subordinate, d-kernel-conditions
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L630-L635 | haarBlock 𝐧 = haarL 𝐧: P1 is stated with the first, the series identity is proved for the second
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise of P1 and of s-forward-series: K satisfies K1)-K4)
```

### s-kernel-square-function
𝒰_{𝐦+𝐡}ΔH_𝐦 is a `tensorL` operator. To apply `s-tensor-vector-bound` it must be dominated a.e. by the positive kernel integral. `s-haar-band-decay` lists `s-tensor-operator` for the same step. This node does not.
```text
DEPS: s-tensor-vector-bound, s-haar-lp-bounds, c-haar-resolution, s-lp-square-calculus, s-lp-sums, s-kernel-band-ops, s-haar-block-ops, s-haar-kernel-1d, s-tensor-operator, d-tensor-kernel-operator, d-square-function, d-kernel-conditions
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L659-L661 | pointwise a.e. representation of tensorL by its product-kernel integral, to dominate it by the positive operator
```

## Outside the scope: four older records that Phase 3 has made false

These were right when they were reviewed. They are not counted in the verdict. I tested the replacements together with the others. The records are marked REVIEWED, so a change needs a new review.

### d-tensor-kernel
The NOTE says that the kernel claim for ΔH_𝐧∘𝒰_{𝐧+𝐡} is excluded from the graph. It is now `s-kernel-band-ops` (c).
```text
NOTE: Ruling R10: the product formula is the definition. That it is the kernel of ΔH_𝐧 ∘ U_{𝐧+𝐡} (L477-L483) is not part of this node; it is s-kernel-band-ops (c).
```

### cov-uniform-l-p-boundedness-of-u
"Not used in the proof of any root" is now false for the first half of the remark.
```text
DISPOSITION: NODE s-tensor-operator, s-haar-kernel-1d
REASON: USED in part: U_n is bounded on L^p, 1 < p < ∞, because K_n is of Schur class (s-haar-kernel-1d (iv)) and s-tensor-operator (b) applies with d = 1; the uniformity in n, the endpoints p = 1, ∞ and the pointwise bound |U_nf| ≲ μ M f are not used [uniform L^p boundedness of U_n and |U_nf| ≲ μ M f]
```

### cov-haar-block-projection-remark-h-n
"Not consumed by root closure" is now false.
```text
DISPOSITION: NODE s-dyadic-avg-hilbert, s-haar-block-ops
REASON: USED in part: ΔH_mΔH_n = δ_{mn}ΔH_n and the self-adjointness of ΔH_n are s-dyadic-avg-hilbert (v), (vi) and s-haar-block-ops (b), (c); that the range is the span of the n-th Haar block is not used (ruling R14) [Haar-block projection remark (ΔH_n orthogonal projection)]
```

### cov-remark-2-4-gammap-qchoice
"No root uses the two claims … first needed in Phase 3" is out of date.
```text
DISPOSITION: NODE s-tk-vector-bound
REASON: USED in a changed form: the existence of an admissible q for every δ > 0 and the dependence of the rate on (δ,p) only are part of the proof of s-tk-vector-bound, with 1 < q < (p/2)' in place of 1 < q < min{2,p}; the display (qchoice) has its own item [Remark 2.4 gammap]
```

## Judgement on the observations about the source

No statement in tex:470-667 is false. The observations about P1, T2 reverse and the adjoints are not errors:

1. **tex:565-569, "P1 uses the kernels only through (pointd)".** A difference of method, not an error. It is true of the paper's own proof, apart from K4), which that proof uses once more at tex:539. The formal proof differs: it uses K1) directly (`s-tk-col-copoint`) and the one-dimensional Lemma 2.3 (`s-tk-row-point`). The first half, "the only place where the kernel hypotheses are used", is true of T2 but not of Corollary C-smooth, whose proof uses K1) and (u2) again at tex:659-660. A wording point at most.
2. **T2 reverse and the uniform multiplier bound for S.** A difference of method in the main argument. The paper works with finite arrays (tex:517-518). For those the interchange of sums at tex:630-632 needs no such bound. The bound is needed where the paper passes to general arrays; see the first gap below.
3. **tex:538-540 and (S2) for the adjoints.** The source is correct. tex:503-508 requires (S2) for {S_𝐧} and for {S*_𝐧}, both at r ∈ {p,p′}. This hypothesis is symmetric under (S,p) ↔ (S*,p′), and (S1) and K4) also pass to adjoints. The NOTE of `s-p1-dual` should not suggest otherwise (replacement above).
4. **K6) is superfluous, the constants depend on (S2), and (S2) at the other exponent.** These are source-findings 4, 6 and 7. I agree with all three. None makes a statement false.

Genuine gaps, all small and none affecting a result:

- **tex:517-519, Fatou.** Cutting Λ down to a finite set must not increase ‖ℋ*_Λ‖ (for the converse, ‖S*_Λ‖) by more than a constant. This needs uniform L^p bounds for the partial sums of ΔH_𝐧 and of S_𝐧, which the text does not mention. Already source-finding 5.
- **tex:519-521 and 526-528, convergence of A_𝐡 and B_𝐡 (not yet in SOURCE-FINDINGS.md).** The paper never says in which sense the two series converge. On the suggested dense subspace they are still infinite series for a general subordinate family, and the bound proved at tex:537-562 is for the sum, not for the partial sums. For A_𝐡 the same estimate applied to partial sums closes the gap. For B_𝐡, duality gives only uniform bounds on the partial sums. Convergence then follows on finite sums of Haar blocks, where the series is finite, and these are dense; `s-p1-dual` argues differently. I suggest adding this as finding 8, status AUTHOR.

Checked and correct: the signs in (shiftinv), the count at tex:551-552, the index shifts at tex:604-608 and 634-638, the constant p′ at tex:621-622, and the remark on β < δ at tex:660.

## Second reading (2026-12-12)

**Verdict: every line of the global reviewer is correct except one item letter (`s-k5-tensorize`). One locator of mine (`s-tensor-lp-square`) became stale. Not all 19 records can name me as the independent reviewer: 11 of them contain lines I wrote.**

- Read: the 19 blocks of `docs/GLOBAL-REVIEW-PHASE3-2026-12-12.md` (sha256 `9726f8ce3ab75228…`, all but `header`), against tex:381-400, 460-467, 517-519, 538-562, 626-667 and the Lean source, proofs included.
- Applied snapshot: `DEPGRAPH.md` sha256 `0b5afcef46ea109a…`, `DEPGRAPH_COVERAGE.md` sha256 `c88a54571144ded4…`, equal to the live files when I read them. All 19 blocks are in it verbatim (script). Linter exit 0 on it, and exit 0 on a scratch copy with the two corrections below.
- The text above this section is unchanged (sha256 of the report before this section: `cf828bf2bbfe71f1…`).

### Verdict per record

"Mine" lists the lines of the final record that come from my own replacements above.

| Record | New lines | Checked against | Mine |
|---|---|---|---|
| cor-c-smooth | correct | `eLpNorm_squareFunction_kernelL_le` in `Internal/KernelSubordination` uses `eLpNorm_squareFunction_mono`, which is `s-lp-square-calculus` (b); (u2) with β = δ/2 only in e-y12 | none |
| t-t2-reverse | correct | finite arrays: tex:517-519; the bound for S is `s-forward-series` (i) | none |
| s-tk-vector-bound | correct | `measurable_uncurry_transitionKernel` opens `dyadicInterval` | none |
| s-haar-duality | correct | all six names exist; the first two and `lintegral_enorm_dyadicDifference_rpow_ne_top` give (i) | none |
| s-k5-tensorize | edge right, **one item letter wrong** | see the correction | none |
| cov3-c-smooth-cz | correct | tex:659-661; the only users of e-u2 are e-y12 (β = δ/2) and e-y14 (β = δ) | none |
| cov3-k6 | correct | source-finding 4 says K1)-K4) | none |
| cov3-c-smooth-iterate-adjoints | correct | fields `adjoint_square_le` (K^T, p) and `adjoint_square_le_conj` (K^T, p′) | none |
| p-p1 | correct | P1 is section 5 of the blueprint | PROOF_SOURCE |
| s-tensor-operator | correct | `ae_lintegral_kernel_lt_top` is private and is the finiteness in (b) | SOURCE_CONCLUSION |
| s-kernel-band-ops | correct | `isSchurKernel_transitionKernel` is (e); (c) is (prodker) with the product written out | STATEMENT_SOURCE, SOURCE_HYPOTHESES, 2 edges |
| s-tensor-vector-bound | correct | Lean proof: induction on d through `Fin.cons`, with Tonelli | 3 edges |
| s-tensor-lp-square | correct; **one older locator is now stale** | `measurableSet_cell`, `stronglyMeasurable_lineAvg`, and the lemma that takes a component of D_nG | 1 edge |
| s-haar-partial-sums | correct | `eNorm_Tn_sub_le_bound`: 2M + 2M = 4M per factor | DEPS, 6 edges |
| s-p1-dual | correct | `exists_right` takes its rate from the band decay at p′; the minimum is in the proof of P1 | NOTE |
| s-forward-series | correct | `forward_core`, its step `hF1`, and `hfwd` in `Internal/TransferenceForward` | DEPS, 1 edge |
| s-reverse-series | correct | `reverse_core`, its step `hF1` (S_𝐦(A′_𝐡f) = S_𝐦(ΔH_{𝐦−𝐡}f)), and `hrev` in `Internal/TransferenceReverse` | 3 statement fields, DEPS, 2 edges |
| s-kernel-square-function | correct | e-y12 lies below `s-tensor-vector-bound` and below no other direct prerequisite | DEPS, 1 edge |
| cov-remark-2-4-gammap-qchoice | correct | tex:464 has min{2,p,p′}, so my earlier text was wrong; `exists_admissible` gives 1 < q < p/(p−2) for p > 2 | DISPOSITION |

The global reviewer's finding 4 also found edges that I had missed in four records I passed or repaired incompletely (`cor-c-smooth`, `s-k5-tensorize`, `s-tk-vector-bound`, `s-tensor-vector-bound`) and in `s-tensor-lp-square`. I agree with all of them.

### Corrections

The same block format as above.

### s-k5-tensorize
The compositions and their sums are the kernels to which items (c) and (d) of `s-tensor-calculus` are applied. Item (a) is applied to K_n and K_{n+i} themselves, whose Schur class is `s-haar-kernel-1d` (iv), already an edge. In Lean: `tensorL_comp` with `hS`, then `sum_piFinset_tensorL` and `tensorL_congr` with the compositions. The edge is right; "(a), " must go.
```text
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L659-L659 | (a): the compositions K_n∘K_{n+i}, K_{n+i}∘K_n and their finite sums are of Schur class, the premise of s-tensor-calculus (c), (d)
```

### s-tensor-lp-square
PROOF_SOURCE is now tex:396-400, which is right. My locator tex:542-546 for this edge therefore lies outside the record; it is a use in P1.
```text
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the operators ΔH_𝐧 acting in the separate variables
```

### Who may be named as reviewer

DEPGRAPH.md says that each node names a reviewer who did not write its final wording. By that rule:

- **7 records may be marked REVIEWED now with `reviewer-slice-phase3-2026-12-12`:** cor-c-smooth, t-t2-reverse, s-tk-vector-bound, s-haar-duality, cov3-c-smooth-cz, cov3-k6, cov3-c-smooth-iterate-adjoints. None of their lines is mine, and I have read every line. I ran no build: LEAN_STATUS and the words "orchestrator-verified" rest on the director's script.
- **s-k5-tensorize** after its correction. The corrected edge is then my wording, so one other person must confirm that line.
- **11 records contain lines of both reviewers:** p-p1, s-tensor-operator, s-kernel-band-ops, s-tensor-vector-bound, s-tensor-lp-square, s-haar-partial-sums, s-p1-dual, s-forward-series, s-reverse-series, s-kernel-square-function, cov-remark-2-4-gammap-qchoice. The global reviewer has read my lines and I have read theirs, so every line has had a reader who did not write it, apart from the new locator in `s-tensor-lp-square`. But neither of us is independent of the whole record. Naming either one alone would claim more than was done.

For those 11 I see two honest ways out. A third reader who wrote none of the lines reads them and is named. Or the rule in the header is changed openly, to say that these records contain lines of both reviewers and that each reviewer read the other's lines. I have no objection to their content. The choice is not mine.
