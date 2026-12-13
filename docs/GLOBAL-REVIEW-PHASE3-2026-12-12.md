PASS

# Global root-closure topology review, Phases 1-3

- Reviewer: reviewer-global-phase3-2026-12-12. Not the writer, not the slice reviewer. I wrote no line of the graph as it stands.
- Scope: eight roots, 91 nodes, 316 edges, 115 coverage items. The records under review are 52 nodes (51 new, and d-tensor-kernel with a new NOTE) and 74 coverage items (65 new, 9 older ones revised).
- Source re-read: tex:185-670.
- Lean read: all 30 statement files in `Frozen/`; the statement of every declaration named in a LEAN_REF or LEAN_NOTE of the new nodes, private ones included; the proofs of TransferenceSeries, KernelSquareFunction and the providers HaarBlockDecay, HaarResolution, TransferenceForward, TransferenceReverse, KernelSubordination; parts of HaarBlockEstimates, HaarPartialSums, TensorLittlewoodPaley, TransitionVectorBound.
- Linter: exit 0 on the files as given; exit 0 (write, then `--check`) on a scratch copy with every replacement below applied (91 nodes, 323 edges, 115 items); exit 0 with `--require-reviewed` on that copy with all PROPOSED records marked REVIEWED.

**Files as read (sha256)**

| File | sha256 |
|---|---|
| DEPGRAPH.md (snapshot, equal to the live file) | `d57b4639612ce51795ebed7bc62c617ffa9b2bf8ac2588a350f3b79218c6353f` |
| DEPGRAPH_COVERAGE.md (snapshot, equal to the live file) | `4e531546db4acdf7dc38aac3208a91a10f076041e0422803560ea1b6ce27d02b` |
| Fourier_Haar_Multiplers.tex | `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` |
| docs/frozen-anchors.json | `68fcff4891d2ba32ed53ccc168c0bcc3371dfd3d7576e5231f9c0c710487969f` |
| docs/GRAPH-SLICE-REVIEW-PHASE3-2026-12-12.md | `cf828bf2bbfe71f170c5d521d124f3e058b0d80f4639af741461a6a1a61cc086` |
| docs/PROPOSAL-PHASE3-2026-12-12.md (rulings) | `83eac45a62424892a851cb8d6489cf04905403283d9a3d4b14c980d339ceea6a` |
| docs/BLUEPRINT-PHASE3-RD-2026-12-12.md | `fa244ea5d28a07fde36d3e5ac66711c15d6eed04165751d69a79e8a01035db3c` |
| docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md (sections 3, 4, 7) | `394d9b7fd12cb6f19faa25fa2c5ff0d2d2dbf8804cec556db39e528ae0a19038` |
| docs/SOURCE-FINDINGS.md | `ee24e512f539058188b253d3a79e8469ba01a795284b9153e65f3e3a784f184c` |
| `shasum -a 256 FourierHaarMultipliers/*.lean` piped to `shasum -a 256` (34 files) | `6dbe2e1b9dbccbe9dee3c6a391a0637828436ee332578f2e5ddd187d65446400` |
| the same for `Frozen/*.lean` (30 files) | `8e76f15736a218e293dbecc577dab92a63b3c15b1fb463aff5b6494e17c75d39` |
| the same for `Internal/*.lean` (11 files) | `918a32304ba897204e9ff53e01a00b13a97439daf5b41e77454f6c80a8e38800` |

**Blocking means:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, or uncovered source. I found none. No SOURCE_HYPOTHESES, SOURCE_QUANTIFIERS or SOURCE_CONCLUSION field needs a change. Findings 1-5 correct false or missing text and should be applied before the records are marked REVIEWED. Findings 6-9 are advisory.

## May the PROPOSED records be marked REVIEWED?

**Yes, all 52 nodes and 74 items, with the replacements applied. For 19 of them someone else must first read the lines I changed.**

- 37 nodes and 70 items are not touched by my replacements. They may be marked REVIEWED with `REVIEWER: reviewer-global-phase3-2026-12-12` now. This includes the records whose last wording came from the slice reviewer and is unchanged here.
- 15 nodes and 4 items contain lines I wrote. I reviewed everything else in them, but DEPGRAPH.md promises that a record names a reviewer who did not write its final wording. One other reader (the slice reviewer would do) should read the replacement lines and be named there:
  s-kernel-square-function, cor-c-smooth, s-reverse-series, t-t2-reverse, s-kernel-band-ops, s-k5-tensorize, s-tensor-lp-square, s-tk-vector-bound, s-tensor-vector-bound, s-haar-partial-sums, s-p1-dual, p-p1, s-forward-series, s-tensor-operator, s-haar-duality; cov3-c-smooth-cz, cov3-k6, cov3-c-smooth-iterate-adjoints, cov-remark-2-4-gammap-qchoice.

## Roots

| Root | Closure | Verdict |
|---|---|---|
| l-pointwise | 25 | PASS, closure unchanged by Phase 3 |
| l-pointwise-op | 32 | PASS, closure unchanged by Phase 3 |
| e-pointd | 33 | PASS; the only change is the NOTE of d-tensor-kernel, which is correct |
| c-haar-resolution | 32 | PASS |
| p-p1 | 65 | PASS |
| t-t2-forward | 75 | PASS |
| t-t2-reverse | 76 | PASS |
| cor-c-smooth | 79 | PASS, findings 1 and 4 |

The five new roots agree with the frozen Lean statements in the hypotheses, the order of quantifiers, the dependence of the constants and the conclusion.

How each proof is assembled from the direct dependencies:

- **c-haar-resolution.** (a) is s-haar-block-ops (a). (b): s-haar-lp-bounds (iii) with λ = 1 gives an unconditional sum; the cubes {-N,…,N}^d exhaust ℤ^d, so s-haar-partial-sums identifies it with f. (c) is s-haar-lp-bounds (iii).
- **p-p1.** s-p1-forward at p and s-p1-dual at p'; γ = 2^{-min(c₁,c₂)}, C = C₁ + C₂. γ is chosen before d, μ, ν, as in the frozen statement. Forward: (S1) left makes S_𝐧f a fixed vector of the band operator. Dual: (S1) right and the adjoint relation give the same for S'_𝐧g and K^T. Convergence comes from the tails of a finite square function, not from the norm bound alone.
- **t-t2-forward.** s-forward-series (ii), then s-maximal-shift-sum with T = ΔH, e = id, g_𝐡 = A_𝐡f, M = CB‖f‖; s-dilation-shift (i), (ii) gives the bound for every shifted array.
- **t-t2-reverse.** The same with T = S, e = -id, g_𝐡 = B_𝐡f. The covariance of S is a hypothesis. The constant does not involve that of the forward theorem, as the frozen statement requires.
- **cor-c-smooth.** U = kernelL p K, U' = kernelL p' K^T. The four (S2) bounds are s-kernel-square-function for (K,p), (K,p'), (K^T,p), (K^T,p'). That node speaks of functions f ∈ L^r, so it applies to f ∈ L^p ∩ L^{p'}. The product with the constant of T2 is absorbed in C.

**Circular arguments.** The graph is acyclic, and I found no cycle in disguise. The three places to look: the Haar inequalities for p > 2 use the opposite inequality at p' < 2 only (s-haar-lower-le2, s-haar-square-upper-le2); s-reverse-series uses s-forward-series (i), not the norm inequalities of T2; s-kernel-square-function uses neither P1 nor T2.

**Junk values.** haarBlock is 0 when ΔH_𝐧f is not in L^p; s-haar-block-ops (a) rules this out for 1 < p < ∞. Infinite right-hand sides (no integrability assumed in s-tensor-lp-square, s-haar-lp-upper and -lower) are harmless because the constants can be taken positive. A = ∞ in T2 is allowed: the bound is then trivial unless B‖f‖ = 0, and in that case the left side is 0.

## New nodes

"Lean" answers: do the declarations named in the record, together, state what the node states?

| Node | Verdict | Lean | Remark |
|---|---|---|---|
| d-lp-space, d-lp-family, d-tensor-haar-difference, d-haar-block, d-tensor-kernel-operator, d-band-operator | PASS | yes | equal to the frozen definitions; d-haar-block records the junk value |
| d-square-function, d-is-subordinate, d-dilation-covariant, d-maximal-sum, d-weak-lp-norm | PASS | yes | the seven fields of IsSubordinate are all listed; R15-R17 |
| d-tensor-kernel (revised) | PASS | yes | the new NOTE is true |
| c-haar-resolution, t-t2-forward | PASS | yes | see above |
| p-p1 | PASS, finding 9 | yes | typing error in the NOTE |
| t-t2-reverse | PASS, finding 2 | yes | NOTE |
| cor-c-smooth | PASS, findings 1, 4 | yes | NOTE, one edge |
| s-max-theorem | PASS | yes | measurability of M_qφ is true for every φ |
| s-positive-kernel-sq | PASS | yes | I recomputed the constants a a', (ab)^{p/2}c^{p/2-1}, D^{p/p'} |
| s-dyadic-avg-enn, s-dyadic-avg-hilbert | PASS | yes | slice text: measurability hypotheses in (v), (vi) are right |
| s-two-point | PASS | yes | p(p-1)/2 is sharp: confirmed numerically and by the limit ‖a‖ → ∞ |
| s-haar-square-upper-le2, s-haar-sum-lower-le2, s-stein, s-haar-lower-le2 | PASS | yes | orthogonality really uses the parallelogram law, so the edge to s-two-point is right |
| s-haar-duality | PASS, finding 8 | yes, note incomplete | (i)-(iv) checked |
| s-haar-lp-upper, s-haar-lp-lower | PASS | yes | finiteness for s-haar-duality (iii) comes from its item (i) |
| s-tk-row-point, s-tk-col-copoint | PASS | yes | both are parts of one private theorem, `estimates` |
| s-tk-vector-bound | PASS, finding 4 | yes | one definition edge |
| s-tensor-operator | PASS, finding 8 | yes, note incomplete | slice text of (b) is right |
| s-tensor-calculus, s-haar-kernel-1d, s-haar-block-ops | PASS | yes | slice text: (vii) is right; the kernel is ±2^{n-1} on I_{n-1}(x), never 0 there |
| s-kernel-band-ops | PASS, findings 3, 8 | yes, note incomplete | NOTE contradicts (c) |
| s-tensor-vector-bound | PASS, finding 4 | yes | one definition edge |
| s-tensor-lp-square | PASS, findings 4, 9 | yes | three definition edges |
| s-lp-square-calculus, s-lp-sums, s-haar-lp-bounds, s-haar-band-decay, s-maximal-shift-sum | PASS | yes | slice text of s-lp-square-calculus (f) is right |
| s-dilation-shift | PASS | yes | signs of 𝐡 checked against d-dilation-covariant |
| s-haar-partial-sums | PASS, finding 5 | yes | wrong factor in the NOTE |
| s-p1-forward | PASS | yes | private declaration, statement read |
| s-p1-dual | PASS, finding 9 | yes | CONSTANT_SCOPE |
| s-forward-series | PASS, finding 8 | only with its provider | see finding 8 |
| s-reverse-series | PASS, findings 2, 8 | only with its provider | see finding 8 |
| s-kernel-square-function | PASS, finding 1 | yes | NOTE |
| s-k5-tensorize | PASS, finding 4 | yes | one edge |

**Text supplied by the slice reviewer.** All 64 lines of its replacements (23 records) are in the files verbatim, checked by script, and no record already marked REVIEWED differs from the file that reviewer saw. I checked each line against the source and Lean. One is wrong: cov-remark-2-4-gammap-qchoice (finding 5).

## Coverage items

All 74 source ranges were read against the dispositions. 60 have nodes, 14 are EXCLUDED.

| Items | Verdict |
|---|---|
| cov-u41, cov-y21, cov-uniform-l-p-boundedness-of-u, cov-haar-block-projection-remark-h-n, cov-s3-tensor-kernels-u-bold-n, cov-s3-delta-h-bold-n-commute, cov-s3-t-bold-h-n-composition, cov-s3-prodker-kernel-of-t | PASS |
| cov-remark-2-4-gammap-qchoice | PASS, finding 5 |
| the 13 new items for tex:196-232 (cov3-haar-system-tensor-display to cov3-t1-weak-lp-norms) | PASS |
| the 13 new items for tex:493-521 (headings, band sum, Definition subord, dilation covariance, finite arrays, dense subspace) | PASS |
| the 13 new items for tex:523-569 (P1) | PASS |
| the 17 new items for tex:571-643 (T2) | PASS |
| cov3-c-smooth-intro, cov3-k5, cov3-c-smooth-statement, cov3-c-smooth-s1, cov3-y27, cov3-cite-graf5-kln | PASS |
| cov3-c-smooth-cz | PASS, finding 1 |
| cov3-k6, cov3-c-smooth-iterate-adjoints | PASS, finding 9 |

Every mathematical line of tex:470-667 is disposed of. The lines in no item are 470, 511, 529, 535-536, 563, 586-587, 600, 644, 648, 651, 658 and 667: a heading, `\begin`/`\end` lines and connecting words ("satisfy", "and therefore"). The headings at 493 and 571 have items and the one at 470 has not; this is only a matter of uniformity. No disposition is false; the two false REASON texts are in findings 1 and 5. The 14 exclusions are right: none of the excluded objects (𝒯_𝐧, T1, K6), the Haar functions, the two citations, the remark after P1) is used in a closure.

## Header, conventions, external policy

- The 30 anchors match the manifest by id, path, export, contract and ABI hash; the 22 definition files also match their file hashes.
- R13-R22 in CONVENTIONS agree with the proposal. "K6) follows from K1)-K3)" is true (almost orthogonality, checked by hand). Source-finding 4 and the Lean proof use K1)-K4), so the records that cite that finding should say K1)-K4) (finding 9). The header line may stay, because it quotes the ruling.
- EXTERNAL_POLICY is true: no external, assumption or route node, and I found no hidden one. The citations met in tex:470-667 (Kar6 Lemma 7, Graf Ch. 1 and Ch. 5, KLN, and (u41), (y21) recalled earlier) are each replaced by proved nodes, and each has an item.
- The intro paragraph on Phase 3 is out of date (finding 6).

## Findings

None is blocking.

**1. False statements about (u2) with β = δ/2 (correct before marking).** Three records say it is not used or not consumed. It is used: e-u2 is applied with β = δ/2 in e-y12 (the NOTE of e-u2 says so), and e-y12 lies below l-pointwise, which P1, T2 and C-smooth reach through s-tk-row-point. What is true is that the new proof does not use it directly. Records: s-kernel-square-function, cor-c-smooth, cov3-c-smooth-cz.

**2. Words attributed to the paper that it does not say (correct before marking).** The edge of s-reverse-series to s-forward-series quotes 'the forward argument has just proved'. That sentence is in the blueprint (RD, section 6), not in the tex, and the locator is not where the bound is used. The NOTE of t-t2-reverse says that the source's 'weak type case is identical' leaves the summability implicit; that sentence of tex:643 is about the weak norm. The paper needs no such bound, since it works with finite arrays (tex:517-519).

**3. s-kernel-band-ops contradicts itself (correct before marking).** Its NOTE denies that T_{𝐡,𝐧} is claimed to have the kernel of d-tensor-kernel. Its item (c), the new NOTE of d-tensor-kernel and the item cov-s3-prodker-kernel-of-t all say that this is what (c) states.

**4. Missing direct edges (add before marking).** The closest call to blocking; closures do not change. I compared the DEPS of each new node by script with the declarations its Lean proof uses, then judged each difference by hand.
(a) s-k5-tensorize applies s-tensor-calculus to the compositions K_n∘K_{n+i} and their sums, and must know that these are of Schur class: s-tensor-operator (a).
(b) cor-c-smooth passes from 𝒰_𝐧f to the L^p elements U_𝐧f inside the square function: s-lp-square-calculus (b).
(c) By the slice review's rule for opened definitions (applied there to s-stein): s-tk-vector-bound and s-tensor-vector-bound need the joint measurability of K_{h,n}(x,t), which opens I_n(x); s-tensor-lp-square needs measurability in all coordinates, which opens ΔH_n, H_n and I_n(x).

**5. Two wrong formulas (correct before marking).** cov-remark-2-4-gammap-qchoice quotes (qchoice) as 1 < q < min{2,p}; tex:464 has min{2,p,p'}. The NOTE of s-haar-partial-sums gives the dominating function m∏2M1_{[-R,R]}; each factor is a difference of two averages, so it is m∏4M1_{[-R,R]}, as in the blueprint and in Lean.

**6. Header (advisory).** Fill the two review fields (block below). Replace the Phase 3 intro paragraph; as written it says that nothing has been reviewed, and it does not mention the ten older records that were revised:
```
The Phase 3 part (the sixteen new frozen anchors, among them the five roots c-haar-resolution, p-p1,
t-t2-forward, t-t2-reverse, cor-c-smooth, and the 35 new intermediate nodes with ids s-*) was
written by writer-phase3-2026-12-12 from docs/PROPOSAL-PHASE3-2026-12-12.md, docs/BLUEPRINT-PHASE3-2026-12-12.md,
docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md and docs/BLUEPRINT-PHASE3-RD-2026-12-12.md. The NOTE of
d-tensor-kernel and nine older coverage items were revised with it. It was reviewed in
docs/GRAPH-SLICE-REVIEW-PHASE3-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE3-2026-12-12.md.
```

**7. Not needed (advisory, no replacement).** In Lean the Schur class of K_n (s-haar-kernel-1d (iv)) goes through s-approx-id with g = 1. The graph has no edge for it. The integral ∫2^n(1+2^n|x-y|)^{-1-δ}dy = 2/δ is elementary, so I do not ask for one.

**8. LEAN_NOTE omissions (advisory).** s-tensor-operator: absolute convergence in (b) is the private `ae_lintegral_kernel_lt_top`. s-kernel-band-ops: (e) is `isSchurKernel_transitionKernel`. s-haar-duality: D_nG ∈ L^p in (i) is `lintegral_enorm_dyadicDifference_rpow_ne_top` with `stronglyMeasurable_dyadicDifference`. s-forward-series and s-reverse-series: `forward_core` and `reverse_core` are abstract. They mention neither K nor B nor IsSubordinate, so alone they do not state the nodes. The instances are steps of the two providers, and the last identity of each node is a step inside the proof of the core lemma. Everything claimed is proved; only the pointers are missing.

**9. Small points (advisory).** p-p1: "sections 5". s-p1-dual: its c is the rate at p'; the minimum is taken in p-p1. s-tensor-lp-square: the proof source is tex:396-400 ("follows from (y21) by iteration"); tex:542-546 is a use in P1. s-tensor-vector-bound: the edge names a Mathlib lemma that its Lean proof does not use. cov3-c-smooth-iterate-adjoints names one of the two bounds that are used. K1)-K3) beside a reference to source-finding 4, which says K1)-K4).

## Replacements

A field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite, or is added. Fields not shown stay. `header` is the header of DEPGRAPH.md. No edge has to be deleted.

### header
```text
GLOBAL_REVIEWER: reviewer-global-phase3-2026-12-12
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE3-2026-12-12.md
```

### s-kernel-square-function
```text
NOTE: REPLACEMENT: replaces the vector-valued Calderon-Zygmund bound (y27) (tex:659-664; cited Graf Ch. 5 and KLN) and its iteration in each variable (tex:665); K6) (tex:650) is not needed since it follows from K1)-K4) (source-findings 4; blueprint review section 7). The smoothness condition (u2) with β = δ/2 is not used here directly; it enters only through Lemma 2.3 (e-y12, below s-tensor-vector-bound). The proof is blueprint section 7 in ℝ^d.
```

### cor-c-smooth
```text
DEPS: s-k5-tensorize, s-kernel-square-function, s-lp-square-calculus, s-kernel-band-ops, s-tensor-calculus, s-haar-kernel-1d, t-t2-forward, d-is-subordinate, d-tensor-kernel-operator, d-kernel-operator, d-maximal-sum, d-weak-lp-norm, d-haar-block, d-lp-family, d-kernel-conditions
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L659-L666 | (b): U_𝐧 f = 𝒰_𝐧 f a.e. for every 𝐧, so the bounds of s-kernel-square-function for the functions 𝒰_𝐧 f are the (S2) bounds of the L^p families U and U'
NOTE: Differs from the paper's proof on purpose: no vector-valued Calderon-Zygmund theory (y27), no hypothesis K6) (it follows from K1)-K4); source-findings 4), no direct use of (u2) with β = δ/2 (it enters only through Lemma 2.3, e-y12). (S2) is proved in s-kernel-square-function by expanding in Haar blocks and using the transposed vector bound. The statement quantifies K5) as a hypothesis (tex:649); {𝒰_𝐧} subordinate to itself includes the adjoint family U' (rulings R15, R16).
```

### cov3-c-smooth-cz
```text
REASON: REPLACED: the Calderon-Zygmund operator with values in ℓ^2 (by K1) and (u2) with β = δ/2), the L^2 bound from K6) and vector-valued Calderon-Zygmund theory are not used; (S2) is proved by expanding in Haar blocks and using the transposed vector bound. (u2) with β = δ/2 enters only through Lemma 2.3 (e-y12) [ℓ^2-valued Calderon-Zygmund argument]
```

### s-reverse-series
```text
EDGE: s-forward-series | Fourier_Haar_Multiplers.tex#S3@L630-L638 | (i): the uniform multiplier bound for S, which dominates the partial sums when the sums over 𝐧 and 𝐡 are interchanged
LEAN_NOTE: with summable_and_norm_sum_le_shift, hasSum_tsum_of_dominated, exists_haarL_decay_operators; reverse_core is abstract (it assumes operators with summable norm bounds and the multiplier bound of S); the instance for a subordinate S is the step hrev of Internal/TransferenceReverse.lean, and S_𝐦(B_𝐡 f) = S_𝐦(ΔH_{𝐦-𝐡} f) is the step hF1 in the proof of reverse_core; orchestrator-verified sorry-free build and axiom audit 2026-12-12
```

### t-t2-reverse
```text
NOTE: The source proves the reverse inequalities by repeating the forward proof with B_𝐡 and S in place of A_𝐡 and ΔH (tex:626-643); the formal proof uses s-reverse-series, which in turn uses the uniform multiplier bound for S, s-forward-series (i). The source works with finite arrays (tex:517-519), where the interchange of sums needs no such bound. Ruling R21: 'orthogonal projections with ∑S = I' is S_𝐦S_𝐧 = δ S_𝐧 and ∑S_𝐧 f = f in L^p.
```

### s-kernel-band-ops
```text
LEAN_NOTE: with coeFn_bandL, integral_bandL_mul, haarL_kernelL, kernelL_haarL, isSchurKernel_transitionKernel; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: T_{𝐡,𝐧} = ΔH_𝐧∘𝒰_{𝐧+𝐡} and its product kernel (tex:480-486) are asserted without proof; (d) is the dual composite 𝒰_{𝐧+𝐡}∘ΔH_𝐧 that the paper uses implicitly through B_𝐡 and B_𝐡^* = A_𝐡 (tex:538). (c) is the kernel claim of (prodker) with the product written out, that is, with the formula that defines d-tensor-kernel (ruling R10); the proof works with the factors K_{h_j,n_j} only, so there is no edge to that definition.
```

### s-k5-tensorize
```text
DEPS: d-kernel-operator, d-kernel-conditions, s-kernel-band-ops, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L659-L659 | (a): the compositions K_n∘K_{n+i}, K_{n+i}∘K_n and their finite sums are of Schur class, the premise of s-tensor-calculus (a), (c), (d)
```

### s-tensor-lp-square
```text
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
DEPS: s-haar-lp-upper, s-haar-lp-lower, d-tensor-haar-difference, s-dyadic-avg-hilbert, d-haar-difference, d-haar-average, d-dyadic-interval
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the factors ΔH_{n_j} act in one coordinate with the others frozen; a component of D_nG for an ℓ^2-valued G is ΔH_n of that component
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L400-L400 | H_n is opened to an integral over I_n(x_j): the functions produced at each step are measurable in all coordinates, as Tonelli requires
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the same point: the set of (x,t) with t ∈ I_n(x) is measurable
```

### s-tk-vector-bound
```text
DEPS: s-tk-row-point, s-tk-col-copoint, s-positive-kernel-sq, s-max-theorem, d-transition-kernel, d-dyadic-interval, d-kernel-conditions
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L555 | joint measurability of K_{h,n}(x,t), a premise of s-positive-kernel-sq: (y19) averages over I_n(x) and I_{n-1}(x), and the set of (x,u) with u ∈ I_n(x) is measurable
```

### s-tensor-vector-bound
```text
DEPS: s-tk-vector-bound, d-tensor-kernel, d-transition-kernel, d-dyadic-interval, d-kernel-conditions
EDGE: s-tk-vector-bound | Fourier_Haar_Multiplers.tex#S3@L552-L557 | one coordinate at a time with the other coordinates frozen (Tonelli, induction on d)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L557 | the joint measurability of K_{h,n}(x,t) opens the averages over I_n(x) and I_{n-1}(x) in (y19)
```

### s-haar-partial-sums
```text
NOTE: SOURCE_GAP: 'using ∑_𝐦 ΔH_𝐦 = I' (tex:595) is invoked without proof (tex:211-212). Proved for continuous f with support in [-R,R]^d and |f| ≤ m by dominated convergence; the box sums are at most m∏4M1_{[-R,R]}(x_j), since each factor is a difference of two averages, each at most 2M1_{[-R,R]}(x_j). Then by density and the uniform bound 2^d of the operators.
```

### s-p1-dual
```text
CONSTANT_SCOPE: c depends on (δ,p) only (it is the rate of s-haar-band-decay at p'; the minimum with the rate at p is taken in p-p1); C depends on (d, μ, δ, p, ν); B explicit (R17); only (S2) for S' at r = p' is used
```

### p-p1
```text
NOTE: Differs from the paper's proof on purpose: no Fefferman-Stein (u41) and no cited (y21); the vector bound of s-tk-vector-bound and the proved Haar Littlewood-Paley inequality replace them (blueprint docs/BLUEPRINT-PHASE3-RD-2026-12-12.md, section 5). No edge to e-pointd or l-pointwise-op: the product kernel is never bounded pointwise by M_q^S; the one-dimensional Lemma 2.3 (l-pointwise) enters through s-tk-row-point. Only (S2) for S at r = p and for S' at r = p' is used (source-findings 7). Infinite sums are unconditional (R18); no finite-array reduction.
```

### s-forward-series
```text
LEAN_NOTE: with summable_and_norm_sum_le_shift, hasSum_tsum_of_dominated, exists_haarL_decay_operators; forward_core is abstract (it assumes operators with summable norm bounds and the Haar multiplier bound); the instance for a subordinate S is the step hfwd of Internal/TransferenceForward.lean, and ΔH_𝐦(A_𝐡 f) = ΔH_𝐦(S_{𝐦+𝐡} f) is the step hF1 in the proof of forward_core; orchestrator-verified sorry-free build and axiom audit 2026-12-12
```

### s-tensor-operator
```text
LEAN_NOTE: with memLp_tensorIntegral, ae_lintegral_kernel_lt_top, tensorIntegral_congr_ae, tensorIntegral_congr_kernel, IsSchurKernel.transpose, IsSchurKernel.kernelComp, IsSchurKernel.sum; ae_lintegral_kernel_lt_top is private (absolute convergence in (b)); orchestrator-verified sorry-free build and axiom audit 2026-12-12
```

### s-haar-duality
```text
LEAN_NOTE: private declaration; with integral_inner_dyadicDifference, stronglyMeasurable_dyadicDifference, lintegral_enorm_dyadicDifference_rpow_ne_top, enorm_integral_inner_sum_le, sum_inner_rpow_smul, sum_enorm_rpow_smul_sq; orchestrator-verified sorry-free build and axiom audit 2026-12-12
```

### cov-remark-2-4-gammap-qchoice
```text
REASON: USED in a changed form: the existence of an admissible q for every δ > 0 and the dependence of the rate on (δ,p) only are part of the proof of s-tk-vector-bound, with 1 < q < (p/2)' (for p > 2) in place of 1 < q < min{2,p,p'}; the display (qchoice) has its own item [Remark 2.4 gammap]
```

### cov3-k6
```text
REASON: NOT NEEDED: hypothesis K6) is omitted (ruling R22): it follows from K1)-K4), source-findings 4, so the formal corollary is stronger [K6]
```

### cov3-c-smooth-iterate-adjoints
```text
REASON: REPLACED: iterating (y27) in each variable is not used (s-kernel-square-function is proved directly in ℝ^d); 'K4) gives the same for the adjoints' becomes: K^T is again adapted (s-haar-kernel-1d), and the bounds for (K^T,p) and (K^T,p') are (S2) for the adjoint family at r = p and r = p' [iteration and adjoints]
```

## Not checked

- No build was run, no axiom audit, no recomputation of the ABI hashes. LEAN_STATUS and the words "orchestrator-verified" rest on the director's script.
- The proofs of the Phase 1 and Phase 2 modules were not read again; I re-walked those closures in the graph and the source only.
- The files of the earlier phases are not available to me, so I cannot confirm that no older record other than the ten named ones changed since the Phase 2 review. I checked the present text.
- The cited works (Kar6, Ste1, Graf, KLN) were not consulted.
- My replacement lines have passed the linter; no one else has read them.
