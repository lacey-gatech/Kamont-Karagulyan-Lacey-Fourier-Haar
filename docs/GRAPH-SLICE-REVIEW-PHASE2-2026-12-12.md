**Overall verdict: FAIL, repairable — 8 of 15 nodes and 11 of 13 coverage items pass; 7 nodes and 2 items need the replacements below, and 1 item is missing.** No root, anchor identity, edge direction or step of the two source proofs is wrong, and no hypothesis is smuggled into a root.

# Slice topology review, Phase 2

- Reviewer: reviewer-slice-phase2-2026-12-12. Not the writer and not the extractor (`orchestrator-phase2-2026-12-12`).
- Scope: the 15 nodes and 13 coverage items with that extractor.
- Source re-read: tex:263-315, 381-414, 460-491; for context tex:215-217 and 415-458.
- Lean read: files under `FourierHaarMultipliers/Frozen/` (statements) and `docs/frozen-anchors.json`. No other Lean file. Proof bodies and the LEAN_* fields were visible there and in the graph; I did not use them.
- Reviewed bytes: `DEPGRAPH.md` sha256 `737e79b1a04c47b3…`, `DEPGRAPH_COVERAGE.md` sha256 `c36d775fa065a13a…`.
- Linter: exit 0 on the files as given. It also exits 0 on a scratch copy with every replacement below applied (40 nodes, 104 edges, 49 items, no cycle, every node reachable).
- The replacements are my text. Someone else (the global reviewer) should check them.

Severity: **A** = a source field, locator or premise discharge is wrong or incomplete. **B** = a direct edge to a definition is missing. The definition is already in the closure, so reachability does not change.

Rule used for B: a definition gets a direct edge when the proof of the node opens it, even if it is reachable another way. This follows Phase 1: `s-grid-endpoints` lists both `d-dyadic-left` and `d-dyadic-interval`, and global-review finding 1 added `d-dyadic-interval` to `e-y13`.

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-kernel-operator | PASS | 265-283 | (y26), integration in the second variable; K1)-K4) not needed to define it |
| d-haar-average | PASS | 285-289 | (r15), first formula; length 2^{-n} from tex:289 |
| d-haar-difference | PASS | 285-289 | (r15), second formula |
| d-transition-operator | PASS | 290-295 | (Thn); both edges at tex:293 are use sites |
| e-repn | FAIL A+B | 281-283, 301-309 | see below |
| s-op-convergence | FAIL A | 281-283, 409-412, 427-432 | see below; the SOURCE_GAP claim is correct |
| l-pointwise-op | PASS | 405-414 | fields, constant scope and all six edges agree with the source |
| d-coord-maximal | PASS | 381-387 | one-dimensional (r24) on a slice |
| d-strong-maximal | PASS | 385-387 | iteration; the order is ruling R6 and is marked as such |
| d-tensor-kernel | PASS | 477-486 | the formula only; the kernel claim is correctly left out (R10) |
| s-enn-transfer | FAIL A | 381-385, 406-411, 487 | see below; the SOURCE_GAP claim is correct |
| s-ms-measurable | FAIL B | 385-387, 487 | see below; statement true; the SOURCE_GAP claim is correct |
| s-ms-congr | FAIL A+B | 385-387, 487-489 | see below; statement true for every 𝐱; the SOURCE_GAP claim is correct |
| s-tensor-iteration | FAIL A+B | 385-387, 487-490 | see below; the induction and the order of iteration are correct |
| e-pointd | FAIL A | 463-466, 471-472, 483-491 | see below |

### e-repn
1. The edge to `d-kernel-conditions` points to tex:281-283. That is the L^p remark on U_n, a different claim, which the coverage manifest excludes. The use site is in (repn)-(y19).
2. The only consumer, `l-pointwise-op`, applies (repn) to a g with M_q(g)(x) < ∞. Such a g need not be in any L^p, so the stated hypothesis is never supplied. The wider condition of ruling R12 appears only in NOTE.
3. The conclusion and one edge use (y19), but STATEMENT_SOURCE stops at tex:304. PROOF_SOURCE is `-`; for a gap it should name the prose that asserts the bridge.
4. (B) The interchange opens ΔH_n, H_n, U_{n+h} and I_k(x). The node's own NOTE says "Fubini on I_k(x) × ℝ", but no edge records this.

Replace the fields of the same name and the `d-kernel-conditions` edge; add the four new edges.
```text
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L309
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L309
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); f in the domain of T_{h,n}: no condition is displayed at L301-L309, L281 names L^p, 1 ≤ p ≤ ∞, and L411-L412 uses T_{h,n} g for g with M_q(g)(x) < ∞; normalized by ruling R12 to f measurable with ∫ |f(t)|(1+|t|)^{-1-δ} dt < ∞, which contains both cases
DEPS: d-transition-operator, d-haar-difference, d-haar-average, d-kernel-operator, d-dyadic-interval, d-transition-kernel, d-kernel-conditions
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L303-L308 | K1) and joint measurability make K_{n+h}(u,t) f(t) absolutely integrable on I_k(x) × ℝ, k = n, n−1, which licenses the interchange
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L307-L307 | the two terms of the kernel are the terms H_n and H_{n−1} of ΔH_n
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L307-L307 | H_n and H_{n−1} are opened to averages over I_n(x) and I_{n−1}(x), which are interchanged with the integral in t
EDGE: d-kernel-operator | Fourier_Haar_Multiplers.tex#S2@L303-L307 | U_{n+h} f(u) is opened to ∫ K_{n+h}(u,t) f(t) dt
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L307-L308 | the interchange is on I_k(x) × ℝ, k = n, n−1, with ∣I_k(x)∣ = 2^{-k} finite
```

### s-op-convergence
The title says that the integrals defining T_{h,n} g(x) converge. That needs K1), which is in neither the hypotheses nor DEPS. The stated conclusion, the weighted bound, is what the three dependencies give. K1) is used in `e-repn`, and with the replacement there the conclusion below is exactly its hypothesis.
```text
TITLE: If M_q(g)(x) < ∞ then g satisfies the integrability hypothesis of (repn)
SOURCE_CONCLUSION: ∫ |g(t)| (1+|t|)^{-1-δ} dt < ∞, which is the hypothesis on f in e-repn
```

### s-enn-transfer
`d-maximal-function` is M_q of a ℂ-valued function (R2, and the frozen type). The conclusion uses M_q of a [0,∞]-valued φ, which no node defines, although this change of carrier is the content of the step.
```text
SOURCE_CONCLUSION: ∫ |k(t)| φ(t) dt ≤ B M_q(φ)(x), where M_q(φ)(x) = sup_{I ∋ x} (|I|^{-1} ∫_I φ^q)^{1/q}, i.e. (r24) with |f| replaced by the [0,∞]-valued φ (ruling R7)
```

### s-ms-measurable
```text
DEPS: d-strong-maximal, d-coord-maximal
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iterated operator is opened to its coordinate operators, and joint measurability in (s,𝐱) is proved for each of them
```

### s-ms-congr
φ and ψ have no declared carrier, and q is free.
```text
SOURCE_HYPOTHESES: q > 0; φ, ψ : ℝ^d → [0,∞] with φ = ψ a.e. on ℝ^d
DEPS: d-strong-maximal, d-coord-maximal
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iterated operator is opened to its coordinate operators, each of which sees only integrals over one-dimensional slices
```

### s-tensor-iteration
The hypotheses use points x_j that are not introduced, and the one-dimensional M_q with no edge to it. The step that matches the one-variable bound with the outermost operator of M_q^S is the content of `d-coord-maximal`, which has no edge.
```text
SOURCE_HYPOTHESES: q > 0; a point 𝐱 ∈ ℝ^d; measurable kernels k_j on ℝ and constants B, P_j ∈ [0,∞] with ∫ |k_j(t)| φ(t) dt ≤ B P_j M_q(φ)(x_j) for every measurable φ : ℝ → [0,∞], 1 ≤ j ≤ d, with M_q(φ) as in s-enn-transfer
DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function, s-ms-measurable
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L489 | the outermost operator of M_q^S is the one-dimensional M_q on the slice in x_1; this matches the bound in one variable to the right side
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the one-dimensional bounds that are iterated have M_q(φ)(x_j) on the right
```

### e-pointd
1. g occurs in the conclusion but in neither the hypotheses nor the quantifiers; d is not quantified.
2. `s-tensor-iteration` assumes measurable kernels k_j. Nothing at this node supplies measurability of t ↦ K_{h_j,n_j}(x_j,t). It follows from (y19) and joint measurability (R3); an edge is enough, a separate step node is not needed.
```text
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); q as in (qchoice): q > 1, q'δ ≥ 2 (and q < min{2,p,p'}, which the bound does not use, ruling R9); g a function on ℝ^d on which no condition is displayed (measurability is implicit; the bound is trivial where the right side is ∞)
SOURCE_QUANTIFIERS: ∀ d, ∀ g, ∀ 𝐱 ∈ ℝ^d, ∀ 𝐧, 𝐡 ∈ ℤ^d
DEPS: d-kernel-conditions, d-transition-kernel, d-tensor-kernel, d-strong-maximal, l-pointwise, s-enn-transfer, s-tensor-iteration, s-ms-congr
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L485-L487 | the iteration runs over the factors K_{h_j,n_j}(x_j,·); their measurability in t, a premise of s-tensor-iteration, comes from formula (y19) and the joint measurability of K_{n+h} (R3)
```

## Coverage items

| Item | Verdict | Spans re-read |
|---|---|---|
| cov-y26-operators-u-n | PASS | 277-280 |
| cov-r15-haar-operators-h-n-h | FAIL A | 285-290 |
| cov-thn-transition-operators-t-h-n | PASS | 291-293 |
| cov-repn-integral-representation-t-h-n | PASS | 301-304 (the formula, 305-309, has its own item) |
| cov-strong-maximal-operator-m-q-s | PASS | 385-387 |
| cov-in-particular-t-h-n-g | PASS | 411-412 |
| cov-s3-tensor-kernels-u-bold-n | FAIL A | 471-477 |
| cov-s3-delta-h-bold-n-commute | PASS | 477-480 (the citation of Kar6, Lemma 7, is recorded in the reason) |
| cov-s3-t-bold-h-n-composition | PASS | 480-483 |
| cov-s3-prodker-kernel-of-t | PASS | 483-486 (L483-L486 would show the whole claim; optional) |
| cov-s3-prodker-formula | PASS | 483-486 |
| cov-s3-pointd | PASS | 487-490 |
| cov-s3-pointd-choice-of-q | PASS | 463-466, 491 |

**cov-r15-haar-operators-h-n-h** (minor). The range includes tex:290, the projection remark. That remark is a separate EXCLUDED item, and the NOTE of `d-haar-difference` says it is not part of the node.
```text
SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
```

**cov-s3-tensor-kernels-u-bold-n, and a missing item.** The excluded range contains tex:471-472: work on ℝ^d with a one-dimensional family satisfying K1)-K4). This is the first hypothesis of the root `e-pointd`, whose edge to `d-kernel-conditions` cites these lines. It cannot be excluded. Shorten the item and insert a new one before it. I found no other uncovered unit in tex:470-491.
```text
SOURCE: Fourier_Haar_Multiplers.tex#S3@L472-L477

ITEM: cov-s3-standing-premise
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L471-L472
DISPOSITION: NODE e-pointd
REASON: standing premise of Section 3.1 (functions on ℝ^d, one-dimensional family satisfying K1)-K4)); it is the first hypothesis of e-pointd and the locator of its edge to d-kernel-conditions [carrier ℝ^d and the family K_n]
COVERAGE_STATUS: PROPOSED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: -
```

## The two source proofs

- **"In particular", tex:411-412.** Represent T_{h,n} g(x) by (repn), take absolute values, apply (point); finiteness of M_q(g)(x) makes (repn) applicable. All present. The case M_q(g)(x) = ∞ is empty in the source and trivial in the frozen form.
- **"iterating Lemma 2.3 in each variable", tex:487.** Measurable representative, Tonelli, inner bound with d−1 variables, measurability in the outer variable, one-dimensional bound for a [0,∞]-valued function, outermost operator. All present except the measurability of the factors (see `e-pointd`).

## Outside the 15 nodes (no verdict)

- Stale Phase 1 text: the NOTEs of `l-pointwise` and `d-transition-kernel` say (repn) is excluded, the NOTE of `d-maximal-function` says M_q^S is excluded, and the REASON of `cov-uniform-l-p-boundedness-of-u` speaks of "the excluded operators".
- `GLOBAL_REVIEW_REF` covers only the Phase 1 closure. The roots `l-pointwise-op` and `e-pointd` still need a global review.

## Delta confirmation

**PASS.** Reviewer: reviewer-slice-phase2-2026-12-12. This checks the lines applied after docs/GLOBAL-REVIEW-PHASE2-2026-12-12.md ("the report"), findings 1-6. No line needs a replacement. Source re-read: tex:301-315, 405-414, 460-491, and 523-569 for later uses.

- `DEPGRAPH.md` `4f850fb685f00baa124da169617d19fe5554aaab4eaa31f18cb45621c8c47dff`
- `DEPGRAPH_COVERAGE.md` `2c56e4c4ac93c72b6248580cb0f3979300c2bd7138f7fd3baeec08d3c9a819ed`

| Changed line | Verdict | Check |
|---|---|---|
| CONVENTIONS | PASS | R5 was written for M_q; the Phase 2 audit extends it to the coordinate operator, and M_q^S only iterates that. The sentence on φ agrees with R7 and the frozen definitions |
| WRITER | PASS | accurate; see note 1 |
| GLOBAL_REVIEWER, GLOBAL_REVIEW_REF | PASS | that report covers all three roots; its author is neither a writer nor an extractor |
| e-repn, SOURCE_HYPOTHESES | PASS | R12 says a.e.-measurable; my "measurable" was too strong for its consumer |
| s-op-convergence, SOURCE_HYPOTHESES | PASS | now gives exactly the hypothesis of e-repn |
| s-ms-measurable, DEPS and EDGE d-maximal-function | PASS | true: shrinking (a,b) to rational intervals containing x_j and monotone convergence, also when the average is ∞; q > 0 |
| s-ms-congr, DEPS and EDGE d-maximal-function | PASS | true; both edges follow rule B above, which I had not applied fully |
| s-tensor-iteration, SOURCE_HYPOTHESES | PASS | the reference to a node that is not a dependency is gone |
| l-pointwise, NOTE | PASS | agrees with R11 and the NOTE of l-pointwise-op |
| e-pointd, NOTE | PASS | B = C₁γ^{∣h_j∣} ≠ 0 since C₁ > 0 and γ > 0; with B = C₁, P_j = γ^{∣h_j∣} the step gives C₁^d γ^{‖𝐡‖₁} |
| cov-constancy-of-k-h-n-t, REASON | PASS | tex:315 is false as printed, see below; used in no root |
| cov-u41-fefferman-stein-vector-valued-maximal, REASON | PASS | (u41) is first used in a proof at tex:556 |
| cov-lemma-2-3-statement-point-incl, DISPOSITION and REASON | PASS | tex:405-414 states both roots |
| cov-qchoice-conditions-on-q (new) | PASS | tex:463-465 is the display, imported at tex:491 |
| cov-remark-2-4-gammap-qchoice, REASON | PASS | γ(δ,p) first appears at tex:533 and the choice of q at tex:557. The overlap with the new item is stated |

**tex:315.** On a dyadic interval of length 2^{-n+1} the second average in (y19) is constant, and the first takes one value on each half. So K_{h,n}(·,t) has opposite values on the two halves. Example: K_m(x,y) = 2^m ψ(2^m(x−y)), ψ(s) = s(1−s²)² on [−1,1] and 0 elsewhere, which satisfies K1)-K4) for 0 < δ ≤ 1 and some μ. With h = n = 0, t = 1 the values are −1/6 on [0,1) and 1/6 on [1,2). The correct length is 2^{-n}.

**Anything beyond the findings?** No. Every changed line is in the report verbatim, except the l-pointwise NOTE (exactly the substitution of finding 5c), WRITER (the answer to the question in finding 6) and two generated dashboard counts (106 edges, 50 items).

**Marking REVIEWED: yes**, for all 15 nodes and all 15 coverage items that are PROPOSED. With them marked, a scratch copy passes the linter with `--require-reviewed` (exit 0). Two notes, neither blocking:
1. The linter compares GLOBAL_REVIEWER with WRITER as whole strings, so a two-name WRITER weakens that gate. Today the names differ, by inspection.
2. REVIEWER should name someone who read the present text and did not write it. Use `reviewer-slice-phase2-2026-12-12`, except for `cov-s3-standing-premise`, whose text is mine: use `reviewer-global-phase2-2026-12-12`. The four older items changed here (cov-constancy…, cov-u41…, cov-lemma-2-3…, cov-remark-2-4…) still name the Phase 1 reviewer, who saw other text: use `reviewer-slice-phase2-2026-12-12`.
