PASS

# Global root-closure topology review, Phases 1-6

- Reviewer: reviewer-global-phase6-2026-12-12. Not the writer, not a slice reviewer. I wrote no line of the graph as it stands.
- Scope: twenty-three roots, 191 nodes, 812 edges, 256 coverage items. The records under review are the 28 PROPOSED nodes (8 frozen anchors, 20 intermediate nodes) and the 55 PROPOSED coverage items `cov6-*`.
- Source re-read: tex:100-300 and tex:1010-1212.
- Lean read, statements and proofs: the thirteen Phase 6 modules MartingaleDifference, MartingaleMaximal, SmoothSpace, SmoothMartingale, SmoothMartingaleLarge (except about 15 lines of one elementary lemma), MartingaleSquareFunction, MultiMartingale, ProductFiltration, ProductMartingale, HaarMartingale, LogUpperBound, RademacherExample, LogBound; the four providers `Internal/{SmoothSpaceLpTwo, ProductSystemSmooth, ProductSystemMaximal, LogarithmicBound}.lean`; the eight new files in `Frozen/`. Of the older modules I read the statements that Phase 6 uses (`eLpNorm_iSup_le_of_tendsto` with its proof).
- Linter (`scripts/proof_depgraph.py`, exit code read from the program itself, options `--require-complete-coverage --require-all-reachable`): exit 0 on the files as given; exit 0 (`--write-dashboard`, then `--check`) on the corrected copies; exit 0 with `--require-reviewed --check` on a further copy in which the 28 nodes and 55 items are marked REVIEWED with this reviewer. With `--require-reviewed` on the corrected copies themselves the exit code is 1, as it must be while the records are PROPOSED.
- Corrected copies, in `<scratch>/workers/GLOB6/`: `DEPGRAPH.corrected.md` (`077a96a091f14d53f02d7c65d8a79a28f9e21d4541e4c20860872b35e337ab94`) and `DEPGRAPH_COVERAGE.corrected.md` (`9bc2d6fe035cb709d4a4c9bb8a1ce62105ee5bae363cbe1a0ac2e5e7519bac01`). They contain the replacements below and nothing else. The records in them are still PROPOSED. The marked copies are `DEPGRAPH.marked.md` (`ac32c541c6a361093dbda6fcb8cae292ac76554f1dd8828f83a69dc8ecc87a70`) and `DEPGRAPH_COVERAGE.marked.md` (`d2962f0aca292f9f621486448b292c8e6058c974340428af5f4247b811407448`) in the same folder. The script is `build.py` there.

**Files as read (sha256)**

| File | sha256 |
|---|---|
| DEPGRAPH.md (snapshot, equal to the live file) | `87977dcae6e338cb9970949b94a268781412b7c34a83ad7640f94068bc5d60dd` |
| DEPGRAPH_COVERAGE.md (snapshot, equal to the live file) | `d9bc5e53b02e1c1417060ae45f395a94fc6365e89f07f84ce78a4677ab31462f` |
| depcheck.txt | `566bc24a6d189fa48cf7c2ef9ad5481ac610668bae1df3344fb7cb105f46efc7` |
| leanref6.json | `112984e07657544745e25fdfb36ab0573f42abbb5dd7c08cc79ec0d7caf3e362` |
| Fourier_Haar_Multiplers.tex | `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` |
| AGENTS.md | `756c22054db39dcb2dec3d54c7c6a439d38924f8b8db2957917f51209450ea90` |
| docs/frozen-anchors.json | `4d9de0bfd28ab86ac64d17adbeb5d3ffe0a846d017603b3443419ed958d4a10f` |
| docs/GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md | `d70a4e4ee67b843b8bab6e4b432248340fa48537ebbe42b6b65b98b2a6612369` |
| docs/GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md | `9a4fcaccff07a480d42c9088b4bcfad30b5993906d1d79e0f7de597ae3188127` |
| docs/PROPOSAL-PHASE6-2026-12-12.md (rulings R36-R42) | `9616aee5a57b1fcf79769cc1746b84553ac671b1cd85b9b013e9f068be20367b` |
| docs/SOURCE-FINDINGS.md | `6978d2799a290a56cb8418f99e76775cb2fe9edabcb46230c2c2594ea70cb195` |
| scripts/proof_depgraph.py (run, not reviewed) | `9919757b86ada5758c3635b521f73ebf8057fa8ae09762f5cf4b63387b6e20ee` |
| `shasum -a 256 *.lean` in `FourierHaarMultipliers/`, piped to `shasum -a 256` (73 files) | `b9b1037530d9f7c5d0700f71edebd27e800eb627668e768628cfb2ecbb587824` |
| the same for `Frozen/*.lean` (66 files) | `d5d43373e64c555ed2ac429bb6afd8fe51e2d9c01c128895e4e65edcc1c81f4f` |
| the same for `Internal/*.lean` (26 files) | `0c331e76fbf9d5bfc87d39fd4f06558014c605a2f498098e5d1731ac18a9d995` |

The last three rows identify the state of the Lean files during the review; I did not read all of them.

**Blocking means:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, or uncovered source. I found none. No field of any node or item needs a change. Findings 1 and 2 are sentences outside the records that go out of date with this review. Finding 3 adds a sentence on what the manifest does not cover. Finding 4 lists preferences.

## May the PROPOSED records be marked REVIEWED?

**Yes, all 28 nodes and all 55 coverage items, now, with `REVIEWER: reviewer-global-phase6-2026-12-12`.** I change no line in any of them, so for each of them I did not write the final wording.

This includes the records whose present wording comes from someone other than the writer. I checked these word by word against the tex and the Lean:

- by the reviewer of slice A: d-martingale-difference, s-sigma-finite-support, s-weighted-jensen, s-md-closure, s-even-lq-smooth, s-square-function-small, s-square-function-large, cov6-martingale-differences;
- by the reviewer of slice B: d-multi-martingale-difference, cov6-intro-t4-from-t1-t5, cov6-arrays, cov6-t5-g-martingale, cov6-t4-upper, and the three new items cov6-intro-indicator-arrays, cov6-intro-t2-overview, cov6-intro-organization;
- by the director: the LEAN_* fields of the 28 nodes.

Every fenced replacement of the two slice reviews is in the files (checked by script).

**Records whose wording I change:** none.

**Text that I wrote and that another person must read:** the two fields GLOBAL_*, the last sentence of the intro paragraph on Phase 6, and the end of the preamble of the coverage manifest, which has one new sentence (finding 3).

## Roots

| Root | Closure | Phase 6 nodes in it | Verdict |
|---|---|---|---|
| l-pointwise | 25 | 0 | PASS, unchanged |
| l-pointwise-op | 32 | 0 | PASS, unchanged |
| e-pointd | 33 | 0 | PASS, unchanged |
| c-haar-resolution | 32 | 0 | PASS, unchanged |
| p-p1 | 65 | 0 | PASS, unchanged |
| t-t2-forward | 75 | 0 | PASS, unchanged |
| t-t2-reverse | 76 | 0 | PASS, unchanged |
| cor-c-smooth | 79 | 0 | PASS, unchanged |
| c-haar-block-expansion | 17 | 0 | PASS, unchanged |
| c-block-multiplier-resolution | 97 | 0 | PASS, unchanged |
| e-sharplp | 97 | 0 | PASS, unchanged |
| t-t1 | 98 | 0 | PASS, unchanged |
| c-torus-block-resolution | 116 | 0 | PASS, unchanged |
| c-torus-haar-resolution | 48 | 0 | PASS, unchanged |
| c-torus-haar-expansion | 47 | 0 | PASS, unchanged |
| t-t3 | 130 | 0 | PASS, unchanged |
| l-haarshift | 55 | 0 | PASS, unchanged |
| l-down | 120 | 0 | PASS, unchanged |
| l-up | 137 | 0 | PASS, unchanged |
| l-ell2smooth | 2 | 2 | PASS |
| t-t5 | 18 | 18 | PASS |
| t-t8 | 26 | 22 | PASS |
| t-t4 | 130 | 25 | PASS |

(The closures count the root.) The 163 older nodes and 201 older items are equal, character by character, to the marked copies of the Phase 5 review, so "No older record was changed" is true. No older node depends on a Phase 6 node, and no sentence of an older record became false through Phase 6.

The four new roots agree with the frozen Lean statements in hypotheses, order of quantifiers, dependence of constants and conclusion. For all 66 anchors the path, export name, contract and ABI hash in the graph equal those in docs/frozen-anchors.json; for the 8 new ones I also compared the source range. The file hashes of all definition-closure entries in the manifest match the files.

How each proof is assembled from the direct dependencies:

- **l-ell2smooth.** Sum the inequality of d-smooth-space over the coordinates. All four series converge, because x+y and x-y lie in ℓ²(X). The index set is arbitrary; no completeness, no D ≥ 0.
- **t-t5.** s-product-system-md gives that (g_𝐧) lies in L^p(ℝ^d) and is a martingale difference family in each index. For a cube A the family 1_{𝐧∉A} g_𝐧 has the same property, index by index (s-md-closure (d)). s-multi-smooth for this family, with the coefficients set to 0 off a finite set t disjoint from A, bounds ∑_{𝐧∈t} λ_𝐧 g_𝐧 by the difference of the sums of g_𝐧 over a large cube and over A, which is small by the hypothesis on f. So the net of finite sums is Cauchy. L^p(ℝ^d;X) is complete. With A = ∅ the norm bound passes to the limit, and the p-th root turns D^{dp} into D^d.
- **t-t8.** t-t5 with X = ℂ and D = 1 (s-smooth-basics (a)) gives F_k for each row. s-multi-maximal bounds the maximal sums over the cubes by C(1+log N)^{d/2} times the norm of the cube sums of g_𝐧, which tends to ‖f‖_p. s-weak-norm (f) passes to the limit for the supremum over all k ∈ ℕ; the rows k ≥ N are 0.
- **t-t4.** (i) is s-haar-log-upper. (ii) is t-t1 for the same Λ with A = C(1+log N)^{d/2}. For (iii) take Λ and f ≠ 0 from s-rademacher-lower, insert f into the hypothesis and divide by ‖f‖_p, which is neither 0 nor ∞; for 𝒯*_Λ first pass to ℋ*_Λ by t-t1. The constants of T1 and of the two bounds precede T, N and Λ, so C depends on d and p only. A = ∞ is harmless.

The nodes below them that carry the new argument:

- **s-weighted-jensen.** The support of u is a countable union of sets of m_0 of finite measure, so μ restricted to it is σ-finite on m_0 and Mathlib's conditional Jensen inequality applies on pieces where u is bounded. This is the only place with a conditional expectation.
- **s-smooth-martingale-small, -large.** The largest index a is split off. The sum over n < a is ℱ_{a-1}-measurable with σ-finite support (s-sigma-finite-support (c), (d)), which is what the Jensen step needs. For p ≤ 2 no maximal inequality is used; for p ≥ 2 the term with ‖∑ g_n‖_p is absorbed, and it is finite because all ∫ ‖g_n‖^p are. D = 0 and X = 0 are treated by s-smooth-basics (c), (d).
- **s-square-function-small, -large.** The spaces are 1-smooth, so the parallelogram law holds (s-smooth-basics (b)) and no inner product is needed. Weights are measurable because the g_n are replaced by ℱ_n-measurable versions. Doob's inequality comes after Hölder's, as the corrected edge reasons say.
- **s-multi-smooth.** Induction on d for all X at once, with ℓ²(I_1;X) as the new space (s-finite-l2-smooth) and s-md-closure (b), (c) for the two derived families. For d = 0 both sides have one term and the constant is 1; only there the separate measurability hypothesis matters.
- **s-multi-maximal.** q = 2m with m = max(1, ⌈(log N)/2⌉) gives N^{1/(2m)} ≤ e and 2m-1 ≤ 1+log N, also for N = 1.
- **s-haar-block-md.** For fixed 𝐤 the functions h_{𝐧-𝟏,𝐤} are a product system of one-variable martingale difference sequences. The sum over 𝐤 (c-haar-block-expansion, 1 < p < ∞) has at most one nonzero term at each point, so the partial sums are dominated by |ΔH_𝐧 f|, which is integrable on sets of finite measure.
- **s-haar-log-upper.** s-haar-block-md and s-multi-maximal on cubes; c-haar-resolution (b), (c) for the limits; s-weak-norm (f).
- **s-rademacher-lower.** For d ≥ 1 and N ≥ 2^d one has m = ⌊log_2 N / d⌋ ≥ 1, (2^m)^d ≤ N and 1+log N ≤ (1+2d)m. At almost every point of [0,1)^d one row gives at least (m/2)^d, and ‖f‖_p = ‖F‖_p^d ≤ (C√m)^d. In the other cases one row ≡ 1 and (1+log N)^{d/2} ≤ (1+d)^{d/2}. f ≠ 0 because the maximal function of 0 is 0 (s-haar-block-ops).

**Circular arguments.** The graph is acyclic, and I found no cycle in disguise.

1. The closure of t-t4 contains neither t-t5 nor t-t8 nor l-ell2smooth, so "T4 does not rest on T8 or T5" is true.
2. The closure of t-t8 contains t-t5 and not t-t4. The closure of t-t5 contains neither.
3. The closure of t-t1 contains no Phase 6 node.
4. The lower bound does not use the upper bound: the only Phase 6 nodes below s-rademacher-lower are itself and d-bounded-arrays. (In the source the lower bound for p ≠ 2 uses the upper bound.)
5. In s-multi-smooth the induction hypothesis is for d-1 and all spaces; the one-parameter inequalities below it do not use it.

**Junk values.** haarBlock is 0 when ΔH_𝐧 f is not in L^p; c-haar-resolution (a) excludes this for 1 < p < ∞. The value 0 of `∑'` in the maximal sums is excluded by c-haar-resolution (c) and t-t1 (i), (ii). Integrals of the martingale differences occur only over sets on which integrability is part of the definition; the Haar coefficients in c-haar-block-expansion converge by Hölder's inequality. D = 0 forces X = 0, and D^0 = 1 for d = 0. Empty boxes, N = 1 (in T8) and d = 0 are allowed and harmless.

## Nodes

"Lean" answers: do the declarations named in the record, together, state what the node states?

| Node | Verdict | Lean | Remark |
|---|---|---|---|
| d-smooth-space | PASS | yes | frozen; every real D |
| d-martingale-difference | PASS | yes | frozen; R36; the rewritten NOTE is right for tex:1023 and tex:1108 |
| d-product-system | PASS | yes | frozen |
| d-bounded-arrays | PASS | yes | frozen; R39 |
| d-multi-martingale-difference | PASS | yes | NOTE: "only if f is a product" is true (the cube sums of a product system are products, and products are closed in L^p) |
| d-coord-filtration | PASS | yes | |
| s-sigma-finite-support | PASS | yes | (a)-(d) |
| s-weighted-jensen | PASS | yes | the list of the choices of u and g in the NOTE is complete |
| s-md-closure | PASS | yes | (a)-(d); completeness where Lean has it |
| s-doob | PASS | yes | |
| s-smooth-basics | PASS | yes | (a)-(d) |
| s-finite-l2-smooth | PASS | yes | |
| s-even-lq-smooth | PASS | yes | the proof in the NOTE is that of Lean |
| l-ell2smooth | PASS | yes | frozen root |
| s-smooth-martingale-small, s-smooth-martingale-large | PASS | yes | factor D^p for the p-th powers |
| s-square-function-small, s-square-function-large | PASS | yes | the rewritten edges to s-doob are right |
| s-multi-smooth | PASS | yes | (A_d), (B_d) are private, as the NOTE says; the statement itself is public |
| s-multi-maximal | PASS | yes | |
| s-product-system-md | PASS | yes | p ∈ [1,∞] |
| t-t5 | PASS | yes | frozen root; R37, R38 |
| t-t8 | PASS | yes | frozen root; R37, R39, R41 |
| s-dyadic-filtration | PASS | yes | (a)-(c) |
| s-haar-block-md | PASS | yes | closes the gap of tex:1147 |
| s-haar-log-upper | PASS | yes | N ≥ 1 |
| s-rademacher-lower | PASS | yes | |
| t-t4 | PASS | yes | frozen root; R39, R40; one Λ and one C in (iii) |

I settled every hit in `depcheck.txt`; none is a missing or false edge. There is no edge that Lean does not use.

- *Types and definitions carried between prerequisites, no edge by the house rule:* d-coord-filtration in t-t5, t-t8, s-haar-log-upper; d-multi-martingale-difference in t-t8, s-haar-log-upper; d-smooth-space in s-multi-maximal, t-t8; s-dyadic-filtration and d-tensor-haar-difference in s-haar-log-upper; d-weak-lp-norm in t-t4; d-lp-space throughout.
- *d-dyadic-left* in s-dyadic-filtration, s-haar-block-md, s-rademacher-lower: the left endpoint of I_n(x), which is part of the statement of d-dyadic-interval.
- *s-tensor-operator* in s-rademacher-lower: only inside s-haar-block-ops.
- *Merged private names:* s-two-point, d-dyadic-interval, s-dyadic-avg-hilbert and s-md-closure in the nodes s-smooth-martingale-small, s-square-function-small and s-square-function-large. The modules SmoothMartingale and MartingaleSquareFunction import, besides Mathlib, only one another's martingale and smoothness modules, so no Haar module and no TwoPointInequality can be reached.

## Coverage items

Every nonblank line of tex:233-262 and tex:1014-1205 lies in a `cov6` item, except 1044 (`\end{remark}`) and 1129 (`\end{proof}`). Every node named in a disposition exists, every Phase 6 node is named by at least one item, and an item is EXCLUDED exactly when its REASON begins with NOT NEEDED. All ten references cited in tex:1014-1205 have an item.

| Items | Verdict |
|---|---|
| USED (23): cov6-t4, cov6-t3-display, cov6-reduction-t1, cov6-t4-display, cov6-lower-plan, cov6-martingale-differences, cov6-t2-product-system, cov6-t8, cov6-t5-display, cov6-remark-lq-norm, cov6-dsmooth, cov6-hilbert-smooth, cov6-ell2smooth, cov6-ell2smooth-proof, cov6-t5, cov6-t5-first-index, cov6-t5-induction-step, cov6-t5-iteration, cov6-t5-lambda-bound, cov6-t8-lambda-bar, cov6-t8-pointwise, cov6-tensor-example, cov6-tensor-transform | PASS. The named nodes state what the lines state |
| USED in part (6): cov6-arrays, cov6-general-martingales-plan, cov6-remark-smoothness, cov6-t8-conclusion, cov6-factorized, cov6-lower-conclusion | PASS. The unused part is named. The reason for N = ∞ in cov6-arrays is that of ruling R39 and is right |
| REPLACED (16): cov6-intro-t4-from-t1-t5, cov6-bcl, cov6-bdg, cov6-bdg-citations, cov6-t5-sj, cov6-t1-claim, cov6-t5-w-space, cov6-t5-g-martingale, cov6-t5-product-lp, cov6-t8-q, cov6-t4-upper, cov6-nikishin-ulyanov, cov6-lower-plan-general-p, cov6-small-n, cov6-n1-choice, cov6-onefactor | PASS. Each names the nodes that take over the work, and those nodes do |
| NOT NEEDED, EXCLUDED (10): cov6-intro-indicator-arrays, cov6-intro-t2-overview, cov6-intro-organization, cov6-heading, cov6-unit-interval-version, cov6-remark-history, cov6-interpolation, cov6-marcinkiewicz-citation, cov6-kaka-citation, cov6-dsharp | PASS. None of these is used in a Phase 6 proof, and none is a theorem or lemma of the paper |

On the three items added by slice B: that λ_k = 1_{S_k} is a special case of t-t1 is right, and no node states that ∑_{𝐧∈S_k} 𝒯_𝐧 is the multiplier of G_k (s-block-multiplier-symbol and s-symbol-calculus (d) give it for finite S_k only). All nodes that cov6-intro-t2-overview and cov6-intro-organization name exist and are what the items say.

**What the manifest does not cover.** With Phase 6 the items cover the paper from tex:182 to tex:1205. In tex:1-232 the following have no item: the preamble, title and front matter (tex:1-130, 142), the abstract (tex:131-140), Section 1.1 (tex:144-178: the display (r22), the trivial bound N^{1/p}, the history of logarithmic bounds and its references) and the heading tex:181. After tex:1205 there are Section 7 (tex:1207-1366, Weyl multipliers) and the references. No node or item has a locator in these parts. Nothing in them is used in a proof, and what the abstract announces is T1, T2 and T4; its formulation with the sets G_k is the subject of cov6-intro-indicator-arrays. The manifest is honest in so far as it lists the ranges that it treats and claims no others. But its first sentence says "every theorem-like source unit … and citation", and no line names the gaps; a reader must work them out, and Section 7, which contains corollaries of the paper, is named only inside the reason of cov6-intro-organization. Finding 3 adds one sentence.

## Header, conventions, external policy

- ROOTS (23), FROZEN_ANCHORS (66), CORPUS, FROZEN_MANIFEST and WRITER are right. The manifest hash equals that of the file. STANDING_ASSUMPTIONS `-` is right.
- EXTERNAL_POLICY is true. No node has KIND external, assumption or route, and all 191 have LEAN_STATUS PROVED. Of the 22 leaves the five new ones are definitions: d-smooth-space, d-martingale-difference, d-product-system, d-bounded-arrays, d-coord-filtration. What the source cites in Section 6 (Ball-Carlen-Lieb, Zorin-Kranich and Pisier, the product Littlewood-Paley inequality for martingales, Nikishin-Ul'yanov, Marcinkiewicz, Chang-Wilson-Wolff) is proved in the form needed or not used; no record hides it.
- CONVENTIONS R36-R42 agree with the proposal and with the frozen statements.
- Intro of DEPGRAPH.md: the counts (eight anchors, of them four definitions and four roots; twenty intermediate nodes), the thirteen modules, the four providers and the description of the proofs are right. Its last sentence goes out of date (finding 1).
- Preamble of DEPGRAPH_COVERAGE.md: right, except that its last sentence goes out of date (finding 2); see also finding 3.

## Findings

**1. Intro paragraph on Phase 6 and the fields GLOBAL_* (not blocking; out of date after this review; apply).** The paragraph says that the records are not reviewed. Replacement below.

**2. Preamble of DEPGRAPH_COVERAGE.md (not blocking; out of date after this review; apply).** "They are not reviewed." Replacement below.

**3. Preamble of DEPGRAPH_COVERAGE.md (not blocking; incomplete; apply).** The manifest does not say which parts of the paper have no item. One sentence is added in the same replacement.

**4. Preferences (no replacement; not in the corrected copies).**
- cov6-t5-g-martingale and the NOTE of s-product-system-md put a paraphrase of tex:1107 in quotation marks. The sense is that of the source, which reads "For fixed values of the variables other than x_j, the function G is a one-dimensional W-valued martingale in x_j".
- LEAN_NOTE names seven declarations that are in another file than LEAN_REF, without the file: aestronglyMeasurable_sum_lt, aestronglyMeasurable_sumsq_lt and isSmoothSpace_zero_eq in SmoothMartingale.lean, IsSmoothSpace.lp_two in SmoothSpace.lean, productSystem_smooth_bound and productSystem_maximal_bound in ProductMartingale.lean, maximalSum_boundedArrays_log_bounds in LogBound.lean. All exist.
- s-rademacher-lower: "at every point of [0,1)^d" in the NOTE, and "at each point" in cov6-factorized, hold almost everywhere for the L^p classes. CONSTANT_SCOPE says that Λ and f depend on N, d and p; Λ depends on N and d only.
- d-multi-martingale-difference, NOTE, and cov6-t4-upper say "for every f ∈ L^p"; meant is 1 < p < ∞, as in s-haar-block-md.
- cov6-bcl and s-even-lq-smooth say that even exponents suffice for T8; through s-multi-maximal they also suffice for T4.
- The optional wording in the two slice reviews. I agree with the reviewers that none of it is an error.

## Replacements

No record changes. No edge is added or dropped.

### header of DEPGRAPH.md
```text
GLOBAL_REVIEWER: reviewer-global-phase6-2026-12-12
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md
```

### intro paragraph of DEPGRAPH.md (Phase 6), its last lines
OLD
```text
statement names it or its proof opens it, not if it only occurs in a type. No older record was changed. Every
new record is TOPOLOGY_STATUS PROPOSED and not reviewed, and GLOBAL_REVIEWER / GLOBAL_REVIEW_REF are `-`: the
global reviews of Phases 1-5 (docs/GLOBAL-REVIEW-*.md) cover the older part only.
```
NEW
```text
statement names it or its proof opens it, not if it only occurs in a type. No older record was changed. The
Phase 6 part was reviewed in docs/GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md.
```

### preamble of DEPGRAPH_COVERAGE.md, its last line
OLD
```text
nodes or NOT NEEDED. The new items have ids cov6-*; they are not reviewed.
```
NEW
```text
nodes or NOT NEEDED. The new items have ids cov6-*; they were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md.
Not covered: the abstract (tex:131-140), Section 1.1 (tex:146-178, history and references) and Section 7 (tex:1207-1366,
Weyl multipliers) have no items. No proof in the graph uses them.
```

### the 28 nodes and 55 items, when they are marked
```text
TOPOLOGY_STATUS: REVIEWED
REVIEWER: reviewer-global-phase6-2026-12-12
```
In the coverage items the first field is `COVERAGE_STATUS`. Run `--write-dashboard` afterwards: the dashboard shows the status of each node.

## Judgement on the source

Entries 15 to 21 of docs/SOURCE-FINDINGS.md, as the Phase 6 records cite them, are right. I found no new error in tex:233-262 or 1014-1205.

## Not checked

- No Lean or lake was run, no axiom audit, no recomputation of the ABI hashes or of the prefix and suffix hashes of the theorem anchors. LEAN_STATUS and the words "orchestrator-verified" rest on the director's script.
- `depcheck.txt` was taken as given; `uses.tsv` was not used.
- The 163 older nodes were compared with the final Phase 5 graph, which is a copy in another worker's scratch folder, and not reviewed again. Of them I read those that a Phase 6 node uses, and not the proofs in their modules.
- The blueprint, the audit and the seal audit of Phase 6 were not compared with the graph.
- The works cited in the paper were not consulted. Section 7 was searched for its headings and references to T3 only.
- No one else has read my replacement lines.
