PASS

# Global root-closure topology review, Phases 1-4

- Reviewer: reviewer-global-phase4-2026-12-12. Not the writer, not the slice reviewer. I wrote no line of the graph as it stands.
- Scope: twelve roots, 119 nodes, 468 edges, 141 coverage items. The records under review are the 33 PROPOSED nodes (28 new, and d-tensor-haar-difference, d-haar-block, c-haar-resolution, s-haar-block-ops, t-t2-forward with a new NOTE) and the 38 PROPOSED coverage items (26 new, 12 older ones revised).
- Source re-read: tex:60-235 and 555-760, so all of 182-232 and 668-711.
- Lean read: every file in `Frozen/` that a Phase 4 node uses; with their proofs, the modules FourierSymbol, SymbolPairing, SymbolOperations, SmoothMultiplierKernel, OrthantProjection, MarcinkiewiczZygmund, SharpBlocks, SharpTransference, BlockMultiplier, KernelFamily and the providers Internal/{HaarBlockExpansion, BlockMultiplierExistence, SharpLittlewoodPaley, MaximalEquivalence}.
- Linter: exit 0 on the files as given; exit 0 (write, then `--check`) on a scratch copy with every replacement below; exit 0 with `--require-reviewed` on that copy with all PROPOSED records marked REVIEWED and this review named. Counts in all three: 119 nodes, 468 edges, 141 items.
- Corrected copies, in `<scratch>/workers/GLOB4/`: `DEPGRAPH.corrected.md` (`16aff9cb0af6698d05cbf6412c6ccfd18151ab58e8294c9e6b076389619ec40c`) and `DEPGRAPH_COVERAGE.corrected.md` (`2c84d659465e7bc488d1d3b072a0b23924fe0d124092268df90df57acaf0c935`). They contain the replacements below and nothing else. The records in them are still PROPOSED.

**Files as read (sha256)**

| File | sha256 |
|---|---|
| DEPGRAPH.md (snapshot, equal to the live file) | `44eb4ee91b1ad97d877e2b122fa16f7d407c63eae09cc22b4e2770691e69590b` |
| DEPGRAPH_COVERAGE.md (snapshot, equal to the live file) | `73740db3ba5cc1abd00c0c47d3698c4dab39194bbb729710e4e0080ff5562208` |
| depcheck.txt | `4bd28840f693877e715014dee5faeca8546ad3b3c4f72c6c4bbfd954c416aca2` |
| uses.tsv | `2956b9cc9b6d9f84950432f6886d7c990efd8dbb4e4db04228749608a2fc1a06` |
| Fourier_Haar_Multiplers.tex | `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` |
| AGENTS.md | `abecec09df0c5cfb7815e428bcd407477e1ebe9ad149ec60c0f75d76deb81771` |
| docs/frozen-anchors.json | `19462791ef95ea6ccf1096bcd52c4f0ee910e2b960d5e84b86dec8e55513a090` |
| docs/GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md | `34a6c4d4faf38be8327b98d56b0b54057c9415a6565cb3943ac4b3f7db8120d9` |
| docs/PROPOSAL-PHASE4-2026-12-12.md (rulings R23-R28) | `d376363722845318700cf05c004c6d3cf16a3081d4285bbdf928ef4bc1718a44` |
| docs/PROPOSAL-PHASE3-2026-12-12.md (heads of rulings R13-R22) | `e4e4bce5d27002abada2b042002766d7b41535eb946fe85c73af6da533c61935` |
| docs/SOURCE-FINDINGS.md | `ee24e512f539058188b253d3a79e8469ba01a795284b9153e65f3e3a784f184c` |
| docs/GLOBAL-REVIEW-PHASE3-2026-12-12.md | `9726f8ce3ab75228b887e5fdfc13fe8151838a7d3ff6f9eadd588faf3b2dfa3e` |
| `shasum -a 256 FourierHaarMultipliers/*.lean` piped to `shasum -a 256` (43 files) | `b697a4e82ac1336c0acc82ee9c7a3780085e862d5be3f6cfc8133a92459c319a` |
| the same for `Frozen/*.lean` (39 files) | `1b48ed73a69f6a04f2e3568660bb691a63255f842ca7947a7c62e2695ccc6365` |
| the same for `Internal/*.lean` (15 files) | `b2cc821c56cac3ab97229198bb26e4f774e299fae4ba04014a07e3357c8576fb` |

The last three rows identify the state of the Lean files during the review; I did not read all of them.

**Blocking means:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, or uncovered source. I found none. No statement, hypothesis, quantifier, dependency or edge of any node needs a change. Findings 1-4 are text that is out of date or incomplete, outside the PROPOSED records. Finding 5 lists preferences.

## May the PROPOSED records be marked REVIEWED?

**Yes, all 33 nodes and all 38 coverage items, now, with `REVIEWER: reviewer-global-phase4-2026-12-12`.** I change no line in any of them, so for each of them I did not write the final wording. This includes the lines written by the slice reviewer and those of the director.

Nodes: d-dyadic-rectangle, d-fourier-transform, d-block-multiplier, d-haar-mother, d-haar-function, d-has-symbol, s-symbol-calculus, s-symbol-pairing, s-symbol-operations, s-multiplier-kernel, s-kernel-symbol, s-subordinate-from-symbols, s-sum-of-subordinate, s-orthant-projection, s-marcinkiewicz-zygmund, e-reproduce, s-sharp-block-exists, s-sharp-subordinate, s-sharp-orthogonal-dilation, s-sharp-resolution, s-sharp-lp-equiv, s-block-multiplier-symbol, s-block-multiplier-selfadjoint, s-haar-mother-kernel, c-haar-block-expansion, c-block-multiplier-resolution, e-sharplp, t-t1; d-tensor-haar-difference, d-haar-block, c-haar-resolution, s-haar-block-ops, t-t2-forward. For the last five I checked the new NOTE; the rest of their text is the one reviewed in Phase 3.

Items: the 26 items cov4-*, the 11 items cov3-haar-system-tensor-display, cov3-delta-h-projection-def, cov3-sharpblock-and-dn, cov3-sharp-blocks-resolution, cov3-sharp-lp-inequalities-claim, cov3-lesssim-convention, cov3-norm-equivalence-remark, cov3-t1-statement, cov3-t1-fourier-maximal-operator, cov3-t1-weak-lp-norms, cov3-sharp-family-dilation-covariant, and cov-haar-block-projection-remark-h-n.

**Text that I wrote and that another person must read:** one sentence in the NOTE of **s-dilation-shift** (a record of Phase 3, now REVIEWED by the global reviewer of Phase 3; its REVIEWER should become the person who reads the new sentence), the header line CONVENTIONS (one insertion), the two fields GLOBAL_*, the end of the intro paragraph on Phase 4, and the end of the preamble of the coverage manifest.

## Roots

| Root | Closure | Phase 4 nodes in it | Verdict |
|---|---|---|---|
| l-pointwise | 25 | 0 | PASS, unchanged |
| l-pointwise-op | 32 | 0 | PASS, unchanged |
| e-pointd | 33 | 0 | PASS, unchanged |
| c-haar-resolution | 32 | 0 | PASS; only NOTE fields changed, and they are true |
| p-p1 | 65 | 0 | PASS; the same |
| t-t2-forward | 75 | 0 | PASS; its NOTE lost a reference to source-findings 5, 6, which are not about the split into two theorems |
| t-t2-reverse | 76 | 0 | PASS; the same |
| cor-c-smooth | 79 | 0 | PASS; the same |
| c-haar-block-expansion | 17 | 4 | PASS |
| c-block-multiplier-resolution | 97 | 21 | PASS |
| e-sharplp | 97 | 21 | PASS |
| t-t1 | 98 | 20 | PASS |

For the eight older roots I compared the snapshot with the final Phase 3 graph by script. No record was removed, and no DEPS, EDGE, statement, hypothesis or constant field of an older node changed. The four new roots agree with the frozen Lean statements in the hypotheses, the order of quantifiers, the dependence of the constants and the conclusion. Anchor id, path, export name, contract and ABI hash of all 39 anchors agree with `docs/frozen-anchors.json`, and for the nine new ones the source range too.

How each proof is assembled from the direct dependencies:

- **c-haar-block-expansion.** s-haar-block-ops replaces haarBlock by the bounded operator haarL; s-tensor-operator writes it a.e. as the integral against ∏_j haarKernel n_j, with the Schur hypothesis from s-haar-kernel-1d. By s-haar-mother-kernel the kernel is h_{𝐧-𝟏,𝐤}(x) h_{𝐧-𝟏,𝐤}(y) with k_j = ⌊2^{n_j-1}x_j⌋, and every other 𝐤 gives a zero term. Taking the factor h_{𝐧-𝟏,𝐤}(x) out of the integral needs no integrability.
- **c-block-multiplier-resolution.** T is the family of s-sharp-block-exists. (i) and (ii): s-block-multiplier-symbol in both directions, and uniqueness of the operator with a given symbol. (iii): s-sharp-orthogonal-dilation (a). (iv): s-block-multiplier-selfadjoint, whose auxiliary families on L^{p'} and L^2 come from s-sharp-block-exists at those exponents; 1 < p' < ∞ and 1 < 2 < ∞ hold. (v): s-sharp-resolution.
- **e-sharplp.** s-block-multiplier-symbol turns the hypothesis into HasSymbol, then s-sharp-lp-equiv. The constant precedes T in both.
- **t-t1.** s-sharp-subordinate at (d,p) gives K, μ and B before T, with δ = 1 and ν = 0. The constants of t-t2-forward and t-t2-reverse depend on (d, μ, δ, p, ν) and precede K, so C = max(C₁, C₂)·B depends on d and p only. T' is the family of s-sharp-block-exists at p'. Summability (i) is a conclusion of t-t2-forward and (ii) is c-haar-resolution (c). The hypotheses of t-t2-reverse are the subordination, the projections and the covariance (s-sharp-orthogonal-dilation (a), (b)) and ∑ T_𝐧 f = f (s-sharp-resolution). Both theorems are for the same Λ and for every A ∈ [0,∞], with the strong and the weak norm.

The nodes below them:

- **s-orthant-projection.** θ from s-multiplier-kernel (a); 𝒰_𝐧 has the symbol ∏_j θ(2^{-n_j}ξ_j). The four (S2) bounds are s-kernel-square-function for the kernels of θ and of θ(-·), at p and at p'. The band relation holds with ν = 1. The partial sums of the symbols lie in [0,1], which is the domination that s-sum-of-subordinate asks for. s-symbol-operations (d) gives the sum, the indicator of the orthant.
- **s-sum-of-subordinate.** t-t2-forward with Λ ≡ 1. Its hypothesis on the Haar side holds with A = 1, because the sum of the ΔH_𝐧f is f (c-haar-resolution).
- **s-sharp-block-exists.** Off a null set 1_{D_𝐧} is a signed sum of 4^d translates of the orthant indicator. The bound 4^d ‖P‖ C₀ uses s-marcinkiewicz-zygmund for P, 𝒯_𝐧 = 𝒯_𝐧𝒰_𝐧 (e-reproduce) and s-kernel-square-function for φ. Modulations preserve the modulus.
- **s-sharp-subordinate.** The band relation with ν = 0 is e-reproduce (a); 1_{D_𝐧} is even because D_𝐧 = -D_𝐧. The bounds at p and p' are s-sharp-block-exists, carried over to T and T' by uniqueness. The bounds at the other exponent use s-symbol-pairing (c) on L^p ∩ L^{p'} (ruling R16).
- **s-sharp-resolution.** s-sum-of-subordinate gives an operator Q with symbol ∑_𝐧 1_{D_𝐧} = 1 a.e.; the identity has the same symbol, so Q = I.
- **s-sharp-lp-equiv.** Upper bound: the field square_le. Lower bound: ∫ f g = ∑_𝐧 ∫ T_𝐧f T'_𝐧g by the resolution, T_𝐧T_𝐧 = T_𝐧 and the pairing; then Cauchy-Schwarz, Hölder, the upper bound for T' at p', and the converse of Hölder.

**Circular arguments.** The graph is acyclic, and I found no cycle in disguise. Phase 4 uses the first part of T2 three times, each time with inputs that are already there:

1. for the orthant projection, with smooth kernels, where (S2) comes from s-kernel-square-function. The closure of that node contains neither P1 nor T2;
2. for ∑ 𝒯_𝐧 = I, where (S2) is the upper half of (sharpLP) from s-sharp-block-exists, which needs only use 1;
3. in T1 itself.

The lower half of (sharpLP) uses the upper half at p' and the resolution. The closures of t-t2-forward, t-t2-reverse and c-haar-resolution contain no Phase 4 node. T1 uses neither e-sharplp nor s-sharp-lp-equiv, as its NOTE says. The only node that uses the second part of T2 is t-t1.

**Junk values.** haarBlock is 0 when ΔH_𝐧f is not in L^p; 1 < p < ∞ rules this out (s-haar-block-ops (a)). The `∑'` in c-haar-block-expansion has at most one term that is not 0, so it never takes its default value. fourierTransform is applied to integrable f only, and the integral over D_𝐧 in IsBlockMultiplier converges because D_𝐧 is bounded. In (iv) of c-block-multiplier-resolution f, g and their images are in L^2, so both integrals converge. For d = 0 the statements hold: ℤ^0 has one element and both operators are the identity.

## Nodes

"Lean" answers: do the declarations named in the record, together, state what the node states?

| Node | Verdict | Lean | Remark |
|---|---|---|---|
| d-dyadic-rectangle, d-fourier-transform, d-block-multiplier, d-haar-mother, d-haar-function | PASS | yes | equal to the frozen definitions and to tex:182-210; R23, R24 |
| d-has-symbol | PASS | yes | not a source notion; CONVENTIONS says so |
| s-symbol-calculus | PASS | yes | each clause (a)-(f) and the elementary facts have a named declaration |
| s-symbol-pairing | PASS | yes | (a)-(e) |
| s-symbol-operations | PASS | yes | (a)-(d) |
| s-multiplier-kernel | PASS | yes | (a)-(d); φ need not be even, since K4) is proved for the transposed kernel |
| s-kernel-symbol | PASS | yes | |
| s-subordinate-from-symbols | PASS | yes | (h1)-(h4) are the four (S2) bounds |
| s-sum-of-subordinate | PASS | yes | |
| s-orthant-projection | PASS | yes | |
| s-marcinkiewicz-zygmund | PASS | yes | stated for 1 ≤ p < ∞, with the operator norm |
| e-reproduce | PASS | yes, as the record says | (a) is a private lemma; (b) is not a declaration but steps of two named proofs. LEAN_NOTE says both |
| s-sharp-block-exists | PASS | yes | |
| s-sharp-subordinate | PASS | yes | |
| s-sharp-orthogonal-dilation | PASS | yes | |
| s-sharp-resolution | PASS | yes | |
| s-sharp-lp-equiv | PASS | yes | |
| s-block-multiplier-symbol | PASS | yes | equivalence, for 1 < p < ∞ |
| s-block-multiplier-selfadjoint | PASS | yes | |
| s-haar-mother-kernel | PASS | yes | three private lemmas |
| c-haar-block-expansion | PASS | yes | frozen; the clause on one nonzero term is now in NOTE |
| c-block-multiplier-resolution | PASS | yes | frozen; one T for (i)-(v) |
| e-sharplp | PASS | yes | frozen; one p, one constant (R26) |
| t-t1 | PASS | yes | frozen; R18, R19, R25 |
| d-tensor-haar-difference, d-haar-block, c-haar-resolution, s-haar-block-ops | PASS | unchanged | the new NOTE is true |
| t-t2-forward | PASS | unchanged | the new NOTE is true |

The edges agree with `depcheck.txt`. No graph dependency of a new node is missing from its proof term in a way that matters. The uses without an edge are of three kinds, and none is a missing theorem-level edge: definitions carried in a type or passed between two prerequisites, which get no edge by the house rule; blockSymbol, which the script assigns to e-reproduce because that record names it, although it is only the indicator of D_𝐧; and s-kernel-symbol inside the proof of s-sharp-block-exists, which the graph supplies through e-reproduce (b).

## Coverage items

Every line of tex:182-232 and 668-711 that is not blank lies in an item. Within the proof of T1 only `\begin{proof}` and `\end{proof}` are covered by the region item cov4-t1-proof alone. Every node and item named in a disposition or REASON exists.

| Items | Verdict |
|---|---|
| cov4-haar-mother, cov4-haar-1d-system, cov4-t1-strong-display, cov4-t1-weak-display, cov4-t1-proof | PASS |
| cov4-haar-orthonormal, cov4-s4-intro, cov4-phi-even, cov4-cite-zyg, cov4-cite-ste1 (EXCLUDED) | PASS. Orthonormality, the evenness of φ and the two citations are indeed not used. The motivation in tex:670-675 is no step of the proof |
| cov4-phi-conditions, cov4-psi-phi-kernel, cov4-u-symbol, cov4-k1-k4-delta1, cov4-psi-one-on-dn, cov4-hat-support, cov4-reproduce, cov4-s1-nu0 | PASS. What is not used (0 ≤ φ ≤ 1, the support condition beyond φ(0) = 0, the symmetry of K_n) is named correctly |
| cov4-s2-reduction, cov4-sharplp-display, cov4-iteration, cov4-adjoints | PASS |
| cov4-orthogonal-projections, cov4-partition-resolution, cov4-dilation-covariance, cov4-t1-conclusion | PASS. The director's change in cov4-partition-resolution is right: there is no such entry in SOURCE-FINDINGS |
| the 12 revised items | PASS. Each old text said that something was not used or not claimed which Phase 4 now uses or proves; each new text is true |

Only the sentence in the preamble of the manifest goes out of date (finding 3).

## Header, conventions, external policy

- ROOTS, FROZEN_ANCHORS (39), CORPUS, FROZEN_MANIFEST and WRITER are right. STANDING_ASSUMPTIONS `-` is right.
- EXTERNAL_POLICY is true. No node has KIND external, assumption or route, and no record cites an outside result as an input. The proofs of the new nodes use Mathlib and modules of this project only; Zygmund and Stein occur only as what is replaced.
- CONVENTIONS: R13-R28 agree with the proposals and with the frozen statements, apart from the missing range of p in R24 (finding 4).
- Intro: the counts (nine new anchors, nineteen intermediate nodes), the list of modules and the description of the proof of T1 are right. The last sentence goes out of date, and it names four older nodes where there are five (finding 1).

## Findings

**1. Intro paragraph on Phase 4 and GLOBAL_* fields (out of date after this review; apply).** The paragraph says that the records are not reviewed. It also names four older nodes with a new NOTE; a fifth is t-t2-forward, and twelve older coverage items were revised. Replacement below.

**2. s-dilation-shift, NOTE (out of date; apply).** "Not needed: the dilation covariance of the Fourier family {𝒯_𝐧} (tex:513-514)." This was right in Phase 3. T1 now needs it, and s-sharp-orthogonal-dilation proves it. The coverage item on the same lines was corrected, this NOTE was not. I found no other older record that Phase 4 makes false.

**3. Preamble of DEPGRAPH_COVERAGE.md (out of date after this review; apply).** "they are PROPOSED again". Replacement below.

**4. CONVENTIONS, R24 (incomplete; apply).** "T_n is the one bounded operator on L^p with ..." holds for 1 < p < ∞ and fails for p = 1, where the sharp cutoff is not bounded if d ≥ 1. Ruling R24 states the range, and c-block-multiplier-resolution has it as a hypothesis. I add it.

**5. Preferences (no replacement; not in the corrected copies).**
- c-haar-resolution, NOTE: "the Haar part is proved here" would be clearer with the name of the node.
- s-orthant-projection, NOTE: "not by the Hilbert transform" answers a question the paper does not raise.
- The edge to d-lp-family is drawn for some nodes that only carry LpFamily in a type and not for others.
- CONVENTIONS, R22: "follows from K1)-K3)" repeats the ruling; source-findings 4 and two nodes say K1)-K4).
- s-haar-mother-kernel, LEAN_NOTE: the two lemmas after "with" are private too.
- Four older nodes (d-dyadic-left, d-dyadic-interval, d-transition-kernel, l-pointwise-op) have a STATEMENT_SOURCE that differs by a few lines from the range in the anchor manifest. Phase 4 did not touch them, and the linter does not compare ranges.
- The paper's step from "the D_𝐧 partition ℝ^d" to "∑ 𝒯_𝐧 = I" (tex:707-708) gives no convergence in L^p for p ≠ 2. The slice reviewer recommends no entry in SOURCE-FINDINGS. I do not object; the node s-sharp-resolution records the point. It is of the same kind as finding 8 there, so the author may want it listed.

## Replacements

A field line replaces the field of the same name. Fields not shown stay. No edge is added or dropped.

### header
One insertion in CONVENTIONS: ", 1 < p < inf," after "the one bounded operator on L^p".
```text
GLOBAL_REVIEWER: reviewer-global-phase4-2026-12-12
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE4-2026-12-12.md
CONVENTIONS: half-open dyadic intervals Ico on the standard grid (ruling R1); C-valued kernels and functions (R2); everywhere-pointwise K1-K4 with joint measurability (R3); M_q and the lemma's inequality are ENNReal-valued via lintegral (R4); the formulas for M_q and M_q^S are read literally for every real q (R5), so a step may assume only q > 0; q' = q/(q-1), q'delta >= 2 rendered 2(q-1) <= delta*q; gamma = 2^{-min{delta/2, 1, 1/q'}} explicit; all implied constants depend only on (mu, delta, q) and precede K, g, n, h, x; in dimension d they may also depend on d; M_q^S iterates M_q with the first coordinate outermost (R6); for a [0,∞]-valued φ, M_q(φ) and M_q^S(φ) are the same formulas with φ in place of the modulus of f (R7); divergent Bochner integrals have the value 0 (R8); Phase 3: R^d = Fin d -> R and operators are continuous linear maps of Lp C p, d = 0 allowed (R13); DeltaH_n on R^d is the composition of the one-dimensional DeltaH_{n_j} (R14), and that it is the projection onto the Haar block is the root c-haar-block-expansion (R27); the adjoint family S' lives on L^{p'} with int(S_n f)g = int f(S'_n g), no conjugation, supplied by the user (R15); (S2) at r != p is asked for f in L^p and L^{p'} (R16); the constant B of (S2) is explicit and conclusions carry C*B with C depending on d,p,mu,delta,nu (R17); infinite sums are unconditional in L^p and their convergence is a conclusion, T2 holds for every array with |lambda| <= 1 (R18); an operator-norm inequality means: every bound A in [0,inf] for one side gives C*B*A for the other (R19); gamma in P1 is some constant in (0,1) depending on (delta,p) only (R20); orthogonal projections with sum S = I mean S_m S_n = delta_{mn} S_n and sum S_n f = f in L^p (R21); K6) is omitted since it follows from K1)-K3), and K5) is asked on L^p(R) for the one p (R22); Phase 4: the Fourier transform is f^(xi) = int e^{-2 pi i x.xi} f(x) dx, not Mathlib FT (R23); T_n is the one bounded operator on L^p, 1 < p < inf, with T_n f = int_{D_n} e^{2 pi i x.xi} f^(xi) dxi a.e. for f in L^1 and L^p (R24), "T has symbol m" (HasSymbol) is a formalization device, not a source notion; ~ in T1 is four implications with one constant C depending on d and p only, comparing T*_Lambda and H*_Lambda for the same Lambda, k in {0,1,...} (R25); (sharpLP) is stated for one p with both inequalities and one constant (R26); Delta H_n f = sum_k <f, h_{n-1,k}> h_{n-1,k} for f in L^p (R27); the T_n are orthogonal projections summing to I as a conclusion, with <T_n f, g> = <f, T_n g> for f, g in L^p and L^2 (R28)
```

### s-dilation-shift
```text
NOTE: SOURCE_GAP: tex:512-515 state 'σ_𝐡 maps the dyadic grid of generation 𝐧+𝐡 onto that of 𝐧' and the norm of σ_𝐡 without proof; shiftinv (tex:591-593) is stated for both the strong and the weak norm. The dilation covariance of the Fourier family {𝒯_𝐧} (tex:513-514) is not part of this node; it is s-sharp-orthogonal-dilation.
```

### intro paragraph of DEPGRAPH.md (Phase 4), its last lines
OLD
```text
(c-haar-block-expansion) and the sharp blocks are no longer left out (c-block-multiplier-resolution); they and every new record are
TOPOLOGY_STATUS PROPOSED and not reviewed, and GLOBAL_REVIEWER / GLOBAL_REVIEW_REF are `-`: the global
reviews of Phases 1-3 (docs/GLOBAL-REVIEW-*.md) cover the older part only.
```
NEW
```text
(c-haar-block-expansion) and the sharp blocks are no longer left out (c-block-multiplier-resolution). A
reference to source-findings was removed from the NOTE of t-t2-forward, and twelve older coverage items were
revised (listed in DEPGRAPH_COVERAGE.md). The Phase 4 part was reviewed in
docs/GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE4-2026-12-12.md.
```

### preamble of DEPGRAPH_COVERAGE.md, its last lines
OLD
```text
the sharp blocks, the maximal operator of the Fourier multipliers or Theorem T1 were not needed; they
are PROPOSED again. The new items have ids cov4-*.
```
NEW
```text
the sharp blocks, the maximal operator of the Fourier multipliers or Theorem T1 were not needed. The new
items have ids cov4-*. The twelve and the new items were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md and
docs/GLOBAL-REVIEW-PHASE4-2026-12-12.md.
```

## Not checked

- No build was run, no axiom audit, no recomputation of the ABI hashes. LEAN_STATUS and the words "orchestrator-verified" rest on the director's script. I did not recompute `depcheck.txt` and `uses.tsv`.
- The proofs of the Phase 1-3 modules were not read again. Of the older nodes I read those that a Phase 4 node uses; for the others I rely on the comparison with the final Phase 3 graph, which is a copy in another worker's scratch folder.
- The blueprint of Phase 4 was not compared with the graph line by line.
- Zygmund, Stein and the other cited works were not consulted.
- No one else has read my replacement lines.
- The brief allowed no git. I ran one read-only `git log` by mistake; it printed that the branch has no commits and changed nothing.
