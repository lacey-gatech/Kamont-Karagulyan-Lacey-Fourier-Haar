FAIL

**Overall verdict: FAIL, repairable — 13 of 14 nodes and 34 of 38 coverage items pass; 1 node and 4 items need the replacements below, and 3 items should be added.** No statement is false, and every statement agrees with Lean. DEPS is right in all 14 nodes: no edge is missing and none has to go. The three roots of the slice, `t-t5`, `t-t8` and `t-t4`, and the definitions `d-product-system` and `d-bounded-arrays` state exactly what the frozen declarations state. The header of `DEPGRAPH.md` is right. The defects are one note that misquotes the source, four coverage reasons that are false or misleading in one clause, and two passages of the introduction without an item. All are severity A, and none touches a statement or an edge.

# Slice topology review, Phase 6, part B

- Reviewer: reviewer-slice-phase6b-2026-12-12. Not the writer and not the extractor (`writer-phase6-2026-12-12`).
- Scope: the 14 nodes in the table below; the 38 coverage items `cov6-*` with source lines in tex:243-255, 1014-1033, 1071-1152 and 1170-1205, except `cov6-martingale-differences`; the header of both files; the question whether tex:233-241 and 256-262 need items. Part A (the one-parameter martingale and smoothness nodes, `l-ell2smooth`, the other 14 items) belongs to another reviewer. I read those records only where a node of this slice uses them.
- Source re-read: tex:120-262 and 1014-1210.
- Lean read, statements and proofs: `MultiMartingale`, `ProductFiltration`, `ProductMartingale`, `HaarMartingale`, `LogUpperBound`, `RademacherExample`, `LogBound`, and the provider `Internal/LogarithmicBound`; the frozen files `ProductSystem`, `BoundedArrays`, `ProductSystemSmooth`, `ProductSystemMaximal`, `LogarithmicBound`, `IsMartingaleDifference`, `IsSmoothSpace`, `MaximalSum`. Of `MartingaleDifference` and `WeakNorm` only the statements and the proofs that this slice uses. I ran no build.
- Also read: `docs/PROPOSAL-PHASE6-2026-12-12.md` (rulings R36-R42), `docs/SOURCE-FINDINGS.md` (5, 8, 15-21), `docs/frozen-anchors.json`.
- Reviewed bytes (sha256): `DEPGRAPH.md` `2f10a83fd116028b…`, `DEPGRAPH_COVERAGE.md` `d7cc7d726d84febc…`, `leanref6.json` `112984e076575447…`, `depcheck.txt` `9d3d6c34c3befa08…`, `uses.tsv` `f45c56eb4ad368ae…`, `Fourier_Haar_Multiplers.tex` `b09c996f787dee1b…`, `docs/frozen-anchors.json` `4d9de0bfd28ab86a…`. The two graph files were equal to the live ones during the review.
- Lean files (sha256): `MultiMartingale` `69dd8aa4ffd55691…`, `ProductFiltration` `03b34b975fda6cc2…`, `ProductMartingale` `6a77439203ff95f4…`, `HaarMartingale` `6a2d2f31d3dde8b2…`, `LogUpperBound` `b17a2017285fd118…`, `RademacherExample` `179174530c862201…`, `LogBound` `81588b2b1652dcfb…`, `Internal/LogarithmicBound` `15fd86e0ee27523f…`, `Frozen/ProductSystem` `fad4ffe11e949bb3…`, `Frozen/BoundedArrays` `e4598c5b0d93d67b…`, `Frozen/ProductSystemSmooth` `f34115619a7bf02c…`, `Frozen/ProductSystemMaximal` `1a6f2e5d6ef6c983…`, `Frozen/LogarithmicBound` `421839a5c8a10a92…`.
- Linter on the snapshot: exit 0 (191 nodes, 812 edges, 253 items, 46 excluded) with `--require-complete-coverage --require-all-reachable --check`.
- Linter on a scratch copy with every block below applied by script: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (191 nodes, 812 edges, 256 items, 49 excluded).
- Corrected copies, in `<scratch>/workers/GREV6B/`: `DEPGRAPH.corrected.md` `722384271ed92f09…`, `DEPGRAPH_COVERAGE.corrected.md` `302135add9547964…`, `leanref6.corrected.json` `112984e076575447…`. The first has the new NOTE of one node and the new item counts in the dashboard, and nothing else. The second has the four new reasons, the three new items and the new line of the preamble, and nothing else. The third is equal to the snapshot, because nothing in it has to change. The script is `apply.py` in the same folder.
- The replacements and the three new items are my text, so someone else must check them. I marked nothing REVIEWED.

Severity: **A** = a field, locator, statement or edge reason is wrong, incomplete or not readable by itself. **B** = a direct edge is missing. There is no B in this slice.

Rules used (those of Phases 2 to 5):
- A definition gets a direct edge when the proof of the node opens it or its statement names it. A definition that is only carried in a type, or passed from one prerequisite to another, needs none. The header of `DEPGRAPH.md` states the same rule.
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- SOURCE_CONCLUSION holds the statement. Proof text goes to NOTE. I found no proof text in the 14 conclusions.
- Every symbol of the statement is introduced in the node.

## Frozen nodes, compared word by word with Lean

| Node | Frozen declaration | Result |
|---|---|---|
| d-product-system | `productSystem` | agrees: ∏_j g_j(n_j)(x_j); the values lie in a commutative monoid, as in Lean |
| d-bounded-arrays | `boundedArrays` | agrees: both clauses, for all k ∈ ℕ and 𝐧 ∈ ℤ^d |
| t-t5 | `exists_productSystem_smooth_le` | agrees: C after d, p and before 𝕜, X, D, ℱ, g, f, λ; f is the limit over the cubes [-N,N]^d, a hypothesis; F is the limit along the finite sets, a conclusion; C·D^d·‖f‖_p |
| t-t8 | `exists_productSystem_maximal_le` | agrees: C after d, p and before ℱ, g, f, N, Λ; N ≥ 1; one F_k for every k ∈ ℕ; exponent d/2 on 1 + log N |
| t-t4 | `maximalSum_boundedArrays_equiv_log` | agrees: C after d, p and before T, N; N ≥ 2; three clauses; in (iii) ∃ Λ before ∀ A, the same Λ and the same C for both operators, entries 0 or 1 |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-product-system | PASS | 1023-1027 | see above |
| d-bounded-arrays | PASS | 245-247 | see above; the NOTE says what is not modeled (N = ∞, ℕ_0^d), true |
| d-multi-martingale-difference | FAIL A | 1103-1112 | statement and DEPS right; the NOTE misquotes tex:1107 |
| d-coord-filtration | PASS | 1107-1108 | agrees; the NOTE on the generated filtration is right |
| s-multi-smooth | PASS | 1072-1129 | agrees, D^{dp} for the p-th powers; ten direct edges, all used; (A_d), (B_d) are private in Lean, as the NOTE says |
| s-multi-maximal | PASS | 1028-1033, 1130-1146 | agrees; q = 2m with m = max(1, ⌈(log N)/2⌉) and the factor e^{-1} are those of the Lean proof |
| s-product-system-md | PASS | 1023-1027, 1103-1112 | (a), (b) agree; (a) holds for p ∈ [1,∞] and without the martingale hypothesis, true |
| t-t5 | PASS | 1072-1129 | root; the Cauchy step with 1_{𝐧∉A} g_𝐧 is the one in Lean |
| t-t8 | PASS | 1028-1033, 1130-1146 | root; `t-t5` is used for the convergence of the rows only, as the NOTE says |
| s-dyadic-filtration | PASS | 211-213 | (a)-(c) agree |
| s-haar-block-md | PASS | 211-213, 1147 | agrees for every f ∈ L^p; eleven direct edges, all used; the gap of tex:1147 is described correctly |
| s-haar-log-upper | PASS | 1017-1021, 1147 | agrees; N ≥ 1 |
| s-rademacher-lower | PASS | 1147-1195 | agrees: C before N, then Λ and f; m = ⌊log_2 N / d⌋, and one row ≡ 1 for N < 2^d or d = 0 |
| t-t4 | PASS | 248-255, 1017-1021, 1147-1195 | root; see above |

I also followed each proof from its direct prerequisites only, and every hypothesis is discharged. Two points needed care:
- `t-t5` applies `s-multi-smooth` to the family with the terms in a cube replaced by 0. That this is again a multi-parameter martingale difference family comes from `s-md-closure` (d), index by index, and the node has both edges.
- `t-t4` gets clause (iii) for 𝒯*_Λ by applying `t-t1` from 𝒯 to Haar with the same Λ. This is the direction needed, and T1 compares the two operators for one array.

The closure of `t-t4` has 129 nodes. It contains `s-multi-smooth` and `t-t1`, and it contains neither `t-t5` nor `t-t8` nor `l-ell2smooth` (computed). So the statement "T4 does not rest on T8 or T5" in the header and in the NOTE is true.

### The mechanical dependency check

`depcheck.txt` reports no edge of this slice as "not in Lean". Each hit in the other direction has one of these reasons, and none needs an edge:
- **`d-coord-filtration` in `t-t5`, `t-t8`, `s-haar-log-upper`; `d-multi-martingale-difference` in `t-t8`, `s-haar-log-upper`; `s-dyadic-filtration` in `s-haar-log-upper`; `d-smooth-space` in `s-multi-maximal`, `t-t8`; `d-weak-lp-norm` in `t-t4`**: passed from one prerequisite to another. For example `s-haar-log-upper` hands the filtrations of `s-haar-block-md` to `s-multi-maximal` and does not open them.
- **`d-tensor-haar-difference` in `s-haar-log-upper`**: it occurs in the statement of `c-haar-resolution` (a), which the proof does not use.
- **`d-lp-space` in all nodes**: the ambient space, as in the earlier phases.
- **`d-dyadic-left` in `s-dyadic-filtration`, `s-haar-block-md`, `s-rademacher-lower`**: the left endpoint in the definition of I_n(x). The edge to `d-dyadic-interval` covers it, as in the reviewed nodes `s-dyadic-avg-hilbert` and `s-dilation-shift`.
- **`s-tensor-operator` in `s-rademacher-lower`**: reached only inside `s-haar-block-ops`.

Private declarations of the same name are merged in this slice too: `tensorHaarDifference_congr_ae` occurs in `RademacherExample.lean` and in `LpDilation.lean`. One further path from `s-rademacher-lower` to `d-dyadic-left` comes from this and is an artefact.

## Header

**`DEPGRAPH.md`: PASS.**
- ROOTS (23) and FROZEN_ANCHORS (66) are right. The anchors are the 66 entries of the manifest, every root is an anchor, and the hash in FROZEN_MANIFEST is that of the file. The source ranges of the five frozen nodes of this slice agree with the manifest.
- CONVENTIONS R36-R42 agree with the proposal and with the frozen statements.
- EXTERNAL_POLICY is true. No node has KIND external, assumption or route. The results cited in Section 6 are replaced by proved nodes or not needed.
- The introduction to Phase 6 is right: eight new anchors and twenty intermediate nodes, the thirteen modules and four providers, and the description of the proofs. "No older record was changed" is true: the 163 older nodes and 201 older items equal the Phase 5 text.

**`DEPGRAPH_COVERAGE.md`: one sentence has to change** if the three items below are added ("the overview passages tex:233-241 and 256-262 have no item"). The rest of the Phase 6 paragraph is right.

## Coverage

Every nonblank line of tex:243-255 and 1014-1205 lies in an item, except the LaTeX end lines 1044 (`\end{remark}`) and 1129 (`\end{proof}`).

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov6-intro-t4-from-t1-t5 | FAIL A | 243; "is not a product system for d ≥ 2" is false as a general statement |
| cov6-arrays | FAIL A | 245-247; the reason given for leaving out N = ∞ is false |
| cov6-t4 | PASS | 248-255; R40 |
| cov6-t3-display | PASS | 250-254; source-findings 21 is the right entry |
| cov6-heading | PASS | 1016 |
| cov6-reduction-t1 | PASS | 1017-1021; the source does leave the lower bound for 𝒯*_Λ implicit |
| cov6-t4-display | PASS | 1018-1020 |
| cov6-lower-plan | PASS | 1021 |
| cov6-general-martingales-plan | PASS | 1021 |
| cov6-unit-interval-version | PASS | 1021; mentioned and not stated, true (R39) |
| cov6-t2-product-system | PASS | 1023-1027 |
| cov6-t8 | PASS | 1028-1033; the source gives no range of p, true |
| cov6-t5-display | PASS | 1030-1032; R37 |
| cov6-t5 | PASS | 1072-1077 |
| cov6-t5-sj | PASS | 1078-1084 |
| cov6-t1-claim | PASS | 1085-1088 |
| cov6-t5-first-index | PASS | 1089-1094 |
| cov6-t5-w-space | PASS | 1095-1102 |
| cov6-t5-g-martingale | FAIL A | 1103-1112; "any filtration and not the generated one" is misleading |
| cov6-t5-induction-step | PASS | 1113-1121 |
| cov6-t5-iteration | PASS | 1121-1127; both misprints are there (source-findings 18) |
| cov6-t5-lambda-bound | PASS | 1128 |
| cov6-t5-product-lp | PASS | 1128; used without reference, true |
| cov6-t8-q | PASS | 1130-1132 |
| cov6-t8-lambda-bar | PASS | 1133-1137 |
| cov6-t8-pointwise | PASS | 1137-1140 |
| cov6-t8-conclusion | PASS | 1141-1146; q-1 = 1 + log N for N = 1, true (source-findings 20) |
| cov6-t4-upper | FAIL A | 1147; "(ΔH_𝐧 f) is not one" is false as a general statement |
| cov6-nikishin-ulyanov | PASS | 1147 |
| cov6-lower-plan-general-p | PASS | 1147 |
| cov6-small-n | PASS | 1148 |
| cov6-n1-choice | PASS | 1148; N_1^d ≤ N and 1 + log N ≤ (1+2d)m checked by hand |
| cov6-onefactor | PASS | 1148-1152 |
| cov6-tensor-example | PASS | 1170-1177 |
| cov6-tensor-transform | PASS | 1177-1181 |
| cov6-factorized | PASS | 1182-1186; one inequality is enough, true |
| cov6-lower-conclusion | PASS | 1187-1195 |
| cov6-dsharp | PASS | 1198-1204; source-findings 19 |

### Do tex:233-241 and 256-262 need items?

Yes, with EXCLUDED as the disposition. The skill asks for an inventory of named claims, citations and cross-references in the declared range and allows exclusion with a concrete reason. Both passages lie in the subsection tex:181-262, whose other parts all have items. They contain claims ("recovers the formulation of the abstract", "T2 contains both T1 and …"). An announcement of the same kind has an item already (`cov5-section-intro`, EXCLUDED). The Phase 4 slice review noted that tex:233-234 has no item. Three items are enough; their text is below. Nothing in the two passages is used by a proof, so no node and no edge is needed.

The title, the abstract and the background part of the introduction (tex:100-178) have no items either. This is exposition outside the declared ranges, and I do not ask for items.

## Findings

1. **`cov6-arrays` (A).** "N = ∞ … not modeled, since no statement of the paper is made for them" is false for N = ∞. The source admits N = ∞ in 𝕃_N^d, and T4 and T8 are stated for 𝕃_N^d. Ruling R39 treats the case and gives the real reason.
2. **`cov6-intro-t4-from-t1-t5` and `cov6-t4-upper` (A).** For d ≥ 2 the family (ΔH_𝐧 f) is a product system when f is a product of functions of one variable (source-findings 15). The text must say "in general not", as the NOTE of `t-t8` does.
3. **`cov6-t5-g-martingale` (A).** "ℱ_j is any filtration and not the generated one" reads as if the generated filtration were excluded. It is admitted; what is dropped is the assumption of σ-finiteness (R36).
4. **`d-multi-martingale-difference`, NOTE (A).** The note gives tex:1107-1112 as "for fixed other indices, a martingale in the variable x_j". The source fixes the values of the other variables, not the indices. The difference matters here, because the Lean definition fixes the indices and freezes no variable.
5. **tex:233-241 and 256-262 have no item (A).** See above: three items to add and one sentence of the preamble to change.

## Optional wording, not failures

These are **not** in the corrected copies:
- `s-rademacher-lower`: the edge to `s-haar-lp-lower` could cite L1148-L1152 (onefactor), as `cov6-onefactor` does, and the edge to `d-maximal-sum` could cite L1182-L1186. "At every point of [0,1)^d" in the NOTE, and in `cov6-factorized`, holds almost everywhere in Lean.
- `cov6-lower-conclusion` lists `s-haar-lp-lower` without saying that it gives ‖F‖_p ≤ C√m.
- The NOTE of `t-t5` could also name rulings R36 and R41, that of `t-t8` ruling R36, as the frozen files do.
- `cov6-t5-first-index` says "applied on ℝ^d"; `s-multi-smooth` works on any measure space.
- `cov6-intro-indicator-arrays` below could have the disposition NODE `t-t1` instead of EXCLUDED.

## Replacements

How to apply a block: a field line replaces the field of the same name. Fields not shown stay. No edge is added or dropped.

### d-multi-martingale-difference
Severity A, finding 4.
```text
NOTE: REPLACEMENT: not a source definition. It is the property of the family λ_𝐧 g_𝐧 that the proof of T5 uses, without product structure. tex:1107-1112 says: for fixed values of the variables other than x_j, a martingale in x_j; here the other indices are fixed, and the sequence is a martingale difference sequence on all of Ω. This generality is needed for T4 (source-findings 15, ruling R41): (ΔH_𝐧 f)_𝐧 has the property for every f ∈ L^p (s-haar-block-md) and is a product system only if f is a product.
```

## Coverage replacements

### cov6-intro-t4-from-t1-t5
Severity A, finding 2.
```text
REASON: REPLACED: "combining T1 and T5": T1 is used as announced; in place of T5, which is stated for product systems, the proof uses the same inequality for families that are martingale difference sequences in each index (s-multi-smooth, s-multi-maximal), because (ΔH_𝐧 f) is in general not a product system for d ≥ 2 (source-findings 15) [announcement: T4 from T1 and T5]
```

### cov6-arrays
Severity A, finding 1.
```text
REASON: USED in part: 𝕃_N^d for finite N and the index set ℤ^d; the rows are numbered 0, …, N-1 and continued by zero rows, the entries are complex (ruling R39); N = ∞ is not modeled: for d ≥ 1 the right sides of T4 and T8 are then infinite, T8 says nothing and T4 follows from the case of finite N (ruling R39); the arrays over ℕ_0^d belong to the periodic version of T4, which the source mentions (tex:1021) and does not state [the arrays 𝕃_N^d]
```

### cov6-t5-g-martingale
Severity A, finding 3.
```text
REASON: REPLACED: "for fixed values of the other variables a one-dimensional martingale in x_j" becomes: a martingale difference sequence on ℝ^d in the index n_j for the filtration ℱ_j in x_j times all Borel sets in the other variables; ℱ_j is any filtration for which (g^{(j)}_n) is a martingale difference sequence, the generated one included; σ-finiteness, which can fail for the generated one, is not assumed (source-findings 17) [G as a W-valued martingale]
```

### cov6-t4-upper
Severity A, finding 2.
```text
REASON: REPLACED: "the upper bound follows from T8" has a gap for d ≥ 2: T8 is stated for product systems and (ΔH_𝐧 f) is in general not one (source-findings 15). Here (ΔH_𝐧 f) is shown to be a martingale difference sequence in each index for every f ∈ L^p(ℝ^d), and the form s-multi-maximal of T8 without product structure is applied [upper bound of T4]
```

### cov6-intro-indicator-arrays
Finding 5. **ADD** the item before `cov6-intro-t4-from-t1-t5`.
```text
ITEM: cov6-intro-indicator-arrays
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L233-L234
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the special case λ_k = 1_{S_k} of t-t1, an array with entries of modulus at most 1; no node states it separately, and that ∑_{𝐧∈S_k} 𝒯_𝐧 is the multiplier operator of G_k is not stated in any node [T1 recovers the formulation of the abstract]
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-slice-phase6b-2026-12-12
REVIEWER: -
```

### cov6-intro-t2-overview
Finding 5. **ADD** the item before `cov6-intro-t4-from-t1-t5`.
```text
ITEM: cov6-intro-t2-overview
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L236-L240
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: overview; what it announces has its own nodes and items: subordination (d-is-subordinate), T2 (t-t2-forward, t-t2-reverse), T1 as a consequence of T2 (t-t1), the smooth decompositions (cor-c-smooth) and the periodic version (t-t3) [overview of T2 and of the periodic case]
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-slice-phase6b-2026-12-12
REVIEWER: -
```

### cov6-intro-organization
Finding 5. **ADD** the item after `cov6-t3-display`.
```text
ITEM: cov6-intro-organization
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S1@L257-L261
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: plan of the paper; the pointwise bound with the constant γ < 1 that it describes is l-pointwise, with its own items; Section 7 (Weyl multipliers) is not part of Phases 1-6 [organization of the paper]
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-slice-phase6b-2026-12-12
REVIEWER: -
```

### preamble of DEPGRAPH_COVERAGE.md (Phase 6), two lines
Finding 5.
OLD
```text
spaces, Lemma ell2smooth, T5 and the proof of T4). No earlier item covered tex:233-262, so none was revised; the
overview passages tex:233-241 and 256-262 have no item. Each result that Section 6 cites is REPLACED by proved
```
NEW
```text
spaces, Lemma ell2smooth, T5 and the proof of T4). No earlier item covered tex:233-262, so none was revised; the
overview passages tex:233-241 and 256-262 have three items, all EXCLUDED. Each result that Section 6 cites is REPLACED by proved
```

## Corrected entries of leanref6.json

None. In all 14 entries `decl` and `also` together state the node, and every name exists in the Lean sources. `productSystem_smooth_bound`, `productSystem_maximal_bound` and `maximalSum_boundedArrays_log_bounds`, listed under the three roots, are in `ProductMartingale.lean` and `LogBound.lean`, not in the frozen files.
```json
{}
```

## Judgement on the source

Entries 15 to 21 of `docs/SOURCE-FINDINGS.md`, as far as this slice cites them, are right. I found no new error in tex:243-255, 1014-1033, 1071-1152 or 1170-1205.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- `depcheck.txt` and `uses.tsv` were taken as given. I did not recompute them.
- The records of part A, except where a node of this slice uses them. The artefact question for `s-two-point` and `s-dyadic-avg-hilbert` concerns nodes of part A.
- The theorem of Nikishin and Ul'yanov and the other references of the paper, and the blueprint, were not consulted.
