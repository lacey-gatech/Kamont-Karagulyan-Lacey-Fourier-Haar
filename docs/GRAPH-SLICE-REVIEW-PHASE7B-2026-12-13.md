FAIL

**Overall verdict: FAIL, repairable — 7 of 11 nodes and 16 of 19 coverage items pass; 4 nodes and 3 items need the replacements below.** No statement is false and every statement agrees with Lean. DEPS is right in all 11 nodes: no edge is added and none is dropped. The two frozen definitions say word by word what the frozen files say. The defects are five edge locators that cite the definition of the prerequisite and not the place where the target uses it, one note and two coverage reasons with words in quotation marks that the source does not have, and one coverage item that is called NOT NEEDED although half of it is used. All are severity A.

# Slice topology review, Phase 7, part B

- Reviewer: reviewer-slice-phase7b-2026-12-13. Not the writer and not the extractor (`writer-phase7-2026-12-13`).
- Scope: the 11 nodes and the 19 coverage items in the tables below (tex:1267-1296, 1299-1305 and 1311-1350). Part A (the multiplier definitions, the passage from (t8) to almost everywhere convergence, C1, C2, the other items, the headers) belongs to another reviewer. I read those records only where they use a node of this slice.
- Source re-read: tex:1207-1367, and tex:160-181, 256-262, 721-742.
- Lean read in full, statements and proofs: `ShellFiltration`, `ShellMaximal`, `ShellPolynomials`, `LogMaximalBound`, and the frozen files `RectangleShell`, `IsShellPolynomialSystem`, `FrequencyBlock`, `TorusLp`, `TorusMeasure`, `TorusHaarFunction`, `HaarMother`, `TorusHaarBlock`, `TorusHaarBlockExpansion`, `TorusHaarBlockResolution`, `TorusBlock`, `TorusMaximalSum`, `TorusMaximalEquivalence`, `IsMartingaleDifference`, `BoundedArrays`. Only the statements that this slice uses: `exists_multiMartingale_maximal_le`, `hasSum_torusBlock_trig`, `torusChar`, `freqVec`, `mem_frequencyBlock_iff`, `integral_haarAddCircle_eq`. I ran no build.
- Also read: `docs/PROPOSAL-PHASE7-2026-12-12.md` (R43-R48), `docs/BLUEPRINT-PHASE7-2026-12-12.md`, `docs/SOURCE-FINDINGS.md` (22-28), the two entries of `docs/frozen-anchors.json`, and `depcheck-notes.md`, which I checked against Lean.
- Reviewed bytes (sha256): `DEPGRAPH.md` `e3a7c2123e47d831…`, `DEPGRAPH_COVERAGE.md` `a5788437e7c4dd2b…`, `leanref7.json` `3f02af4200a486b7…`, `depcheck.txt` `aec63934915958ae…`, `depcheck-notes.md` `6b7529432cc1c589…`, `uses.tsv` `556091c155b6c81d…`, `Fourier_Haar_Multiplers.tex` `b09c996f787dee1b…`, `docs/frozen-anchors.json` `1853edba92700c24…`, `docs/SOURCE-FINDINGS.md` `e1293b4e87ff2ec4…`. The two graph files were equal to the live ones.
- Lean files (sha256): `ShellFiltration` `83afa649297c095a…`, `ShellMaximal` `655550a7164ece22…`, `ShellPolynomials` `62637f9153617661…`, `LogMaximalBound` `b777a43b64899792…`, `Frozen/RectangleShell` `ffb5275d94d90b7d…`, `Frozen/IsShellPolynomialSystem` `95891d4432e2f3fd…`, `TorusSeries` `c9ce53c13362e43e…`, `DyadicIndex` `62b3db143498ab11…`, `MultiMartingale` `69dd8aa4ffd55691…`, `Frozen/TorusMaximalEquivalence` `8e8a99a3eadd8091…`, `Frozen/TorusHaarBlockExpansion` `d0ce6c5a2930cd1a…`, `Frozen/TorusHaarBlockResolution` `5a89f9eadf1ebc59…`. The header comment of `ShellMaximal.lean` was changed at 08:05 on 2026-12-13, when the review started; I compared the text with an older copy, and nothing but comments and one import line differs.
- Linter on the snapshot: exit 0 (215 nodes, 879 edges, 315 items, 72 excluded) with `--require-complete-coverage --require-all-reachable --check`.
- Linter on the scratch copy with the replacements below: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (215 nodes, 879 edges, 315 items, 71 excluded).
- Corrected copies, in `<scratch>/workers/GREV7B/`: `DEPGRAPH.corrected.md` `78071d5542b37e8e…`, `DEPGRAPH_COVERAGE.corrected.md` `737756bfefa57c56…`, `leanref7.corrected.json` `3f02af4200a486b7…` (equal to the snapshot). A diff against the snapshots shows changes only in the 4 nodes and 3 items below and in the number of excluded items in the dashboard. They were made by `apply.py` in the same folder from the blocks of this file.
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.

Severity: **A** = a field, locator, statement or edge reason is wrong, incomplete or not readable by itself. **B** = a direct edge is missing. There is no B in this slice.

Rules used (those of Phases 2 to 6):
- A definition gets a direct edge when the statement of the node names it or its proof opens it, none when it is only carried in a type or passed from one prerequisite to another.
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- An edge locator cites the place where the target uses the prerequisite. A locator that cites only the prerequisite's own definition is an A (review of Phase 3, repeated in Phase 4). It was not applied everywhere: for example `l-haarshift` → `d-shift-array` and `s-product-system-md` → `d-product-system`, both REVIEWED, cite the definition. If the orchestrator prefers to accept such locators, the edge lines below can be left out, and then `s-shell-md`, `s-shell-maximal` and `s-shell-window` pass as they are.
- SOURCE_CONCLUSION holds the statement, proof text goes to NOTE. I found no proof text in the 11 conclusions.
- Words in quotation marks must be in the source (severity A in the reviews of Phase 6).

## Frozen nodes, compared word by word with Lean

| Node | Frozen declaration | Result |
|---|---|---|
| d-rectangle-shell | `rectangleShell` | agrees: `Iic (r 0)` for 0 and `Iic (r (m+1)) \ Iic (r m)` for m+1, r arbitrary, finite sets; pin 1270-1275 as in the manifest |
| d-shell-polynomial-system | `IsShellPolynomialSystem` | agrees: monotone, tends to ∞, orthonormal, then ∃ G, c with the three clauses; 𝓛_m any subset of ℕ, one c for all m. The locator is the hull of the two ranges of the manifest, and the NOTE says so; the linter allows one range only |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-rectangle-shell | PASS | 1270-1278 | see above; the NOTE on the numbering and on tex:1277 is right |
| d-shell-polynomial-system | PASS | 1270-1275, 1298-1305 | see above; four edges, all named in the statement; the NOTE is right, also for d = 0 |
| d-shell-filtration | PASS | 1279-1286 | agrees: σ-algebra of the map t ↦ (⌊2^{r_i(l^+)} t~_i⌋)_i, l ∈ ℤ, with the hypothesis that the r_i are nondecreasing |
| s-torus-haar-cells | PASS | 1279-1296 | (a)-(d) agree, 𝐤 arbitrary and S arbitrary as in Lean; all four edges used as described |
| s-shell-md | FAIL A | 1279-1296 | statement, DEPS and NOTE right; one edge locator |
| s-torus-haar-sum-contraction | PASS | 1337-1343 | agrees; (ii) and (iii) of c-torus-haar-resolution are what the proof uses |
| s-shell-maximal | FAIL A | 1331-1350 | statement agrees, C before d, r, N, L, J, g; C = 2 + 2C_1 is right; one edge locator |
| s-shell-index-sets | FAIL A | 1299-1301, 1315-1336 | statement agrees; two edge locators; one quotation in the NOTE is not in the source, and the reason for finiteness is incomplete |
| s-shell-window | FAIL A | 1318-1339 | (a)-(c) agree, monotonicity only in (b), as in Lean; one edge locator |
| s-shell-log-bound | PASS | 1298-1305, 1310-1350 | agrees, C after d and before r, P; seven edges, all used as described; C is the square of the constant of T3 times that of s-shell-maximal, true |
| s-shell-stability | PASS | 1352-1357 | agrees, the same r and any a : ℕ → ℂ; orthonormality of (p_i) is a hypothesis, as the NOTE says |

I also followed each proof from its direct prerequisites only. Every hypothesis is discharged. The points that needed care:
- `s-shell-md`: the sets of the σ-algebra l-1 are the sets {c_q(t) ∈ S} with q = r(l-1) for l ≥ 1. For 𝐧 ∈ U_l there is i with n_i > r_i(l-1), so (c) of `s-torus-haar-cells` applies. For l ≤ 0 the function is 0.
- `s-shell-maximal`: with one index and p = 2 the factor (1 + log N)^{dp/2} of `s-multi-maximal` is 1 + log N. The second moments that it asks for are finite because the shell sums are in L².
- `s-shell-log-bound`: the rows of the array are 0 for k ≥ N. The partial sum with M terms, 1 ≤ M ≤ N, is row M-1, and M = 0 gives 0. The bound A for the Haar side is finite, but T3 does not ask for that.
- The closure of `s-shell-log-bound` has 163 nodes. It contains `t-t3`, `t-t1` and `s-multi-maximal`, and it contains none of `t-t8`, `t-t5`, `t-t4`, `l-ell2smooth` (computed).

### The mechanical dependency check

The explanations in `depcheck-notes.md` for this slice are right. I checked each on the Lean text:
- **`measurable_cellMap` in `d-shell-filtration`**: only the measurability of t~ and of the floor function. No edge to `s-torus-haar-cells` is right.
- **`s-torus-haar-kernel` in `s-torus-haar-cells`; `s-shell-index-sets` in `s-shell-maximal` and `s-shell-window`**: merged names. `torusHaarFunction_eq` and `measurable_torusHaarFunction` are private in `TorusHaarFunction.lean` (lines 39, 176) and in `ShellFiltration.lean` (173, 262), and `rectangleShell_disjoint` is private in `ShellMaximal.lean` (131) and in `ShellPolynomials.lean` (48).
- **`s-torus-le-line-cell` through `freqVec`**: an abbreviation for ν coordinatewise; the edge to `s-cell-index` is there.
- **`d-torus-tensor-haar-difference` in `s-torus-haar-sum-contraction`**: claim (i) of `torusHaarBlock_resolution`, discarded by the proof.
- **`d-torus-block`, `d-torus-haar-block`, `d-torus-weak-lp-norm`, `d-martingale-difference`, `d-shell-filtration`, `d-torus-haar-function` where reported**: passed from one prerequisite to another, not opened.
- **`s-shell-window` → `s-cell-index`, "in graph not in Lean"**: the statement names ν, so the edge is right.
- **`d-torus-lp` and `d-torus-measure`**: see the first optional point.

## Coverage

Every nonblank line of tex:1267-1296, 1299-1305 and 1311-1350 lies in an item (computed).

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov7-plan-c1 | FAIL A | 1267-1268; disposition right; the quotation puts T3 where the source has a reference to an undefined label |
| cov7-rect | PASS | 1270-1275; R43, R46 |
| cov7-shell-partition | FAIL A | 1276-1278; EXCLUDED and NOT NEEDED, although the disjointness is used in three nodes |
| cov7-conditional-expectation | PASS | 1278-1286; R48 |
| cov7-down-sets | PASS | 1286-1288; a comment, true |
| cov7-onmds | PASS | 1290-1294; source-findings 23 |
| cov7-onmds-martingale-differences | PASS | 1295-1296 |
| cov7-c1-system | PASS | 1299-1305; R46 |
| cov7-t8 | PASS | 1311-1313; R48 |
| cov7-c1-index-sets | PASS | 1315-1316 |
| cov7-c1-norm-of-f | PASS | 1316-1318 |
| cov7-c1-array | PASS | 1318-1322 |
| cov7-c1-partial-sums | PASS | 1322-1325 |
| cov7-c1-t3 | PASS | 1326-1331 |
| cov7-c1-haar-index-sets | FAIL A | 1333-1336; disposition right; the quotation is not in the source |
| cov7-c1-q | PASS | 1336-1340 |
| cov7-c1-normalization | PASS | 1340-1343 |
| cov7-c1-kar1 | PASS | 1343-1344; says no more about Kar1 than the paper, source-findings 24 |
| cov7-c1-haar-bound | PASS | 1344-1350 |

## Optional wording, not failures

These are **not** in the corrected copies:
- `d-torus-measure` in `s-shell-maximal`: the Lean statement names `torusMeasure d` as the measure of its two integrals. Read literally, the edge rule asks for an edge. Reviewed nodes of Phase 5 (`s-torus-le-line-cell`, `s-line-le-torus-cell`, `s-torus-maximal-from-line`, `s-line-maximal-from-torus`, `s-torus-haar-norms`) also name it in their Lean statements and have no such edge, and no property of the measure is used here. I left it: this is a decision for the whole graph. In `s-torus-haar-sum-contraction`, `s-shell-window`, `s-shell-log-bound` and `s-shell-stability` the measure is only in the type of the L² space.
- `s-shell-window`, STATEMENT_SOURCE: tex:1318-1325 has the array and (c); what corresponds to (b) is at tex:1336-1339, inside PROOF_SOURCE. 1318-1339 would cover all.
- `s-shell-stability`: the argument ends at tex:1356, as in `cov7-c1-stability`; line 1357 is its application.
- `d-rectangle-shell`, TITLE: "an increasing sequence" is the intended case; the definition takes any r, as the node says.
- `cov7-c1-index-sets`: the Lean proof uses the disjointness of the G_m, which is equivalent to that of the B_k.
- `cov7-c1-t3`: line 1331 states the Haar side, so `s-shell-maximal` could be in the disposition too; it is in that of `cov7-c1-haar-bound`.
- `leanref7.json`: `measurable_cellMap` could also be listed under `d-shell-filtration`, whose measurability field uses it.

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite. Fields not shown stay. No edge is added and none is dropped, so DEPS stays.

### s-shell-md
Severity A. The locator tex:1270-1275 is the definition of the shells, outside the spans of this node. The source uses 𝐧 ∈ U_m at tex:1295-1296.
```text
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1295-L1296 | 𝐧 ∈ U_l implies 𝐧 ≤ r(l), and n_i > r_i(l-1) for some i if l ≥ 1
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

### s-shell-maximal
Severity A. The same locator. The shells enter the Haar side at tex:1335-1336, "each is a union of shells of 𝓓".
```text
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1336 | the shells U_l, finite and pairwise disjoint because r is nondecreasing
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

### s-shell-index-sets
Severity A, three points. (1) The locators of both definitions cite the definition of the shells and the hypothesis of the corollary; the uses are tex:1335-1336 (unions of shells) and tex:1315-1316 (B_k = {𝐧 : Δ_𝐧 ⊂ G_k}). (2) "each A_k is a union of shells" is not in the source; tex:1335-1336 reads "each is a union of shells of 𝓓". (3) J_k is finite also because the shells are disjoint: the proof maps l to a frequency in G_κ with ν in U_l, and this map is injective for that reason.
```text
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1336 | the shells are pairwise disjoint because r is nondecreasing
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S7@L1315-L1316 | the blocks Δ_𝐧
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
NOTE: J_k, k < N, is the set of the l with U_l ≠ ∅ that lie in some 𝓛_{τ(i)} with i ≤ k; it is finite because the G_m are finite, the blocks are not empty and the shells are pairwise disjoint, and empty shells have to be left out. In the source the sets of blocks are B_1 ∪ ⋯ ∪ B_m with B_k = {𝐧 : Δ_𝐧 ⊂ G_k}; the remark on the A_k, "each is a union of shells of 𝓓" (tex:1335-1336), is the same observation.
```

### s-shell-window
Severity A. The same locator. The shells are used in (b), whose counterpart is tex:1335-1339.
```text
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1339 | the shells, pairwise disjoint in (b)
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

## Coverage replacements

### cov7-plan-c1
Severity A. tex:1268 reads `\trm{thm:periodic}`, and no `\label{thm:periodic}` exists. The item gives "T3" inside quotation marks and does not say so. That T3 is meant is clear (source-findings 28, in its present version).
```text
REASON: REPLACED: the plan is to combine T3 with the result of Kar1; the reference to T3 at tex:1268 is to a label that is not defined, thm:periodic (source-findings 28). T3 is used as announced, the result of Kar1 is replaced by s-shell-maximal; that the one-dimensional case is in KLN is history [plan of the proof of C1]
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

### cov7-shell-partition
Severity A. The item covers the claim that the shells are a partition. Half of it, the disjointness, is used, as the reason itself says, so NOT NEEDED and EXCLUDED are wrong. The same case in Section 5, `cov5-block-partition`, is USED in part with a node. The number of excluded items goes from 72 to 71.
```text
DISPOSITION: NODE s-shell-maximal, s-shell-index-sets, s-shell-window
REASON: USED in part: that the shells are pairwise disjoint, for which it suffices that the r_i are nondecreasing, is proved inside the three nodes; that they cover ℕ_0^d is not used, and the examples are comments (the first one is misnumbered, source-findings 28) [the shells as a partition; examples]
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

### cov7-c1-haar-index-sets
Severity A. The same quotation as in `s-shell-index-sets`.
```text
REASON: REPLACED: no basis 𝓓 and no sets A_k of indices; that each A_k "is a union of shells of 𝓓" by the hypothesis on G_k is carried over to the sets J_k of shells [the sets A_k]
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
```

## Corrected entries of leanref7.json

No change. In all 11 entries `decl` and `also` together state the node. Every name is declared in the file that the entry gives (checked by script). The notes on private declarations are right.
```json
{}
```

## Judgement on the source

I found no error in tex:1267-1296 or 1310-1357 that is not in `docs/SOURCE-FINDINGS.md` (23, 24, 26, 28). The entries that this slice cites are the right ones.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- `depcheck.txt` and `uses.tsv` were taken as given and not recomputed. The hits on this slice were checked by reading the Lean text.
- The headers of both files and the records of part A, except where a node of this slice uses them. Of the prerequisites from Phases 5 and 6 I read the statements, not the proofs.
- [Kar1], [KLN] and [KaKa] were not looked up. The graph does not rest on them.
