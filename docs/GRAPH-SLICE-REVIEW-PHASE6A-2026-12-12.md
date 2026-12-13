FAIL

**Overall verdict: FAIL, repairable — 7 of 14 nodes and 13 of 14 coverage items pass; 7 nodes and 1 item need the replacements below.** No statement is false, every statement agrees with Lean, and DEPS is right in all 14 nodes: no edge is missing and none has to go. The root of the slice, `l-ell2smooth`, and the two frozen definitions state exactly what the Lean declarations state. The defects are four notes and one coverage reason that are wrong or incomplete, three edge reasons that misdescribe the proof, and one node that uses a space F without introducing it.

# Slice topology review, Phase 6, part A

- Reviewer: reviewer-slice-phase6a-2026-12-12. Not the writer and not the extractor (`writer-phase6-2026-12-12`).
- Scope: the 14 nodes in the table below, the 13 coverage items `cov6-*` with source lines in tex:1034-1070 and 1153-1169, and `cov6-martingale-differences`. Part B (the multi-parameter nodes, T5, T8, the Haar part, T4, the other items, the header) belongs to another reviewer. I read those records only where they use a node of this slice.
- Source re-read: tex:240-262 and 1010-1210.
- Lean read in full, statements and proofs: `MartingaleDifference`, `MartingaleMaximal`, `SmoothSpace`, `SmoothMartingale`, `SmoothMartingaleLarge`, `MartingaleSquareFunction`, `Internal/SmoothSpaceLpTwo`, and the frozen files `IsSmoothSpace`, `IsMartingaleDifference`, `SmoothSpaceLpTwo`. `MultiMartingale` and `ProductMartingale` in part, for the use of this slice. I ran no build.
- Also read: `docs/SOURCE-FINDINGS.md`, `docs/PROPOSAL-PHASE6-2026-12-12.md` (rulings), `docs/BLUEPRINT-PHASE6-2026-12-12.md`.
- Reviewed bytes (sha256): `DEPGRAPH.md` `2f10a83fd116028b…`, `DEPGRAPH_COVERAGE.md` `d7cc7d726d84febc…`, `leanref6.json` `112984e076575447…`, `depcheck.txt` `9d3d6c34c3befa08…`, `uses.tsv` `f45c56eb4ad368ae…`. The two graph files were equal to the live ones during the review.
- Lean files (sha256): `MartingaleDifference` `a9ddc57efd94b326…`, `MartingaleMaximal` `37f176ef47dc3dc2…`, `SmoothSpace` `bfbfa037415376ab…`, `SmoothMartingale` `069a9ed6b36a24f6…`, `SmoothMartingaleLarge` `0cbfbaaed06eec03…`, `MartingaleSquareFunction` `6c714efd005c6c7f…`, `Internal/SmoothSpaceLpTwo` `528b4420cec8c4f4…`, `Frozen/IsSmoothSpace` `3a9a886a3ad0e721…`, `Frozen/IsMartingaleDifference` `486accad40703c1e…`, `Frozen/SmoothSpaceLpTwo` `96518f83d29815ce…`. Source: `Fourier_Haar_Multiplers.tex` `b09c996f787dee1b…`.
- Linter on the snapshot: exit 0 (191 nodes, 812 edges, 253 items) with `--require-complete-coverage --require-all-reachable --check`.
- Linter on the scratch copy with the replacements below: exit 0 for the same call, after `--write-dashboard` (exit 0). The counts do not change: 191 nodes, 812 edges, 253 items.
- Corrected copies, in `<scratch>/workers/GREV6A/`: `DEPGRAPH.corrected.md` (sha256 `53e62fa5af9e469f…`), `DEPGRAPH_COVERAGE.corrected.md` (`271f8e3fc309e867…`), `leanref6.corrected.json` (unchanged, `112984e076575447…`). They were made by `apply.py` in the same folder from the blocks of this file. A diff against the snapshots shows 8 changed lines in the graph and 1 in the coverage file, all in records of this slice.
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.
- One deviation from the brief: in the same step in which I read it I ran `git status` once, read-only. I ran no other git command.

Severity: **A** = a field, locator, statement or edge reason is wrong, incomplete or not readable by itself. **B** = a direct edge is missing. There is no B in this slice.

Rules used (those of Phases 2 to 5):
- A definition gets a direct edge when the proof of the node opens it or its statement names it. A definition that is only carried in a type needs none.
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- SOURCE_CONCLUSION holds the statement, proof text goes to NOTE. I found no proof text in the 14 conclusions.
- Every symbol of the statement is introduced in the node.

## Frozen nodes, compared word by word with Lean

| Node | Frozen declaration | Result |
|---|---|---|
| d-smooth-space | `IsSmoothSpace` | agrees: D real, X a normed abelian group, the inequality for all x, y |
| d-martingale-difference | `IsMartingaleDifference` | agrees: a.e. strong ℱ_n-measurability; for A ∈ ℱ_{n-1} of finite measure integrability and integral 0; no finiteness of μ, no completeness of E |
| l-ell2smooth (root) | `isSmoothSpace_lp_two` | agrees: any index set ι, any normed abelian group X, any real D, the same D |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-smooth-space | PASS | 1047-1050 | see above |
| d-martingale-difference | FAIL A | 1023, 1107-1108 | statement agrees; the NOTE says that the source names no filtration, but tex:1108 does |
| s-sigma-finite-support | FAIL A | 1023, 1107-1108 | (a)-(d) agree; F is not introduced; a quotation in the NOTE is not in the source |
| s-weighted-jensen | FAIL A | 1053-1059 | statement agrees; the NOTE is wrong about the g to which the inequality is applied |
| s-md-closure | FAIL A | 1103-1112 | (a)-(d) agree, with completeness where Lean has it; the edge reason is wrong for (c) |
| s-doob | PASS | 1053-1059 | agrees: C after p and before everything else; C = (p/(p-1))^p; all three edges used as described |
| s-smooth-basics | PASS | 1051 | (a)-(d) agree; D ≥ 0 is needed in (c) and is there |
| s-finite-l2-smooth | PASS | 1060-1070 | agrees; proved directly, true |
| s-even-lq-smooth | FAIL A | 1051-1053 | statement agrees; the NOTE leaves out a step of the proof |
| l-ell2smooth | PASS | 1060-1070 | see above; no consumer, true, and waived in `docs/seal-unconsumed.json` |
| s-smooth-martingale-small | PASS | 1053-1059, 1094 | agrees: 1 ≤ p ≤ 2, one C for all X and D, factor D^p; C = 4; six edges, all used as described |
| s-smooth-martingale-large | PASS | 1053-1059, 1094 | agrees; seven edges, all used as described; the pointwise and the summed inequality are the ones of Lean |
| s-square-function-small | FAIL A | 1125-1128 | statement and DEPS right; the reason for s-doob names the wrong place |
| s-square-function-large | FAIL A | 1125-1128 | the same; C = 2 for p = 2 is right |

I also followed each proof from its direct prerequisites only. Every hypothesis is discharged: for instance the σ-finite support that `s-weighted-jensen` asks for comes from `s-sigma-finite-support` (d), also for the pair (∑ g_n, D(∑‖g_n‖²)^{1/2}) in X ⊕ ℝ; the weights in `s-square-function-large` are ℱ_j-measurable because the g_n were replaced by ℱ_n-measurable versions; and the finiteness used for absorption follows from ∫ ‖g_n‖^p < ∞ for all n.

### The mechanical dependency check

`depcheck.txt` has hits on three nodes of this slice (`s-smooth-martingale-small`, `s-square-function-small`, `s-square-function-large`). **All are artefacts of merged names**, as the brief supposed, but the place is another one: `step_le_two` occurs in `SmoothMartingale.lean` (line 224) and in `MartingaleSquareFunction.lean` (line 500), not in `HaarSquareFunction.lean`. `HaarSquareFunction` shares four other names with `MartingaleSquareFunction`: `runMax`, `runMax_ne_top`, `measurable_runMax`, `holder_step`. `TwoPointInequality` shares eight, among them `enorm_two_point` and `two_point_norm`.
- **`s-two-point`** (the two nodes for p ≤ 2): `SmoothMartingale` contains no two-point inequality; `MartingaleSquareFunction` proves its own private one from the parallelogram law, as the NOTE says.
- **`d-dyadic-interval`** (three nodes) and **`s-dyadic-avg-hilbert`** (the two square function nodes): through the shared names `runMax` and `measurable_runMax`.
- **`s-md-closure` in `s-square-function-small`**: `clm_comp` is used by the `step_le_two` of `SmoothMartingale`. The `step_le_two` of `MartingaleSquareFunction` does not use it: it multiplies g_a by a real number inside `jensen_step` and opens the definition for it.
- The imports confirm this. The six modules import, besides Mathlib, only the frozen files `IsSmoothSpace` and `IsMartingaleDifference` and one another. No Haar module and not `TwoPointInequality` can be reached.

## Coverage

Every nonblank line of tex:1034-1070 and 1153-1169 lies in an item, except line 1044, `\end{remark}`.

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov6-martingale-differences | FAIL A | 1023; disposition and span right; the same wrong sentence as in d-martingale-difference |
| cov6-remark-history | PASS | 1035-1036; the source says itself that its proof uses another argument |
| cov6-remark-lq-norm | PASS | 1036; `norm_piLp_le` in `MultiMartingale.lean`; the misprint is source-findings 20 |
| cov6-remark-smoothness | PASS | 1038-1043; USED in part is right |
| cov6-dsmooth | PASS | 1047-1050 |
| cov6-hilbert-smooth | PASS | 1051 |
| cov6-bcl | PASS | 1051-1053; REPLACED is right, even exponents only |
| cov6-bdg | PASS | 1053-1058; tex:1094 uses the sum only, true |
| cov6-bdg-citations | PASS | 1059; no cited result is used, true |
| cov6-ell2smooth | PASS | 1060-1062 |
| cov6-ell2smooth-proof | PASS | 1063-1070; Z for X, source-findings 20 |
| cov6-interpolation | PASS | 1153-1168; NOT NEEDED is right, `s-rademacher-lower` is stated for every 1 < p < ∞ |
| cov6-marcinkiewicz-citation | PASS | 1161 |
| cov6-kaka-citation | PASS | 1168-1169 |

## Optional wording, not failures

These are **not** in the corrected copies:
- `d-smooth-space` in the two square function nodes: the proofs do not open the definition, they use `s-smooth-basics` (b). The statement names it, so the edge follows the rule in the header. I dropped nothing.
- `s-square-function-large`, NOTE: S_j is not defined there; meant is S_j² = ∑_{n∈s, n≤j} ‖g_n‖².
- `s-even-lq-smooth` and `cov6-bcl` say "suffices for T8". It also carries the upper bound of T4, through `s-multi-maximal`.
- `cov6-bdg`: "its case r = 1" means the case for M*. The inequality for the sum is proved at p = 1 too, as the item says before.
- `cov6-bdg-citations`: the proof for p ≥ 2 also uses `s-doob`, which is itself proved from the Jensen inequality.
- `cov6-remark-smoothness`: the induction in `s-multi-smooth` is for filtrations on any measure space Ω; ℝ^d is the application.

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite. Fields not shown stay. No edge is added and none is dropped.

### d-martingale-difference
Severity A. "The source names neither the filtration …" is true of tex:1023 only. At tex:1108 the source takes the filtration generated by the sequence, and the NOTE of `s-sigma-finite-support` says so. Ruling R36 has both facts.
```text
NOTE: Ruling R36. At tex:1023 the source names neither the filtration nor the sense of "martingale difference" for functions on ℝ that need not be integrable; its proof of T5 uses the filtration generated by the sequence (tex:1108), here ℱ is any filtration (source-findings 17). If μ is σ-finite on ℱ_{n-1} the condition is E[g_n given ℱ_{n-1}] = 0 in the form that makes sense in L^p; σ-finiteness is not assumed, and then the definition admits more sequences than the usual one. The conditional expectation of Mathlib is not used in the definition.
```

### s-sigma-finite-support
Severity A, two points. (1) The statement takes norms of values in F, and the node does not say what F is. In Lean it is a normed abelian group; u_i and v may have values in different ones. (2) "the filtration generated by the sequence" stands in quotation marks, but tex:1108 reads "adapted to the filtration generated by" and then the symbol of the sequence.
```text
SOURCE_HYPOTHESES: (Ω, μ) a measure space, m_0 a sub-σ-algebra; a function u on Ω with values in a normed abelian group has σ-finite support in m_0 if there are B_k ∈ m_0, k ∈ ℕ, with μ(B_k) < ∞ and u = 0 almost everywhere off ⋃_k B_k (HasSigmaFiniteSupport); in (a), (b), (d) u, the u_i and v have values in normed abelian groups, one for all u_i, possibly another one for v; in (c), (d) (g_n) is a martingale difference sequence for a filtration ℱ and μ with values in a real normed space, and s ⊂ ℤ is finite
NOTE: REPLACEMENT: the source speaks of a martingale "adapted to the filtration generated by" the sequence (tex:1108). On this filtration Lebesgue measure is in general not σ-finite, so that conditional expectations are not defined (source-findings 17). This step supplies what is needed in their place and makes it unnecessary to assume σ-finiteness (ruling R36).
```

### s-weighted-jensen
Severity A. "g is ±g_a" is wrong for three of the five consumers: the two square function nodes use g_a/2 (`s-square-function-large` also g_a), and `s-doob` uses the whole tail ∑_{n>b} g_n.
```text
NOTE: REPLACEMENT: the common tool behind the replacements of (bdg) and of the product Littlewood-Paley inequality; no source counterpart. In a martingale step u is built from the g_n with n < a and g is -g_a (the smooth martingale inequalities; for p ≤ 2 as the pair (-g_a, 0)) or g_a/2, once also g_a (the square function bounds); in s-doob u = ∑_{n≤b} g_n and g = ∑_{n>b} g_n. Proved from the conditional Jensen inequality of Mathlib on sets of finite measure on which u is bounded; the conditional expectation occurs in this proof only.
```

### s-md-closure
Severity A. (c) is not checked on the definition. `IsMartingaleDifference.piLp` writes the ℓ²-valued sequence as a finite sum of linear images and applies (a) and (b).
```text
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (a), (b) and (d) are checked on the two conditions of the definition; (c) follows from (a) for the coordinate embeddings E → ℓ²(ι;E) and (b)
```

### s-even-lq-smooth
Severity A. Comparing binomial coefficients proves the two-point inequality for real numbers only (`real_two_mul_pow_le`). The step from complex x, y to the real numbers ‖x‖, ‖y‖ (`complex_two_mul_pow_le`, with the parallelogram law and `convex_pair_le`) is left out.
```text
NOTE: REPLACEMENT: the source cites Ball, Carlen and Lieb for ℓ^q with every real q ≥ 2 and for the optimality of q-1; even exponents and finite sets suffice for T8 (s-multi-maximal), and optimality is not needed (ruling R42). Proof: for complex numbers ‖x+y‖^{2m} + ‖x-y‖^{2m} ≤ 2(‖x‖² + (2m-1)‖y‖²)^m; by the parallelogram law and the convexity of t ↦ t^m the left side is at most (‖x‖+‖y‖)^{2m} + (‖x‖-‖y‖)^{2m}, and then binomial coefficients are compared. From this, for families, by Minkowski's inequality in ℓ^m and the convexity of t ↦ t^m.
```

### s-square-function-small
Severity A. The inequality that the reason names does not use Doob's inequality (`sum_le_two`), and "before Hölder's inequality" reads as if Doob came first. Lean applies Hölder (`holder_step`) and then Doob to the factor ∫ (M*)^p that is left (`core_le_two`).
```text
EDGE: s-doob | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | ∫ (M*)^p ≤ C ∫ ‖∑ g_n‖^p for the maximal partial sum M*; used for p < 2, after Hölder's inequality has bounded ∫ (∑‖g_n‖²)^{p/2} by powers of ∫ (∑‖g_n‖²)(M*)^{p-2} ≤ C ∫ ‖∑ g_n‖^p and of ∫ (M*)^p
```

### s-square-function-large
Severity A. The same: Doob is applied last, after Hölder and the absorption of ∫ S^p (`core_gt_two`).
```text
EDGE: s-doob | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | for p > 2: ∫ (M*)^p ≤ C ∫ ‖∑ g_n‖^p for the maximal partial sum M*, after Hölder's inequality and absorption have turned ∫ S^p ≤ C ∫ S^{p-2}(M*)², S² = ∑‖g_n‖², into ∫ S^p ≤ C ∫ (M*)^p
```

## Coverage replacements

### cov6-martingale-differences
Severity A. The same sentence as in `d-martingale-difference`.
```text
REASON: USED: at this place the source names neither the filtration nor the sense of the notion for functions on ℝ, and its proof of T5 uses the filtration generated by the sequence (tex:1108); here (g_n) is a martingale difference sequence for any given filtration, defined by integrals over sets of finite measure, without σ-finiteness (ruling R36, source-findings 17) [martingale difference sequences on ℝ]
```

## Corrected entries of leanref6.json

None. In all 14 entries `decl` and `also` together state the node, and every name exists in the Lean sources. Where a declaration is in another file than the entry says (two of `s-sigma-finite-support`, one of `s-smooth-basics`, two of `l-ell2smooth`), the note says so; for `l-ell2smooth` it says "provider and library theorem" without the file names `Internal/SmoothSpaceLpTwo.lean` and `SmoothSpace.lean`.
```json
{}
```

## Judgement on the source

I found no new error in tex:1034-1070 or 1153-1169. The findings that this slice cites (16, 17, 20) are the right entries of `docs/SOURCE-FINDINGS.md`.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- `depcheck.txt` and `uses.tsv` were taken as given. I did not recompute them.
- The records of part B, and the header of both files, except where a node of this slice uses them.
- The cited results themselves (Ball-Carlen-Lieb, Zorin-Kranich, Pisier, Zygmund, the references of the remark) were not looked up. The graph does not rest on them.
