FAIL

**Overall verdict: FAIL, repairable — 11 of 13 nodes and 38 of 41 coverage items pass; 2 nodes and 3 items need the replacements below.** No node statement is false, the four frozen definitions and the two roots `cor-c1`, `cor-c2` state exactly what Lean states, and DEPS is right in all 13 nodes: no edge is missing and none has to go. The defects are two notes and three coverage reasons that are wrong or misleading.

# Slice topology review, Phase 7, part A

- Reviewer: reviewer-slice-phase7a-2026-12-13. Not the writer and not the extractor (`writer-phase7-2026-12-13`).
- Scope: the 13 nodes and the 41 coverage items in the tables below. The other Phase 7 records and the headers belong to the reviewer of slice B. I read `s-shell-log-bound`, `s-shell-stability`, `s-shell-maximal`, `d-shell-polynomial-system`, `d-rectangle-shell`, `t-t1`, `t-t2-*`, `t-t4` only where a record of this slice refers to them.
- Source re-read: tex:131-262, 400-406, 1200-1366.
- Lean read in full, statements and proofs: `LogMaximalBound`, `WeylMultiplier`, `UCMultiplier`, `WeylCorollaries`, `ShellPolynomials`, `Internal/LogPCMultiplier`, `Internal/ShellUCMultiplier`, and the frozen files `IsWeylMultiplier`, `IsRCMultiplier`, `IsUCMultiplier`, `IsPCMultiplier`, `IsShellPolynomialSystem`, `RectangleShell`, `LogPCMultiplier`, `ShellUCMultiplier`. I ran no build.
- Also read: `docs/SOURCE-FINDINGS.md`, `docs/PROPOSAL-PHASE7-2026-12-12.md` (rulings R43-R48), `docs/BLUEPRINT-PHASE7-2026-12-12.md`, parts of `docs/AUDIT-PHASE7-2026-12-12.md`.
- Reviewed bytes (sha256): `DEPGRAPH.md` `e3a7c2123e47d831…`, `DEPGRAPH_COVERAGE.md` `a5788437e7c4dd2b…`, `leanref7.json` `3f02af4200a486b7…`, `depcheck.txt` `aec63934915958ae…`, `depcheck-notes.md` `6b7529432cc1c589…`, `uses.tsv` `556091c155b6c81d…`. The two graph files were equal to the live ones during the review.
- Lean files (sha256): `LogMaximalBound` `b777a43b64899792…`, `WeylMultiplier` `9183704c7134c198…`, `UCMultiplier` `29476f928a6e9f5c…`, `WeylCorollaries` `497090c341381dd3…`, `ShellPolynomials` `62637f9153617661…`, `Internal/LogPCMultiplier` `2069809e370d0cc1…`, `Internal/ShellUCMultiplier` `bcbff7fbdb0f6fd8…`, `Frozen/IsWeylMultiplier` `e29842bd0694128f…`, `Frozen/IsRCMultiplier` `b87c28114b616267…`, `Frozen/IsUCMultiplier` `be66abe1d669a496…`, `Frozen/IsPCMultiplier` `ac216b840aa21bd6…`, `Frozen/IsShellPolynomialSystem` `95891d4432e2f3fd…`, `Frozen/RectangleShell` `ffb5275d94d90b7d…`, `Frozen/LogPCMultiplier` `f1dce3419aa4d4e2…`, `Frozen/ShellUCMultiplier` `86dd5bb727377dee…`. Source: `Fourier_Haar_Multiplers.tex` `b09c996f787dee1b…`. Manifest `docs/frozen-anchors.json` `1853edba92700c24…`, equal to the header of the graph.
- Linter on the snapshot: exit 0 with `--require-complete-coverage --require-all-reachable --check`.
- Linter on the scratch copy with the replacements below: exit 0 for the same call, after `--write-dashboard` (exit 0). The counts do not change: 215 nodes, 879 edges, 315 items, 72 of them excluded.
- Corrected copies, in `<scratch>/workers/GREV7A/`: `DEPGRAPH.corrected.md` (sha256 `da6220e9c597db56…`), `DEPGRAPH_COVERAGE.corrected.md` (`ab96542332fc5bd0…`), `leanref7.corrected.json` (unchanged, `3f02af4200a486b7…`). They were made by `apply.py` in the same folder from the blocks of this file. A diff against the snapshots shows 4 changed lines in the graph and 6 in the coverage file, all in records of this slice; half of them are EXTRACTOR lines.
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.

Severity: **A** = a field, locator, statement or edge reason is wrong, incomplete or misleading. **B** = a direct edge is missing. There is no B in this slice.

Rules used: those of Phases 2 to 6. A definition gets a direct edge when the statement of the node names it or its proof opens it, none when it is only carried in a type or passed from one prerequisite to another. A theorem-level use gets an edge, also when it is reachable another way. An EDGE locator may be the place where the source defines the notion (75 of the 879 edges cite exactly the statement source of the prerequisite, 60 of them in reviewed phases), so I did not object to that.

## Frozen nodes, compared word by word with Lean

| Node | Frozen declaration | Result |
|---|---|---|
| d-weyl-multiplier | `IsWeylMultiplier` | agrees: any measure, `Summable` is absolute convergence, then a limit in ℂ for a.e. x; nothing asked of w or φ |
| d-rc-multiplier | `IsRCMultiplier` | agrees: every injective σ : ℕ → ℕ, the same w, so w_k belongs to φ_{σ(k)} |
| d-uc-multiplier | `IsUCMultiplier` | agrees: ∀ a, ∀ permutation σ, then a.e. x; the condition on a does not contain σ |
| d-pc-multiplier | `IsPCMultiplier` | agrees: pairwise disjoint finite G_m, one sequence a, (p_m) orthonormal, then the Weyl property of (p_m) |
| cor-c1 (root) | `isPCMultiplier_log_of_isShellPolynomialSystem` | agrees: ∀ d, r, P; three conclusions for n ↦ log(n+1) |
| cor-c2 (root) | `isUCMultiplier_of_isShellPolynomialSystem` | agrees: w > 0, nondecreasing, ∑ 1/((n+1) w_n) < ∞ |

Statement sources, contract ids and ABI hashes agree with the manifest entries.

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-weyl-multiplier | PASS | 1208-1217 | see above; the NOTE is right about what the source asks for and the definition does not |
| d-rc-multiplier | PASS | 1221-1222 | see above |
| d-uc-multiplier | PASS | 1222-1224 | see above |
| d-pc-multiplier | PASS | 1256-1262 | see above; both statements that use the notion, `s-pc-rc-weyl` (a) and `cor-c1`, have orthonormal φ, as the NOTE says |
| d-log-maximal-bound | PASS | 1310-1313 | agrees with `HasLogMaximalBound`: C ∈ [0,∞), N ≥ 1, τ injective on {0, …, N-1} only, supremum over M ≤ N; 1 + log N ≤ 3 log N for N ≥ 2 is right |
| s-log-bound-basics | FAIL A | 1310-1313 | statement and edge right; the NOTE calls both parts a piece of the "standard argument", but (a) has no use there |
| s-log-blocks | PASS | 1310 | (a)-(c) agree with the twelve declarations; B_0 = {1, 2}; n = 0 is in no block |
| s-log-weyl | PASS | 1208-1217, 1310-1313 | agrees; the constants 4C and 2 of the NOTE are those of the proof; four edges used as described |
| s-pc-rc-weyl | FAIL A | 1262-1263, 1305-1307, 1358-1360 | statement and DEPS right; the NOTE says that (b) is proved as in the source, which is not so |
| s-a4-blocks | PASS | 1238-1242, 1362 | (a)-(c) agree; D_0 = {0}, D_{k+1} = B_k; the bound 2^{k-2}/2 for k ≥ 2 and w_n ≤ w_{lo(k)} on D_{k-1} are those of the proof |
| s-log-uc | PASS | 1222-1224, 1244-1246, 1362 | agrees, φ need not be orthonormal; the proof is the one of the NOTE; four edges used |
| cor-c1 | PASS | 1298-1308, 1309-1361 | see above; eight edges, all used; orthonormality of (p_i), which `s-log-weyl` needs, is in the hypothesis of the PC-property, that of P in `IsShellPolynomialSystem` |
| cor-c2 | PASS | 1362, 1363-1366 | see above; four edges, all used; C1 is not used, true |

I also followed each proof from its direct prerequisites only. Every hypothesis is discharged: the block B_k is nonempty, as `s-log-bound-basics` (b) asks, by `s-log-blocks` (a); the sets s_k = σ^{-1}(D_k) contain every n exactly once, as `s-a4-blocks` (c) asks, by (a) of the same node; the system (p_i) satisfies `IsShellPolynomialSystem` with the same r, so the constant of `s-shell-log-bound` applies to it.

### The mechanical dependency check

`depcheck.txt` has hits on three nodes of this slice. I compared them with `uses.tsv` and with the sources; the explanations in `depcheck-notes.md` are right.
- **`s-a4-blocks`, `d-frequency-block`**: an artefact of merged names. `blk` is a private definition in `TorusShifts.lean:153` (which uses `frequencyBlock`) and another one in `UCMultiplier.lean:126` (which uses `exists_blk` and `lo` only). `UCMultiplier` imports no Haar or torus module.
- **`cor-c1`, `cor-c2`, `d-log-maximal-bound`**: passed from `s-shell-log-bound` to `s-log-weyl` and `s-log-uc`; neither statement names it.
- **`cor-c1`, `d-frequency-block` and `d-rectangle-shell`**: they come in with the type of `h.2.2.1`, which opens `d-shell-polynomial-system` to take the orthonormality.
- **`cor-c1`, `cor-c2`, `d-torus-lp` and `d-torus-measure`**: the space of P, a type.

The unowned helpers of `s-log-bound-basics`, `s-log-weyl`, `s-a4-blocks` and `s-log-uc` are private lemmas of the same module that serve one node each, or general facts on sums and norms.

## Coverage

Every nonblank line of tex:131-181 and 1207-1265 lies in an item.

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov6-intro-organization | PASS | 257-261; "sharp" is the word of the source, finding 27 is the right entry |
| cov7-abstract-projections | PASS | 131-134 |
| cov7-abstract-indicator-case | PASS | 134-136; strong and weak type are both in `t-t1` |
| cov7-abstract-transference | FAIL A | 136-138; `t-t1` is not for arbitrary arrays |
| cov7-abstract-sharp-bound | FAIL A | 138-140; the upper bound of `t-t4` is claimed for every single array |
| cov7-intro-heading | PASS | 142-146 |
| cov7-intro-r22 | PASS | 147-152 |
| cov7-intro-trivial-bound | PASS | 153 |
| cov7-intro-menshov-rademacher | PASS | 153; no node uses it |
| cov7-intro-directional | PASS | 155-162; the ten references are right |
| cov7-intro-cz-families | PASS | 164-171 |
| cov7-intro-kaka-kar1 | PASS | 171-176; tex:173-174 says no more than the item |
| cov7-intro-kln | PASS | 176-178 |
| cov7-intro-main-result-heading | PASS | 181 |
| cov7-pointwise-comment | PASS | 402-404 |
| cov7-heading | PASS | 1207 |
| cov7-weyl-multiplier | PASS | 1208-1217 |
| cov7-t6 | PASS | 1210-1212 |
| cov7-t7 | PASS | 1214-1216 |
| cov7-weyl-citations | PASS | 1217 |
| cov7-menshov-rademacher | PASS | 1217-1219 |
| cov7-rc-multiplier | PASS | 1221-1222 |
| cov7-uc-multiplier | PASS | 1222-1224 |
| cov7-orlicz-tandori | PASS | 1224-1226 |
| cov7-history-log-scale | PASS | 1228-1233; the nine references are right |
| cov7-ot1 | PASS | 1234-1243; its only use in a proof is tex:1362, true |
| cov7-a4 | PASS | 1240-1242 |
| cov7-poleshchuk | PASS | 1244-1246; it claims nothing about the cited paper; finding 22 is right |
| cov7-survey-analogues | PASS | 1248-1249 |
| cov7-survey-open-problem | PASS | 1250-1251 |
| cov7-survey-necessity | PASS | 1252-1254 |
| cov7-pc-multiplier | PASS | 1256-1262 |
| cov7-pc-rc | PASS | 1262-1263 |
| cov7-pc-optimal | FAIL A | 1263-1265; as worded it denies optimality for every system, the Haar system included |
| cov7-c1 | PASS | 1298-1308 |
| cov7-c1-standard-argument | PASS | 1309-1310; REPLACED is right |
| cov7-c1-stability | PASS | 1352-1356 |
| cov7-c1-pc | PASS | 1357-1358 |
| cov7-c1-rc-weyl | PASS | 1358-1361; says correctly where the proof leaves the source |
| cov7-combination | PASS | 1362; REPLACED is right |
| cov7-c2 | PASS | 1363-1366 |

## Optional wording, not failures

These are **not** in the corrected copies:
- `s-log-uc`, edge to `s-a4-blocks`: (a) gives not only the number of elements of s_k but also that every n is in exactly one s_k, which is the hypothesis of (c) and is used for ∑_k ∑_{n∈s_k} = ∑_n.
- `cor-c1`, SOURCE_HYPOTHESES: "pairwise disjoint finite unions of the sets" is equivalent to the frozen hypothesis, "finite sets, each a union of some of the sets"; the second is the wording of the source.
- `d-log-maximal-bound`, NOTE: "C bounds the square of the norm" means that C is the constant in the inequality for the square of the norm.
- `cov7-c1-stability` writes a_m for the coefficients and then α_m, the letter of the source.
- `cov7-pointwise-comment`: "Section 2.3" is right. "Lemma 2.3" is the label of this project (`docs/SOURCE.md`, AGENTS.md, title of the graph); in the PDF the lemma is Lemma 2.1. This concerns the whole repository, not this record.
- Header of `DEPGRAPH.md` (not my slice): "PC => RC => Weyl" is listed there as part of the frame of the paper's proof; see `s-pc-rc-weyl` below.

## Replacements

How to apply a block: a field line replaces the field of the same name. Fields not shown stay. No edge is changed, added or dropped.

### s-log-bound-basics
Severity A. In Lean (a) (`HasLogMaximalBound.comp`) is used once, in `HasLogMaximalBound.isUCMultiplier`, that is for C2. The passage from (t8) to the Weyl multiplier in C1, which the source calls the standard argument, uses (b) only, as the edge of `s-log-weyl` says.
```text
NOTE: (b) is a step of the passage from (t8) to almost everywhere convergence, the "standard argument" that the source cites without giving it (s-log-weyl), and is also used for C2; (a) is used for C2 only (s-log-uc). (a): σ∘τ is injective on {0, …, N-1} if τ is. (b): apply the definition with N = #s and τ the increasing enumeration of s; every sum over {n < N, n ∈ s} is a sum of the first terms in this enumeration.
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
```

### s-pc-rc-weyl
Severity A. The source never deduces the Weyl property from the RC-property. At tex:1359-1360 it takes singletons Γ_i again and gets it from the PC-property. `cov7-c1-rc-weyl` says this correctly, and the NOTE contradicts it.
```text
NOTE: (a) is as in the source (tex:1262-1263, recalled at tex:1358-1359): singletons. (b) is not stated there: the source obtains the Weyl property from the PC-property too, with singletons Γ_i (tex:1359-1360); here it follows from the RC-property with σ = identity. Orthonormality of φ, hence of (φ_{σ(m)})_m, is what makes (a) applicable; (b) does not need it.
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
```

## Coverage replacements

### cov7-abstract-transference
Severity A. `t-t1`, `t-t2-forward` and `t-t2-reverse` all assume that the entries of the array have modulus at most 1 (tex:223, ruling R18); "for arbitrary arrays" is the wording of the abstract, not of the nodes.
```text
REASON: USED: announcement of T1 for all arrays with entries of modulus at most 1, a condition that the abstract does not mention, and of T2, under the same condition, for families subordinate to kernels [abstract: the transference principle]
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
```

### cov7-abstract-sharp-bound
Severity A. "It is not claimed for every single array" is wrong for the upper bound: (i) and (ii) of `t-t4` hold for every Λ ∈ 𝕃_N^d. Only the lower bound (iii) is for one array.
```text
REASON: USED: announcement of T4: for N ≥ 2 the upper bound holds for every array of N rows with entries of modulus at most 1, and the lower bound for one such array, with 1 + log N in place of log N; it is not claimed that every single array attains this order [abstract: the sharp bound (log N)^{d/2}]
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
```

### cov7-pc-optimal
Severity A. "For each single system of martingale differences optimality is not true" says that it fails for all of them. Source-findings 27 says that it is true for the Haar system and for the class, but not for each system.
```text
REASON: NOT NEEDED: that log n is the optimal PC-multiplier for the Haar system, systems of martingale differences and wavelet type systems (references Kar1, KaKa, not consulted); this is not true of every single system of martingale differences, for example not of the Rademacher functions (source-findings 27). For the use in the proof of C1 see cov7-c1-kar1 [optimality of log n]
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
```

## Corrected entries of leanref7.json

No change. In all 13 entries `decl` and `also` together state the node, and every name exists in the Lean sources, in the file that the entry or its note names. For `s-a4-blocks` the bound for the number of elements of D_k is inside a proof, as the note says; it is immediate from D_k = [lo(k), lo(k+1)).
```json
{}
```

## Judgement on the source

I found no new error in the lines of this slice. The findings that the slice cites (22, 24-28) are the right entries of `docs/SOURCE-FINDINGS.md` and agree with the tex lines that they quote.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- `depcheck.txt` and `uses.tsv` were taken as given. I did not recompute them.
- The records of slice B, the header of both files, and the proofs in `ShellMaximal` and `ShellFiltration`.
- The cited literature. That the references not listed as consulted say what the paper attributes to them is not claimed here.
- The two examples behind findings 22 and 27 (Rademacher functions, e^{2πi 2^m x}) were not proved here; the Lean check of the first that finding 22 mentions was not repeated.
