FAIL

**Overall verdict: FAIL, repairable — 12 of 18 nodes and 35 of 35 coverage items pass; 6 nodes need the replacements below.** No statement is false, and every statement agrees with Lean. The two roots of the slice, `c-torus-block-resolution` and `t-t3`, state exactly what the frozen theorems state. The defects are one missing direct edge, two nodes whose hypotheses do not introduce the indices ν or c, one edge reason with a letter in two meanings, and two notes that are incomplete or wrong about the proof.

# Slice topology review, Phase 5, part A

- Reviewer: reviewer-slice-phase5a-2026-12-12. Not the writer and not the extractor (`writer-phase5-2026-12-12`).
- Scope: the 18 nodes in the table below and the 35 coverage items `cov5-*` with source lines in tex:713-802 and 956-1012. Part B (definitions, torus Haar part, shift lemmas, the other items, the header) belongs to another reviewer. I read those records only where a node of this slice uses them.
- Source re-read: tex:700-1015, and 221-232, 512-522.
- Lean read, statements and proofs: `WeakNorm`, `TorusCube`, `DyadicIndex`, `SchwartzTiles`, `AveragingOperator`, `StepSymbols`, `TorusFourier`, `TorusSeries`, `TransferenceToTorus`, `BandDecomposition`, `TransferenceToLine`, `TorusMaximal`, and the providers `Internal/{TorusBlockResolution, TorusMaximalEquivalence}`. Also the frozen files they state or use. I ran no build.
- Reviewed bytes (sha256): `DEPGRAPH.md` `a694d8ebc1ec7d5a…`, `DEPGRAPH_COVERAGE.md` `71ccd4a76a689cf9…`, `leanref5.json` `2d69416b44a4d30f…`, `depcheck.txt` `c0532a1c0330e4ad…`, `uses.tsv` `b657ccd25d116eaa…`. The two graph files were equal to the live ones during the review.
- Linter on the snapshot: exit 0 (163 nodes, 703 edges, 201 items) with `--require-complete-coverage --require-all-reachable --check`.
- Linter on a scratch copy with every block below applied by script: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (163 nodes, 704 edges, 201 items).
- Corrected copies, in `<scratch>/workers/GREV5A/`: `DEPGRAPH.corrected.md` `0ca6f4caf5fa0e9f…`, `DEPGRAPH_COVERAGE.corrected.md` `71ccd4a76a689cf9…`, `leanref5.corrected.json` `2d69416b44a4d30f…`. The first has the blocks below and the new edge count in the dashboard, and nothing else. The other two are equal to the snapshot, because nothing in them has to change.
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.
- One deviation from the brief: before I had read it I ran `git status` and `git log` once. Both are read-only. I ran no other git command.

Severity: **A** = a field, locator, statement or edge reason is wrong, incomplete or not readable by itself. **B** = a direct edge is missing.

Rules used (those of Phases 2 to 4):
- A definition gets a direct edge when the proof of the node opens it. A definition that is only carried in a type, or produced by one prerequisite and consumed by another, needs none.
- The reviewed nodes keep edges to definitions that the statement names, for example `d-lp-family` ("T is a family of operators on L^p") in `t-t1` and `d-has-symbol` ("the hypotheses are HasSymbol") in `s-sharp-resolution`. I followed that precedent and dropped no such edge. They are listed under "Optional wording".
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- SOURCE_CONCLUSION holds the statement. Proof text goes to NOTE. I found no proof text in the 18 conclusions.
- Every symbol of the statement is introduced in the node (Phase 4, `s-haar-mother-kernel`).

## Roots, compared word by word with Lean

| Root | Frozen theorem | Result |
|---|---|---|
| c-torus-block-resolution | `torusBlock_resolution` | the three clauses agree, in the same order: `1 < p < ∞`; (ii) for all f, g ∈ L^p, with the conjugate on the second factor; (iii) `HasSum` in L^p |
| t-t3 | `torusMaximalSum_torusBlock_equiv_haar` | agrees: C after d, p and before Λ; the two summability clauses for every k and f; then ∀ A ∈ [0,∞] the four implications (Haar to 𝒯, 𝒯 to Haar, strong, then weak) with C·A |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| s-weak-norm | PASS | 819-821, 1004-1005 | (a)-(g) agree with Lean; both weak norms are opened in (a); (g) allows A = ∞, true |
| s-torus-cube | PASS | 721-732 | (a)-(d) agree; (c) has no measurability hypothesis on F in Lean either |
| s-cell-index | PASS | 721-728 | (a)-(c) agree; the NOTE on (𝐦+𝟏)^+ and on the negative half-line is right |
| s-schwartz-tiles | PASS | 743-802 | (a)-(c) agree, order ∃ ψ; ∃ η, B, c; ∀ ψ ∃ K |
| s-averaging | PASS | 979-1006 | agrees: C after p, M, K and before the spaces; one C for both bounds; the NOTE describes the Lean proof |
| s-step-symbols | PASS | 743-802, 908-911 | (a)-(d) agree; five edges, all used |
| s-line-operator | PASS | 734-741, 743-802 | (a), (b) agree; C before T, γ, b; the symbol form of T1 is used, and the NOTE says so |
| s-torus-multiplier | FAIL A | 726-728 | ν is used in (b) and not introduced |
| s-transfer-to-torus | PASS | 743-802, 875-880 | agrees: 1 ≤ p < ∞, one C for strong and weak, conclusion for trigonometric polynomials only |
| s-band-split | PASS | 743-802, 979-1006 | (a)-(c) agree; DEPS complete |
| s-transfer-to-line | FAIL B | 979-1006 | statement agrees; `d-torus-measure` missing |
| s-torus-le-line-cell | PASS | 734-741, 875-880 | agrees; the identity with τ_σ is right for both signs |
| s-line-le-torus-cell | FAIL A | 734-741, 979-1006 | statement agrees; ν and c not introduced |
| s-torus-series | FAIL A | 731-732 | statement agrees; c(𝐣) has two meanings in neighbouring edges |
| s-torus-maximal-from-line | FAIL A | 734-741, 875-880 | statement and DEPS right; the NOTE leaves out the shift by 𝟏 |
| s-line-maximal-from-torus | FAIL A | 734-741, 819-821, 979-1006 | statement and DEPS right; one sentence of the NOTE is false, one citation is incomplete |
| c-torus-block-resolution | PASS | 726-732 | root; agrees, see above |
| t-t3 | PASS | 734-741, 743-1006 | root; agrees, see above; seventeen direct edges, none missing; C is the sum of four products, as the NOTE says |

I also followed each proof from its direct prerequisites only. Every hypothesis is discharged: for instance ‖Λ‖ ≤ 1 passes to the cut-off arrays, the finite support that `s-transfer-to-line` asks for comes from `s-cell-index` (a), and dilation covariance of T in `t-t3` comes from `s-sharp-orthogonal-dilation`.

### The mechanical dependency check

Every hit of `depcheck.txt` on this slice now has an edge or one of these reasons:
- **`s-transfer-to-line` → `d-torus-measure`**: opened. Edge added below.
- **`s-transfer-to-line` → `d-torus-lp`, and all hits on `d-lp-space`**: the ambient spaces. The reviewed nodes `s-symbol-calculus` and `s-symbol-pairing` also turn functions into elements of L^p(ℝ^d) without an edge to `d-lp-space`.
- **hits on `d-torus-lp`, `d-torus-measure`, `d-has-symbol`, `d-lp-family`, `d-block-multiplier`, `d-haar-block`, `d-maximal-sum`, `d-weak-lp-norm`, `d-dilation-covariant` in the other nodes, and `d-torus-measure` in `s-weak-norm`**: carried in a type, or passed from one prerequisite to the next.
- **hits on `s-cell-index` and `s-step-symbols` in `s-torus-series`, `s-torus-maximal-from-line`, and on `s-step-symbols` in `s-line-maximal-from-torus`**: the symbol b(c(⌊ξ⌋)) goes from `s-line-operator` to the cell lemmas unopened.
- **hits on `s-torus-le-line-cell`** through `freqVec`, `cellVec`, `NormPair`, `normPair_strong`, `normPair_weak`, and on `s-line-le-torus-cell` through `normPairL_*`: abbreviations and the bookkeeping structure for the two norms. Their content has edges to `s-cell-index` and `s-weak-norm`.
- **edges to `s-weak-norm` reported as "not in Lean"** (`s-torus-maximal-from-line`, `s-line-maximal-from-torus`) are right: the lemmas are the fields `monoT`, `denseT`, `tendL` of that structure.
- **edges to `c-block-multiplier-resolution` and `s-block-multiplier-symbol` reported as "not in Lean" (`t-t3`)** are right: they are used through `exists_sharpBlockFamily`, which `leanref5.json` lists under `s-torus-series`.
- **edge `s-line-operator` → `s-block-multiplier-symbol`** is right: `t-t1` is stated for block multipliers, the node for symbols. Lean uses the symbol form `maximalSum_sharpBlock_equiv`.
- **`modulate`** (`s-symbol-operations`) in the two cell nodes: covered by `s-step-symbols` (b), (d).
- **hits on `e-reproduce`** through `blockSymbol`: the indicator function of D_𝐧, as in Phase 4.
- **`lineArray`** (`s-torus-maximal-from-line`) in `s-line-maximal-from-torus`: an abbreviation, written out in both nodes.
- **hits on `s-tensor-operator`, `d-dyadic-interval`, `d-weak-lp-norm` in `s-line-operator`**: from the definition of `haarL` and the statement of T1.

## Coverage

Every nonblank line of tex:717-802 and 956-1012 lies in an item, except line 1006, `\end{proof}`.

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov5-section-intro | PASS | 717-719; announcement only |
| cov5-torus | PASS | 721; R29 |
| cov5-pblocks | PASS | 721-725 |
| cov5-block-partition | PASS | 726; the cardinality is not used, true |
| cov5-torus-projection | PASS | 726-728; R30 |
| cov5-haar-one-variable | PASS | 728-730; R31 |
| cov5-haar-tensor | PASS | 730-731 |
| cov5-haar-projection | PASS | 728-731; the root states the formula, orthonormality stays outside, as in the reviewed item cov3-delta-h-projection-def |
| cov5-complete-families | PASS | 731-732; R32 |
| cov5-t3 | PASS | 734-741; R33 |
| cov5-t3-maximal-operators | PASS | 734-741; Section 5 does not define them again, true |
| cov5-t3-strong | PASS | 737-738 |
| cov5-t3-weak | PASS | 739 |
| cov5-modifications-intro | PASS | 743-745; REPLACED is right |
| cov5-periodic-kernels | PASS | 747-750 |
| cov5-k3-restriction | PASS | 750-753 |
| cov5-index-convention | PASS | 755-756 |
| cov5-periodic-maximal-functions | PASS | 757-758 |
| cov5-dilations | PASS | 760-765; REPLACED is right, one shift by 𝟏 and back on ℝ^d |
| cov5-fejer-kernel | PASS | 767-772 |
| cov5-wm-coefficients | PASS | 772-783 |
| cov5-vn | PASS | 783-787 |
| cov5-vn-coefficients | PASS | 787-791 |
| cov5-vn-estimates | PASS | 791-796 |
| cov5-periodic-subordination | PASS | 796-798 |
| cov5-periodic-littlewood-paley | PASS | 798-800; no external leaf, true |
| cov5-p1-t2-unchanged | PASS | 800-802 |
| cov5-remark-sharpconst | PASS | 956-962; source-findings 11 is the right item |
| cov5-remark-dimd | PASS | 964-977; R34 |
| cov5-t3-forward | PASS | 979-980; the chain is the one in Lean |
| cov5-needt | PASS | 980-984 |
| cov5-bda-bdb | PASS | 985-994; `t-t3` uses no shift lemma, true |
| cov5-t3-reverse | PASS | 994-1004; no finiteness of X is used, true |
| cov5-t3-weak-proof | PASS | 1004-1005 |
| cov5-final-remark | PASS | 1008-1012 |

## Optional wording, not failures

These are **not** in the corrected copies:
- Edges to definitions that the statement names and the proof does not open: `d-lp-family`, `d-has-symbol`, `d-haar-block` in `s-line-operator`; `d-has-symbol` in the two cell nodes; `d-has-symbol`, `d-lp-family`, `d-torus-block` in `s-torus-maximal-from-line`; `d-has-symbol`, `d-lp-family` in `s-line-maximal-from-torus`; `d-torus-block` in `s-torus-series`; `d-torus-measure` in `s-transfer-to-torus`. The literal rule would drop them, and then the same edges of the reviewed Phase 4 nodes as well. This is a decision for the whole graph.
- `cov5-t3-forward` and `cov5-t3-reverse` name "a dilation by 2". The DISPOSITION could list its node, `s-dilation-shift`.
- `cov5-vn-estimates` says "K1)-K4) with δ = 1"; the source has K3) for n ≥ 1 only, as `cov5-periodic-kernels` says.
- `leanref5.json`, `s-torus-series`: the note could say that `exists_sharpBlockFamily`, `exists_norm_trig_le`, `exists_norm_finset_sum_torusBlock_le` and `summable_of_dense_of_finset_bound` are steps of the proof, not parts of the statement.
- `s-torus-cube` could also state that π is continuous (`continuous_torusMk`), which `s-transfer-to-torus` uses.

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite, or is added when marked **ADD**. Fields not shown stay. No edge is dropped.

### s-torus-multiplier
Severity A. (b) uses ν(𝐣) twice, and the node does not say what ν is.
```text
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p), in (d) also p < ∞; s a finite subset of ℤ^d; a, c : ℤ^d → ℂ; f, g ∈ L^p(𝕋^d); e_𝐣 ∈ L^p(𝕋^d) the class of e^{2πi 𝐣·𝐱} (torusChar); ν the block index of s-cell-index, taken coordinatewise
```

### s-transfer-to-line
Severity B. The proof applies the hypothesis to the function u(·,y) on 𝕋^d, as the private definition `bandLp`. For this it opens torusMeasure: a bounded function is in L^p(𝕋^d) because the measure is finite (`memLp_bandSplit`), and the Fourier coefficient is rewritten as an integral over it (`mFourierCoeff_bandLp`). `s-transfer-to-torus`, which uses the measure less, has the edge.

**ADD** the edge to `d-torus-measure`, with the new DEPS line.
```text
DEPS: s-band-split, s-averaging, s-schwartz-tiles, s-torus-cube, s-torus-multiplier, s-step-symbols, s-weak-norm, s-symbol-calculus, d-has-symbol, d-torus-measure
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | for fixed y the bounded function u(·,y) is an element of L^p(𝕋^d) because the measure is finite, and its Fourier coefficients are integrals over 𝕋^d
```

### s-line-le-torus-cell
Severity A. The hypotheses use ν and c, and the node does not introduce them. `s-torus-le-line-cell` does.
```text
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; s ⊂ ℤ^d finite; ν, c the indices of s-cell-index; b_k : ℕ^d → ℂ with b_k(ν(𝐣)) = 0 for 𝐣 ∉ s, k ∈ ℕ; R_k bounded operators on L^p(ℝ^d) with symbol stepSymbol (𝐣 ↦ b_k(c(𝐣))); A ∈ [0,∞]; 𝒩 the strong or the weak norm, as in s-transfer-to-line
```

### s-torus-series
Severity A. The edge to `s-line-operator` writes c(𝐣) for the cell index. The next edge writes c(𝐣) for the coefficients of a polynomial, so the sum there reads as a wrong formula.
```text
EDGE: s-torus-le-line-cell | Fourier_Haar_Multiplers.tex#S5@L731-L732 | transfers this bound (one operator, strong norm) to ∑ λ(ν(𝐣)) c'(𝐣) e_𝐣 for every trigonometric polynomial ∑ c'(𝐣) e_𝐣
```

### s-torus-maximal-from-line
Severity A. "The other ingredients of the forward inequality are T1 and s-torus-haar-norms" leaves out one. T1 gives the bound for Λ~(𝐧) = Λ(𝐧^+), this node needs it for Λ'(𝐧) = Λ~(𝐧+𝟏), and `t-t3` passes from one to the other with `s-dilation-shift`.
```text
NOTE: REPLACEMENT: half of what (fwdper) gives in the paper (tex:875-880); the other ingredients of the forward inequality are s-torus-haar-norms, T1 and the shift of the array by 𝟏 on ℝ^d (s-dilation-shift), combined in t-t3. There is no additive constant.
```

### s-line-maximal-from-torus
Severity A. "The truncation is the only place of Phase 5 where finite arrays occur" is false. `s-line-le-torus-cell` and `s-transfer-to-line` assume finite support, and the proof of `s-torus-series` cuts λ off to a finite set. Entry 5 of `docs/SOURCE-FINDINGS.md` covers tex:819-821 itself, not only tex:518-519. The first sentence leaves out the shift by 𝟏, as in the node before.
```text
NOTE: REPLACEMENT: with the shift of the array by -𝟏 on ℝ^d (s-dilation-shift), T1 and s-torus-haar-norms this replaces (needT), (bda), (bdb) and the bootstrap (tex:979-1006). The arrays are cut off because s-line-le-torus-cell needs finite support; the other direction, s-torus-maximal-from-line, does not cut them off. The uniform bound for cut-off arrays, which the reduction "by Fatou's lemma" of tex:819-821 needs and does not mention (source-findings 5), is proved here from s-torus-series. Finiteness of the norms (tex:819-821) is not needed, A = ∞ is allowed.
```

## Coverage replacements

None.

## Corrected entries of leanref5.json

None. In all 18 entries `decl` and `also` together state the node, and every name exists in the Lean sources. Where a declaration is in another file than the entry says, the note gives the file, except for three helpers of `c-torus-block-resolution` (`torusBlock_torusBlock` and `integral_torusBlock_mul_conj` are in `TorusFourier.lean`, `exists_summable_torusBlock` is in `TorusSeries.lean`).
```json
{}
```

## Judgement on the source

I found no new error in tex:713-802 or 956-1012. The findings that this slice cites (5, 11, 12) are the right entries of `docs/SOURCE-FINDINGS.md`.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- `depcheck.txt` and `uses.tsv` were taken as given. I did not recompute them.
- The records of part B, and the header of both files, except where a node of this slice uses them.
- The blueprint and the references of the paper (Zygmund) were not consulted.
