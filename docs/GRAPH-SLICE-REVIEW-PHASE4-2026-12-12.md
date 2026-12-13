FAIL

**Overall verdict: FAIL, repairable — 18 of 32 nodes and 35 of 38 coverage items pass; 14 nodes and 3 items need the replacements below.** No node statement is false, and no dependency is circular or superfluous. The roots `e-sharplp` and `t-t1` state exactly what the frozen theorems state; `c-haar-block-expansion` claims one clause more, and `c-block-multiplier-resolution` has an unreadable quantifier field. The other defects are six missing direct edges, proof text inside conclusions, and edges or notes that name the wrong fact.

# Slice topology review, Phase 4

- Reviewer: reviewer-slice-phase4-2026-12-12. Not the writer and not the extractor (`writer-phase4-2026-12-12`).
- Scope: the 32 nodes (28 new, 4 older ones with a new NOTE) and 38 coverage items (26 new, 12 revised) with that extractor, and the header of `DEPGRAPH.md`. The 87 other nodes were context only.
- Source re-read: tex:150-240, 285-292, 470-563, 571-600, 655-732.
- Lean read: the frozen files of Phase 4 and those they import; the four providers `Internal/{HaarBlockExpansion, BlockMultiplierExistence, SharpLittlewoodPaley, MaximalEquivalence}`; and, with their proofs, `FourierSymbol`, `SymbolPairing`, `SymbolOperations`, `SmoothMultiplierKernel`, `OrthantProjection`, `SharpBlocks`, `SharpTransference`, `BlockMultiplier` and `MarcinkiewiczZygmund`. I ran no build.
- Four of these modules (`MarcinkiewiczZygmund`, `SmoothMultiplierKernel`, `OrthantProjection`, `SharpTransference`) were saved again at 16:23 during the review, by someone else. I read all their theorem statements again after that, and the proof steps behind the replacements below; both agree with this report. `depcheck.txt` and `uses.tsv` are older than that change.
- Reviewed bytes (sha256): `DEPGRAPH.md` `00b2b0e8f8e2aaee…`, `DEPGRAPH_COVERAGE.md` `00ef90f722b5c98c…`, `leanref4.json` `04f872be18b34ae5…`. The two graph files were equal to the live ones during the review.
- Linter on the snapshot: exit 0 (119 nodes, 462 edges, 141 items). This includes the binding of every frozen node to `docs/frozen-anchors.json`.
- Linter on a scratch copy with every block below applied by script: exit 0 for `--write-dashboard` and for `--require-complete-coverage --require-all-reachable --check` (119 nodes, 468 edges, 141 items, no cycle, every node reachable).
- Corrected copies, in `<scratch>/workers/GREV4/`: `DEPGRAPH.corrected.md` `92b95054b81a2e84…`, `DEPGRAPH_COVERAGE.corrected.md` `0af5c7d6dff0261a…`, `leanref4.corrected.json` `ae4b90d461d3ee68…`. They contain the blocks below, the new edge count in the dashboard, and nothing else.
- The replacements are my text, so someone else must check them. I marked nothing REVIEWED.

Severity: **A** = a field, locator, statement or edge reason is wrong or incomplete. **B** = a direct edge is missing.

Rules used (those of Phases 2 and 3):
- A definition gets a direct edge when the proof of the node opens it. A definition that is only carried in a type, or produced by one prerequisite and consumed by another, gets none.
- A theorem-level use gets an edge, also when the prerequisite is reachable another way.
- An edge locator cites the place where the target uses the prerequisite.
- SOURCE_CONCLUSION holds the statement. Proof text goes to NOTE. A text search found no proof text there in the reviewed nodes of Phases 1-3.

## Roots, compared word by word with Lean

| Root | Frozen theorem | Result |
|---|---|---|
| c-haar-block-expansion | `haarBlock_ae_eq_tsum_haarFunction` | the formula agrees: `1 < p < ∞`, every 𝐧 and f ∈ L^p, index 𝐧 - 𝟏, pointwise `∑'`, a.e. equality. **One clause too many**: "at every x at most one term of the sum is not 0" is in the docstring, not in the theorem |
| c-block-multiplier-resolution | `exists_unique_blockMultiplier` | clauses (i)-(v) agree, with one T for all of them and (iv) for f, g ∈ L^p ∩ L^2. The quantifier field is not readable |
| e-sharplp | `blockMultiplier_squareFunction_equiv` | agrees: C after d, p and before T; both inequalities with the same C; one p (R26) |
| t-t1 | `maximalSum_blockMultiplier_equiv_haar` | agrees: C after d, p and before T, Λ; the two summability clauses; then ∀ A ∈ [0,∞] the four implications with C·A; weak type through `weakLpNorm` (R19, R25) |

## Nodes

| Node | Verdict | Spans re-read | Reason |
|---|---|---|---|
| d-tensor-haar-difference | PASS | 477-479 | only NOTE changed since the reviewed version; the new sentence (agreement is `c-haar-block-expansion`, R27) is true |
| d-haar-block | PASS | 201-202, 477-479 | only NOTE changed; true |
| c-haar-resolution | PASS | 211-214 | only NOTE changed; the two Phase 4 roots it names are right |
| s-haar-block-ops | PASS | 477-480, 542 | only NOTE changed; `c-haar-block-expansion` does use this node |
| d-dyadic-rectangle | PASS | 207-210 | agrees with Lean: strict below, closed above |
| d-fourier-transform | PASS | 204-206, 728 | agrees with Lean; R23 and the remark on the factor 2π are right |
| d-block-multiplier | PASS | 203-210 | agrees with Lean; formula required on L^1 ∩ L^p (R24) |
| d-haar-mother | PASS | 182-191 | agrees with Lean |
| d-haar-function | PASS | 193-200 | agrees with Lean; real powers 2^{n_j/2} |
| d-has-symbol | PASS | 686, 692 | the three clauses of the structure; marked as a device, not a source notion |
| s-symbol-calculus | FAIL A | 686, 691-696 | p < ∞ attached to the wrong item; five declarations missing in leanref |
| s-symbol-pairing | PASS | 204-206, 704-705 | (a)-(e) agree with Lean, each with its own hypotheses; both edges right |
| s-symbol-operations | FAIL A | 509-511, 707-709 | one edge names facts that are not used; origin of (a), (d) not said |
| s-multiplier-kernel | FAIL A | 678-689 | proof text in the conclusion |
| s-kernel-symbol | FAIL B | 686-689 | `s-haar-kernel-1d`, `s-symbol-calculus` missing |
| s-subordinate-from-symbols | PASS | 498-508, 691-705 | all hypotheses (h1)-(h4) and the band relation stated; eight direct edges, none missing |
| s-sum-of-subordinate | PASS | 571-579, 707-708 | agrees with Lean; T2 first part with Λ = 1 and A = 1; DEPS complete |
| s-orthant-projection | FAIL B | 702-704 | `s-kernel-band-ops`, `s-lp-square-calculus` missing |
| s-marcinkiewicz-zygmund | PASS | 702-704 | agrees with Lean: constant is the operator norm, 1 ≤ p < ∞ |
| e-reproduce | FAIL A | 691-696 | (b) states half of the identity; STATEMENT_SOURCE; Lean status of (b) |
| s-sharp-block-exists | FAIL A+B | 691-704 | proof text in the conclusion; garbled NOTE; `s-kernel-band-ops` missing |
| s-sharp-subordinate | FAIL A+B | 498-508, 691-705 | quantifiers cut off; K named; `d-square-function` missing; evenness not recorded |
| s-sharp-orthogonal-dilation | PASS | 509-514, 707-709 | agrees with Lean; DEPS complete |
| s-sharp-resolution | PASS | 707-708 | agrees with Lean; DEPS complete; SOURCE_GAP tag is fair, see the last section |
| s-sharp-lp-equiv | FAIL A | 699-705 | proof text in the conclusion; NOTE names the wrong family |
| s-block-multiplier-symbol | FAIL A | 203-210 | proof text in the conclusion; evenness not recorded |
| s-block-multiplier-selfadjoint | FAIL A | 211-213 | proof text in the conclusion; edge cites an item that does not apply |
| s-haar-mother-kernel | FAIL A | 182-202, 285-290 | variables of the last clause not introduced |
| c-haar-block-expansion | FAIL A | 182-202 | root; one clause is not in the frozen theorem |
| c-block-multiplier-resolution | FAIL A | 203-214 | root; quantifier field written with dots |
| e-sharplp | PASS | 699-704 | root; agrees, see above |
| t-t1 | PASS | 215-232, 677-711 | root; agrees, see above; thirteen direct edges, none missing |

### The mechanical dependency check

Every theorem-level use in `depcheck.txt` without an edge now has an edge or one of these reasons:
- **`s-sharp-block-exists` → `s-kernel-symbol`**: the use is the local step `hrep`, which is `e-reproduce` (b). The edge to `e-reproduce` covers it.
- **`s-sharp-subordinate` → `s-block-multiplier-symbol`**: a false hit. `SharpTransference` has its own private `blockSymbol_neg` and does not import `BlockMultiplier`.
- **`s-block-multiplier-selfadjoint` → `s-block-multiplier-symbol`**: only `integrable_blockSymbol` and `blockSymbol_eq_indicator` are used, elementary facts on D_𝐧. The edge to `d-dyadic-rectangle` covers them.
- **hits on `s-tensor-operator`** through `tensorLinear`: they come from the definition of `kernelL` and `bandL`, not from the proofs.
- **hits on `e-reproduce`, and the hits of `e-reproduce` on later nodes**: through `blockSymbol` this is the indicator function of D_𝐧, covered by `d-dyadic-rectangle`. The rest is an artifact of `leanref4.json`, which lists the later theorems `exists_sharpBlock` and `exists_isSubordinate_sharpBlock` under `e-reproduce`; the corrected entry removes it.
- **edges to `d-dyadic-rectangle` reported as "not in Lean"** are right: Lean writes the set out.
- **`t-t1`** → `d-is-subordinate`, `d-kernel-conditions`, `d-dilation-covariant`, `d-has-symbol`, and the similar hits on `s-orthant-projection`, `s-sharp-resolution`, `s-sum-of-subordinate`, `c-block-multiplier-resolution`, `e-sharplp`: the definitions pass from one prerequisite to another and are never opened.
- **`s-haar-mother-kernel` → `s-haar-kernel-1d`** is an edge that the check does not see. It is right: that node introduces haarKernel, which is expanded here.
- **`c-haar-block-expansion`** → `d-haar-mother`, `d-dyadic-interval`: opened in `s-haar-mother-kernel`, not here.

## Header

PASS: title, ROOTS (twelve), CONVENTIONS R14 and R23-R28, EXTERNAL_POLICY and the Phase 4 paragraph. The counts (nine frozen anchors, nineteen intermediate nodes, four older nodes, twelve older items) are right, and the four older nodes differ from their reviewed version in NOTE and the bookkeeping fields only.

## Coverage

Every nonblank line of tex:182-232 and tex:668-711 lies in an item (checked by script). Each item has one disposition. Lines lie in two items where a parent item has children (`cov3-t1-statement`, `cov4-t1-proof`), where one sentence speaks of both families (tex:211-213), and where two sentences share a line, as in Phase 3.

| Item | Verdict | Lines re-read and reason |
|---|---|---|
| cov-haar-block-projection-remark-h-n | PASS | 289-290; the three nodes give the three parts named |
| cov3-haar-system-tensor-display | PASS | 196-200 |
| cov3-delta-h-projection-def | PASS | 201-202; R14 and R27 named |
| cov3-sharpblock-and-dn | FAIL A | 203-210; R23 attached to D_𝐧 |
| cov3-sharp-blocks-resolution | PASS | 211-212 |
| cov3-sharp-lp-inequalities-claim | PASS | 212-213; asserted there, proved here: REPLACED is right |
| cov3-lesssim-convention | PASS | 215-217; source-findings 6 is the right item |
| cov3-norm-equivalence-remark | PASS | 217-220 |
| cov3-t1-statement | PASS | 221-232 |
| cov3-t1-fourier-maximal-operator | PASS | 224-226 |
| cov3-t1-weak-lp-norms | FAIL A | 228-231; names two items that do not exist |
| cov3-sharp-family-dilation-covariant | PASS | 513-514 |
| cov4-haar-mother | PASS | 182-191 |
| cov4-haar-orthonormal | PASS | 192; not used, true |
| cov4-haar-1d-system | PASS | 193-195 |
| cov4-t1-strong-display | PASS | 229 |
| cov4-t1-weak-display | PASS | 230 |
| cov4-s4-intro | PASS | 670-675; motivation only, true |
| cov4-t1-proof | PASS | 677-711; parent of the items below |
| cov4-phi-even | PASS | 678; evenness is not used, true |
| cov4-phi-conditions | PASS | 679-681 |
| cov4-psi-phi-kernel | PASS | 682-685 |
| cov4-u-symbol | PASS | 686 |
| cov4-k1-k4-delta1 | FAIL A | 686-689; "real" is not needed for the symmetry |
| cov4-psi-one-on-dn | PASS | 691-692 |
| cov4-hat-support | PASS | 692-693; REPLACED is right |
| cov4-reproduce | PASS | 694-696 |
| cov4-s1-nu0 | PASS | 697 |
| cov4-s2-reduction | PASS | 697-698 |
| cov4-sharplp-display | PASS | 699-701 |
| cov4-cite-zyg | PASS | 702-703; no external leaf, true |
| cov4-cite-ste1 | PASS | 703; no external leaf, true |
| cov4-iteration | PASS | 703-704; REPLACED is right |
| cov4-adjoints | PASS | 704-705; REPLACED is right |
| cov4-orthogonal-projections | PASS | 707 |
| cov4-partition-resolution | PASS | 707-708 |
| cov4-dilation-covariance | PASS | 708-709 |
| cov4-t1-conclusion | PASS | 710 |

Optional wording, not failures. These are **not** in the corrected copies:
- `t-t1`, NOTE: "The constants of the two parts of T2 are independent (source-findings 5, 6)". Neither item says this; it is the order of quantifiers in the two T2 nodes. Item 6 says that the constants depend on the one of (S2). The reviewed note of `t-t2-forward` has the same citation.
- R28 in CONVENTIONS could say that ⟨f, g⟩ is the integral of f times the conjugate of g.
- `c-haar-block-expansion`, edge to `s-haar-mother-kernel`: the vanishing clause is used as well, to reduce the sum to one term.
- `cov4-partition-resolution` calls the SOURCE_GAP of `s-sharp-resolution` a "source finding"; there is no such entry, and I recommend none (last section).
- tex:233-234, the remark on λ_k = 1_{S_k} after Theorem T1, lies outside the declared range and has no item.

## Replacements

How to apply a block: a field line replaces the field of the same name. An EDGE line replaces the edge to the same prerequisite, or is added when marked **ADD**. Fields not shown stay. No edge is dropped.

### s-symbol-calculus
Severity A. `p < ∞` is needed for the uniqueness (f), `HasSymbol.ext`, not for (e), `HasSymbol.congr`. The facts on planeWave and invFourier at the end of the conclusion are right, but five of the declarations are missing in `leanref4.json` (below).
```text
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p) (p < ∞ for (f)); T, S : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d); symbols m, m' : ℝ^d → ℂ; a finite index set s; f a Schwartz function on ℝ^d
```

### s-symbol-operations
Severity A. The edge to `s-symbol-calculus` names composition and sums of symbols. Neither is used in SymbolOperations. What is used is Fourier inversion for Schwartz functions, in (c), and that planeWave is continuous of modulus one, in (a) and (b). The NOTE does not say that (a) and (d) are not at the cited place of the source.
```text
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L707-L709 | (c): Fourier inversion for Schwartz functions, on which the two operators are compared before density extends the identity to L^p; (a), (b): planeWave is continuous and has modulus one
NOTE: SOURCE_GAP: "the sets D_𝐧 partition ℝ^d up to a null set, so that ∑ 𝒯_𝐧 = I" and "σ_𝐡 dilates the Fourier transform by 2^𝐡" (tex:707-709) are used on L^p without proof; the symbol of an L^p-convergent series needs the uniform bound on the partial sums, which is the content of (b). Items (a) and (d) have no counterpart in the source: (a) serves the translated orthants of s-sharp-block-exists, (d) the sum of the symbols in s-orthant-projection.
```

### s-multiplier-kernel
Severity A. The parenthesis in (d) is the proof of (d); Lean has the formula K_n(x,y) = 2^n Φ(2^n(x-y)) only as a private lemma (`multiplierKernel_eq`). It belongs in NOTE. The statement (a)-(d) is otherwise exact.
```text
SOURCE_CONCLUSION: (a) there is a smooth, compactly supported θ : ℝ → ℝ with θ 0 = 0, θ ≥ 0, ∑_{n∈ℤ} θ(2^{-n}ξ) = 1 for ξ > 0 and = 0 for ξ ≤ 0 (unconditional), and θ(2^{-n}ξ) · ∑_{i∈{-1,0,1}} θ(2^{-(n+i)}ξ) = θ(2^{-n}ξ) for all n, ξ; (b) there is a smooth, compactly supported φ : ℝ → ℂ with φ 0 = 0 and φ ξ = 1 whenever 1 ≤ ‖ξ‖ ≤ 2; (c) ∫ K_n(x,y) e^{2πi y ξ} dy = χ(2^{-n}ξ) e^{2πi x ξ} for all n, x, ξ; (d) if χ 0 = 0 there is μ > 0 with IsAdaptedKernelFamily μ 1 K, that is K1)-K4) with δ = 1
NOTE: REPLACEMENT: the paper fixes one even φ with 0 ≤ φ ≤ 1 and supp φ in {1/2 < ‖ξ‖ < 4} (tex:678-681); only the properties in (b) are used, and the second bump θ of (a), with exact telescoping sum, is what replaces the Hilbert transform in s-orthant-projection. The proof of (d) writes K_n(x,y) = 2^n Φ(2^n(x-y)) with Φ the inverse Fourier transform of χ, a Schwartz function (tex:682-685): K1), K2) come from the decay of order 2 of Φ and Φ', K3) from ∫ Φ_n = χ(0) = 0, K4) from the same bounds for the transposed kernel, so evenness of φ is not needed.
```

### s-kernel-symbol
Severity B. The Fubini step needs y ↦ ∏_j K_{n_j}(x_j,y_j) integrable for every x and the plane wave bounded and jointly measurable. The first is the Schur class of K_n, `s-haar-kernel-1d` (iv) (`IsAdaptedKernelFamily.isSchurKernel`). The second is in `s-symbol-calculus` (`norm_planeWave`, `continuous_planeWave`).

**ADD** the edges to `s-haar-kernel-1d` and `s-symbol-calculus`, with the new DEPS line.
```text
DEPS: d-has-symbol, s-multiplier-kernel, s-kernel-band-ops, s-tensor-operator, d-tensor-kernel-operator, s-haar-kernel-1d, s-symbol-calculus
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S4@L686-L686 | (iv): every K_n is of Schur class, so y ↦ ∏_j K_{n_j}(x_j,y_j) is integrable for every x, which Fubini needs
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L686-L686 | planeWave has modulus one and is jointly continuous, so the double integral in Fubini converges absolutely
```

### s-orthant-projection
Severity B. `s-kernel-square-function` bounds the square function of `tensorKernelOperator K 𝐧 f`. The subordination needs it for the operators `kernelL` on L^p and L^{p'}. Two facts make this step (private lemma `eLpNorm_squareFunction_kernelL_le`): the a.e. identification `s-kernel-band-ops` (a) and the monotonicity `s-lp-square-calculus` (b).

**ADD** the edges to `s-kernel-band-ops` and `s-lp-square-calculus`, with the new DEPS line.
```text
DEPS: s-multiplier-kernel, s-kernel-symbol, s-kernel-square-function, s-subordinate-from-symbols, s-sum-of-subordinate, s-symbol-operations, d-has-symbol, s-kernel-band-ops, s-lp-square-calculus
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (a): kernelL agrees a.e. with tensorKernelOperator, for which s-kernel-square-function is stated
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (b): families that agree a.e. have square functions of the same norm, so the bound passes to kernelL on L^p and on L^{p'}
```

### e-reproduce
Severity A. (reproduce) is the double identity 𝒯_𝐧 = 𝒰_𝐧𝒯_𝐧 = 𝒯_𝐧𝒰_𝐧. The conclusion states one half and only alludes to the other. Item (a) is tex:691-692, which STATEMENT_SOURCE leaves out. The NOTE must say that (b) is no Lean declaration. Both halves are true and follow from the five prerequisites (composition and uniqueness), so DEPS stay.
```text
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L696
SOURCE_CONCLUSION: (a) 1_{D_𝐧}(ξ) · ∏_j φ(2^{-n_j}ξ_j) = 1_{D_𝐧}(ξ) for every ξ ∈ ℝ^d (blockSymbol 𝐧 is the indicator function of dyadicRectangle 𝐧); (b) T_𝐧 (𝒰_𝐧 f) = T_𝐧 f and 𝒰_𝐧 (T_𝐧 f) = T_𝐧 f, with 𝒰_𝐧 = kernelL p (multiplierKernel φ) 𝐧
NOTE: REPLACEMENT: the paper argues with supports of Fourier transforms ("since the Fourier transform of 𝒯_𝐧 f is supported in D_𝐧", tex:692-693); the formal argument multiplies symbols. In Lean only (a) is a declaration, the private lemma blockSymbol_mul_prod of SharpBlocks.lean (the same computation is repeated inline in exists_isSubordinate_sharpBlock). (b) is not a declaration: T_𝐧 𝒰_𝐧 = T_𝐧 is the local step hrep of exists_sharpBlock, for the family built there; for an arbitrary family both halves are the fields band_right and band_left of IsSubordinate with ν = 0, which s-sharp-subordinate obtains from (a) through s-subordinate-from-symbols.
```

### s-sharp-block-exists
Severity A+B. The last sentence of the conclusion is the proof; it belongs in NOTE. The first sentence of the NOTE is garbled: it says the node replaces (S2). The bound of `s-kernel-square-function` is for `tensorKernelOperator` and is applied to `kernelL`, so `s-kernel-band-ops` (a) is missing.

**ADD** the edge to `s-kernel-band-ops`, with the new DEPS line.
```text
SOURCE_CONCLUSION: ∃ T : LpFamily d p with HasSymbol (T 𝐧) (blockSymbol 𝐧) for every 𝐧 ∈ ℤ^d, and ∃ C ∈ ℝ≥0 such that for every f ∈ L^p, eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p ≤ C · eLpNorm f p
DEPS: d-dyadic-rectangle, d-has-symbol, d-lp-family, d-square-function, s-symbol-calculus, s-symbol-operations, s-orthant-projection, s-marcinkiewicz-zygmund, e-reproduce, s-kernel-square-function, s-lp-square-calculus, s-multiplier-kernel, s-kernel-band-ops
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (a): 𝒰_𝐧 f = kernelL p (multiplierKernel φ) 𝐧 f agrees a.e. with tensorKernelOperator, for which s-kernel-square-function is stated
NOTE: REPLACEMENT: for the upper inequality of (sharpLP), which is (S2), the paper cites the one-variable theorem and iterates in d variables (tex:702-704); neither is used here. Proof: 1_{D_𝐧} = ∑_s ± 1_O(ξ - a(s,𝐧)) almost everywhere (4^d terms, O the orthant), T_𝐧 = ∑_s ± M_a P M_{-a} with P the orthant projection, T_𝐧 = T_𝐧 𝒰_𝐧, and the Marcinkiewicz-Zygmund extension of P. The paper also asserts the exact reproducing identities and the symbol of 𝒯_𝐧 without proving that an operator with this symbol exists on L^p.
```

### s-sharp-subordinate
Severity A+B. The quantifier field ends in a comma. The conclusion adds "here K = multiplierKernel φ", which the Lean statement does not say. The square function is opened: T_𝐧 f = T'_𝐧 g a.e. for all 𝐧 gives equal square functions (private lemma `square_ae_eq`), and no edge records it. The edge to `d-dyadic-rectangle` omits D_𝐧 = -D_𝐧, the evenness that both `s-subordinate-from-symbols` and `s-symbol-pairing` (c) require.

**ADD** the edge to `d-square-function`, with the new DEPS line.
```text
SOURCE_QUANTIFIERS: ∀ d, p, p' ∃ K, μ, B ∀ T : LpFamily d p ∀ T' : LpFamily d p'
SOURCE_CONCLUSION: ∃ K : ℤ → ℝ → ℝ → ℂ, μ > 0, B ∈ ℝ≥0 with IsAdaptedKernelFamily μ 1 K (K1)-K4) with δ = 1) such that for all T : LpFamily d p and T' : LpFamily d p' with HasSymbol (T 𝐧) 1_{D_𝐧} and HasSymbol (T' 𝐧) 1_{D_𝐧} for every 𝐧, IsSubordinate K 0 B T T'
DEPS: e-reproduce, s-sharp-block-exists, s-subordinate-from-symbols, s-symbol-calculus, s-symbol-pairing, s-multiplier-kernel, d-is-subordinate, d-kernel-conditions, d-dyadic-rectangle, d-has-symbol, d-square-function
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the band relation holds on D_𝐧; D_𝐧 = -D_𝐧, so 1_{D_𝐧} is even, as s-subordinate-from-symbols and the consistency (c) of s-symbol-pairing require
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L704-L705 | opened for (S2) at the other exponent: if T_𝐧 f = T'_𝐧 g a.e. for every 𝐧 then the two square functions agree a.e.
NOTE: The paper states: (S1) with ν = 0 by (reproduce), (S2) is (sharpLP), and "since each 𝒯_𝐧 is self-adjoint, (S2) holds for the adjoints as well" (tex:697-705); the adjoint family T' is a family on L^{p'} with the same symbol (rulings R15, R16). In the proof K = multiplierKernel φ with φ of s-multiplier-kernel (b); the statement only asserts that K exists.
```

### s-sharp-lp-equiv
Severity A. The second half of the conclusion is the proof. The NOTE says that the upper bound is (S2) for the smooth family; it is (S2) for the sharp family. tex:704-705 is about the adjoints and not part of the statement; the root `e-sharplp` cites 699-704.
```text
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L699-L704
SOURCE_CONCLUSION: eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p ≤ C · eLpNorm f p and eLpNorm f p ≤ C · eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p
NOTE: REPLACEMENT: this is (sharpLP) in symbol form. The paper cites the classical theorem and iterates in d variables (tex:702-704). Here the upper inequality is (S2) for the sharp blocks, the field square_le of s-sharp-subordinate, which rests on s-sharp-block-exists. The lower one is duality: ∫ f g = ∑_𝐧 ∫ (T_𝐧 f)(T'_𝐧 g) with T' on L^{p'}, Cauchy-Schwarz and Hölder with the upper bound at p', then the converse of Hölder. The proof of T1 uses only the upper bound, in s-sharp-subordinate.
```

### s-block-multiplier-symbol
Severity A. The second half of the conclusion is the proof. The edge to `d-dyadic-rectangle` omits the evenness of 1_{D_𝐧}, the premise of `s-symbol-pairing` (d).
```text
SOURCE_CONCLUSION: IsBlockMultiplier 𝐧 T ↔ HasSymbol T (blockSymbol 𝐧), where blockSymbol 𝐧 is the indicator function of D_𝐧
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S1@L207-L210 | blockSymbol 𝐧 is the indicator function of D_𝐧, which is measurable, bounded and symmetric, so 1_{D_𝐧} is integrable and even, the premises of s-symbol-pairing (d)
NOTE: The paper writes (sharpblock) as a formula for the Fourier transform of 𝒯_𝐧 f without saying on which space it holds (ruling R24); this node ties the formula to the symbol notion. The proof uses fourierTransform f ξ = invFourier f (-ξ), the identity ∫_{D_𝐧} e^{2πi x·ξ} f^(ξ) dξ = invFourier (ξ ↦ 1_{D_𝐧}(ξ) invFourier f (-ξ)) x, and the families of s-sharp-block-exists on both exponents.
```

### s-block-multiplier-selfadjoint
Severity A. The second half of the conclusion is the proof. The edge to `s-symbol-pairing` cites the consistency (c) for L^p and L^2, but (c) holds for conjugate exponents only. The proof (`HasSymbol.ae_eq_of_ae_eq`) compares T and R through the pairing (b) at (p,p') and at (2,2), tested on Schwartz functions, on which operators with the same symbol agree by Fourier inversion.
```text
SOURCE_CONCLUSION: ∫ (T f)(x) conj(g(x)) dx = ∫ f(x) conj((T g)(x)) dx
EDGE: s-symbol-pairing | Fourier_Haar_Multiplers.tex#S1@L211-L213 | pairing (b) at the exponents (p,p') and (2,2); (d) for the integrable symbol 1_{D_𝐧}, which gives the commutation with complex conjugation on integrable functions
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S1@L211-L213 | Fourier inversion for Schwartz functions, so operators with the same symbol on different L^r agree on them, and the elementary facts on planeWave and invFourier used for the conjugation
NOTE: SOURCE_GAP: tex:211-213 says that {𝒯_𝐧} are mutually orthogonal projections summing to the identity; self-adjointness is part of "orthogonal projection" and is not argued (ruling R28 makes it a conclusion). The proof shows that T agrees a.e. with R on L^p ∩ L^2 (pairing against Schwartz functions) and that an operator with a real even integrable symbol commutes with complex conjugation; then (b) on L^2 gives the claim.
```

### s-haar-mother-kernel
Severity A. v and k in the last clause are not introduced and not quantified.
```text
SOURCE_HYPOTHESES: n ∈ ℤ; x, y ∈ ℝ; haarKernel n x y = 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y); h = haarMother; in the last clause v ∈ ℝ and k ∈ ℤ
SOURCE_QUANTIFIERS: ∀ n, x, y; ∀ v, k with k ≠ ⌊v⌋
SOURCE_CONCLUSION: haarKernel n x y = (2^{(n-1)/2} h(2^{n-1} x - ⌊2^{n-1} x⌋)) · (2^{(n-1)/2} h(2^{n-1} y - ⌊2^{n-1} x⌋)), real numbers viewed in ℂ; and h(v - k) = 0 for every real v and every integer k ≠ ⌊v⌋, so at each x all but one of the values h_{n-1,k}(x), k ∈ ℤ, vanish
```

### c-haar-block-expansion
Severity A. Root. "At every x at most one term of the sum is not 0" is not in the frozen theorem, only in its docstring. The rest agrees word by word.
```text
SOURCE_CONCLUSION: haarBlock 𝐧 f =ᵐ (x ↦ ∑' over 𝐤 ∈ ℤ^d of (∫ haarFunction (𝐧 - 𝟏) 𝐤 y · f(y) dy) · haarFunction (𝐧 - 𝟏) 𝐤 x), the Bochner integral over ℝ^d of the product of the real function haarFunction (𝐧 - 𝟏) 𝐤 viewed in ℂ and f
NOTE: SOURCE_GAP: ΔH_𝐧 is defined twice, as the L^2 projection onto the Haar block (tex:201-202) and as the composition of one-dimensional operators (tex:285-289, 477-479); the paper does not say they agree. Ruling R27 / this claim supersedes the non-claim of ruling R14. At every x at most one term of the sum is not 0 (last clause of s-haar-mother-kernel), so the pointwise sum always converges; this is used in the proof and is not part of the statement. Orthonormality of the h_{𝐧-𝟏,𝐤} is not part of the statement; for p = 2 it makes the right side the orthogonal projection.
```

### c-block-multiplier-resolution
Severity A. Root. The five clauses agree word by word with the frozen theorem. The quantifier field is written with dots in place of the clauses, so it cannot be read by itself.
```text
SOURCE_QUANTIFIERS: ∀ d, p ∃ T : LpFamily d p (one T for all five clauses): (i) ∀ 𝐧; (ii) ∀ 𝐧 ∀ R; (iii) ∀ 𝐦, 𝐧, f; (iv) ∀ 𝐧, f, g; (v) ∀ f
```

## Coverage replacements

### cov3-t1-weak-lp-norms
The items `cov4-t1-strong` and `cov4-t1-weak` do not exist.
```text
REASON: USED: the quasi-norm of L^{p,∞} behind ‖·‖_{L^p→L^{p,∞}} (ruling R19); the equivalences (T1-strong), (T1-weak) are the root t-t1 (the items cov4-t1-strong-display and cov4-t1-weak-display) [weak L^p norms]
```

### cov3-sharpblock-and-dn
Ruling R23 fixes the normalization of the Fourier transform, not D_𝐧.
```text
REASON: USED: (sharpblock) with its Fourier transform (ruling R23 for the normalization) becomes IsBlockMultiplier on L^1 ∩ L^p (ruling R24), D_𝐧 is dyadicRectangle; the formula is tied to the symbol 1_{D_𝐧} by s-block-multiplier-symbol [sharpblock and Dn]
```

### cov4-k1-k4-delta1
K_n(x,y) = K_n(y,x) says that Φ is even, and this needs only φ even.
```text
REASON: USED: K1)-K4) with δ = 1 is s-multiplier-kernel (d), for every smooth compactly supported χ with χ(0) = 0: K1) and K2) are the rescaled decay bounds of order 2 for Φ and Φ', K3) holds because ∫ Φ_n = χ(0) = 0; K4) is not derived from the symmetry K_n(x,y) = K_n(y,x) (which needs φ even) but from the same bounds for the transposed kernel [K1)-K4) with δ = 1]
```

## Corrected entries of leanref4.json

`s-symbol-calculus` claims elementary facts whose declarations were not listed. `e-reproduce` listed the two later theorems `exists_sharpBlock` and `exists_isSubordinate_sharpBlock`, which belong to `s-sharp-block-exists` and `s-sharp-subordinate` and depend on this node. The other 26 entries are right.
```json
{
 "s-symbol-calculus": {
  "file": "FourierHaarMultipliers/FourierSymbol.lean",
  "decl": "FourierHaarMultipliers.schwartz_eq_invFourier",
  "also": [
   "FourierHaarMultipliers.hasSymbol_id",
   "FourierHaarMultipliers.HasSymbol.comp",
   "FourierHaarMultipliers.HasSymbol.sum",
   "FourierHaarMultipliers.HasSymbol.const_smul",
   "FourierHaarMultipliers.HasSymbol.congr",
   "FourierHaarMultipliers.HasSymbol.ext",
   "FourierHaarMultipliers.norm_planeWave",
   "FourierHaarMultipliers.continuous_planeWave",
   "FourierHaarMultipliers.planeWave_add_left",
   "FourierHaarMultipliers.planeWave_add_right",
   "FourierHaarMultipliers.norm_invFourier_le",
   "FourierHaarMultipliers.continuous_invFourier",
   "FourierHaarMultipliers.invFourier_congr_ae",
   "FourierHaarMultipliers.invFourier_add",
   "FourierHaarMultipliers.invFourier_smul",
   "FourierHaarMultipliers.invFourier_sum"
  ],
  "note": "items (a)-(f) of the node; HasSymbol.ext is the uniqueness (f); the planeWave and invFourier lemmas are the elementary facts"
 },
 "e-reproduce": {
  "file": "FourierHaarMultipliers/SharpBlocks.lean",
  "decl": "FourierHaarMultipliers.blockSymbol_mul_prod",
  "also": [
   "FourierHaarMultipliers.blockSymbol"
  ],
  "note": "private lemma blockSymbol_mul_prod is item (a) only; item (b) is not a declaration: one half is the local step hrep inside exists_sharpBlock, both halves are the fields band_right and band_left (nu = 0) given by exists_isSubordinate_sharpBlock"
 }
}
```

## Judgement on the writer's observations about the source

**None of the three is a genuine gap. I recommend no new entry in `docs/SOURCE-FINDINGS.md`.** The SOURCE_GAP tags in the nodes may stay: they say what the formal proof had to supply.

1. **"∑ 𝒯_𝐧 = I" from the partition (tex:707-708): a routine step.** The partition alone gives the identity on L^2 only. But (sharpLP) stands a few lines above, for every 1 < r < ∞ and with both inequalities. With orthogonality it gives ‖∑_{𝐧∈E} 𝒯_𝐧 f‖_p ≲ ‖(∑_{𝐧∈E}‖𝒯_𝐧 f‖²)^{1/2}‖_p for finite E. The right side tends to 0 as E leaves every finite set, so the series converges unconditionally. Its sum g has 𝒯_𝐧(f - g) = 0 for all 𝐧, and the lower inequality gives f = g. The formal proof takes another way (the first part of T2) because it needs the sum before the lower inequality.
2. **"Since each 𝒯_𝐧 is self-adjoint" (tex:704-705) uses one operator on all exponents: a routine step.** 𝒯_𝐧 is given by one formula on Schwartz functions, its symbol is real and even, and (sharpLP) is asserted for every r. The same question for a general subordinate family is item 7 of the findings.
3. **(sharpblock), tex:204-206, does not say for which f: a customary omission.** The formula is meant on a dense class and extended. Ruling R24 settles the reading.

I found no other error in tex:182-232 and 670-711. In particular these are right: K1)-K4) with δ = 1, ψ_n ≡ 1 on D_n, ν = 0 in (S1), and 2^𝐡 D_𝐧 = D_{𝐧+𝐡}.

## Not checked

- No build, no axiom audit, no recomputation of the ABI hashes. I compared them only with the manifest, through the linter.
- The 87 nodes outside the scope were read only where a Phase 4 node uses them.
- The references of the paper (Zygmund, Stein) were not consulted.
