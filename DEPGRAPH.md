# Proof dependency database — FourierHaarMultipliers (Phases 1-7: Lemma 2.3, (pointd), P1, T2, C-smooth, T1, T3, T5, T8, T4, C1, C2)

GRAPH_VERSION: 4
ROOTS: l-pointwise, l-pointwise-op, e-pointd, c-haar-resolution, p-p1, t-t2-forward, t-t2-reverse, cor-c-smooth, c-haar-block-expansion, c-block-multiplier-resolution, e-sharplp, t-t1, c-torus-block-resolution, c-torus-haar-resolution, c-torus-haar-expansion, t-t3, l-haarshift, l-down, l-up, l-ell2smooth, t-t5, t-t8, t-t4, cor-c1, cor-c2
CORPUS: Fourier_Haar_Multiplers.tex | sha256:b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2
CONVENTIONS: half-open dyadic intervals Ico on the standard grid (ruling R1); C-valued kernels and functions (R2); everywhere-pointwise K1-K4 with joint measurability (R3); M_q and the lemma's inequality are ENNReal-valued via lintegral (R4); the formulas for M_q and M_q^S are read literally for every real q (R5), so a step may assume only q > 0; q' = q/(q-1), q'delta >= 2 rendered 2(q-1) <= delta*q; gamma = 2^{-min{delta/2, 1, 1/q'}} explicit; all implied constants depend only on (mu, delta, q) and precede K, g, n, h, x; in dimension d they may also depend on d; M_q^S iterates M_q with the first coordinate outermost (R6); for a [0,∞]-valued φ, M_q(φ) and M_q^S(φ) are the same formulas with φ in place of the modulus of f (R7); divergent Bochner integrals have the value 0 (R8); Phase 3: R^d = Fin d -> R and operators are continuous linear maps of Lp C p, d = 0 allowed (R13); DeltaH_n on R^d is the composition of the one-dimensional DeltaH_{n_j} (R14), and that it is the projection onto the Haar block is the root c-haar-block-expansion (R27); the adjoint family S' lives on L^{p'} with int(S_n f)g = int f(S'_n g), no conjugation, supplied by the user (R15); (S2) at r != p is asked for f in L^p and L^{p'} (R16); the constant B of (S2) is explicit and conclusions carry C*B with C depending on d,p,mu,delta,nu (R17); infinite sums are unconditional in L^p and their convergence is a conclusion, T2 holds for every array with |lambda| <= 1 (R18); an operator-norm inequality means: every bound A in [0,inf] for one side gives C*B*A for the other (R19); gamma in P1 is some constant in (0,1) depending on (delta,p) only (R20); orthogonal projections with sum S = I mean S_m S_n = delta_{mn} S_n and sum S_n f = f in L^p (R21); K6) is omitted since it follows from K1)-K3), and K5) is asked on L^p(R) for the one p (R22); Phase 4: the Fourier transform is f^(xi) = int e^{-2 pi i x.xi} f(x) dx, not Mathlib FT (R23); T_n is the one bounded operator on L^p, 1 < p < inf, with T_n f = int_{D_n} e^{2 pi i x.xi} f^(xi) dxi a.e. for f in L^1 and L^p (R24), "T has symbol m" (HasSymbol) is a formalization device, not a source notion; ~ in T1 is four implications with one constant C depending on d and p only, comparing T*_Lambda and H*_Lambda for the same Lambda, k in {0,1,...} (R25); (sharpLP) is stated for one p with both inequalities and one constant (R26); Delta H_n f = sum_k <f, h_{n-1,k}> h_{n-1,k} for f in L^p (R27); the T_n are orthogonal projections summing to I as a conclusion, with <T_n f, g> = <f, T_n g> for f, g in L^p and L^2 (R28); Phase 5: T^d = (R/Z)^d is UnitAddTorus (Fin d) with the Haar probability measure, d = 0 allowed (R29); T_n f = sum_{j in Delta_n} f^(j) e^{2 pi i j.x} is defined on L^p(T^d) for every p >= 1 (R30); on T, DeltaH_0 f = int f and DeltaH_n = H_n - H_{n-1} for n >= 1, H_n the mean over the dyadic interval of length 2^{-n} of [0,1) containing the point, tensor products are compositions in the separate variables, first variable outermost, and that they are the projections onto the Haar blocks is the root c-torus-haar-expansion (R31); a complete family of mutually orthogonal projections on T^d means, on L^p, 1 < p < inf: S_m S_n = delta_{mn} S_n, <S_n f, g> = <f, S_n g> for all f, g in L^p, and sum S_n f = f unconditionally (R32); T3 has the form of T1: four implications, one constant C depending on d and p only, the same Lambda, k in {0,1,...}, summability a conclusion, no normalization sup = 1 and no additive constant (R33); the shift lemmas are stated for d = 1 and the strong norm, up for every array, haarshift and down for |lambda| <= 1, which cannot be dropped (R34); in Lemma up one constant C(A+1) serves all h >= 0 (R35); Phase 6: (g_n), n in Z, is a martingale difference sequence for a filtration (F_n) if g_n is F_n-measurable up to a null set and, for every A in F_{n-1} of finite measure, integrable over A with int_A g_n = 0; sigma-finiteness is not assumed and the conditional expectation of Mathlib is not used in the definition (R36); sum_{n in Z^d} g_n is the limit f in L^p(R^d) of the sums over the cubes [-N,N]^d, whose existence is a hypothesis, and the unconditional convergence of sum lambda_n g_n is a conclusion (R37); in T5 X is any real or complex Banach space, D >= 0 and 1 < p < inf, and the constant depends on d and p only (R38); L_N^d is for finite N, with complex entries and index n in Z^d, rows numbered 0,...,N-1 and continued by zero rows, T4 is stated for N >= 2 and T8 for N >= 1, the arrays over N_0^d and a periodic version of T4 are not part (R39); T4 is: one constant C depending on d and p only, upper bounds for every Lambda in L_N^d, and one Lambda with entries 0 and 1 for which the norms of both operators are at least C^{-1}(1+log N)^{d/2}, log the natural logarithm, attainment of the maxima not claimed (R40); T5 and T8 are stated for product systems as printed, while T4 goes through families that are martingale difference sequences in each index (R41); the results cited in Section 6 are not stated as theorems, what is needed of them is proved, and d = 0 is allowed (R42); Phase 7: sequences are numbered from 0, so that the weight log n of the paper is log(n+1), (a4) is sum 1/((n+1) w_n) < inf, and the shells are U_0 = R_0, U_{m+1} = R_{m+1} minus R_m (R43); the definitions of Weyl, RC-, UC- and PC-multipliers are for a sequence phi in the complex L^2(mu) of any measure space, with the squared moduli of the coefficients in (t7), they do not ask that w be positive or tend to infinity or that phi be orthonormal, and almost everywhere convergence means a limit in C (R44); RC: the order is an injective map of N and w_k belongs to the k-th member of the new sequence; UC: a permutation, the null set may depend on it, w_n stays with a_n phi_n; PC: infinite orthonormal systems of polynomials over disjoint finite index sets, complex coefficients (R45); the systems of C1 are elements of L^2(T^d) with one complex coefficient function for all m and disjoint finite frequency sets that are unions of shells of blocks, r_i(m) -> inf is kept as in the source although the proofs do not use it, and for d = 0 there is no such system (R46); C2 is for w positive and nondecreasing, its converse is not claimed (R47); (t8) is a theorem of the library with a constant that depends on d only and is not frozen, and the results of the literature quoted in Section 7, the system (ONMDS) and the operators E_m are not stated (R48)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: a cited external result would be a KIND external leaf with LEAN_STATUS EXTERNAL; the root closures of Phases 1-7 cite none (Phase 3 replaces u41, y21, y27 and the Fatou reduction by proved nodes; Phase 4 proves (sharpLP) instead of citing Zygmund and Stein; Phase 5 does not need the periodic Littlewood-Paley inequality cited at tex:798-800 nor the Riesz projections of tex:908-909; Phase 6 proves what it needs of (bdg), of the Ball-Carlen-Lieb inequality and of the product Littlewood-Paley inequality for martingales, and does not need the theorem of Nikishin and Ul'yanov nor the Marcinkiewicz interpolation theorem; Phase 7 proves the passage from (t8) to almost everywhere convergence, which the paper cites, and needs neither the theorem of Karagulyan [Kar1] on PC-multipliers for martingale differences (tex:1343-1344) nor the theorem of Poleshchuk (tex:1244-1246), Theorem OT1 or the Menshov-Rademacher theorem)
FROZEN_ANCHORS: l-pointwise, d-dyadic-left, d-dyadic-interval, d-maximal-function, d-transition-kernel, d-kernel-operator, d-haar-average, d-haar-difference, d-transition-operator, d-coord-maximal, d-strong-maximal, d-tensor-kernel, l-pointwise-op, e-pointd, d-lp-space, d-lp-family, d-tensor-haar-difference, d-haar-block, d-tensor-kernel-operator, d-band-operator, d-square-function, d-is-subordinate, d-dilation-covariant, d-maximal-sum, d-weak-lp-norm, c-haar-resolution, p-p1, t-t2-forward, t-t2-reverse, cor-c-smooth, d-dyadic-rectangle, d-fourier-transform, d-block-multiplier, d-haar-mother, d-haar-function, c-haar-block-expansion, c-block-multiplier-resolution, e-sharplp, t-t1, d-torus-measure, d-torus-lp, d-frequency-block, d-torus-block, d-torus-haar-average, d-torus-haar-difference, d-torus-tensor-haar-difference, d-torus-haar-block, d-torus-haar-function, d-torus-maximal-sum, d-torus-weak-lp-norm, d-shift-array, c-torus-block-resolution, c-torus-haar-expansion, c-torus-haar-resolution, t-t3, l-haarshift, l-down, l-up, d-smooth-space, d-martingale-difference, d-product-system, d-bounded-arrays, l-ell2smooth, t-t5, t-t8, t-t4, d-weyl-multiplier, d-rc-multiplier, d-uc-multiplier, d-pc-multiplier, d-rectangle-shell, d-shell-polynomial-system, cor-c1, cor-c2
FROZEN_MANIFEST: docs/frozen-anchors.json | sha256:1853edba92700c24dc4f97f4e8dcca03dcbb871caf33d00bc4f40be7e448b7cf
WRITER: writer-phase7-2026-12-13
GLOBAL_REVIEWER: reviewer-global-phase7-2026-12-13
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md

The Phase 1 part was written by fable-orchestrator-2026-12-12 and globally reviewed
in docs/GLOBAL-REVIEW-2026-12-12.md. The Phase 2 part was reviewed in
docs/GRAPH-SLICE-REVIEW-PHASE2-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE2-2026-12-12.md;
each node names the reviewer who did not write its final wording.

The Phase 3 part (the sixteen new frozen anchors, among them the five roots c-haar-resolution, p-p1,
t-t2-forward, t-t2-reverse, cor-c-smooth, and the 35 new intermediate nodes with ids s-*) was
written by writer-phase3-2026-12-12 from docs/PROPOSAL-PHASE3-2026-12-12.md, docs/BLUEPRINT-PHASE3-2026-12-12.md,
docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md and docs/BLUEPRINT-PHASE3-RD-2026-12-12.md. The NOTE of
d-tensor-kernel and nine older coverage items were revised with it. It was reviewed in
docs/GRAPH-SLICE-REVIEW-PHASE3-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE3-2026-12-12.md. Twelve records with
lines by both reviewers were read by a third reader, docs/GRAPH-THIRD-READING-PHASE3-2026-12-12.md.

The Phase 4 part (nine new frozen anchors: the definitions d-dyadic-rectangle, d-fourier-transform,
d-block-multiplier, d-haar-mother, d-haar-function and the four new roots c-haar-block-expansion,
c-block-multiplier-resolution, e-sharplp, t-t1; and nineteen intermediate nodes, among them the
definition d-has-symbol) was written by writer-phase4-2026-12-12 from docs/PROPOSAL-PHASE4-2026-12-12.md,
docs/BLUEPRINT-PHASE4-2026-12-12.md and the Lean modules MarcinkiewiczZygmund, SmoothMultiplierKernel,
FourierSymbol, SymbolPairing, SymbolOperations, OrthantProjection, SharpBlocks, SharpTransference,
BlockMultiplier and the providers Internal/{HaarBlockExpansion, BlockMultiplierExistence,
SharpLittlewoodPaley, MaximalEquivalence}; where the blueprint and the Lean differ the Lean was followed.
The proof of T1 modeled here differs from the paper's on purpose: (sharpLP) is proved, not cited; the
projection onto the positive orthant is bounded by Theorem T2 (first part) for a smooth one-sided
partition of unity, where the paper cites the classical theorem; the l^2-valued form is the Marcinkiewicz-Zygmund
extension (rotation invariance); there is no iteration over coordinates. No external leaf occurs. Four
older records (d-haar-block, d-tensor-haar-difference, s-haar-block-ops, c-haar-resolution) had their
NOTE revised, because the agreement of the two descriptions of Delta H_n (ruling R14) is now a theorem
(c-haar-block-expansion) and the sharp blocks are no longer left out (c-block-multiplier-resolution). A
reference to source-findings was removed from the NOTE of t-t2-forward, and twelve older coverage items were
revised (listed in DEPGRAPH_COVERAGE.md). The Phase 4 part was reviewed in
docs/GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE4-2026-12-12.md.

The Phase 5 part (Section 5, tex:717-1012, the periodic case: nineteen new frozen anchors, namely twelve
definitions d-torus-measure, ..., d-shift-array and the seven new roots c-torus-block-resolution,
c-torus-haar-resolution, c-torus-haar-expansion, t-t3, l-haarshift, l-down, l-up; and twenty-five intermediate
nodes) was written by writer-phase5-2026-12-12 from docs/PROPOSAL-PHASE5-2026-12-12.md,
docs/BLUEPRINT-PHASE5-2026-12-12.md and the Lean modules WeakNorm, TorusCube, DyadicIndex, SchwartzTiles,
AveragingOperator, StepSymbols, BandDecomposition, TorusFourier, TorusHaarKernel, TorusHaar, TorusHaarFunction,
TransferenceToTorus, TransferenceToLine, TorusSeries, TorusMaximal, TorusShifts, TorusShiftsHaar with the seven
providers Internal/Torus*.lean; where the blueprint and the Lean differ the Lean was followed. The proof of
T3 modeled here differs from the paper's on purpose: T3 is deduced from Theorem T1 (t-t1) by transference
between the torus and R^d in both directions, for symbols that are constant on unit cubes; the paper's
periodic kernels, the cited periodic Littlewood-Paley inequality, the Riesz projections, the decimation, the
shift lemmas inside the proof of T3 and the bootstrap are not used. Lemma haarshift for h >= 0 and Lemma down
follow the paper; Lemma haarshift for h < 0 goes through R, and Lemma up is deduced from T3 and Lemma
haarshift, not conversely. No external leaf occurs. No older record was changed. The Phase 5 part was
reviewed in docs/GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md, docs/GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md and
docs/GLOBAL-REVIEW-PHASE5-2026-12-12.md.

The Phase 6 part (Section 6, tex:1014-1205, and the statement of Theorem T4, tex:245-255: eight new frozen
anchors, namely the definitions d-smooth-space, d-martingale-difference, d-product-system, d-bounded-arrays
and the four new roots l-ell2smooth, t-t5, t-t8, t-t4; and twenty intermediate nodes, among them the
definitions d-multi-martingale-difference and d-coord-filtration) was written by writer-phase6-2026-12-12
from docs/PROPOSAL-PHASE6-2026-12-12.md, docs/BLUEPRINT-PHASE6-2026-12-12.md and the Lean modules
MartingaleDifference, MartingaleMaximal, SmoothSpace, SmoothMartingale, SmoothMartingaleLarge,
MartingaleSquareFunction, MultiMartingale, ProductFiltration, ProductMartingale, HaarMartingale, LogUpperBound,
RademacherExample, LogBound with the four providers Internal/{SmoothSpaceLpTwo, ProductSystemSmooth,
ProductSystemMaximal, LogarithmicBound}.lean; where the blueprint and the Lean differ the Lean was followed.
The proof modeled here differs from the paper's on purpose: a weighted conditional Jensen inequality and
Doob's inequality are proved directly; a smooth martingale inequality linear in D takes the place of (bdg), and
a martingale square function bound that of the product Littlewood-Paley inequality; l^q is used for even q = 2m
over finite sets only, in place of the Ball-Carlen-Lieb inequality; the induction over the parameters is done for
families that are martingale difference sequences in each index, over finite boxes, not only for product systems,
so that it applies to Delta H_n f for every f in L^p. Theorem T4 therefore does not rest on T8 or T5, and the gap at
tex:1147 (source-findings 15) is closed. The lower bound uses sums of Rademacher functions for every
1 < p < inf, in place of the theorem of Nikishin and Ul'yanov and of interpolation. The statement for the Fourier
multipliers follows from T1 (t-t1). No external leaf occurs. A definition is a direct prerequisite of a node if its
statement names it or its proof opens it, not if it only occurs in a type. No older record was changed. The
Phase 6 part was reviewed in docs/GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md.

The Phase 7 part (Section 7, tex:1207-1366: eight new frozen anchors, namely the definitions d-weyl-multiplier,
d-rc-multiplier, d-uc-multiplier, d-pc-multiplier, d-rectangle-shell, d-shell-polynomial-system and the two new
roots cor-c1, cor-c2; and sixteen intermediate nodes, among them the definitions d-log-maximal-bound and
d-shell-filtration) was written by writer-phase7-2026-12-13 from docs/PROPOSAL-PHASE7-2026-12-12.md,
docs/BLUEPRINT-PHASE7-2026-12-12.md, docs/AUDIT-PHASE7-2026-12-12.md and the Lean modules LogMaximalBound,
WeylMultiplier, UCMultiplier, ShellFiltration, ShellMaximal, ShellPolynomials, WeylCorollaries with the two providers
Internal/{LogPCMultiplier, ShellUCMultiplier}.lean; where the blueprint and the Lean differ the Lean was followed.
The proof of C1 has the frame of the paper's: reduction of (t8) to the Haar side by T3, stability under
non-overlapping polynomials, PC => RC and PC => Weyl (the latter here by way of RC). It differs at three places.
The "standard argument" from (t8) to
almost everywhere convergence is proved, with the blocks 2^(2^k) <= n+1 < 2^(2^(k+1)) (source-findings 26). On the
Haar side the theorem of [Kar1] and the orthonormal system (ONMDS) are replaced by the shell sums of Delta H_n g,
one for each sigma-algebra, and by the maximal inequality s-multi-maximal of Phase 6 for one index and p = 2, with
the first shell, which contains the mean, treated separately (source-findings 23, 24). C2 is deduced from (t8)
directly and not from Theorem OT1 and the theorem of Poleshchuk (source-findings 22, 25). No external leaf occurs.
The rule for edges to definitions is that of Phase 6. The space L^2(T^d) and its measure count as part of the type,
also where a statement writes a norm or an integral over T^d: a Phase 7 node has an edge to d-torus-lp or
d-torus-measure only if the definition is its content (d-shell-polynomial-system) or its proof uses a property of the
measure (s-torus-haar-cells, s-shell-md). Older nodes that have such an edge for the norms keep it. No older record
was changed. The Phase 7 part was reviewed in docs/GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md,
docs/GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md and docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md. The director
read the five edge locators that the global reviewer wrote in s-log-weyl and s-log-uc, and the lines of that reviewer in
this introduction and in the preamble of DEPGRAPH_COVERAGE.md.

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.
This source-extraction skill writes only `NOT_STARTED`, `EXTERNAL`, or
`ASSUMED`. A later Lean workflow owns every subsequent status and its meaning.
`CONTRACT_ID` and `CONTRACT_VERSION` together form the versioned contract
identity and are extracted only from the source statement.
`DEPS` may never add a premise to them: proof ingredients belong in the graph,
not in the theorem's hypothesis list.

`FROZEN_ANCHORS` is the graph's ABI boundary. Each named node corresponds to
one author-approved Lean declaration file and exact declaration name. With
`--source-root`, the linter hashes the JSON manifest file named in the header,
then binds every frozen node to its unique manifest entry by anchor ID, path,
export, contract ID/version, and elaborated ABI hash. It deliberately neither
reads Lean bodies nor interprets a manifest entry's proof/status fields. A
changed contract requires a new versioned declaration, anchor, and manifest
hash; prior audit evidence does not transfer. The graph may add or correct
`DEPS`, but can never alter an anchor's declaration, statement, or ABI.

## Node schema

See assets/DEPGRAPH.template.md of the build-proof-dependency-graph skill;
schema is unchanged.

## Nodes

NODE: d-kernel-conditions
KIND: definition
TITLE: Adapted kernel family — L∞ kernel sequence satisfying K1)-K4) (IsAdaptedKernelFamily)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L265-L276
PROOF_SOURCE: -
CONTRACT_ID: paper.K_conditions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: μ, δ > 0 fixed parameters
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x, y, y' ∈ ℝ (per condition)
SOURCE_CONCLUSION: Data: K_n : ℝ² → ℂ, L∞, n ∈ ℤ (r37). Predicates: K1) |K_n(x,y)| ≤ μ·2^n/(1+2^n|x-y|)^{1+δ}; K2) |K_n(x,y)-K_n(x,y')| ≤ μ·2^n(2^n|y-y'|)^δ/(1+2^n|x-y|)^{1+δ} whenever |x-y| > 2|y-y'|; K3) ∫_ℝ K_n(x,y) dy = 0 for every x; K4) K1)-K3) with x and y interchanged
CONSTANT_SCOPE: none (definition; μ, δ are carried data)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelFamily.lean:FourierHaarMultipliers.IsAdaptedKernelFamily
LEAN_NOTE: structure landed, signature-pinned in docs/frozen-structures.json; orchestrator-verified build 2026-12-12
NOTE: Models the structure FourierHaarMultipliers.IsAdaptedKernelFamily (module FourierHaarMultipliers/KernelFamily.lean), pinned in docs/frozen-structures.json, NOT in the anchors manifest; hence all FROZEN_* fields are `-` by instruction. The r37 ambient data (L∞ sequence of ℂ-valued kernels) is folded into this node as the structure's carrier.

NODE: d-dyadic-left
KIND: definition
TITLE: Left endpoint of the dyadic interval of scale 2^{-n} containing x
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L289-L289
PROOF_SOURCE: -
CONTRACT_ID: paper.I_n_left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: The left endpoint 2^{-n}·⌊2^n x⌋ of the unique half-open dyadic interval of length 2^{-n} containing x (implicit in the paper's "unique dyadic interval I_n(x)")
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/DyadicLeft.lean
FROZEN_DECL: FourierHaarMultipliers.dyadicLeft
FROZEN_ANCHOR_ID: dyadic_left_v1
FROZEN_ABI_SHA256: d50e7a8687f6f7f0f18e01f303fdecebe06c883761d03a9f32e470277f539406
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/DyadicLeft.lean:FourierHaarMultipliers.dyadicLeft
LEAN_NOTE: sealed frozen definition (dyadic_left_v1)
NOTE: Not an explicit paper display; it is the formalization's witness for the uniqueness claim at L289 and the grid fact used at L374-L375 (endpoints lie in 2^{-n}ℤ). Half-open convention per graph conventions.

NODE: d-dyadic-interval
KIND: definition
TITLE: Dyadic interval I_n(x) of length 2^{-n} containing x (half-open)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L289-L289
PROOF_SOURCE: -
CONTRACT_ID: paper.I_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: I_n(x) = the unique half-open dyadic interval of length 2^{-n} containing x, i.e. [dyadicLeft n x, dyadicLeft n x + 2^{-n})
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/DyadicInterval.lean
FROZEN_DECL: FourierHaarMultipliers.dyadicInterval
FROZEN_ANCHOR_ID: dyadic_interval_v1
FROZEN_ABI_SHA256: d067ab6e1dc917ca5ec85d7ead708afe822546a1f7f19052f7e376c445ea0bef
DEPS: d-dyadic-left
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-left | Fourier_Haar_Multiplers.tex#S2@L289-L289 | I_n(x) is determined by its left endpoint; the half-open interval is built from dyadicLeft
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/DyadicInterval.lean:FourierHaarMultipliers.dyadicInterval
LEAN_NOTE: sealed frozen definition (dyadic_interval_v1)
NOTE: Key consumed properties: nesting I_n(x) ⊂ I_{n-1}(x) (L310), diameter bounds |u-u'| ≤ 2^{-n+1} and |x-u| ≤ 2^{-n+1} on I_{n-1}(x) (L334), endpoints in 2^{-n}ℤ (L374).

NODE: d-transition-kernel
KIND: definition
TITLE: Transition kernel K_{h,n}(x,t) — difference of two dyadic averages of K_{n+h}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L305-L309
PROOF_SOURCE: -
CONTRACT_ID: paper.K_hn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family {K_n} (data only; the K1)-K4) predicate is not needed for the definition)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x, t ∈ ℝ
SOURCE_CONCLUSION: K_{h,n}(x,t) = 2^n ∫_{I_n(x)} K_{n+h}(u,t) du − 2^{n-1} ∫_{I_{n-1}(x)} K_{n+h}(u,t) du (display y19), ℂ-valued
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TransitionKernel.lean
FROZEN_DECL: FourierHaarMultipliers.transitionKernel
FROZEN_ANCHOR_ID: transition_kernel_v1
FROZEN_ABI_SHA256: 1f0f3d7aaa6aa842d94d892e835f2750217a6d2f36a4ebdb42c53b966d5ea77f
DEPS: d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L307-L308 | the two averages in the defining formula are taken over I_n(x) and I_{n-1}(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TransitionKernel.lean:FourierHaarMultipliers.transitionKernel
LEAN_NOTE: sealed frozen definition (transition_kernel_v1)
NOTE: The paper introduces K_{h,n} as the kernel of T_{h,n} = ΔH_n ∘ U_{n+h} (repn, L301-L304); the frozen contract takes the explicit formula y19 as the definition, so the operator identity repn is not used by this definition; it is the separate node e-repn (Phase 2). The second equality at L307-L308 (averages vs 2^n-normalized integrals) is definitional unfolding.

NODE: d-maximal-function
KIND: definition
TITLE: Maximal function M_q (one-dimensional; M = M_1)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L381-L385
PROOF_SOURCE: -
CONTRACT_ID: paper.M_q
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 ≤ q < ∞
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ, sup over all open intervals I ∋ x
SOURCE_CONCLUSION: M_q(f)(x) = sup_{I ∋ x} (|I|^{-1} ∫_I |f|^q)^{1/q}, ℝ≥0∞-valued via lintegral per graph conventions; M := M_1
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/MaximalFunction.lean
FROZEN_DECL: FourierHaarMultipliers.maximalFunction
FROZEN_ANCHOR_ID: maximal_function_v1
FROZEN_ABI_SHA256: 2ca99543fdf382edb5cff38f6a432eb846e31fff4de1416e97374b178aaecba9
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/MaximalFunction.lean:FourierHaarMultipliers.maximalFunction
LEAN_NOTE: sealed frozen definition (maximal_function_v1)
NOTE: The paper states the sup over "open cubes I ⊂ ℝ^d"; this slice's closure uses only d = 1 (intervals). The strong maximal operator M_q^S (L385-L387) is not part of this node; it is d-strong-maximal, built from d-coord-maximal (Phase 2).

NODE: d-near-field
KIND: definition
TITLE: Near field J_0 = J_0(n,x) = 9·I_{n-1}(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L325-L330
PROOF_SOURCE: -
CONTRACT_ID: paper.J_0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: J_0 = 9I_{n-1}(x), the union of I_{n-1}(x) with its four same-length neighbours on each side; |J_0| = 18·2^{-n}
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L327-L329 | J_0 is the 9-fold concentric dilate of I_{n-1}(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/NearField.lean:FourierHaarMultipliers.nearField
LEAN_NOTE: orchestrator-verified sorry-free build + axiom audit 2026-12-12
NOTE: Also the base of the dilate family J_k = 2^k J_0 used in the lemma proof (s-annuli). The characterization "union of 18 dyadic intervals of length 2^{-n}" (L448) is a property of this definition consumed by s-dn-count.

NODE: d-grid-distance
KIND: definition
TITLE: Grid distance d_n(t) = dist(t, 2^{-n}ℤ)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L379-L379
PROOF_SOURCE: -
CONTRACT_ID: paper.d_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ t ∈ ℝ
SOURCE_CONCLUSION: d_n(t) = min_{j ∈ ℤ} |t − j·2^{-n}|
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/NearField.lean:FourierHaarMultipliers.gridDist
LEAN_NOTE: orchestrator-verified sorry-free build + axiom audit 2026-12-12
NOTE: Reused by e-y13 (statement) and s-dn-count (level-set counting on J_0).

NODE: e-osc
KIND: display
TITLE: Oscillation bound: |K_{h,n}(x,t)| bounded by the max oscillation of K_{n+h}(·,t) on I_{n-1}(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L312-L314
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L310-L311
CONTRACT_ID: paper.e_osc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} an L∞ kernel family (r37 carrier of d-kernel-conditions; no K1)-K4) needed)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x, t ∈ ℝ
SOURCE_CONCLUSION: |K_{h,n}(x,t)| ≤ max_{u,u' ∈ I_{n-1}(x)} |K_{n+h}(u,t) − K_{n+h}(u',t)|
CONSTANT_SCOPE: none (constant 1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-transition-kernel, d-dyadic-interval, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L310-L311 | the proof reads K_{h,n} via its y19 form as a difference of mean values
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L310-L310 | uses the nesting I_n(x) ⊂ I_{n-1}(x) so both averages are over subsets of I_{n-1}(x)
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L265-L268 | integrability/measurability of K_{n+h}(·,t) (r37 carrier) makes the mean values well defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelEstimates.lean:FourierHaarMultipliers.norm_transitionKernel_le_of_osc
LEAN_NOTE: forall-form per NOTE; takes K1 bundle per global review finding 3; orchestrator-verified 2026-12-12
NOTE: Elementary nested-averages oscillation inequality. In Lean the max over u,u' ∈ I_{n-1}(x) is naturally a sup (⨆) or an ∀-form "≤ C whenever |K(u,t)−K(u',t)| ≤ C on I_{n-1}(x)²"; the consumers e-y12/e-y14 use it only in that ∀-form. The side remark at L315 (K_{h,n}(·,t) constant on dyadic intervals of length 2^{-n+1}) is not consumed by this closure and is excluded. Lean-rendering note (global review finding 3): the source's r37 carrier is L∞, but the Lean structure's carrier K : ℤ → ℝ → ℝ → ℂ carries no bound outside the K1 field, so the Lean statement takes K1 (or an explicit boundedness/local-integrability premise) to make the Bochner mean values well defined; every consumer already carries the full K1-K4 bundle.

NODE: e-u2
KIND: display
TITLE: Hölder-regularity interpolation (u2): K1)+K2) give the K2) bound with any exponent 0 < β ≤ δ
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L319-L323
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L317-L319
CONTRACT_ID: paper.e_u2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1) and K2) (and K4) for the variable-interchanged variant); 0 < β ≤ δ
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x, y, y' ∈ ℝ with |x−y| > 2|y−y'|
SOURCE_CONCLUSION: |K_n(x,y) − K_n(x,y')| ≲ 2^n (2^n|y−y'|)^β / (1+2^n|x−y|)^{1+δ}, and likewise with x and y interchanged
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L317-L319 | proof case-splits on 2^n∣y−y'∣ ≤ 1 (where K2) with (2^n∣y−y'∣)^δ ≤ (2^n∣y−y'∣)^β applies) versus 2^n∣y−y'∣ > 1 (where the triangle inequality and K1) at y and y' suffice, using ∣x−y'∣ ∼ ∣x−y∣ from ∣x−y∣ > 2∣y−y'∣); the symmetric form invokes K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelEstimates.lean:FourierHaarMultipliers.IsAdaptedKernelFamily.norm_sub_fst_le_rpow (and .norm_sub_snd_le_rpow, proved but not consumed by the root)
LEAN_NOTE: explicit constant (1+2^(1+delta))*mu; orchestrator-verified 2026-12-12
NOTE: Covers both the "WLOG 2^n|y−y'| ≤ 1" reduction (L317-L318) and display u2; the WLOG is realized as the internal case split described on the edge, not as a modification of the K2) axiom. Consumed with β = δ/2 (e-y12) and β = δ (e-y14).

NODE: e-farcond
KIND: display
TITLE: Far-field geometry (farcond): t ∉ J_0 puts (u,t) in the K2)/u2 regime uniformly for u, u' ∈ I_{n-1}(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L330-L333
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L334-L336
CONTRACT_ID: paper.e_farcond
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t ∉ J_0(n,x); u, u' ∈ I_{n-1}(x)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x, t ∈ ℝ, ∀ u, u' ∈ I_{n-1}(x)
SOURCE_CONCLUSION: |u−t| ≥ 8·2^{-n} > 2|u−u'| and |u−t| ∼ |x−t| ≥ 8·2^{-n}
CONSTANT_SCOPE: absolute constants (the ∼ has universal comparability constants)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-near-field, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L330-L332 | the hypothesis t ∉ J_0 and the width ∣J_0∣ = 18·2^{-n} give the distance floor 8·2^{-n} from I_{n-1}(x)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L334-L334 | uses ∣u−u'∣ ≤ 2^{-n+1} and ∣x−u∣ ≤ 2^{-n+1} for u, u' ∈ I_{n-1}(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/NearField.lean:FourierHaarMultipliers.farcond
LEAN_NOTE: orchestrator-verified sorry-free build + axiom audit 2026-12-12; comparability constant 2 each way per graph record
NOTE: The enabling geometric lemma for both far-field kernel bounds; the paper remarks (L334-L336) this is exactly why J_0 is taken larger than I_{n-1}(x).

NODE: e-y12
KIND: display
TITLE: Far-field kernel bound, h ≥ 0 (y12): |K_{h,n}(x,t)| ≲ 2^{-nδ} 2^{-hδ/2} |x−t|^{-(1+δ)} off J_0
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L340-L345
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L338-L339
CONTRACT_ID: paper.e_y12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h ≥ 0; t ∉ J_0(n,x)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h ≥ 0, ∀ x ∈ ℝ, ∀ t ∉ J_0
SOURCE_CONCLUSION: |K_{h,n}(x,t)| ≲ 1/(2^{nδ} · 2^{hδ/2} · |x−t|^{1+δ})
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-osc, e-u2, e-farcond, d-transition-kernel, d-near-field, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: e-osc | Fourier_Haar_Multiplers.tex#S2@L339-L339 | proof applies the oscillation bound to reduce to a difference of kernel values on I_{n-1}(x)
EDGE: e-u2 | Fourier_Haar_Multiplers.tex#S2@L339-L339 | applies u2 in the first variable with β = δ/2 (via K4))
EDGE: e-farcond | Fourier_Haar_Multiplers.tex#S2@L338-L339 | t ∉ J_0 gives ∣u−t∣ > 2∣u−u'∣ and ∣u−t∣ ∼ ∣x−t∣, so u2 is applicable; also feeds 2^{n+h}∣x−t∣ ≥ 2^{h+3} ≥ 1 (so 1+2^{n+h}∣x−t∣ ∼ 2^{n+h}∣x−t∣) and 2^{n+h}∣u−u'∣ ≤ 2^{h+1}
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L341-L341 | the statement bounds K_{h,n}
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L338-L338 | statement hypothesis t ∉ J_0
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L265-L276 | statement premise: the family satisfies K1)-K4) (the subsection's ambient hypothesis, invoked at L338)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/FarFieldBounds.lean:FourierHaarMultipliers.norm_transitionKernel_le_farField_of_nonneg
LEAN_NOTE: explicit constant (1+2^(1+delta))*mu*2^(1+3delta/2); orchestrator-verified sorry-free build + axiom audit 2026-12-12
NOTE: The two rewritings at L343-L344 are exponent algebra internal to this node. The gain 2^{-hδ/2} (rather than 2^{-hδ}) comes from paying 2^{hδ/2} in (2^{n+h}|u−u'|)^{δ/2} ≤ 2^{(h+1)δ/2}.

NODE: e-y14
KIND: display
TITLE: Far-field kernel bound, h < 0 (y14): |K_{h,n}(x,t)| ≲ 2^{hδ} · 2^{n+h}/(1+2^{n+h}|x−t|)^{1+δ} off J_0
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L347-L351
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L346-L346
CONTRACT_ID: paper.e_y14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h < 0; t ∉ J_0(n,x)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h < 0, ∀ x ∈ ℝ, ∀ t ∉ J_0
SOURCE_CONCLUSION: |K_{h,n}(x,t)| ≲ 2^{hδ} · 2^{n+h}/(1+2^{n+h}|x−t|)^{1+δ}
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-osc, e-u2, e-farcond, d-transition-kernel, d-near-field, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: e-osc | Fourier_Haar_Multiplers.tex#S2@L346-L349 | oscillation bound reduces to a first-variable kernel increment over I_{n-1}(x)
EDGE: e-u2 | Fourier_Haar_Multiplers.tex#S2@L346-L346 | since 2^{n+h}∣u−u'∣ ≤ 2^{h+1} ≤ 1, u2 applies with the full exponent β = δ (via K4)); here one keeps the full (1+2^{n+h}∣x−t∣)^{1+δ} denominator
EDGE: e-farcond | Fourier_Haar_Multiplers.tex#S2@L346-L346 | t ∉ J_0 gives the regime ∣u−t∣ > 2∣u−u'∣ and ∣u−t∣ ∼ ∣x−t∣ needed for u2
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L348-L348 | the statement bounds K_{h,n}
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L346-L346 | statement hypothesis t ∉ J_0 (carried over from paragraph 4's standing assumption, L338)
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L265-L276 | statement premise: the family satisfies K1)-K4) (the subsection's ambient hypothesis, invoked at L346)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/FarFieldBounds.lean:FourierHaarMultipliers.norm_transitionKernel_le_farField_of_neg
LEAN_NOTE: explicit constant (1+2^(1+delta))*mu*2^(1+2delta); orchestrator-verified sorry-free build + axiom audit 2026-12-12
NOTE: Uses |u−u'| ≤ 2^{-n+1}, giving (2^{n+h}·2^{-n+1})^δ = 2^{(h+1)δ}; the resulting kernel is an approximate identity at scale 2^{-(n+h)} with prefactor 2^{hδ} = 2^{-|h|δ}.

NODE: e-trivbd
KIND: display
TITLE: Trivial size bound (trivbd): |K_{h,n}(x,t)| ≲ 2^{n+h} everywhere
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L354-L358
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L352-L358
CONTRACT_ID: paper.e_trivbd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x ∈ ℝ, ∀ t ∈ ℝ
SOURCE_CONCLUSION: |K_{h,n}(x,t)| ≤ 2^{n-1}∫_{I_{n-1}(x)}|K_{n+h}(u,t)|du + 2^n∫_{I_n(x)}|K_{n+h}(u,t)|du ≲ 2^{n+h}
CONSTANT_SCOPE: implied constant depends on (μ) only (e.g. 2μ)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-conditions, d-transition-kernel, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L353-L353 | K1) supplies the uniform bound ∣K_{n+h}(u,t)∣ ≤ μ·2^{n+h}
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L355-L356 | triangle inequality applied to the two normalized integrals of the y19 formula
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L355-L356 | the normalizations 2^{n-1}∣I_{n-1}∣ = 2^n∣I_n∣ = 1 use the interval lengths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelEstimates.lean:FourierHaarMultipliers.norm_transitionKernel_le
LEAN_NOTE: explicit constant 2*mu*2^(n+h); orchestrator-verified 2026-12-12
NOTE: Consumed only in the h < 0 near-field step s-y15a.

NODE: e-y22
KIND: display
TITLE: Interval integral bound (y22): |∫_I K_{n+h}(u,t) du| ≲ (1+2^{n+h} min{|t−a|,|t−b|})^{-δ}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L360-L363
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L364-L373
CONTRACT_ID: paper.e_y22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K4) (i.e. K1) and K3) in the first variable); I = (a,b) ⊂ ℝ an interval
SOURCE_QUANTIFIERS: ∀ m = n+h ∈ ℤ, ∀ intervals I = (a,b), ∀ t ∈ ℝ
SOURCE_CONCLUSION: |∫_I K_{n+h}(u,t) du| ≲ (1 + 2^{n+h} min{|t−a|, |t−b|})^{-δ}
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L364-L372 | three-way case split: t ≤ a and t ≥ b use K1) with variables interchanged (tail integral of the majorant, L365-L368); t ∈ (a,b) uses the cancellation K3) in the first variable to replace ∫_I by the complementary tails, then K1) again (L369-L372); all first-variable uses are licensed by K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelGridBound.lean:FourierHaarMultipliers.norm_setIntegral_Ico_le_decay
LEAN_NOTE: constant 2*mu/delta; Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: The only place K3) (cancellation) enters this closure. The internal tail estimate ∫_a^∞ μ2^m(1+2^m|u−t|)^{-(1+δ)}du ≲ (1+2^m|t−a|)^{-δ} is routine calculus kept inside this node. Half-open vs open interval endpoints are measure-zero immaterial for the integral; the Lean statement should take a, b with a ≤ b.

NODE: s-grid-endpoints
KIND: step
TITLE: Endpoints of I_n(x) and I_{n-1}(x) lie in 2^{-n}ℤ; hence their distance to t dominates d_n(t)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L374-L375
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L374-L375
CONTRACT_ID: paper.s_grid_endpoints
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x, t ∈ ℝ, each endpoint e of I_n(x) or I_{n-1}(x)
SOURCE_CONCLUSION: every endpoint e of I_n(x) and of I_{n-1}(x) satisfies e ∈ 2^{-n}ℤ, so |t − e| ≥ d_n(t) and min over the endpoints of each interval is ≥ d_n(t)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-left, d-dyadic-interval, d-grid-distance
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-left | Fourier_Haar_Multiplers.tex#S2@L374-L374 | dyadicLeft n x ∈ 2^{-n}ℤ is the source of the grid membership (and dyadicLeft (n-1) x ∈ 2^{-n+1}ℤ ⊂ 2^{-n}ℤ)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L374-L374 | the endpoints in question are those of I_n(x) and I_{n-1}(x)
EDGE: d-grid-distance | Fourier_Haar_Multiplers.tex#S2@L374-L379 | d_n(t) is the infimum over the grid, hence ≤ ∣t − e∣ for grid points e
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelGridBound.lean:FourierHaarMultipliers.gridDist_le_abs_sub_dyadicLeft
LEAN_NOTE: with gridDist_le_abs_sub_dyadicRight and the two _pred variants (one lemma per endpoint); Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: Split out because it is exactly the kind of grid fact the frozen dyadicLeft anchor exists to support; it is the bridge from e-y22's endpoint-distance bound to e-y13's d_n bound.

NODE: e-y13
KIND: display
TITLE: Grid-distance kernel bound (y13): |K_{h,n}(x,t)| ≲ 2^n (1+2^{n+h} d_n(t))^{-δ}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L376-L379
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L374-L376
CONTRACT_ID: paper.e_y13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (K4) suffices via e-y22)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x ∈ ℝ, ∀ t ∈ ℝ
SOURCE_CONCLUSION: |K_{h,n}(x,t)| ≲ 2^n / (1 + 2^{n+h} d_n(t))^δ
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-y22, s-grid-endpoints, d-transition-kernel, d-grid-distance, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: e-y22 | Fourier_Haar_Multiplers.tex#S2@L374-L375 | y22 is applied to each of the two integrals in the y19 formula
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L374-L375 | y22 is instantiated at the concrete intervals I = I_n(x) and I = I_{n-1}(x) (global review finding 1)
EDGE: s-grid-endpoints | Fourier_Haar_Multiplers.tex#S2@L374-L374 | replaces min{∣t−a∣,∣t−b∣} for each interval by d_n(t), since all endpoints lie in 2^{-n}ℤ
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L375-L377 | the triangle inequality on the two normalized terms of y19 produces the factor 2^n (= 2^{n-1}+2^n up to the implied constant)
EDGE: d-grid-distance | Fourier_Haar_Multiplers.tex#S2@L377-L379 | d_n appears in the conclusion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelGridBound.lean:FourierHaarMultipliers.norm_transitionKernel_le_gridDist
LEAN_NOTE: constant 3*mu/delta; Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: Valid for all t ∈ ℝ and all h ∈ ℤ; consumed only on the near field in the h ≥ 0 Hölder step (s-u56 via s-dn-count).

NODE: s-annuli
KIND: step
TITLE: Near/far decomposition: dilates J_k = 2^k J_0 and the split ∫ = A + B
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L416-L421
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L416-L418
CONTRACT_ID: paper.s_annuli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g locally integrable (the lintegral form needs only measurability)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x ∈ ℝ, ∀ k ≥ 1
SOURCE_CONCLUSION: With J_k = 2^k J_0 (k ≥ 1): x ∈ I_{n-1}(x) ⊆ J_0 ⊆ J_1 ⊆ ⋯ ; |J_0| = 18·2^{-n} (recalled at L416) and |J_k| ∼ 2^{k-n}; |t−x| ≳ 2^{k-n} for t ∈ J_k ∖ J_{k-1}; ⋃_k J_k = ℝ; and ∫_ℝ |K_{h,n}(x,t)||g(t)| dt = ∫_{J_0} + Σ_{k≥1} ∫_{J_k∖J_{k-1}} =: A + B (ℝ≥0∞-valued, lintegral additivity over the disjoint decomposition)
CONSTANT_SCOPE: absolute constants (comparability of |J_k| and the distance floor)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-near-field, d-transition-kernel, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L416-L417 | J_k is built as the concentric dilate 2^k J_0 of the near field
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L419-L421 | the decomposed integrand is ∣K_{h,n}(x,·)∣∣g∣
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L416-L418 | x ∈ I_{n-1}(x) ⊆ J_0 (center distance ≤ 2^{-n}) underlies the floor ∣t−x∣ ≳ 2^{k-n} on J_k ∖ J_{k-1} and the membership x ∈ J_0 ⊆ J_k consumed by s-y15a, s-y7, s-u56
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Annuli.lean:FourierHaarMultipliers.iUnion_annulus_eq_compl_nearField (with the nearFieldDilate API; the packaged form lintegral_eq_nearField_add_tsum_annuli is proved but not consumed by the root)
LEAN_NOTE: exact-equality decomposition; annuli indexed nearFieldDilate (k+1) \ nearFieldDilate k with floor 8*2^k*2^(-n); orchestrator-verified sorry-free build + axiom audit 2026-12-12
NOTE: Construction node (dyadic annuli around x at scale 2^{-n}); its outputs (A, B, measure and distance facts) are consumed by s-y15a, s-y15, s-y7, s-u56 and recombined in the root.

NODE: s-y15a
KIND: step
TITLE: Case h < 0, near field (y15a): A ≲ 2^{-|h|} M g(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L424-L426
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L423-L426
CONTRACT_ID: paper.s_y15a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h < 0; g locally integrable with M g(x) < ∞ (or ℝ≥0∞-valued unconditionally)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h < 0, ∀ x ∈ ℝ
SOURCE_CONCLUSION: A = ∫_{J_0} |K_{h,n}(x,t)||g(t)| dt ≲ 2^{n+h} ∫_{J_0}|g| ≲ 2^h M g(x) = 2^{-|h|} M g(x)
CONSTANT_SCOPE: implied constant depends on (μ) only (18·(trivbd constant))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-trivbd, s-annuli, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: e-trivbd | Fourier_Haar_Multiplers.tex#S2@L423-L425 | the kernel on J_0 is bounded by 2^{n+h} via trivbd
EDGE: s-annuli | Fourier_Haar_Multiplers.tex#S2@L420-L425 | A is the J_0-piece of the decomposition; ∣J_0∣ = 18·2^{-n} ∼ 2^{-n}
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L425-L425 | the average of ∣g∣ over (an interval containing) J_0 ∋ x is dominated by M g(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/PointwiseNeg.lean:FourierHaarMultipliers.Internal.setLIntegral_nearField_transitionKernel_le
LEAN_NOTE: holds for every h; constant 38*mu; Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: The geometric gain here is 2^{-|h|} (exponent 1), one of the three terms in c = min{δ/2, 1, 1/q'}.

NODE: s-approx-id
KIND: claim
TITLE: Approximate-identity domination: ∫ 2^m |g(t)| (1+2^m|x−t|)^{-(1+δ)} dt ≲ M g(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L427-L432
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L427-L428
CONTRACT_ID: paper.s_approx_id
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0; g locally integrable (ℝ≥0∞-valued form)
SOURCE_QUANTIFIERS: ∀ m ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: ∫_ℝ 2^m |g(t)| / (1+2^m|x−t|)^{1+δ} dt ≲ M g(x)
CONSTANT_SCOPE: implied constant depends on (δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L431-L431 | the conclusion is domination by M g(x) = M_1 g(x); the standard proof decomposes ℝ into annuli of scale 2^{j-m} around x and bounds each annular average by M g(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ApproxIdentity.lean:FourierHaarMultipliers.lintegral_enorm_mul_decay_le_maximalFunction
LEAN_NOTE: SOURCE_GAP discharged in Lean; explicit witness C = ofReal(2^(2+delta))*(1-ofReal(2^(-delta)))^-1; orchestrator-verified 2026-12-12
NOTE: SOURCE_GAP: asserted inline without proof at L427-L428 ("…integrable approximate identity of scale 2^{-(n+h)} because δ > 0"); standard radial-majorant/maximal-function domination, a plausible independent Lean lemma (possibly in Mathlib in some form — NOT checked, per constraints). Kept KIND claim rather than EXTERNAL since no bibliographic citation is given.

NODE: s-y15
KIND: step
TITLE: Case h < 0, far field (y15): B ≲ 2^{-|h|δ} M g(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L429-L432
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L427-L432
CONTRACT_ID: paper.s_y15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h < 0; g locally integrable (ℝ≥0∞ form)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h < 0, ∀ x ∈ ℝ
SOURCE_CONCLUSION: B = Σ_{k≥1} ∫_{J_k∖J_{k-1}} |K_{h,n}(x,t)||g(t)| dt ≲ 2^{hδ} ∫_ℝ 2^{n+h}|g(t)|(1+2^{n+h}|x−t|)^{-(1+δ)} dt ≲ 2^{-|h|δ} M g(x)
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-y14, s-approx-id, s-annuli, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: e-y14 | Fourier_Haar_Multiplers.tex#S2@L427-L430 | on the far field ℝ ∖ J_0 the kernel is bounded by the y14 approximate-identity majorant with prefactor 2^{hδ}
EDGE: s-approx-id | Fourier_Haar_Multiplers.tex#S2@L430-L431 | the majorant integral at scale m = n+h is dominated by M g(x)
EDGE: s-annuli | Fourier_Haar_Multiplers.tex#S2@L420-L420 | B is the ℝ ∖ J_0 piece of the decomposition (every t in B's domain satisfies t ∉ J_0, licensing e-y14)
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L431-L431 | conclusion stated against M g(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/PointwiseNeg.lean:FourierHaarMultipliers.Internal.setLIntegral_compl_nearField_transitionKernel_le_of_neg
LEAN_NOTE: Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: Gain 2^{-|h|δ}; combined with s-y15a at L433 the h < 0 case yields 2^{-|h|min{δ,1}} M g(x) ≤ γ^{|h|} M_q g(x) (combination folded into the root).

NODE: s-y7
KIND: step
TITLE: Case h ≥ 0, far field (y7): B ≲ 2^{-hδ/2} M g(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L436-L442
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L435-L443
CONTRACT_ID: paper.s_y7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h ≥ 0; g locally integrable (ℝ≥0∞ form)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h ≥ 0, ∀ x ∈ ℝ
SOURCE_CONCLUSION: B ≲ 2^{-nδ} 2^{-hδ/2} Σ_{k≥1} 2^{-(k-n)(1+δ)} ∫_{J_k}|g| ≲ 2^{-hδ/2} M g(x), using Σ_{k≥1} 2^{-(k-n)δ} ≲ 2^{nδ}
CONSTANT_SCOPE: implied constant depends on (μ, δ) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-y12, s-annuli, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: e-y12 | Fourier_Haar_Multiplers.tex#S2@L435-L437 | on each annulus J_k ∖ J_{k-1} ⊂ ℝ ∖ J_0 the kernel is bounded by the y12 power decay
EDGE: s-annuli | Fourier_Haar_Multiplers.tex#S2@L435-L439 | uses ∣J_k∣ ∼ 2^{k-n} and ∣t−x∣ ≳ 2^{k-n} on J_k ∖ J_{k-1}, and that B is the sum over the annuli
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L439-L439 | the average ∣J_k∣^{-1}∫_{J_k}∣g∣ over the interval J_k ∋ x is dominated by M g(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/PointwiseFar.lean:FourierHaarMultipliers.Internal.setLIntegral_compl_nearField_transitionKernel_le_of_nonneg
LEAN_NOTE: Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: The geometric series Σ_{k≥1} 2^{-(k-n)δ} ≲ 2^{nδ} (L443) is routine and kept internal. Gain 2^{-hδ/2}, matching the δ/2 term in c.

NODE: s-dn-count
KIND: step
TITLE: Grid-distance counting on J_0: ∫_{J_0} (1+2^{n+h} d_n(t))^{-q'δ} dt ≲ 2^{-(n+h)}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L450-L452
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L448-L449
CONTRACT_ID: paper.s_dn_count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q > 1 with q'δ ≥ 2 (rendered 2(q-1) ≤ δq); in fact only q'δ > 1 is used here
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h ∈ ℤ (used with h ≥ 0), ∀ x ∈ ℝ
SOURCE_CONCLUSION: ∫_{J_0} dt/(1+2^{n+h} d_n(t))^{q'δ} ≲ ∫_0^∞ ds/(1+2^{n+h}s)^{q'δ} ≲ 2^{-(n+h)}
CONSTANT_SCOPE: implied constant depends on (δ, q) only (36 × the tail-integral constant 1/(q'δ−1))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-grid-distance, d-near-field
ROUTES: -
ROUTE_FOR: -
EDGE: d-grid-distance | Fourier_Haar_Multiplers.tex#S2@L448-L449 | the counting argument: d_n restricted to J_0 attains each value in [0, 2^{-n-1}] at most 36 times (layer-cake / piecewise-linear change of variables)
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L448-L448 | uses that J_0 is a union of 18 dyadic intervals of length 2^{-n} (two monotone branches of d_n per interval, hence the 36)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/GridCounting.lean:FourierHaarMultipliers.setLIntegral_nearField_one_add_gridDist_rpow_neg_le
LEAN_NOTE: constant 36/(rho-1), rho > 1; Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: Nontrivial counting/change-of-variable step; the tail-integral condition is q'δ > 1, which follows from the lemma's hypothesis q'δ ≥ 2 > 1 (L449). Candidate Lean shape: on each half of each constituent dyadic interval, d_n(t) equals a linear function, reducing to the one-variable tail integral.

NODE: s-u56
KIND: step
TITLE: Case h ≥ 0, near field (u56): Hölder + y13 give A ≲ 2^{-h/q'} M_q(g)(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L454-L456
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L443-L456
CONTRACT_ID: paper.s_u56
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4); h ≥ 0; q > 1 with q'δ ≥ 2 (2(q-1) ≤ δq); g ∈ L^q_loc (ℝ≥0∞ form)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ h ≥ 0, ∀ x ∈ ℝ; m = n+h
SOURCE_CONCLUSION: A ≤ (∫_{J_0}|g|^q)^{1/q} (∫_{J_0}|K_{h,n}(x,t)|^{q'} dt)^{1/q'} ≲ 2^{-n/q} M_q(g)(x) · 2^n · 2^{-m/q'} = 2^{-h/q'} M_q(g)(x), using 1/q + 1/q' = 1
CONSTANT_SCOPE: implied constant depends on (μ, δ, q)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-y13, s-dn-count, s-annuli, d-maximal-function, d-near-field
ROUTES: -
ROUTE_FOR: -
EDGE: e-y13 | Fourier_Haar_Multiplers.tex#S2@L443-L446 | the q'-norm of the kernel on J_0 is bounded by inserting the y13 majorant 2^n(1+2^{n+h}d_n(t))^{-δ}, giving the integrand 2^{nq'}(1+2^{n+h}d_n(t))^{-q'δ}
EDGE: d-near-field | Fourier_Haar_Multiplers.tex#S2@L443-L446 | ∣J_0∣ = 18·2^{-n} ∼ 2^{-n} (L443) gives (∫_{J_0}∣g∣^q)^{1/q} ≤ ∣J_0∣^{1/q} M_q(g)(x) ∼ 2^{-n/q} M_q(g)(x), using x ∈ J_0 (via x ∈ I_{n-1}(x), from s-annuli/d-dyadic-interval)
EDGE: s-dn-count | Fourier_Haar_Multiplers.tex#S2@L450-L453 | evaluates ∫_{J_0}(1+2^{n+h}d_n(t))^{-q'δ} dt ≲ 2^{-(n+h)}, yielding the factor 2^n·2^{-m/q'} at L455
EDGE: s-annuli | Fourier_Haar_Multiplers.tex#S2@L445-L445 | A is the J_0-piece of the decomposition; Hölder (exponents q, q') is applied on J_0
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L446-L446 | (∫_{J_0}∣g∣^q)^{1/q} ≤ ∣J_0∣^{1/q} M_q(g)(x) ∼ 2^{-n/q} M_q(g)(x) since J_0 ∋ x (uses ∣J_0∣ ∼ 2^{-n}, L443)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/PointwiseNear.lean:FourierHaarMultipliers.Internal.setLIntegral_nearField_transitionKernel_le_rpow
LEAN_NOTE: holds for every h; Sonnet worker proof; orchestrator-verified sorry-free build, pinned-statement match and axiom audit 2026-12-12
NOTE: Covers the Hölder application (L444-L447) and the exponent bookkeeping 2^{-n/q}·2^n·2^{-m/q'} = 2^{-h/q'} (L453-L455). Gain 2^{-h/q'}, the 1/q' term in c. Hölder's inequality itself is treated as ambient library material, not a node.

NODE: s-mq-mono
KIND: claim
TITLE: Monotonicity M ≤ M_q for q ≥ 1
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L457-L457
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L457-L457
CONTRACT_ID: paper.s_mq_mono
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 ≤ q < ∞
SOURCE_QUANTIFIERS: ∀ g, ∀ x ∈ ℝ
SOURCE_CONCLUSION: M g(x) ≤ M_q g(x) (pointwise, constant 1; Hölder/Jensen on each averaging interval)
CONSTANT_SCOPE: none (constant 1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L457-L457 | both sides are instances of the maximalFunction definition; the comparison is per-interval Jensen
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MaximalFunctionAPI.lean:FourierHaarMultipliers.maximalFunction_one_le
LEAN_NOTE: SOURCE_GAP discharged in Lean (M_1 <= M_q for 1 <= q, AEMeasurable g); orchestrator-verified 2026-12-12
NOTE: SOURCE_GAP: recalled without proof at L457 ("recalling M ≤ M_q") and used implicitly in the h < 0 combination at L433; per-interval Jensen/Hölder, constant 1. Standard; may exist in Mathlib — NOT checked, per constraints.

NODE: l-pointwise
KIND: lemma
TITLE: Lemma 2.3 (pointwise): ∫ |K_{h,n}(x,t)||g(t)| dt ≲ γ^{|h|} M_q(g)(x) with γ = 2^{-min{δ/2,1,1/q'}}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L405-L414
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L415-L458
CONTRACT_ID: paper.l_pointwise
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); q > 1 with q'δ ≥ 2 where q' = q/(q-1) (rendered 2(q-1) ≤ δq); g ∈ L^q_loc(ℝ) with finite right-hand side (in the frozen ℝ≥0∞/lintegral rendering the finiteness proviso is vacuous)
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ, ∀ n, h ∈ ℤ
SOURCE_CONCLUSION: ∫_ℝ |K_{h,n}(x,t)| |g(t)| dt ≲ γ^{|h|} M_q(g)(x) (ℝ≥0∞-valued via lintegral), with γ = 2^{-c}, c = min{δ/2, 1, 1/q'} explicit
CONSTANT_SCOPE: implied constant depends on (μ, δ, q) only
FROZEN_FILE: FourierHaarMultipliers/Frozen/PointwiseLemma.lean
FROZEN_DECL: FourierHaarMultipliers.transitionKernel_lintegral_le
FROZEN_ANCHOR_ID: pointwise_lemma_v1
FROZEN_ABI_SHA256: 5a60e5e13fc8004ee9b253a9d78db7b5803b5793e23ad84fd7698036d0dc176c
DEPS: d-kernel-conditions, d-transition-kernel, d-maximal-function, s-annuli, s-y15a, s-y15, s-y7, s-u56, s-mq-mono
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L406-L406 | statement premise: {K_n} satisfies K1)-K4)
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L409-L409 | the left-hand side integrates ∣K_{h,n}(x,·)∣
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L409-L409 | the right-hand side is γ^{∣h∣} M_q(g)(x)
EDGE: s-annuli | Fourier_Haar_Multiplers.tex#S2@L416-L421 | the proof opens by decomposing the integral as A + B over J_0 and the annuli J_k ∖ J_{k-1}
EDGE: s-y15a | Fourier_Haar_Multiplers.tex#S2@L423-L433 | case h < 0: near-field bound A ≲ 2^{-∣h∣} M g(x), summed at L433
EDGE: s-y15 | Fourier_Haar_Multiplers.tex#S2@L427-L433 | case h < 0: far-field bound B ≲ 2^{-∣h∣δ} M g(x), summed at L433
EDGE: s-y7 | Fourier_Haar_Multiplers.tex#S2@L435-L457 | case h ≥ 0: far-field bound B ≲ 2^{-hδ/2} M g(x), combined at L457
EDGE: s-u56 | Fourier_Haar_Multiplers.tex#S2@L443-L457 | case h ≥ 0: near-field bound A ≲ 2^{-h/q'} M_q(g)(x), combined at L457
EDGE: s-mq-mono | Fourier_Haar_Multiplers.tex#S2@L433-L457 | both case combinations upgrade M g(x) to M_q(g)(x) via M ≤ M_q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/PointwiseLemma.lean:FourierHaarMultipliers.transitionKernel_lintegral_le
LEAN_NOTE: SEALED 2026-12-12 (pointwise_lemma_v1), provider Internal/PointwiseLemma.lean; independent seal audit docs/SEAL-AUDIT-PHASE1-2026-12-12.md PASS; axioms propext, Classical.choice, Quot.sound; kernel replay of all modules passed
NOTE: The final assembly folded into this node: the sign case split h < 0 vs h ≥ 0, and the exponent comparisons 2^{-|h|min{δ,1}} ≤ γ^{|h|}, 2^{-hδ/2} ≤ γ^h, 2^{-h/q'} ≤ γ^h with the explicit γ = 2^{-min{δ/2,1,1/q'}} (L412-L413, L433, L457) — routine monotone-exponent algebra. The "In particular |T_{h,n}g(x)| ≲ γ^{|h|}M_q(g)(x)" sentence (L411-L412) is NOT part of the frozen kernel-level ABI (transitionKernel_lintegral_le); it is the separate root l-pointwise-op (ruling R11; the constants of the two anchors are chosen independently), which consumes the operator identity e-repn (L301-L309).

NODE: d-kernel-operator
KIND: definition
TITLE: Kernel operators U_n f(x) = ∫ K_n(x,y) f(y) dy (y26)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L277-L280
PROOF_SOURCE: -
CONTRACT_ID: paper.U_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family {K_n} (data only)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: U_n f(x) = ∫_ℝ K_n(x,y) f(y) dy, integration in the second kernel variable
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/KernelOperator.lean
FROZEN_DECL: FourierHaarMultipliers.kernelOperator
FROZEN_ANCHOR_ID: kernel_operator_v1
FROZEN_ABI_SHA256: 2be163bb4241b666a62beb2501ee27fe691d15281ab696e8fee2e099b4433832
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/KernelOperator.lean:FourierHaarMultipliers.kernelOperator
LEAN_NOTE: sealed frozen definition (kernel_operator_v1)
NOTE: The source uses U_n on L^p, 1 ≤ p ≤ ∞ (L281), where the integral converges. Ruling R8: a divergent integral has the value 0.

NODE: d-haar-average
KIND: definition
TITLE: Haar averaging operators H_n (r15)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
PROOF_SOURCE: -
CONTRACT_ID: paper.H_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f locally integrable (implicit)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: H_n f(x) = |I_n(x)|^{-1} ∫_{I_n(x)} f(t) dt, with |I_n(x)| = 2^{-n}
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarAverage.lean
FROZEN_DECL: FourierHaarMultipliers.haarAverage
FROZEN_ANCHOR_ID: haar_average_v1
FROZEN_ABI_SHA256: 9ea56cb814de8827c627b22a5b8235e896927166084f2eb0b5ea3742ff98f32a
DEPS: d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L287-L289 | the average is taken over I_n(x), whose length is 2^{-n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarAverage.lean:FourierHaarMultipliers.haarAverage
LEAN_NOTE: sealed frozen definition (haar_average_v1)
NOTE: Ruling R8: a divergent integral has the value 0.

NODE: d-haar-difference
KIND: definition
TITLE: Haar difference operators ΔH_n = H_n − H_{n−1} (r15)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f locally integrable (implicit)
SOURCE_QUANTIFIERS: ∀ n ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: ΔH_n f(x) = H_n f(x) − H_{n−1} f(x)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarDifference.lean
FROZEN_DECL: FourierHaarMultipliers.haarDifference
FROZEN_ANCHOR_ID: haar_difference_v1
FROZEN_ABI_SHA256: d923c29668e85f478a07e4f7d4b43630e922606d48cb2cfa0416e019b4ff02a0
DEPS: d-haar-average
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L287-L287 | ΔH_n is the difference of two consecutive averages H_n, H_{n−1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarDifference.lean:FourierHaarMultipliers.haarDifference
LEAN_NOTE: sealed frozen definition (haar_difference_v1)
NOTE: The remark that ΔH_n is an orthogonal projection (L289-L290) is not part of this node.

NODE: d-transition-operator
KIND: definition
TITLE: Transition operators T_{h,n} = ΔH_n ∘ U_{n+h} (Thn)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L291-L293
PROOF_SOURCE: -
CONTRACT_ID: paper.T_hn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family {K_n} (data only)
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: T_{h,n} f(x) = ΔH_n(U_{n+h} f)(x)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TransitionOperator.lean
FROZEN_DECL: FourierHaarMultipliers.transitionOperator
FROZEN_ANCHOR_ID: transition_operator_v1
FROZEN_ABI_SHA256: 05a0cf0953819bf2cad1174ba6c75885767dff0107736243971c6ea91998fd0f
DEPS: d-haar-difference, d-kernel-operator
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L293-L293 | the outer operator of the composition is ΔH_n
EDGE: d-kernel-operator | Fourier_Haar_Multiplers.tex#S2@L293-L293 | the inner operator of the composition is U_{n+h}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TransitionOperator.lean:FourierHaarMultipliers.transitionOperator
LEAN_NOTE: sealed frozen definition (transition_operator_v1)
NOTE: The sum T_h over n (y1, L294) is not part of this node.

NODE: e-repn
KIND: display
TITLE: Integral representation (repn): T_{h,n} f(x) = ∫ K_{h,n}(x,t) f(t) dt
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L309
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L309
CONTRACT_ID: paper.e_repn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); f in the domain of T_{h,n}: no condition is displayed at L301-L309, L281 names L^p, 1 ≤ p ≤ ∞, and L411-L412 uses T_{h,n} g for g with M_q(g)(x) < ∞; normalized by ruling R12 to f a.e.-measurable with ∫ |f(t)|(1+|t|)^{-1-δ} dt < ∞, which contains both cases
SOURCE_QUANTIFIERS: ∀ n, h ∈ ℤ, ∀ x ∈ ℝ
SOURCE_CONCLUSION: T_{h,n} f(x) = ∫_ℝ K_{h,n}(x,t) f(t) dt, with K_{h,n} given by (y19)
CONSTANT_SCOPE: none (exact identity)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-transition-operator, d-haar-difference, d-haar-average, d-kernel-operator, d-dyadic-interval, d-transition-kernel, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: d-transition-operator | Fourier_Haar_Multiplers.tex#S2@L303-L303 | the left side is T_{h,n} f(x)
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L307-L307 | the two terms of the kernel are the terms H_n and H_{n−1} of ΔH_n
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L307-L307 | H_n and H_{n−1} are opened to averages over I_n(x) and I_{n−1}(x), which are interchanged with the integral in t
EDGE: d-kernel-operator | Fourier_Haar_Multiplers.tex#S2@L303-L307 | U_{n+h} f(u) is opened to ∫ K_{n+h}(u,t) f(t) dt
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L307-L308 | the interchange is on I_k(x) × ℝ, k = n, n−1, with ∣I_k(x)∣ = 2^{-k} finite
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S2@L305-L309 | the kernel on the right is the one displayed in (y19)
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L303-L308 | K1) and joint measurability make K_{n+h}(u,t) f(t) absolutely integrable on I_k(x) × ℝ, k = n, n−1, which licenses the interchange
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelRepresentation.lean:FourierHaarMultipliers.transitionOperator_eq_integral
LEAN_NOTE: at every x under the weighted hypothesis of ruling R12; .lintegral_weight_ne_top_of_memLp supplies it for L^p, 1 ≤ p ≤ ∞; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: SOURCE_GAP: asserted without proof at L301-L309; the missing step is Fubini on I_k(x) × ℝ for k = n, n−1. Ruling R12: proved as an ordinary theorem, not frozen, for a.e.-measurable f with ∫ |f(t)|(1+|t|)^{-1-δ} dt < ∞, which contains every L^p, 1 ≤ p ≤ ∞, at every x.

NODE: s-op-convergence
KIND: step
TITLE: If M_q(g)(x) < ∞ then g satisfies the integrability hypothesis of (repn)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L410-L412
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L411-L412
CONTRACT_ID: paper.s_op_convergence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0; q > 1; g a.e.-measurable with M_q(g)(x) < ∞ at one point x
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ
SOURCE_CONCLUSION: ∫ |g(t)| (1+|t|)^{-1-δ} dt < ∞, which is the hypothesis on f in e-repn
CONSTANT_SCOPE: none (finiteness only)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-approx-id, s-mq-mono, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: s-approx-id | Fourier_Haar_Multiplers.tex#S2@L410-L412 | with m = 0 the approximate-identity domination bounds ∫ ∣g(t)∣(1+∣x−t∣)^{-1-δ} dt by M g(x)
EDGE: s-mq-mono | Fourier_Haar_Multiplers.tex#S2@L410-L412 | M g(x) ≤ M_q g(x) transfers the finiteness from M_q to M
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L410-L411 | the hypothesis is finiteness of M_q(g)(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelRepresentation.lean:FourierHaarMultipliers.lintegral_weight_ne_top_of_maximalFunction_ne_top
LEAN_NOTE: stated for q = 1; maximalFunction_one_le passes from M_q to M; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the sentence beginning 'In particular' (L411-L412) applies T_{h,n} to a g that is only in L^q_loc with M_q(g)(x) < ∞, and does not say why T_{h,n} g(x) is defined. The change of centre from x to 0 in the weight is routine.

NODE: l-pointwise-op
KIND: lemma
TITLE: Lemma 2.3 (pointwise), 'In particular': |T_{h,n} g(x)| ≲ γ^{|h|} M_q(g)(x)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L405-L414
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L411-L412
CONTRACT_ID: paper.l_pointwise_operator
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); q > 1 with q'δ ≥ 2 where q' = q/(q-1) (rendered 2(q-1) ≤ δq); g ∈ L^q_loc(ℝ) with finite right-hand side
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ, ∀ n, h ∈ ℤ
SOURCE_CONCLUSION: |T_{h,n} g(x)| ≲ γ^{|h|} M_q(g)(x) with γ = 2^{-c}, c = min{δ/2, 1, 1/q'}
CONSTANT_SCOPE: implied constant depends on (μ, δ, q) only
FROZEN_FILE: FourierHaarMultipliers/Frozen/TransitionOperatorBound.lean
FROZEN_DECL: FourierHaarMultipliers.eNorm_transitionOperator_le
FROZEN_ANCHOR_ID: pointwise_operator_v1
FROZEN_ABI_SHA256: 25ca90b5e7f6842efbc25ba66c08143b88a4376b10c1dd0c0f4b9acf8b1ed0ee
DEPS: d-kernel-conditions, d-transition-operator, d-maximal-function, e-repn, l-pointwise, s-op-convergence
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S2@L406-L406 | statement premise: {K_n} satisfies K1)-K4)
EDGE: d-transition-operator | Fourier_Haar_Multiplers.tex#S2@L412-L412 | the left side is ∣T_{h,n} g(x)∣
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L412-L412 | the right side is γ^{∣h∣} M_q(g)(x)
EDGE: e-repn | Fourier_Haar_Multiplers.tex#S2@L411-L412 | T_{h,n} g(x) is written as the integral of K_{h,n}(x,t) g(t), so its modulus is at most the left side of (point)
EDGE: l-pointwise | Fourier_Haar_Multiplers.tex#S2@L411-L412 | the integral of ∣K_{h,n}(x,t)∣∣g(t)∣ is bounded by the kernel half of the lemma
EDGE: s-op-convergence | Fourier_Haar_Multiplers.tex#S2@L410-L412 | finiteness of M_q(g)(x) is what makes (repn) applicable to g
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TransitionOperatorBound.lean:FourierHaarMultipliers.eNorm_transitionOperator_le
LEAN_NOTE: sealed (pointwise_operator_v1), provider Internal/TransitionOperatorBound.lean; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: Ruling R11: second of the two anchors for Lemma 2.3; constants are chosen independently in the two anchors.

NODE: d-coord-maximal
KIND: definition
TITLE: M_q acting in the variable x_j of a function on ℝ^d
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L381-L387
PROOF_SOURCE: -
CONTRACT_ID: paper.M_q_coord
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 ≤ q < ∞
SOURCE_QUANTIFIERS: ∀ j, ∀ x ∈ ℝ^d
SOURCE_CONCLUSION: the value at x_j of the one-dimensional M_q applied to the slice s ↦ f(x_1, …, s, …, x_d), with s in position j; values in [0,∞]
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/CoordMaximalFunction.lean
FROZEN_DECL: FourierHaarMultipliers.coordMaximalFunction
FROZEN_ANCHOR_ID: coord_maximal_function_v1
FROZEN_ABI_SHA256: a52782f255c67d6d1da2199bf003c035277d413846567bae21ef7150a1ce2891
DEPS: d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L385-L387 | 'iterating the one-dimensional operators M_q in each coordinate': each step is the one-dimensional M_q on a slice
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/CoordMaximalFunction.lean:FourierHaarMultipliers.coordMaximalFunction
LEAN_NOTE: sealed frozen definition (coord_maximal_function_v1)
NOTE: Ruling R7: acts on ℝ≥0∞-valued functions, because the inner operators of the iteration may take the value ∞.

NODE: d-strong-maximal
KIND: definition
TITLE: Strong maximal operator M_q^S, the iteration of M_q over the coordinates
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L385-L387
PROOF_SOURCE: -
CONTRACT_ID: paper.M_q_S
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 ≤ q < ∞
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ^d
SOURCE_CONCLUSION: M_q^S f = M_q^{(1)}(M_q^{(2)}( … M_q^{(d)}(|f|) … )), first coordinate outermost
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/StrongMaximalFunction.lean
FROZEN_DECL: FourierHaarMultipliers.strongMaximalFunction
FROZEN_ANCHOR_ID: strong_maximal_function_v1
FROZEN_ABI_SHA256: c7a140045f044c460b734f51e9ec7b72282fcfca4e5739d7a04ef8f8f83f9b37
DEPS: d-coord-maximal
ROUTES: -
ROUTE_FOR: -
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S2@L385-L387 | M_q^S is the iteration of the coordinate operators
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/StrongMaximalFunction.lean:FourierHaarMultipliers.strongMaximalFunction
LEAN_NOTE: sealed frozen definition (strong_maximal_function_v1)
NOTE: Ruling R6 fixes the order of iteration, which the source leaves open.

NODE: d-tensor-kernel
KIND: definition
TITLE: Product kernel K_{𝐡,𝐧}(𝐱,𝐭) = ∏_j K_{h_j,n_j}(x_j,t_j) (prodker)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L483-L486
PROOF_SOURCE: -
CONTRACT_ID: paper.K_hn_tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family {K_n} (data only)
SOURCE_QUANTIFIERS: ∀ 𝐧, 𝐡 ∈ ℤ^d, ∀ 𝐱, 𝐭 ∈ ℝ^d
SOURCE_CONCLUSION: K_{𝐡,𝐧}(𝐱,𝐭) = ∏_{j=1}^d K_{h_j,n_j}(x_j,t_j)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TensorTransitionKernel.lean
FROZEN_DECL: FourierHaarMultipliers.tensorTransitionKernel
FROZEN_ANCHOR_ID: tensor_transition_kernel_v1
FROZEN_ABI_SHA256: d2ace6b514cb9a94ad47b356047e9e93f813c91e2a1a2c0da4de471cde9dd974
DEPS: d-transition-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L485-L485 | the factors are the one-dimensional transition kernels
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TensorTransitionKernel.lean:FourierHaarMultipliers.tensorTransitionKernel
LEAN_NOTE: sealed frozen definition (tensor_transition_kernel_v1)
NOTE: Ruling R10: the product formula is the definition. That it is the kernel of ΔH_𝐧 ∘ U_{𝐧+𝐡} (L477-L483) is not part of this node; it is s-kernel-band-ops (c).

NODE: s-enn-transfer
KIND: step
TITLE: Transfer of a one-dimensional kernel bound from ℂ-valued to [0,∞]-valued functions
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
CONTRACT_ID: paper.s_enn_transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q > 0; a kernel k, a point x and a constant B ≠ 0 with ∫ |k(t)||g(t)| dt ≤ B M_q(g)(x) for every measurable g : ℝ → ℂ
SOURCE_QUANTIFIERS: ∀ measurable φ : ℝ → [0,∞]
SOURCE_CONCLUSION: ∫ |k(t)| φ(t) dt ≤ B M_q(φ)(x), where M_q(φ)(x) = sup_{I ∋ x} (|I|^{-1} ∫_I φ^q)^{1/q}, i.e. (r24) with |f| replaced by the [0,∞]-valued φ (ruling R7)
CONSTANT_SCOPE: none (same B)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | both sides are stated with the one-dimensional M_q; if M_q(φ)(x) < ∞ then φ < ∞ a.e. and φ may be replaced by a ℂ-valued function
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MaximalFunctionENNReal.lean:FourierHaarMultipliers.lintegral_eNorm_mul_le_eMaximalFunction
LEAN_NOTE: M_q of a [0,∞]-valued function is eMaximalFunction; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: SOURCE_GAP: 'iterating Lemma 2.3 in each variable' (L487) applies the lemma to functions that are themselves maximal functions and may take the value ∞; the lemma is stated for g ∈ L^q_loc.

NODE: s-ms-measurable
KIND: step
TITLE: Measurability of the inner iterated maximal function in an outer variable
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
CONTRACT_ID: paper.s_ms_measurable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q > 0; α a measurable space
SOURCE_QUANTIFIERS: ∀ measurable Φ : α × ℝ^d → [0,∞]
SOURCE_CONCLUSION: (s, 𝐱) ↦ M_q^S(Φ(s,·))(𝐱) is measurable on α × ℝ^d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-strong-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the statement is about the iterated operator M_q^S of a function with a parameter
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iterated operator is opened to its coordinate operators, and joint measurability in (s,𝐱) is proved for each of them
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the supremum in (r24) is opened: intervals with rational endpoints suffice, so it is a countable supremum of functions measurable in (s,𝐱)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/StrongMaximalFunctionAPI.lean:FourierHaarMultipliers.measurable_eStrongMaximalFunction
LEAN_NOTE: via rational endpoints (eMaximalFunction_eq_iSup_rat); orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: SOURCE_GAP: needed to apply the one-dimensional lemma in the outer variable s; not mentioned in the source. Lower semicontinuity does not help, since s is a parameter and not a maximal variable.

NODE: s-ms-congr
KIND: step
TITLE: M_q^S(g)(𝐱) depends only on the a.e. class of g, at every 𝐱
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L489
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
CONTRACT_ID: paper.s_ms_congr
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q > 0; φ, ψ : ℝ^d → [0,∞] with φ = ψ a.e. on ℝ^d
SOURCE_QUANTIFIERS: ∀ 𝐱 ∈ ℝ^d
SOURCE_CONCLUSION: M_q^S(φ)(𝐱) = M_q^S(ψ)(𝐱)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-strong-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L489 | the statement is about M_q^S
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iterated operator is opened to its coordinate operators, each of which sees only integrals over one-dimensional slices
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | (r24) is opened: its averages are integrals over intervals, so they do not change when the slice changes on a null set
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/StrongMaximalFunctionAPI.lean:FourierHaarMultipliers.eStrongMaximalFunction_congr_ae
LEAN_NOTE: holds for every real q; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: SOURCE_GAP: not mentioned in the source; slices are null sets, so this needs Fubini and induction on d. It lets a measurable representative replace an a.e.-measurable g.

NODE: s-tensor-iteration
KIND: step
TITLE: Iteration over the coordinates: one-dimensional bounds give the bound for a product kernel
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L490
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
CONTRACT_ID: paper.s_tensor_iteration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q > 0; a point 𝐱 ∈ ℝ^d; measurable kernels k_j on ℝ and constants B, P_j ∈ [0,∞] with ∫ |k_j(t)| φ(t) dt ≤ B P_j M_q(φ)(x_j) for every measurable φ : ℝ → [0,∞], 1 ≤ j ≤ d, with M_q(φ) as in the graph conventions (R7)
SOURCE_QUANTIFIERS: ∀ d, ∀ measurable φ : ℝ^d → [0,∞]
SOURCE_CONCLUSION: ∫_{ℝ^d} ∏_j |k_j(t_j)| φ(𝐭) d𝐭 ≤ B^d (∏_j P_j) M_q^S(φ)(𝐱)
CONSTANT_SCOPE: constant B^d exactly
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function, s-ms-measurable
ROUTES: -
ROUTE_FOR: -
EDGE: d-strong-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L489 | the right side is M_q^S, unfolded one coordinate at a time
EDGE: d-coord-maximal | Fourier_Haar_Multiplers.tex#S3@L487-L489 | the outermost operator of M_q^S is the one-dimensional M_q on the slice in x_1; this matches the bound in one variable to the right side
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the one-dimensional bounds that are iterated have M_q(φ)(x_j) on the right
EDGE: s-ms-measurable | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the inner integral is bounded by a constant times s ↦ M_q^S(φ(s,·))(𝐱'), to which the one-dimensional bound in s is applied
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorIteration.lean:FourierHaarMultipliers.lintegral_prod_eNorm_mul_le
LEAN_NOTE: orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: Tonelli and induction on d, coordinate 0 outermost, matching ruling R6. Tonelli's theorem is ambient library material.

NODE: e-pointd
KIND: display
TITLE: d-dimensional pointwise bound (pointd): ∫ |K_{𝐡,𝐧}(𝐱,𝐭)||g(𝐭)| d𝐭 ≲ γ^{‖𝐡‖₁} M_q^S(g)(𝐱)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L491
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L487
CONTRACT_ID: paper.e_pointd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); q as in (qchoice): q > 1, q'δ ≥ 2 (and q < min{2,p,p'}, which the bound does not use, ruling R9); g a function on ℝ^d on which no condition is displayed (measurability is implicit; the bound is trivial where the right side is ∞)
SOURCE_QUANTIFIERS: ∀ d, ∀ g, ∀ 𝐱 ∈ ℝ^d, ∀ 𝐧, 𝐡 ∈ ℤ^d
SOURCE_CONCLUSION: ∫_{ℝ^d} |K_{𝐡,𝐧}(𝐱,𝐭)||g(𝐭)| d𝐭 ≲ γ^{‖𝐡‖₁} M_q^S(g)(𝐱), ‖𝐡‖₁ = Σ_j |h_j|, with the γ of Lemma 2.3
CONSTANT_SCOPE: implied constant depends on (d, μ, δ, q) only
FROZEN_FILE: FourierHaarMultipliers/Frozen/TensorPointwiseLemma.lean
FROZEN_DECL: FourierHaarMultipliers.tensorTransitionKernel_lintegral_le
FROZEN_ANCHOR_ID: pointd_v1
FROZEN_ABI_SHA256: 92e83f324c737c69983b7ffb8d6c83c02d4f068cd8473336e95e7cc0b6179ab1
DEPS: d-kernel-conditions, d-transition-kernel, d-tensor-kernel, d-strong-maximal, l-pointwise, s-enn-transfer, s-tensor-iteration, s-ms-congr
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L471-L472 | statement premise: the one-dimensional family satisfies K1)-K4)
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L485-L487 | the iteration runs over the factors K_{h_j,n_j}(x_j,·); their measurability in t, a premise of s-tensor-iteration, comes from formula (y19) and the joint measurability of K_{n+h} (R3)
EDGE: d-tensor-kernel | Fourier_Haar_Multiplers.tex#S3@L489-L489 | the left side integrates ∣K_{𝐡,𝐧}(𝐱,·)∣
EDGE: d-strong-maximal | Fourier_Haar_Multiplers.tex#S3@L489-L491 | the right side is M_q^S(g)(𝐱)
EDGE: l-pointwise | Fourier_Haar_Multiplers.tex#S3@L487-L487 | 'iterating Lemma 2.3 in each variable': the one-dimensional bound is the kernel half of the lemma
EDGE: s-enn-transfer | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iteration applies the one-dimensional bound to [0,∞]-valued functions
EDGE: s-tensor-iteration | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the iteration over the coordinates
EDGE: s-ms-congr | Fourier_Haar_Multiplers.tex#S3@L489-L489 | replaces g by a measurable representative on both sides
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TensorPointwiseLemma.lean:FourierHaarMultipliers.tensorTransitionKernel_lintegral_le
LEAN_NOTE: sealed (pointd_v1), provider Internal/TensorPointwiseLemma.lean; orchestrator-verified sorry-free build, pinned type and axiom audit 2026-12-12
NOTE: The constant is C₁^d with C₁ > 0 the constant of l-pointwise; s-enn-transfer is applied with B = C₁γ^{|h_j|} ≠ 0 and s-tensor-iteration with B = C₁, P_j = γ^{|h_j|}. ∏_j γ^{|h_j|} = γ^{‖𝐡‖₁} is routine algebra kept inside this node.

NODE: d-lp-space
KIND: definition
TITLE: The complex space L^p(ℝ^d) (LpSpace)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L498-L499
PROOF_SOURCE: -
CONTRACT_ID: paper.Lp_space
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ and p ∈ [0,∞] (the carrier is defined for every p; the theorems take 1 < p < ∞)
SOURCE_QUANTIFIERS: ∀ d ∈ ℕ, ∀ p
SOURCE_CONCLUSION: LpSpace d p = Lp ℂ p volume over ℝ^d = (Fin d → ℝ) with Lebesgue measure (ruling R13): the a.e.-classes of ℂ-valued functions with finite L^p norm
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/LpSpace.lean
FROZEN_DECL: FourierHaarMultipliers.LpSpace
FROZEN_ANCHOR_ID: lp_space_v1
FROZEN_ABI_SHA256: 23beb7c4b7ff6b5cd47837cf2f0dd4e2885deb7284031283a5ea6786406ff161
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/LpSpace.lean:FourierHaarMultipliers.LpSpace
LEAN_NOTE: sealed anchor lp_space_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R13: d = 0 is allowed and harmless (ℝ^0 is a point of mass 1).

NODE: d-lp-family
KIND: definition
TITLE: A family {S_𝐧}_{𝐧∈ℤ^d} of bounded operators on L^p(ℝ^d) (LpFamily)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L498-L499
PROOF_SOURCE: -
CONTRACT_ID: paper.Lp_family
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p)
SOURCE_QUANTIFIERS: ∀ d, p
SOURCE_CONCLUSION: LpFamily d p = ((Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p): a map 𝐧 ↦ S_𝐧 into the continuous ℂ-linear maps of L^p(ℝ^d)
CONSTANT_SCOPE: none (definition; no norm bound on the family)
FROZEN_FILE: FourierHaarMultipliers/Frozen/LpFamily.lean
FROZEN_DECL: FourierHaarMultipliers.LpFamily
FROZEN_ANCHOR_ID: lp_family_v1
FROZEN_ABI_SHA256: e1506129b17a2d47546dff2bc198493960df69d30f77ae20158cd3163ef840a8
DEPS: d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S3@L498-L499 | the operators act on L^p(ℝ^d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/LpFamily.lean:FourierHaarMultipliers.LpFamily
LEAN_NOTE: sealed anchor lp_family_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R13: an operator on L^p is a continuous linear map of Mathlib's Lp.

NODE: d-tensor-haar-difference
KIND: definition
TITLE: ΔH_𝐧 on ℝ^d: composition of the one-dimensional ΔH_{n_j} in the separate variables (tensorHaarDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L477-L479
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n_tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐧 ∈ ℤ^d; f : ℝ^d → ℂ an arbitrary function (no integrability)
SOURCE_QUANTIFIERS: ∀ 𝐧, ∀ f, ∀ 𝐱 ∈ ℝ^d
SOURCE_CONCLUSION: ΔH_𝐧 f = ΔH_{n_{1}}(ΔH_{n_{2}}(… ΔH_{n_d} f)) where ΔH_{n_j} is the frozen one-dimensional haarDifference applied to the slice s ↦ g(x_1,…,s,…,x_d) in the variable x_j, the first variable outermost (a List.finRange foldr); function-valued, defined everywhere
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TensorHaarDifference.lean
FROZEN_DECL: FourierHaarMultipliers.tensorHaarDifference
FROZEN_ANCHOR_ID: tensor_haar_difference_v1
FROZEN_ABI_SHA256: 24ff65200779bed487835e4c256a0e29e8ec0c2de176a73067d63da587ebdaa5
DEPS: d-haar-difference
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L477-L479 | each factor is the one-dimensional operator ΔH_{n_j}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TensorHaarDifference.lean:FourierHaarMultipliers.tensorHaarDifference
LEAN_NOTE: sealed anchor tensor_haar_difference_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R14: this composition is the definition of ΔH_𝐧; that it is the projection onto the Haar block of tex:201-202 is the theorem c-haar-block-expansion (ruling R27, Phase 4), which Phases 1-3 do not use. Ruling R8 (value 0 for a divergent Bochner integral) applies slice by slice.

NODE: d-haar-block
KIND: definition
TITLE: ΔH_𝐧 f as an element of L^p(ℝ^d) (haarBlock)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L477-L479
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n_Lp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p ∈ [0,∞]; 𝐧 ∈ ℤ^d; f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ 𝐧, ∀ f
SOURCE_CONCLUSION: haarBlock 𝐧 f is the L^p class of tensorHaarDifference 𝐧 f if that function lies in L^p, and 0 otherwise; the second case does not occur for 1 < p < ∞ (first claim of c-haar-resolution)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarBlock.lean
FROZEN_DECL: FourierHaarMultipliers.haarBlock
FROZEN_ANCHOR_ID: haar_block_v1
FROZEN_ABI_SHA256: 71da87e22cab7b809d3df3bbc19ae65479585ee27e6fc280c1593000d6d41ee6
DEPS: d-tensor-haar-difference, d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S3@L477-L479 | the L^p element is the class of ΔH_𝐧 f
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S1@L201-L202 | the operator acts on the L^2 (here L^p) space of the source
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarBlock.lean:FourierHaarMultipliers.haarBlock
LEAN_NOTE: sealed anchor haar_block_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The source defines ΔH_𝐧 at tex:201-202 as the orthogonal projection of L^2(ℝ^d) onto the span of a Haar block, and at tex:477-479 as the composition of the one-dimensional projections; ruling R14 takes the composition as the definition; that the two agree is the theorem c-haar-block-expansion (ruling R27, Phase 4), which Phases 1-3 do not use. The anchor is pinned to tex:477-479 (statement range of the manifest); tex:201-202 is the second locator of the proposal.

NODE: d-tensor-kernel-operator
KIND: definition
TITLE: Tensor kernel operators 𝒰_𝐧 f(𝐱) = ∫ K_𝐧(𝐱,𝐲) f(𝐲) d𝐲 (tensorKernelOperator)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L472-L477
PROOF_SOURCE: -
CONTRACT_ID: paper.U_n_tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family K : ℤ → ℝ → ℝ → ℂ (data only; K1)-K4) are assumed by the theorems that use it); 𝐧 ∈ ℤ^d; f : ℝ^d → ℂ
SOURCE_QUANTIFIERS: ∀ 𝐧, ∀ f, ∀ 𝐱 ∈ ℝ^d
SOURCE_CONCLUSION: 𝒰_𝐧 f(𝐱) = ∫_{ℝ^d} (∏_{j=1}^d K_{n_j}(x_j,y_j)) f(𝐲) d𝐲, a ℂ-valued Bochner integral over ℝ^d
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TensorKernelOperator.lean
FROZEN_DECL: FourierHaarMultipliers.tensorKernelOperator
FROZEN_ANCHOR_ID: tensor_kernel_operator_v1
FROZEN_ABI_SHA256: 9864d43baf84ce0778872f2c4a5062212bc116188af1b17efe42f5c19f991350
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TensorKernelOperator.lean:FourierHaarMultipliers.tensorKernelOperator
LEAN_NOTE: sealed anchor tensor_kernel_operator_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R8: a divergent integral has the value 0. The product kernel is written out; the one-dimensional d-kernel-operator is not used in the definition.

NODE: d-band-operator
KIND: definition
TITLE: Band sums 𝒰^±_𝐧 = ∑_{‖𝐣‖_∞ ≤ ν} 𝒰_{𝐧+𝐣} (bandOperator)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L493-L497
PROOF_SOURCE: -
CONTRACT_ID: paper.U_n_band
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family K (data only); ν ∈ ℕ; 𝐧 ∈ ℤ^d; f : ℝ^d → ℂ
SOURCE_QUANTIFIERS: ∀ ν, 𝐧, f, 𝐱
SOURCE_CONCLUSION: 𝒰^±_𝐧 f(𝐱) = ∑_{𝐣 ∈ ℤ^d, ‖𝐣‖_∞ ≤ ν} 𝒰_{𝐧+𝐣} f(𝐱), the sum over the finite box {-ν,…,ν}^d
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/BandOperator.lean
FROZEN_DECL: FourierHaarMultipliers.bandOperator
FROZEN_ANCHOR_ID: band_operator_v1
FROZEN_ABI_SHA256: baffd44c81066aa02c2d717e73f743ce0e0f259a53dd6b6e3095546a23a52559
DEPS: d-tensor-kernel-operator
ROUTES: -
ROUTE_FOR: -
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L494-L497 | each summand is 𝒰_{𝐧+𝐣}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/BandOperator.lean:FourierHaarMultipliers.bandOperator
LEAN_NOTE: sealed anchor band_operator_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: -

NODE: d-square-function
KIND: definition
TITLE: Square function (∑_𝐧 |F_𝐧|²)^{1/2} with values in [0,∞] (squareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L503-L506
PROOF_SOURCE: -
CONTRACT_ID: paper.square_function
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; F : ℤ^d → (ℝ^d → ℂ) any family of functions
SOURCE_QUANTIFIERS: ∀ F, ∀ 𝐱
SOURCE_CONCLUSION: sq(F)(𝐱) = ((∑'_{𝐧 ∈ ℤ^d} ‖F_𝐧(𝐱)‖ₑ^2))^{1/2} ∈ [0,∞], the unconditional ℝ≥0∞-sum
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/SquareFunction.lean
FROZEN_DECL: FourierHaarMultipliers.squareFunction
FROZEN_ANCHOR_ID: square_function_v1
FROZEN_ABI_SHA256: a304d422603489c3bb4203ecc13560e7e92d77c6379bbba83df600dac7a581e2
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/SquareFunction.lean:FourierHaarMultipliers.squareFunction
LEAN_NOTE: sealed anchor square_function_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: -

NODE: d-is-subordinate
KIND: definition
TITLE: Definition subord: the family S is subordinate to {𝒰_𝐧} with band ν (IsSubordinate)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L498-L508
PROOF_SOURCE: -
CONTRACT_ID: paper.d_subord
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a kernel family K (the structure does not assume K1)-K4)); ν ∈ ℕ; a constant B ∈ ℝ≥0; exponents p, p' with Fact(1 ≤ p), Fact(1 ≤ p'); S : LpFamily d p; S' : LpFamily d p' (the family of adjoints)
SOURCE_QUANTIFIERS: a Prop-valued structure of ∀ 𝐧 and ∀ f, g in each field
SOURCE_CONCLUSION: seven fields: (adjoint) ∀𝐧 ∀f ∈ L^p ∀g ∈ L^{p'}: ∫ (S_𝐧 f) g = ∫ f (S'_𝐧 g), no complex conjugation; (S1 left) S_𝐧 f =ᵐ 𝒰^±_𝐧 (S_𝐧 f); (S1 right) g =ᵐ 𝒰^±_𝐧 f ⟹ S_𝐧 g = S_𝐧 f; (S2) ‖sq(S_𝐧 f)‖_p ≤ B‖f‖_p for f ∈ L^p, and ‖sq(S_𝐧 f)‖_{p'} ≤ B‖f‖_{p'} for f ∈ L^p ∩ L^{p'}; and for the adjoints ‖sq(S'_𝐧 g)‖_p ≤ B‖g‖_p for g ∈ L^{p'} ∩ L^p and ‖sq(S'_𝐧 g)‖_{p'} ≤ B‖g‖_{p'} for g ∈ L^{p'}
CONSTANT_SCOPE: B is an explicit parameter (ruling R17); not a hidden constant
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsSubordinate.lean
FROZEN_DECL: FourierHaarMultipliers.IsSubordinate
FROZEN_ANCHOR_ID: is_subordinate_v1
FROZEN_ABI_SHA256: 7b5e5ac9e3dc6fe6113cc7faccfae94a6cfe9ddb1d53870e1a5f140f58f2a1c0
DEPS: d-lp-family, d-band-operator, d-square-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S3@L499-L500 | S and S' are families of bounded operators on L^p and L^{p'}
EDGE: d-band-operator | Fourier_Haar_Multiplers.tex#S3@L502-L502 | (S1) is S_𝐧 = 𝒰^±_𝐧 S_𝐧 = S_𝐧 𝒰^±_𝐧
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S3@L503-L506 | (S2) bounds the square function
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsSubordinate.lean:FourierHaarMultipliers.IsSubordinate
LEAN_NOTE: sealed anchor is_subordinate_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Rulings R15 (adjoints without conjugation, supplied by the user of the theorems), R16 ((S2) at the exponent r ≠ p only for f in L^p ∩ L^{p'}), R17 (explicit B). That p, p' are conjugate and that K satisfies K1)-K4) is not part of the structure; the theorems assume it. Source-findings 6 and 7.

NODE: d-dilation-covariant
KIND: definition
TITLE: Dilation covariance S_{𝐧+𝐡} σ_𝐡 = σ_𝐡 S_𝐧 (IsDilationCovariant)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L509-L511
PROOF_SOURCE: -
CONTRACT_ID: paper.d_subord_covariant
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S : LpFamily d p with Fact(1 ≤ p); σ_𝐡 f(𝐱) = f(2^{h_1}x_1,…,2^{h_d}x_d)
SOURCE_QUANTIFIERS: ∀ 𝐧, 𝐡 ∈ ℤ^d, ∀ f, g ∈ L^p
SOURCE_CONCLUSION: g =ᵐ σ_𝐡 f ⟹ S_{𝐧+𝐡} g =ᵐ σ_𝐡 (S_𝐧 f), i.e. S_{𝐧+𝐡} σ_𝐡 = σ_𝐡 S_𝐧 (the source writes σ_𝐡^{-1} S_{𝐧+𝐡} σ_𝐡 = S_𝐧)
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsDilationCovariant.lean
FROZEN_DECL: FourierHaarMultipliers.IsDilationCovariant
FROZEN_ANCHOR_ID: is_dilation_covariant_v1
FROZEN_ABI_SHA256: 04ba4fb95ecf79e1f5693116c90ff7115becdb20504167f177b8f60add2c8582
DEPS: d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S3@L509-L511 | the family S whose covariance is defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsDilationCovariant.lean:FourierHaarMultipliers.IsDilationCovariant
LEAN_NOTE: sealed anchor is_dilation_covariant_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: -

NODE: d-maximal-sum
KIND: definition
TITLE: Maximal sum sup_k |∑_𝐧 λ_k(𝐧) u_𝐧| (S*_Λ, ℋ*_Λ; maximalSum)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L579-L579
PROOF_SOURCE: -
CONTRACT_ID: paper.S_Lambda_star
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Λ : ℕ → ℤ^d → ℂ (no bound on Λ in the definition); u : ℤ^d → L^p(ℝ^d) with Fact(1 ≤ p)
SOURCE_QUANTIFIERS: ∀ Λ, u, ∀ 𝐱
SOURCE_CONCLUSION: maximalSum Λ u (𝐱) = sup_{k ∈ ℕ} ‖(∑'_𝐧 Λ(k,𝐧) u_𝐧)(𝐱)‖ₑ ∈ [0,∞], the inner sum being the unconditional sum in L^p (0 if not summable) evaluated through the coercion of the class to a function; with u_𝐧 = S_𝐧 f it is S*_Λ f, with u_𝐧 = ΔH_𝐧 f it is ℋ*_Λ f (tex:221-226)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/MaximalSum.lean
FROZEN_DECL: FourierHaarMultipliers.maximalSum
FROZEN_ANCHOR_ID: maximal_sum_v1
FROZEN_ABI_SHA256: 8adbb1a5640b03a47eaab48f9d1e4a992474c837b5417ac159af311135f8c4f7
DEPS: d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S3@L579-L579 | the inner sum is taken in L^p(ℝ^d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/MaximalSum.lean:FourierHaarMultipliers.maximalSum
LEAN_NOTE: sealed anchor maximal_sum_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R18: infinite sums are unconditional sums in L^p. The value is defined up to a null set (it depends on the chosen representative); every statement uses it only through eLpNorm and weakLpNorm.

NODE: d-weak-lp-norm
KIND: definition
TITLE: Quasi-norm of weak L^p (L^{p,∞}; weakLpNorm)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L228-L231
PROOF_SOURCE: -
CONTRACT_ID: paper.weak_Lp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F : ℝ^d → [0,∞]; p ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ F, p
SOURCE_CONCLUSION: weakLpNorm F p = sup_{t ∈ ℝ≥0} t · |{x : F(x) > t}|^{1/p.toReal} ∈ [0,∞]
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/WeakLpNorm.lean
FROZEN_DECL: FourierHaarMultipliers.weakLpNorm
FROZEN_ANCHOR_ID: weak_lp_norm_v1
FROZEN_ABI_SHA256: 4a5267c2cd02ddd4d7aa390cb7dfda9ecb70f303cf7a175f67109c8976e98afb
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/WeakLpNorm.lean:FourierHaarMultipliers.weakLpNorm
LEAN_NOTE: sealed anchor weak_lp_norm_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The operator norms ‖·‖_{L^p→L^{p,∞}} of tex:230 are rendered as the bound weakLpNorm(Tf) ≤ A‖f‖_p for all f (ruling R19).

NODE: c-haar-resolution
KIND: claim
TITLE: ∑_𝐧 ΔH_𝐧 = I unconditionally in L^p(ℝ^d), and bounded Haar multipliers converge (hasSum_haarBlock)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L214
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L214
CONTRACT_ID: paper.haar_resolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; f ∈ L^p(ℝ^d) (the source states the Haar blocks as projections of L^2 summing to the identity, tex:211-212; ruling R18 asks the statement on L^p and makes convergence a conclusion)
SOURCE_QUANTIFIERS: ∀ d, ∀ p, ∀ f ∈ L^p; the last clause also ∀ λ : ℤ^d → ℂ with ‖λ_𝐧‖ ≤ 1
SOURCE_CONCLUSION: (a) ∀ 𝐧: haarBlock 𝐧 f =ᵐ tensorHaarDifference 𝐧 f (so ΔH_𝐧 f ∈ L^p); (b) the family (ΔH_𝐧 f)_𝐧 is unconditionally summable in L^p with sum f; (c) for every λ with |λ_𝐧| ≤ 1 the family (λ_𝐧 ΔH_𝐧 f)_𝐧 is unconditionally summable in L^p. ΔH_𝐦ΔH_𝐧 = δ_{𝐦𝐧}ΔH_𝐧 and the Littlewood-Paley inequality (y21) are not part of the statement (ruling R18)
CONSTANT_SCOPE: no constants
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarResolution.lean
FROZEN_DECL: FourierHaarMultipliers.hasSum_haarBlock
FROZEN_ANCHOR_ID: haar_resolution_v1
FROZEN_ABI_SHA256: 557a3ff4822549fb05df292bd9c8a3754b5fd864622487844e955d8df55ab968
DEPS: d-haar-block, d-tensor-haar-difference, s-haar-block-ops, s-haar-partial-sums, s-haar-lp-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S1@L211-L213 | ΔH_𝐧 f as an element of L^p
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S1@L211-L213 | clause (a) identifies haarBlock with the function ΔH_𝐧 f
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S1@L211-L213 | ΔH_𝐧 is the bounded operator haarL; (a) and the orthogonality used by the unconditional sums
EDGE: s-haar-partial-sums | Fourier_Haar_Multiplers.tex#S1@L211-L213 | the box partial sums of ∑ ΔH_𝐧 f converge to f
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S1@L212-L213 | unconditional convergence of ∑ ΔH_𝐧 u_𝐧 and of the bounded multipliers
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarResolution.lean:FourierHaarMultipliers.hasSum_haarBlock
LEAN_NOTE: sealed anchor haar_resolution_v1, provider FourierHaarMultipliers.Internal.HaarResolution; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:211-213 asserts without proof that the Haar blocks are mutually orthogonal projections summing to the identity and satisfy Littlewood-Paley inequalities; the Haar part is proved here; the same statement for the sharp blocks 𝒯_𝐧 is c-block-multiplier-resolution and their Littlewood-Paley inequalities are e-sharplp (Phase 4). The proof does not go through finite arrays or through (y21) as an input.

NODE: p-p1
KIND: proposition
TITLE: Proposition P1: ∑_𝐧 ΔH_𝐧 S_{𝐧+𝐡} and ∑_𝐧 S_{𝐧+𝐡} ΔH_𝐧 converge unconditionally with norm ≲ γ^{‖𝐡‖₁}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L523-L535
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L536-L563
CONTRACT_ID: paper.p_P1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0; 1 < p < ∞ with p' the conjugate exponent; d ∈ ℕ; μ > 0; ν ∈ ℕ; K satisfies K1)-K4) with (μ,δ); B ∈ ℝ≥0; S : LpFamily d p and S' : LpFamily d p' with IsSubordinate K ν B S S'; 𝐡 ∈ ℤ^d
SOURCE_QUANTIFIERS: ∀ δ, p, p' ∃ γ ∈ (0,1) ∀ d, μ, ν ∃ C ∈ ℝ ∀ K, B, S, S' ∀ 𝐡 ∃ A, A' bounded operators on L^p
SOURCE_CONCLUSION: for every f ∈ L^p: ∑_𝐧 ΔH_𝐧 (S_{𝐧+𝐡} f) = A f and ∑_𝐧 S_{𝐧+𝐡} (ΔH_𝐧 f) = A' f, both unconditionally convergent in L^p, and ‖A‖ + ‖A'‖ ≤ C · B · γ^{‖𝐡‖₁}
CONSTANT_SCOPE: γ ∈ (0,1) depends on (δ,p) only (ruling R20: some γ, weaker than the source's γ of Lemma 2.3); C depends on (d, δ, p, μ, ν) only, not on K, B, S, S', 𝐡; the factor B is explicit (rulings R17, R20)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarBlockDecay.lean
FROZEN_DECL: FourierHaarMultipliers.exists_haarBlock_sum_decay
FROZEN_ANCHOR_ID: p1_v1
FROZEN_ABI_SHA256: cd87afe864dac426d0d49347c4f943fbdcf5730c5344c1384fec71e054b934fc
DEPS: s-p1-forward, s-p1-dual, d-is-subordinate, d-haar-block, d-kernel-conditions, d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: s-p1-forward | Fourier_Haar_Multiplers.tex#S3@L541-L562 | the operator A_𝐡 and its norm bound
EDGE: s-p1-dual | Fourier_Haar_Multiplers.tex#S3@L537-L540 | the operator B_𝐡 = A' and its norm bound (the source's duality at tex:537-540)
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L524-L525 | S is subordinate to {𝒰_𝐧} with band ν
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L526-L528 | the blocks ΔH_𝐧 in A_𝐡 and B_𝐡
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L523-L525 | premise: K satisfies K1)-K4)
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S3@L524-L525 | S and S' are families of operators on L^p and L^{p'}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarBlockDecay.lean:FourierHaarMultipliers.exists_haarBlock_sum_decay
LEAN_NOTE: sealed anchor p1_v1, provider FourierHaarMultipliers.Internal.HaarBlockDecay; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Differs from the paper's proof on purpose: no Fefferman-Stein (u41) and no cited (y21); the d-dimensional vector bound s-tensor-vector-bound, which enters through s-haar-band-decay, and the proved Haar Littlewood-Paley bounds s-haar-lp-bounds replace them (blueprint docs/BLUEPRINT-PHASE3-RD-2026-12-12.md, section 5). No edge to e-pointd or l-pointwise-op: the product kernel is never bounded pointwise by M_q^S; the one-dimensional Lemma 2.3 (l-pointwise) enters through s-tk-row-point. Only (S2) for S at r = p and for S' at r = p' is used (source-findings 7). Infinite sums are unconditional (R18); no finite-array reduction.

NODE: t-t2-forward
KIND: theorem
TITLE: Theorem T2, forward inequalities (main) and (main-weak): ‖S*_Λ‖ ≲ ‖ℋ*_Λ‖ in L^p→L^p and L^p→L^{p,∞}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L571-L579
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L587-L624
CONTRACT_ID: paper.t_T2_forward
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; μ, δ > 0; 1 < p < ∞ with p' conjugate; ν ∈ ℕ; K satisfies K1)-K4) with (μ,δ); B ∈ ℝ≥0; S : LpFamily d p, S' : LpFamily d p' with IsSubordinate K ν B S S'; Λ : ℕ → ℤ^d → ℂ with ‖Λ(k,𝐧)‖ ≤ 1; A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, μ, δ, p, p', ν ∃ C ∈ ℝ≥0 ∀ K, B, S, S', Λ: [∀ k, f the series is summable] ∧ ∀ A ∈ [0,∞]: (strong) ∧ (weak)
SOURCE_CONCLUSION: (i) for all k and f ∈ L^p the family (Λ(k,𝐧) S_𝐧 f)_𝐧 is unconditionally summable in L^p; (ii) if ‖ℋ*_Λ f‖_p ≤ A‖f‖_p for all f ∈ L^p (ℋ*_Λ f = maximalSum Λ (ΔH_· f)) then ‖S*_Λ f‖_p ≤ C·B·A‖f‖_p for all f; (iii) if weakLpNorm(ℋ*_Λ f, p) ≤ A‖f‖_p for all f then weakLpNorm(S*_Λ f, p) ≤ C·B·A‖f‖_p for all f
CONSTANT_SCOPE: C depends on (d, μ, δ, p, ν) only, not on K, B, S, S', Λ, A; the factor B is explicit (R17); the operator-norm inequalities (main), (main-weak) are rendered as implications for every bound A ∈ [0,∞] (R19); infinite arrays are treated directly (R18)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TransferenceForward.lean
FROZEN_DECL: FourierHaarMultipliers.maximalSum_le_haar
FROZEN_ANCHOR_ID: t2_forward_v1
FROZEN_ABI_SHA256: 05fa2f2f8a37f9be85364bdfcc4a0f634640eb1fd0342a24911fe7f4556307c0
DEPS: p-p1, s-forward-series, s-maximal-shift-sum, s-dilation-shift, s-haar-block-ops, d-is-subordinate, d-maximal-sum, d-weak-lp-norm, d-haar-block, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: p-p1 | Fourier_Haar_Multiplers.tex#S3@L609-L616 | the operators A_𝐡 = ∑ ΔH_𝐧 S_{𝐧+𝐡} and their decay γ^{‖𝐡‖₁}
EDGE: s-forward-series | Fourier_Haar_Multiplers.tex#S3@L595-L608 | S*_Λ f is dominated by ∑_𝐡 ℋ*_{Λ_𝐡}(A_𝐡 f): the series identity at tex:595-608
EDGE: s-maximal-shift-sum | Fourier_Haar_Multiplers.tex#S3@L609-L624 | the abstract estimate that sums the decaying terms, strongly and weakly
EDGE: s-dilation-shift | Fourier_Haar_Multiplers.tex#S3@L588-L593 | shiftinv: ℋ*_{Λ_𝐡} has the bound of ℋ*_Λ
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L573-L574 | S is subordinate to {𝒰_𝐧}
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L579-L579 | S*_Λ and ℋ*_Λ
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L577-L577 | the L^p → L^{p,∞} norms of (main-weak)
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L576-L577 | the blocks defining ℋ*_Λ
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise: K satisfies K1)-K4)
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L588-L592 | (a): haarBlock 𝐧 = haarL 𝐧, so the blocks of ℋ*_Λ form a family of bounded operators, to which s-maximal-shift-sum and the covariance of s-dilation-shift apply
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TransferenceForward.lean:FourierHaarMultipliers.maximalSum_le_haar
LEAN_NOTE: sealed anchor t2_forward_v1, provider FourierHaarMultipliers.Internal.TransferenceForward; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Differs from the paper's proof on purpose: no reduction to finite arrays by Fatou (tex:517-521), no equivalent norm of L^{p,∞} (tex:619-624; replaced by the weighted union bound in s-lp-sums, used through s-maximal-shift-sum). Split by the author: forward (this node) and reverse (t-t2-reverse) have independent constants.

NODE: t-t2-reverse
KIND: theorem
TITLE: Theorem T2, reverse inequalities: ‖ℋ*_Λ‖ ≲ ‖S*_Λ‖ for a dilation covariant resolution of the identity
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L580-L585
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L626-L643
CONTRACT_ID: paper.t_T2_reverse
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the hypotheses of t-t2-forward (d, μ, δ, p, p', ν, K, B, S, S', Λ, A) and in addition: S_𝐦(S_𝐧 f) = δ_{𝐦𝐧} S_𝐧 f for all 𝐦, 𝐧, f; ∑_𝐧 S_𝐧 f = f (HasSum in L^p) for all f; S is dilation covariant (IsDilationCovariant)
SOURCE_QUANTIFIERS: ∀ d, μ, δ, p, p', ν ∃ C ∈ ℝ≥0 ∀ K, B, S, S' subordinate; if S is a resolution of the identity of orthogonal projections and dilation covariant then ∀ Λ with ‖Λ‖ ≤ 1 ∀ A ∈ [0,∞]: (strong) ∧ (weak)
SOURCE_CONCLUSION: (strong) if ‖S*_Λ f‖_p ≤ A‖f‖_p for all f then ‖ℋ*_Λ f‖_p ≤ C·B·A‖f‖_p for all f; (weak) if weakLpNorm(S*_Λ f, p) ≤ A‖f‖_p for all f then weakLpNorm(ℋ*_Λ f, p) ≤ C·B·A‖f‖_p for all f
CONSTANT_SCOPE: C depends on (d, μ, δ, p, ν) only, not on K, B, S, S', Λ, A; independent of the constant of t-t2-forward; the factor B is explicit (R17)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TransferenceReverse.lean
FROZEN_DECL: FourierHaarMultipliers.haar_le_maximalSum
FROZEN_ANCHOR_ID: t2_reverse_v1
FROZEN_ABI_SHA256: 228c897e519eebc6749d03c60f2754faaa16052f11ebb40bf271d93531cefa73
DEPS: p-p1, s-reverse-series, s-maximal-shift-sum, s-dilation-shift, d-is-subordinate, d-dilation-covariant, d-maximal-sum, d-weak-lp-norm, d-haar-block, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: p-p1 | Fourier_Haar_Multiplers.tex#S3@L639-L641 | the operators B_𝐡 = ∑ S_{𝐧+𝐡} ΔH_𝐧 and their decay
EDGE: s-reverse-series | Fourier_Haar_Multiplers.tex#S3@L630-L638 | ℋ*_Λ f is dominated by ∑_𝐡 S*_{Λ_{-𝐡}}(B_𝐡 f): the series identity at tex:630-638
EDGE: s-maximal-shift-sum | Fourier_Haar_Multiplers.tex#S3@L639-L643 | the abstract estimate that sums the decaying terms, strongly and weakly
EDGE: s-dilation-shift | Fourier_Haar_Multiplers.tex#S3@L627-L628 | S*_{Λ_{-𝐡}} has the bound of S*_Λ by dilation covariance (as in shiftinv)
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L573-L574 | S is subordinate to {𝒰_𝐧}
EDGE: d-dilation-covariant | Fourier_Haar_Multiplers.tex#S3@L580-L582 | the dilation covariance hypothesis
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L579-L579 | S*_Λ and ℋ*_Λ
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L583-L584 | the L^p → L^{p,∞} norms
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L631-L631 | the blocks defining ℋ*_Λ
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TransferenceReverse.lean:FourierHaarMultipliers.haar_le_maximalSum
LEAN_NOTE: sealed anchor t2_reverse_v1, provider FourierHaarMultipliers.Internal.TransferenceReverse; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The source proves the reverse inequalities by repeating the forward proof with B_𝐡 and S in place of A_𝐡 and ΔH (tex:626-643); the formal proof uses s-reverse-series, which in turn uses the uniform multiplier bound for S, s-forward-series (i). The source works with finite arrays (tex:517-519), where the interchange of sums needs no such bound. Ruling R21: 'orthogonal projections with ∑S = I' is S_𝐦S_𝐧 = δ S_𝐧 and ∑S_𝐧 f = f in L^p.

NODE: cor-c-smooth
KIND: corollary
TITLE: Corollary C-smooth: under K1)-K5) {𝒰_𝐧} is subordinate to itself and ‖𝒰*_Λ‖ ≲ ‖ℋ*_Λ‖
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L646-L657
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L658-L667
CONTRACT_ID: paper.c_C_smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; μ, δ > 0; 1 < p < ∞ with p' conjugate; ν ∈ ℕ; K satisfies K1)-K4) with (μ,δ) and K5) on L^p(ℝ) in the form: for every n and f ∈ L^p(ℝ), 𝒰_n(∑_{|i|≤ν} 𝒰_{n+i} f) =ᵐ 𝒰_n f and ∑_{|i|≤ν} 𝒰_{n+i}(𝒰_n f) =ᵐ 𝒰_n f; hypothesis K6) is NOT assumed (ruling R22); Λ with ‖Λ‖ ≤ 1; A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, μ, δ, p, p', ν ∃ C ∈ ℝ≥0 ∀ K [K5) ⟹] ∃ U : LpFamily d p, U' : LpFamily d p' with (U_𝐧 f =ᵐ 𝒰_𝐧 f for all 𝐧, f) ∧ IsSubordinate K ν C U U' ∧ ∀ Λ ∀ A: (strong) ∧ (weak)
SOURCE_CONCLUSION: the operators 𝒰_𝐧 f (f ∈ L^p) agree a.e. with elements U_𝐧 f of a family U on L^p with an adjoint family U' on L^{p'}, U is subordinate to {𝒰_𝐧} with band ν and (S2)-constant C; and if ‖ℋ*_Λ f‖_p ≤ A‖f‖_p for all f then ‖𝒰*_Λ f‖_p ≤ C·A‖f‖_p, and the same for weakLpNorm, where 𝒰*_Λ f = maximalSum Λ (U_· f)
CONSTANT_SCOPE: C depends on (d, μ, δ, p, ν) only (not on η of K6)); one and the same C is the (S2)-constant of IsSubordinate K ν C U U' and the multiplier of A in the two norm inequalities (the product of T2's constant and the (S2)-constant is absorbed into it); K5) is asked on L^p(ℝ) for the one p of the statement (R22)
FROZEN_FILE: FourierHaarMultipliers/Frozen/KernelSubordination.lean
FROZEN_DECL: FourierHaarMultipliers.exists_isSubordinate_tensorKernelOperator
FROZEN_ANCHOR_ID: c_smooth_v1
FROZEN_ABI_SHA256: 2733a4e212d37ea7f451eec51ee8b0ada044a2f53dfba6a02ce8f440b942b9e1
DEPS: s-k5-tensorize, s-kernel-square-function, s-lp-square-calculus, s-kernel-band-ops, s-tensor-calculus, s-haar-kernel-1d, t-t2-forward, d-is-subordinate, d-tensor-kernel-operator, d-kernel-operator, d-maximal-sum, d-weak-lp-norm, d-haar-block, d-lp-family, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-k5-tensorize | Fourier_Haar_Multiplers.tex#S3@L659-L659 | (S1) is K5) tensorized
EDGE: s-kernel-square-function | Fourier_Haar_Multiplers.tex#S3@L659-L666 | (S2) for {𝒰_𝐧} and, with K^T, for the adjoints, replacing (y27)
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L659-L659 | U_𝐧 = kernelL, its a.e. identification with 𝒰_𝐧 and the band operator
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L665-L666 | the adjoint family U'_𝐧 has the transposed kernels (integral_mul_eq)
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L665-L666 | K4): the transposed family K^T is again adapted, so (S2) holds for the adjoints
EDGE: t-t2-forward | Fourier_Haar_Multiplers.tex#S3@L653-L656 | 'consequently' (tex:653-656): the norm inequalities are T2 applied to the family {𝒰_𝐧}
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L653-L653 | the conclusion that {𝒰_𝐧} is subordinate to itself
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L653-L653 | the operators 𝒰_𝐧 on ℝ^d
EDGE: d-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L649-L649 | K5) is stated for the one-dimensional operators 𝒰_n
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L654-L656 | 𝒰*_Λ and ℋ*_Λ
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L655-L656 | the weak-type inequality
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L654-L656 | the blocks defining ℋ*_Λ
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S3@L653-L653 | U and U' are families of operators on L^p and L^{p'}
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L652-L653 | premise: K satisfies K1)-K4)
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L659-L666 | (b): U_𝐧 f = 𝒰_𝐧 f a.e. for every 𝐧, so the bounds of s-kernel-square-function for the functions 𝒰_𝐧 f are the (S2) bounds of the L^p families U and U'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/KernelSubordination.lean:FourierHaarMultipliers.exists_isSubordinate_tensorKernelOperator
LEAN_NOTE: sealed anchor c_smooth_v1, provider FourierHaarMultipliers.Internal.KernelSubordination; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Differs from the paper's proof on purpose: no vector-valued Calderon-Zygmund theory (y27), no hypothesis K6) (it follows from K1)-K4); source-findings 4), no direct use of (u2) with β = δ/2 (it enters only through Lemma 2.3, e-y12). (S2) is proved in s-kernel-square-function by expanding in Haar blocks and using the transposed vector bound. The statement quantifies K5) as a hypothesis (tex:649); {𝒰_𝐧} subordinate to itself includes the adjoint family U' (rulings R15, R16).

NODE: s-max-theorem
KIND: claim
TITLE: Hardy-Littlewood maximal theorem on ℝ for [0,∞]-valued functions: M_qφ is measurable and ∫(M_qφ)^s ≤ C∫φ^s for 0 < q < s (MaximalTheorem)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
CONTRACT_ID: phase3.s_max_theorem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q, s real with 0 < q < s; φ : ℝ → [0,∞] a.e.-measurable (the measurability of M_qφ needs no hypothesis on φ and only q > 0); M_qφ(x) = sup_{a<x<b} ((b-a)^{-1} ∫_{(a,b)} φ^q)^{1/q} ∈ [0,∞] (the formula (r24) with φ in place of |f|, rulings R5, R7)
SOURCE_QUANTIFIERS: ∀ q > 0, ∀ φ: M_qφ is Borel measurable; ∀ 0 < q < s ∃ C ∈ [0,∞) ∀ φ a.e.-measurable
SOURCE_CONCLUSION: ∫_ℝ (M_qφ)^s dx ≤ C ∫_ℝ φ^s dx
CONSTANT_SCOPE: C depends on (q,s) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L387-L394 | M_q of a [0,∞]-valued φ is the maximal function (r24) with φ for ∣f∣ (ruling R7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MaximalTheorem.lean:FourierHaarMultipliers.lintegral_eMaximalFunction_rpow_le
LEAN_NOTE: with measurable_eMaximalFunction; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the cited Fefferman-Stein vector-valued maximal inequality (u41), tex:387-394, by its scalar case, proved by the weak (1,1) bound with the Vitali covering lemma and the layer-cake formula (blueprint section 1). Not needed in the vector-valued form: the weighted duality of s-positive-kernel-sq does the vector-valued work.

NODE: s-positive-kernel-sq
KIND: claim
TITLE: Square functions of positive kernels: the p = 2, p > 2 and duality bounds (PositiveKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L556-L561
CONTRACT_ID: phase3.s_positive_kernel_sq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (α,ν) an s-finite measure space; ι a finite type; k_i : α × α → [0,∞] jointly measurable (i ∈ ι); φ_i : α → [0,∞] measurable; P_iφ(x) = ∫ k_i(x,t) φ(t) dν(t)
SOURCE_QUANTIFIERS: three separate statements, each ∀ k, φ as above
SOURCE_CONCLUSION: (2b) if ∫k_i(x,t)dt ≤ a for all i,x and ∫k_i(x,t)dx ≤ a' for all i,t then ∫ ∑_i (P_iφ_i)^2 ≤ a a' ∫ ∑_i φ_i^2. (2a) if p > 2, a, a', b, c < ∞, the rows are ≤ a, the columns ≤ a', and N maps measurable w to measurable Nw with ∫k_i(x,t)w(x)dx ≤ b·Nw(t) for all i,t and ∫(Nw)^{p/(p-2)} ≤ c ∫w^{p/(p-2)}, then ∫(∑_i (P_iφ_i)^2)^{p/2} ≤ (ab)^{p/2} c^{p/2-1} ∫(∑_i φ_i^2)^{p/2}. (2c) if p, p' are Hölder conjugate reals, a, a', D < ∞, rows ≤ a, columns ≤ a', and the transposed family satisfies ∫(∑_i(∫k_i(x,t)ψ_i(x)dx)^2)^{p'/2}dt ≤ D ∫(∑_i ψ_i^2)^{p'/2} for all measurable ψ, then ∫(∑_i(P_iφ_i)^2)^{p/2} ≤ D^{p/p'} ∫(∑_i φ_i^2)^{p/2}
CONSTANT_SCOPE: explicit constants as displayed; independent of the cardinality of ι
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/PositiveKernel.lean:FourierHaarMultipliers.lintegral_sum_sq_kernel_le_of_two_lt
LEAN_NOTE: with lintegral_sum_sq_kernel_le_two, lintegral_sum_sq_kernel_le_of_transpose; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: this is where the vector-valued maximal inequality (u41) of tex:556-557 is replaced: the square function of a family of positive kernels is bounded by weighted duality (blueprint section 2 with the referee's repairs: a priori finiteness, both rows and columns hypotheses of 2c). Pure measure theory, no source counterpart.

NODE: s-dyadic-avg-enn
KIND: claim
TITLE: Algebra of the dyadic averages E_n φ = 2^n ∫_{I_n(x)} φ of [0,∞]-valued functions (DyadicAverage, eDyadicAverage)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
CONTRACT_ID: phase3.s_dyadic_avg_enn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℤ; φ, ψ : ℝ → [0,∞]; E_nφ(x) = 2^n ∫_{I_n(x)} φ with I_n(x) the half-open dyadic interval of length 2^{-n} (d-dyadic-interval); M = M_1
SOURCE_QUANTIFIERS: ∀ n, x as indicated (each item with its own hypotheses)
SOURCE_CONCLUSION: (i) E_nφ is measurable for every φ; (ii) E_nφ(y) = E_nφ(x) for y ∈ I_n(x); (iii) ∫E_nφ·ψ = ∫φ·E_nψ for a.e.-measurable φ, ψ; (iv) ∫E_nφ = ∫φ for a.e.-measurable φ; (v) E_n(φψ) = ψ·E_nφ for a.e.-measurable φ if ψ is constant on the generation-n intervals; (vi) Jensen (E_nφ)^p ≤ E_n(φ^p) pointwise, for a.e.-measurable φ and p ≥ 1; (vii) E_nφ(x) ≤ 2 Mφ(x) pointwise for all n, x
CONSTANT_SCOPE: absolute constants (2 in (vii))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-interval, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L287-L289 | E_n averages over I_n(x)
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S2@L285-L289 | (vii) compares E_n with the maximal function M = M_1 (enlarge [a,b) to an open interval)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/DyadicAverage.lean:FourierHaarMultipliers.lintegral_eDyadicAverage_mul
LEAN_NOTE: with measurable_eDyadicAverage, eDyadicAverage_eq_of_mem, lintegral_eDyadicAverage, eDyadicAverage_mul_of_const, eDyadicAverage_rpow_le, eDyadicAverage_le_eMaximalFunction; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the source uses dyadic averages only through the operators H_n of (r15) and states no calculus for them; the [0,∞]-valued versions are what the square-function arguments of the replacement need (the sup/Tonelli manipulations cannot be done with ℂ-valued operators).

NODE: s-dyadic-avg-hilbert
KIND: claim
TITLE: Algebra of the Hilbert-space valued dyadic averages E_n G and differences D_n G (DyadicAverage)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L542-L542
CONTRACT_ID: phase3.s_dyadic_avg_hilbert
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H a complex Hilbert space; G, Ψ : ℝ → H; E_nG(x) = 2^n ∫_{I_n(x)} G (Bochner), D_nG = E_nG - E_{n-1}G; items (iv)-(v) need G locally integrable; (vi) needs 1 < p < ∞ with p' conjugate and G ∈ L^p, Ψ ∈ L^{p'}
SOURCE_QUANTIFIERS: ∀ n, m ∈ ℤ, ∀ x (each item with its own hypotheses)
SOURCE_CONCLUSION: (i) for H = ℂ, haarAverage = E_n and haarDifference = D_n (definitional); (ii) E_nG is constant on I_n(x) and strongly measurable; (iii) ‖E_nG‖ ≤ E_n‖G‖ pointwise and E_n is a contraction of L^p, p ≥ 1; L^p functions, p ≥ 1, are locally integrable; (iv) tower: E_mE_nG = E_{min(m,n)}G; (v) D_mD_nG = δ_{mn}D_nG, ‖D_nG‖ is constant on the generation-(n-1) intervals, and for every Θ : H → [0,∞] the generation-(n-1) average of Θ(E_nG) at x equals (Θ(a+d) + Θ(a-d))/2 with a = E_{n-1}G(x), d = D_nG(x); (vi) ∫⟨E_nG,Ψ⟩ = ∫⟨G,E_nΨ⟩
CONSTANT_SCOPE: none (exact identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-haar-average, d-haar-difference, d-dyadic-interval, s-dyadic-avg-enn
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L285-L289 | item (i): H_n is the case H = ℂ
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L542-L542 | item (i): ΔH_n is the case H = ℂ; the identity ΔH_mΔH_n = δΔH_n (tex:542)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L287-L289 | E_n averages over I_n(x); I_{n-1}(x) is the union of two generation-n intervals
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S2@L285-L289 | ‖E_nG‖ ≤ E_n‖G‖ and the Jensen and constancy facts of the [0,∞]-valued averages
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/DyadicAverage.lean:FourierHaarMultipliers.dyadicDifference_dyadicDifference
LEAN_NOTE: with haarAverage_eq_dyadicAverage, haarDifference_eq_dyadicDifference, dyadicAverage_eq_of_mem, stronglyMeasurable_dyadicAverage, enorm_dyadicAverage_le, lintegral_enorm_dyadicAverage_rpow_le, locallyIntegrable_of_lintegral_rpow, dyadicAverage_dyadicAverage, enorm_dyadicDifference_eq_of_mem, eDyadicAverage_comp_dyadicAverage, integral_inner_dyadicAverage; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:542 uses ΔH_mΔH_n = 0 (m ≠ n) without proof; the Hilbert-space valued versions are needed because the d-dimensional square functions are applied one coordinate at a time to ℓ^2-valued slices (blueprint RD section 2).

NODE: s-two-point
KIND: claim
TITLE: Two-point inequality for 1 < p ≤ 2 in a complex inner product space, with the parallelogram law (TwoPointInequality)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_two_point
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H a complex inner product space; 1 < p ≤ 2; a, d ∈ H; for the [0,∞]-valued version M ∈ [0,∞) with ‖a‖ + ‖d‖ ≤ M
SOURCE_QUANTIFIERS: ∀ a, d (and M)
SOURCE_CONCLUSION: (i) ‖a‖^p + (p(p-1)/4) ‖d‖^2 (‖a‖+‖d‖)^{p-2} ≤ (‖a+d‖^p + ‖a-d‖^p)/2; (ii) the same in ℝ≥0∞ with ‖·‖ₑ and (‖a‖+‖d‖) replaced by M ≥ ‖a‖ₑ+‖d‖ₑ finite; (iii) the parallelogram law (‖a+d‖ₑ^2 + ‖a-d‖ₑ^2)/2 = ‖a‖ₑ^2 + ‖d‖ₑ^2
CONSTANT_SCOPE: the constant p(p-1)/4 depends on p only (the sharp constant is p(p-1)/2; blueprint review section 4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TwoPointInequality.lean:FourierHaarMultipliers.two_point_norm
LEAN_NOTE: with enorm_two_point, enorm_parallelogram; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: classical inequality behind the proof of the upper half of the Haar Littlewood-Paley inequality (y21) that replaces the citation of (y21). Proved by the scalar reduction of the referee's section 4b. No source counterpart.

NODE: s-haar-square-upper-le2
KIND: claim
TITLE: Haar square function bound for 1 < p ≤ 2: ∫(∑_{n∈F}‖D_nG‖^2)^{p/2} ≤ C∫‖G‖^p (HaarSquareFunction, blueprint 4b)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_square_upper_le2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p ≤ 2; H a complex Hilbert space (any universe-0 type); F ⊂ ℤ finite; G : ℝ → H a.e.-strongly measurable (∫‖G‖^p may be ∞)
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) depending on p only ∀ H, F, G
SOURCE_CONCLUSION: ∫_ℝ (∑_{n∈F} ‖D_nG(x)‖^2)^{p/2} dx ≤ C ∫_ℝ ‖G(x)‖^p dx
CONSTANT_SCOPE: C depends on p only; independent of H and of the cardinality of F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-two-point, s-dyadic-avg-hilbert, s-dyadic-avg-enn, s-max-theorem
ROUTES: -
ROUTE_FOR: -
EDGE: s-two-point | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the two-point inequality for the two halves of a generation-(n-1) interval, integrated and telescoped
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S2@L396-L400 | two-halves identity, tower property and contraction of E_n on L^p for the telescoping
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S2@L396-L400 | E_n‖G‖ ≤ 2M‖G‖ to bound the running maximum
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S2@L396-L400 | ∫m^p ≤ C∫‖G‖^p for the running maximum m = sup_n ‖E_nG‖
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarSquareFunction.lean:FourierHaarMultipliers.lintegral_haar_square_le_of_le_two
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: upper half of (y21) (tex:396-400, there cited, here proved) for 1 < p ≤ 2 and H-valued G; the whole proof is blueprint section 4b with the referee's repairs (m includes the index n-1; p = 2 separately).

NODE: s-haar-sum-lower-le2
KIND: claim
TITLE: Haar lower bound for 1 < p ≤ 2: ∫‖∑_{n∈F}D_nG_n‖^p ≤ C∫(∑_{n∈F}‖D_nG_n‖^2)^{p/2} (HaarSquareFunction, blueprint 4c)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_sum_lower_le2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p ≤ 2; H a complex Hilbert space; F ⊂ ℤ finite; G_n : ℝ → H a.e.-strongly measurable with ∫‖G_n‖^p < ∞ for every n
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) depending on p only ∀ H, F, (G_n)
SOURCE_CONCLUSION: ∫_ℝ ‖∑_{n∈F} D_nG_n(x)‖^p dx ≤ C ∫_ℝ (∑_{n∈F} ‖D_nG_n(x)‖^2)^{p/2} dx
CONSTANT_SCOPE: C depends on p only; independent of H and of the cardinality of F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-two-point, s-dyadic-avg-hilbert, s-dyadic-avg-enn, s-max-theorem
ROUTES: -
ROUTE_FOR: -
EDGE: s-two-point | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the parallelogram law for the orthogonality of the normalised differences e_n in L^2
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S2@L396-L400 | D_mD_n = δ_{mn}D_n, constancy of ‖D_nG‖ on generation n-1, tower property
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S2@L396-L400 | E_n‖G‖ ≤ 2M‖G‖ for the maximal function of the martingale
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the maximal theorem at the exponent 2 for the sup of the partial sums W_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarSquareFunction.lean:FourierHaarMultipliers.lintegral_haar_sum_le_square_of_le_two
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: lower half of (y21) for 1 < p ≤ 2 in the form needed for vector-valued bounds (blueprint section 4c: normalised differences, Abel summation, Hölder).

NODE: s-stein
KIND: claim
TITLE: Stein's inequality for dyadic averages and differences, 1 < p < ∞ (HaarLittlewoodPaley, blueprint 4a)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
CONTRACT_ID: phase3.s_stein
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; (a) ι a finite type, n : ι → ℤ (repetitions allowed), φ_i : ℝ → [0,∞] measurable; (b) H a complex Hilbert space, F ⊂ ℤ finite, G_n : ℝ → H a.e.-strongly measurable
SOURCE_QUANTIFIERS: ∃ C, C' ∈ [0,∞) depending on p only ∀ ι, n, φ resp. ∀ H, F, G
SOURCE_CONCLUSION: (a) ∫(∑_i (E_{n_i}φ_i)^2)^{p/2} ≤ C ∫(∑_i φ_i^2)^{p/2}; (b) ∫(∑_{n∈F} ‖D_nG_n‖^2)^{p/2} ≤ C' ∫(∑_{n∈F} ‖G_n‖^2)^{p/2}
CONSTANT_SCOPE: C, C' depend on p only; independent of ι, n, H, F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-positive-kernel-sq, s-max-theorem, s-dyadic-avg-enn, s-dyadic-avg-hilbert, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: s-positive-kernel-sq | Fourier_Haar_Multiplers.tex#S2@L387-L394 | E_n has the symmetric kernel 2^n 1_{I_n(x)}(t), rows and columns 1: the bounds 2a, 2b, 2c at p > 2, p = 2, p < 2
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S2@L387-L394 | the dominating operator N = M bounded on L^{(p/2)'}
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S2@L387-L394 | E_nw ≤ 2Mw as the pointwise domination of the dominating operator
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S2@L387-L394 | ‖D_nG‖ ≤ E_n‖G‖ + E_{n-1}‖G‖, to pass from (a) to (b)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L387-L394 | the kernel 2^n 1_{I_n(x)}(t) is opened: t ∈ I_n(x) iff x ∈ I_n(t), joint measurability, and ∣I_n(x)∣ = 2^{-n} (rows and columns 1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarLittlewoodPaley.lean:FourierHaarMultipliers.stein_of_one_lt
LEAN_NOTE: private declaration; with stein_diff; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the case q = 1 of the Fefferman-Stein inequality (u41) that is needed, for dyadic averages only; the general (u41) for M_q is replaced by the weighted vector bounds of s-tk-vector-bound.

NODE: s-haar-lower-le2
KIND: step
TITLE: Haar lower bound for 1 < p ≤ 2 with arbitrary G_n: ∫‖∑_{n∈F}D_nG_n‖^p ≤ C∫(∑_{n∈F}‖G_n‖^2)^{p/2}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_lower_le2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p ≤ 2; H a complex Hilbert space; F ⊂ ℤ finite; G_n : ℝ → H a.e.-strongly measurable (no finiteness assumption)
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) depending on p only ∀ H, F, (G_n)
SOURCE_CONCLUSION: ∫_ℝ ‖∑_{n∈F} D_nG_n(x)‖^p dx ≤ C ∫_ℝ (∑_{n∈F} ‖G_n(x)‖^2)^{p/2} dx
CONSTANT_SCOPE: C depends on p only; independent of H and of the cardinality of F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-sum-lower-le2, s-stein
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-sum-lower-le2 | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the bound with ‖D_nG_n‖ on the right
EDGE: s-stein | Fourier_Haar_Multiplers.tex#S2@L396-L400 | (b): ∑‖D_nG_n‖^2 is dominated in L^{p/2} by ∑‖G_n‖^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarLittlewoodPaley.lean:FourierHaarMultipliers.haar_sum_le_of_le_two
LEAN_NOTE: private declaration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: Blueprint section 4d, 'lower(p ≤ 2) ← 4c, 4a'. When the right side is infinite there is nothing to prove, otherwise each ∫‖G_n‖^p is finite.

NODE: s-haar-duality
KIND: step
TITLE: Duality tools for the Haar Littlewood-Paley inequality: self-adjointness of D_n, the pairing bound, the closing step
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_duality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p, p' real Hölder conjugate, 1 < p < ∞; H a complex Hilbert space; F ⊂ ℤ finite; G, G_n ∈ L^p(H), Ψ ∈ L^{p'}(H) (a.e.-strongly measurable with finite ∫‖·‖^p resp. ∫‖·‖^{p'})
SOURCE_QUANTIFIERS: ∀ such data
SOURCE_CONCLUSION: (i) D_nG ∈ L^p and ∫⟨D_nG,Ψ⟩ = ∫⟨G,D_nΨ⟩; (ii) ‖∫⟨∑_{n∈F}D_nG_n, Ψ⟩‖ ≤ ∫ (∑_F‖G_n‖^2)^{1/2} (∑_F‖D_nΨ‖^2)^{1/2}; (iii) if A, B : ℝ → [0,∞] are a.e.-measurable, X, C ∈ [0,∞], X ≠ ∞, X ≤ ∫AB and ∫B^{p'} ≤ C X, then X ≤ C^{p-1} ∫A^p; (iv) for p > 2 and v_n ∈ H: ∑_F⟨v_n, w_n⟩ = (∑‖v_m‖^2)^{p/2} and ∑_F ‖w_n‖^2 = (∑‖v_m‖^2)^{p-1} with w_n = (∑‖v_m‖^2)^{(p-2)/2} v_n
CONSTANT_SCOPE: none (identities and an inequality with explicit constants)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-dyadic-avg-hilbert
ROUTES: -
ROUTE_FOR: -
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S2@L396-L400 | self-adjointness of E_n (item vi) gives that of D_n = E_n - E_{n-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarLittlewoodPaley.lean:FourierHaarMultipliers.duality_close
LEAN_NOTE: private declaration; with integral_inner_dyadicDifference, stronglyMeasurable_dyadicDifference, lintegral_enorm_dyadicDifference_rpow_ne_top, enorm_integral_inner_sum_le, sum_inner_rpow_smul, sum_enorm_rpow_smul_sq; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the duality scaffolding of blueprint section 4d (extremizers G|G|^{p-2}); used only for p > 2, so nothing is singular at 0.

NODE: s-haar-lp-upper
KIND: claim
TITLE: Haar Littlewood-Paley square function bound, all 1 < p < ∞, H-valued: ∫(∑_{n∈F}‖D_nG‖^2)^{p/2} ≤ C∫‖G‖^p (HaarLittlewoodPaley)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_lp_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; H a complex Hilbert space; F ⊂ ℤ finite; G : ℝ → H a.e.-strongly measurable
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) depending on p only ∀ H, F, G
SOURCE_CONCLUSION: ∫_ℝ (∑_{n∈F} ‖D_nG(x)‖^2)^{p/2} dx ≤ C ∫_ℝ ‖G(x)‖^p dx
CONSTANT_SCOPE: C depends on p only; independent of H and of F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-square-upper-le2, s-haar-lower-le2, s-haar-duality
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-square-upper-le2 | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the case 1 < p ≤ 2
EDGE: s-haar-lower-le2 | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the case p > 2 by duality from the lower bound at p' < 2
EDGE: s-haar-duality | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the extremizer, pairing bound and closing step of the duality argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarLittlewoodPaley.lean:FourierHaarMultipliers.lintegral_haar_square_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the upper half of the Haar Littlewood-Paley inequality (y21), tex:396-400, proved instead of cited. The case p > 2 uses the lower bound at the conjugate exponent (blueprint 4d), no cycle with s-haar-lp-lower.

NODE: s-haar-lp-lower
KIND: claim
TITLE: Haar Littlewood-Paley lower bound, all 1 < p < ∞, H-valued: ∫‖∑_{n∈F}D_nG_n‖^p ≤ C∫(∑_{n∈F}‖G_n‖^2)^{p/2}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_haar_lp_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; H a complex Hilbert space; F ⊂ ℤ finite; G_n : ℝ → H a.e.-strongly measurable
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) depending on p only ∀ H, F, (G_n)
SOURCE_CONCLUSION: ∫_ℝ ‖∑_{n∈F} D_nG_n(x)‖^p dx ≤ C ∫_ℝ (∑_{n∈F} ‖G_n(x)‖^2)^{p/2} dx
CONSTANT_SCOPE: C depends on p only; independent of H and of F
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-lower-le2, s-haar-square-upper-le2, s-haar-duality
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-lower-le2 | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the case 1 < p ≤ 2
EDGE: s-haar-square-upper-le2 | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the case p > 2 by duality from the upper bound at p' < 2
EDGE: s-haar-duality | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the extremizer, pairing bound and closing step of the duality argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarLittlewoodPaley.lean:FourierHaarMultipliers.lintegral_haar_sum_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the lower half of (y21) in the form ‖∑D_nG_n‖_p ≲ ‖(∑|G_n|^2)^{1/2}‖_p needed for the d-dimensional iteration (blueprint 4d).

NODE: s-tk-row-point
KIND: step
TITLE: Row and pointwise bounds for T_{h,n}: ∫|K_{h,n}(x,t)|w(t)dt ≤ A_r 2^{-ρ|h|} M_qw(x) for [0,∞]-valued w (TransitionVectorBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L557
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L555
CONTRACT_ID: phase3.s_tk_row_point
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: μ, δ > 0; q > 1 with 2(q-1) ≤ δq (q'δ ≥ 2); K satisfies K1)-K4) with (μ,δ); h, n ∈ ℤ; w : ℝ → [0,∞] measurable; ρ(δ,q) = min{δ/2, min{1,(q-1)/q}} (which equals 1/q' under the hypothesis on q, source-findings 2)
SOURCE_QUANTIFIERS: ∃ A_r ∈ [0,∞) ∀ K ∀ h, n ∈ ℤ: (a) ∀ w measurable ∀ x; (b) ∀ x
SOURCE_CONCLUSION: (a) ∫_ℝ |K_{h,n}(x,t)| w(t) dt ≤ A_r 2^{-ρ|h|} M_qw(x); (b) ∫_ℝ |K_{h,n}(x,t)| dt ≤ A_r 2^{-ρ|h|}
CONSTANT_SCOPE: A_r depends on (μ,δ,q) only (the constant of Lemma 2.3 and of the transfer to [0,∞]-valued w); uniform in K, h, n, x; (b) is (a) with w = 1 since M_q1 ≤ 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: l-pointwise, s-enn-transfer, d-maximal-function, d-transition-kernel, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: l-pointwise | Fourier_Haar_Multiplers.tex#S3@L552-L555 | Lemma 2.3 (pointwise): the kernel bound ∫∣K_{h,n}(x,t)∣∣g(t)∣dt ≲ γ^{∣h∣}M_qg(x), with g = ∣w∣
EDGE: s-enn-transfer | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the bound is applied to [0,∞]-valued w, not only to ℂ-valued g
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L552-L555 | M_qw on the right-hand side
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the kernel K_{h,n}
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L552-L555 | premise: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransitionVectorBound.lean:FourierHaarMultipliers.estimates
LEAN_NOTE: private declaration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the only place where Lemma 2.3 is consumed by Section 3 in the formalized proof. The paper applies it in d dimensions as (pointd); here it is applied in one variable, to the rows of the one-dimensional positive kernel, and the d-dimensional statement is obtained from the vector bound s-tk-vector-bound by iteration over the coordinates (s-tensor-vector-bound). e-pointd is not used.

NODE: s-tk-col-copoint
KIND: step
TITLE: Column and co-pointwise bounds for T_{h,n}: ∫|K_{h,n}(x,t)|dx ≤ A_c and ∫|K_{h,n}(x,t)|w(x)dx ≤ A_o M(Mw)(t) (TransitionVectorBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L557
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L555
CONTRACT_ID: phase3.s_tk_col_copoint
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: μ, δ > 0; K satisfies K1)-K4) with (μ,δ) (only measurability and K1) are used); h, n ∈ ℤ; w : ℝ → [0,∞] measurable; M = M_1
SOURCE_QUANTIFIERS: ∃ A_c, A_o ∈ [0,∞) ∀ K ∀ h, n ∈ ℤ: (c) ∀ t; (d) ∀ w measurable ∀ t
SOURCE_CONCLUSION: (c) ∫_ℝ |K_{h,n}(x,t)| dx ≤ A_c; (d) ∫_ℝ |K_{h,n}(x,t)| w(x) dx ≤ A_o M(Mw)(t)
CONSTANT_SCOPE: A_c, A_o depend on (μ,δ) only, uniform in K, h, n, t; (c) and (d) have no decay in h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-conditions, d-transition-kernel, d-dyadic-interval, s-approx-id, s-enn-transfer, s-max-theorem, d-maximal-function
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L552-L555 | K1) size bound ∣K_m(u,t)∣ ≤ μ 2^m (1+2^m∣t-u∣)^{-1-δ}
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L555 | K_{h,n} is a difference of two dyadic averages of K_{n+h} in the first variable
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the two averages are over I_n(x) and I_{n-1}(x); Tonelli moves them onto w, and I_l(u) lies in an open interval of comparable length, so E_lw ≤ c·Mw
EDGE: s-approx-id | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the approximate-identity bound ∫2^m(1+2^m∣t-u∣)^{-1-δ}φ(u)du ≲ Mφ(t), applied with φ = Mw
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L552-L555 | M and M∘M on the right-hand side
EDGE: s-enn-transfer | Fourier_Haar_Multiplers.tex#S3@L552-L555 | extends s-approx-id from ℂ-valued g to the [0,∞]-valued function Mw
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S3@L552-L555 | only its first clause: Mw is measurable, as s-enn-transfer requires
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransitionVectorBound.lean:FourierHaarMultipliers.estimates
LEAN_NOTE: private declaration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: facts (col) and (copoint) of blueprint section 3. They replace the Fefferman-Stein step of tex:556-557: no decay in h is claimed, the loss is absorbed by the geometric mean ab in s-positive-kernel-sq (blueprint review: rate γ^{1/2} for this method).

NODE: s-tk-vector-bound
KIND: claim
TITLE: Vector bound for the transition kernels in one dimension: the square function of ∫|K_{h,n_i}(x,t)|φ_i(t)dt is bounded on L^p with norm C 2^{-c|h|} (TransitionVectorBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L557
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L561
CONTRACT_ID: phase3.s_tk_vector_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0, p > 1 real; μ > 0; K satisfies K1)-K4) with (μ,δ); ι a finite type; n : ι → ℤ (repetitions allowed); h ∈ ℤ; φ_i : ℝ → [0,∞] measurable
SOURCE_QUANTIFIERS: ∃ c > 0 ∀ μ > 0 ∃ C ∈ [0,∞) ∀ K ∀ ι, n, h, φ
SOURCE_CONCLUSION: (direct) ∫_ℝ (∑_i (∫|K_{h,n_i}(x,t)| φ_i(t) dt)^2)^{p/2} dx ≤ C 2^{-c|h|} ∫(∑_i φ_i^2)^{p/2}; (transposed) ∫_ℝ (∑_i (∫|K_{h,n_i}(x,t)| φ_i(x) dx)^2)^{p/2} dt ≤ C 2^{-c|h|} ∫(∑_i φ_i^2)^{p/2}
CONSTANT_SCOPE: c depends on (δ,p) only; C depends on (μ,δ,p); both uniform in K, ι, n, h, φ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tk-row-point, s-tk-col-copoint, s-positive-kernel-sq, s-max-theorem, d-transition-kernel, d-dyadic-interval, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-tk-row-point | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the row and pointwise bounds carry the decay 2^{-ρ∣h∣}
EDGE: s-tk-col-copoint | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the column and co-pointwise bounds give the dominating operator M∘M and the transposed rows
EDGE: s-positive-kernel-sq | Fourier_Haar_Multiplers.tex#S3@L556-L561 | the bounds 2a (p > 2), 2b (p = 2) and 2c (p < 2, by duality) for positive kernels
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S3@L556-L561 | M∘M bounded on L^s, s = (p/2)' (direct), M_q bounded on L^s with 1 < q < s (transposed)
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L555 | the kernels K_{h,n_i}
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L552-L555 | premise: K satisfies K1)-K4)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L555 | joint measurability of K_{h,n}(x,t), a premise of s-positive-kernel-sq: (y19) averages over I_n(x) and I_{n-1}(x), and the set of (x,u) with u ∈ I_n(x) is measurable
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransitionVectorBound.lean:FourierHaarMultipliers.lintegral_sum_sq_transitionKernel_le
LEAN_NOTE: with lintegral_sum_sq_transitionKernel_transpose_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces '(pointd) then (u41)' in the proof of P1 (tex:552-557) and, in its transposed form, (y27) in the proof of C-smooth. Direct and transposed statements are proved together (p < 2 by duality swaps them). For p > 2 the admissible q satisfies 1 < q < (p/2)' and 2(q-1) ≤ δq; the rate c is then the minimum with the 'half' lost to the geometric mean (blueprint review section 3), depending on (δ,p) only.

NODE: s-tensor-operator
KIND: step
TITLE: Schur-class kernels and the bounded operator f ↦ ∫∏_j k_j(x_j,y_j) f(y) dy on L^p(ℝ^d) (TensorOperator)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L472-L477
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L479-L483
CONTRACT_ID: phase3.s_tensor_operator
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; d ∈ ℕ; k_j : ℝ → ℝ → ℂ (j < d) of Schur class, i.e. jointly measurable with ∫|k(x,y)|dy ≤ a and ∫|k(x,y)|dx ≤ a for some a < ∞ and all x resp. y; f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p, k, f
SOURCE_CONCLUSION: (a) the transpose, the composition (k∘l)(x,z) = ∫k(x,y)l(y,z)dy and finite sums of Schur kernels are of Schur class; (b) for f ∈ L^p the integral ∫ (∏_j |k_j(x_j,y_j)|) |f(y)| dy is finite for a.e. x, the function x ↦ ∫ (∏_j k_j(x_j,y_j)) f(y) dy lies in L^p, and the map is a bounded linear operator tensorL p k of L^p(ℝ^d) that agrees a.e. with it; (c) the integral operator depends only on the a.e.-class of f (everywhere in x), and changing each k_j on a null set of ℝ^2 (a.e. x, a.e. y) changes it only a.e.
CONSTANT_SCOPE: the operator norm is at most the product of the Schur constants of the k_j; the statement does not record it, and no constant of the paper is involved
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S3@L479-L483 | tensorL p k is a bounded operator of L^p(ℝ^d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorOperator.lean:FourierHaarMultipliers.coeFn_tensorL
LEAN_NOTE: with memLp_tensorIntegral, ae_lintegral_kernel_lt_top, tensorIntegral_congr_ae, tensorIntegral_congr_kernel, IsSchurKernel.transpose, IsSchurKernel.kernelComp, IsSchurKernel.sum; ae_lintegral_kernel_lt_top is private (absolute convergence in (b)); orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the paper asserts at tex:479-486 that the operators ΔH_𝐧 and 𝒰_{𝐧+𝐡} are integral operators with product kernels and that operators in distinct variables commute (citing Kar6, Lemma 7); the formal proof needs L^p boundedness (Schur's test on the product kernel) and a.e. finiteness of ∫∏|k_j||f| (blueprint RD section 1).

NODE: s-tensor-calculus
KIND: step
TITLE: Calculus of the tensor integral operators: composition, adjoint, sums over a box, null sets, separate variables (TensorOperator)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L477-L483
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L479-L483
CONTRACT_ID: phase3.s_tensor_calculus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞ with p' conjugate; k_j, l_j of Schur class (j < d); for sums, kernels k_{j,a} of Schur class (a ∈ ℤ) and s ⊂ ℤ finite; f ∈ L^p(ℝ^d), g ∈ L^{p'}(ℝ^d); for separate variables, operators O_j : (ℝ → ℂ) → ℝ → ℂ with O_jφ(x) = ∫k_j(x,s)φ(s)ds whenever s ↦ k_j(x,s)φ(s) is integrable, and f ∈ L^p strongly measurable
SOURCE_QUANTIFIERS: ∀ d, p, k, l, f, g as indicated
SOURCE_CONCLUSION: (a) tensorL_k(tensorL_l f) = tensorL_{(k_j∘l_j)_j} f; (b) ∫(tensorL_k f)g = ∫ f (tensorL^{p'}_{(k_j^T)_j} g) with k^T(x,y) = k(y,x), no complex conjugation; (c) ∑_{i ∈ s^d} tensorL_{(k_{j,i_j})_j} f = tensorL_{(∑_{a∈s}k_{j,a})_j} f; (d) kernels equal for a.e. x, a.e. y in every variable give equal operators; (e) the iterated operator (…(O_d f)…)(x_1,…) with O_j acting in the variable x_j (first variable outermost) equals the product-kernel integral a.e.
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tensor-operator
ROUTES: -
ROUTE_FOR: -
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L479-L483 | tensorL and the Schur class; all identities are between such operators
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorOperator.lean:FourierHaarMultipliers.tensorL_comp
LEAN_NOTE: with integral_tensorL_mul, sum_piFinset_tensorL, tensorL_congr, foldr_update_ae_eq_tensorIntegral; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:479-483 'operators acting in distinct variables commute' and 'consequently T_{h,n} has the integral kernel prodker' (Kar6, Lemma 7) are replaced by a single Fubini argument (blueprint RD section 1, 'separate variables': induction on the set of coordinates with the finiteness sets A_l(x)).

NODE: s-haar-kernel-1d
KIND: step
TITLE: One-dimensional kernel identities: the kernel of ΔH_n, K^T adapted, ΔH_n∘U_{n+h} and U_{n+h}∘ΔH_n have the transition kernels (TensorHaarKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L309
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L480-L486
CONTRACT_ID: phase3.s_haar_kernel_1d
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: haarKernel n x y = 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y) ∈ ℂ; δ > 0 for items (iii)-(vi); K satisfies K1)-K4) with (μ,δ); h, n, m ∈ ℤ; K^T_n(x,y) = K_n(y,x); φ : ℝ → ℂ in item (vii)
SOURCE_QUANTIFIERS: ∀ n, m, h ∈ ℤ, ∀ x, z, t ∈ ℝ
SOURCE_CONCLUSION: (i) haarKernel n is of Schur class and symmetric; (ii) (haarKernel m ∘ haarKernel n)(x,z) = haarKernel n (x,z) if m = n and 0 otherwise; (iii) K^T satisfies K1)-K4) with the same (μ,δ); (iv) every K_n is of Schur class; (v) (haarKernel n ∘ K_{n+h})(x,t) = K_{h,n}(x,t) and (K_{n+h} ∘ haarKernel n)(x,t) = K^T_{h,n}(t,x), where K^T_{h,n} is the transition kernel of the family K^T; (vi) the transition kernels K_{h,n} are of Schur class; (vii) if s ↦ haarKernel n (x,s) φ(s) is integrable then φ is integrable on I_{n-1}(x) and ∫ haarKernel n (x,s) φ(s) ds = ΔH_nφ(x)
CONSTANT_SCOPE: none (identities); the Schur constants depend on (μ,δ)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tensor-operator, d-kernel-conditions, d-transition-kernel, d-dyadic-interval, d-haar-difference, d-haar-average
ROUTES: -
ROUTE_FOR: -
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L480-L483 | Schur class and the composition kernelComp
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L480-L486 | premise K1)-K4); items (iii), (iv) and (v) use K1) and the symmetry of the conditions
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L483-L486 | items (v), (vi): the kernels K_{h,n} (y19)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L307-L308 | haarKernel n is written with I_n(x) and I_{n-1}(x); the proofs use their nesting, symmetry and lengths
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L307-L307 | item (vii): the two terms of haarKernel n are the terms H_n and H_{n-1} of ΔH_n
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L307-L307 | item (vii): H_n and H_{n-1} are opened to averages over I_n(x) and I_{n-1}(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorHaarKernel.lean:FourierHaarMultipliers.kernelComp_haarKernel
LEAN_NOTE: with isSchurKernel_haarKernel, haarKernel_comm, IsAdaptedKernelFamily.transpose, IsAdaptedKernelFamily.isSchurKernel, kernelComp_haarKernel_left, kernelComp_haarKernel_right, isSchurKernel_transitionKernel, integral_haarKernel_mul, integrableOn_of_integrable_haarKernel_mul; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: (repn) tex:301-309 states T_{h,n}f(x) = ∫K_{h,n}(x,t)f(t)dt and tex:483-486 its tensor form; the transposed identity (v) and 'K4) gives the adjoints' (tex:539, 666) are used silently by the paper. Item (iii) is the content of 'K4) says that K^T is again adapted'.

NODE: s-haar-block-ops
KIND: step
TITLE: ΔH_𝐧 as a bounded operator haarL on L^p(ℝ^d): agreement with haarBlock and with tensorHaarDifference, orthogonality, self-adjointness (TensorHaarKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L477-L480
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L542-L542
CONTRACT_ID: phase3.s_haar_block_ops
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞ with p' conjugate; d ∈ ℕ; 𝐧, 𝐦 ∈ ℤ^d; f ∈ L^p(ℝ^d), g ∈ L^{p'}(ℝ^d); haarL p 𝐧 = tensorL p (haarKernel n_j)_j
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, 𝐦, f, g
SOURCE_CONCLUSION: (a) haarL p 𝐧 f =ᵐ tensorHaarDifference 𝐧 f and haarBlock 𝐧 f = haarL p 𝐧 f (in particular ΔH_𝐧 f ∈ L^p); (b) haarL p 𝐦 (haarL p 𝐧 f) = haarL p 𝐧 f if 𝐦 = 𝐧 and 0 otherwise; (c) ∫(haarL p 𝐧 f) g = ∫ f (haarL p' 𝐧 g)
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-haar-block, d-tensor-haar-difference, d-haar-difference, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L477-L480 | the L^p element ΔH_𝐧 f
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S3@L477-L480 | the composition of the one-dimensional ΔH_{n_j}
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L477-L480 | the operators O_j = ΔH_{n_j} to which s-tensor-calculus (e) is applied
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L477-L480 | haarL is a tensorL of Schur kernels
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L477-L480 | composition of tensor operators and the transposed kernel, symmetric here; iterated operators equal the product-kernel integral
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L477-L480 | (i), (ii): haarKernel is Schur, symmetric, and haarKernel m ∘ haarKernel n = δ_{mn} haarKernel n; (vii): haarKernel n represents ΔH_n, the premise of s-tensor-calculus (e)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorHaarKernel.lean:FourierHaarMultipliers.haarBlock_eq_haarL
LEAN_NOTE: with coeFn_haarL, haarL_haarL, integral_haarL_mul; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:477-480 defines ΔH_𝐧 on ℝ^d as the composition of the one-dimensional projections and tex:542 uses ΔH_𝐦ΔH_𝐧 = 0 (𝐦 ≠ 𝐧) without proof. Ruling R14: ΔH_𝐧 is the composition; its agreement with the projection of tex:201-202 is c-haar-block-expansion (ruling R27, Phase 4), which consumes this node.

NODE: s-kernel-band-ops
KIND: step
TITLE: The operators 𝒰_𝐧 and 𝒰^±_𝐧 on L^p(ℝ^d): a.e. identification, adjoint of the band operator, and the composites ΔH_𝐧∘𝒰_{𝐧+𝐡}, 𝒰_{𝐧+𝐡}∘ΔH_𝐧 (TensorHaarKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L480-L486
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L547-L550
CONTRACT_ID: phase3.s_kernel_band_ops
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞ with p' conjugate; d ∈ ℕ; δ > 0; K satisfies K1)-K4) with (μ,δ); ν ∈ ℕ; 𝐧, 𝐡 ∈ ℤ^d; f ∈ L^p, g ∈ L^{p'}; haarL p 𝐧 = tensorL p (haarKernel n_j)_j as in s-haar-block-ops; kernelL p K 𝐧 = tensorL p (K_{n_j})_j; bandL p K ν 𝐧 = ∑_{𝐢 ∈ {-ν,…,ν}^d} kernelL p K (𝐧+𝐢)
SOURCE_QUANTIFIERS: ∀ d, p, μ, δ, K, ν, 𝐧, 𝐡, f, g
SOURCE_CONCLUSION: (a) kernelL p K 𝐧 f =ᵐ 𝒰_𝐧 f (tensorKernelOperator) and bandL p K ν 𝐧 f =ᵐ 𝒰^±_𝐧 f (bandOperator); (b) ∫(bandL p K ν 𝐧 f) g = ∫ f (bandL p' K^T ν 𝐧 g); (c) haarL p 𝐧 (kernelL p K (𝐧+𝐡) f) = tensorL p (K_{h_j,n_j})_j f, the operator with the product kernel ∏_j K_{h_j,n_j} (prodker); (d) kernelL p K (𝐧+𝐡) (haarL p 𝐧 f) = tensorL p ((x,t) ↦ K^T_{h_j,n_j}(t,x))_j f; (e) the transition kernels K_{h,n} are of Schur class
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-tensor-kernel-operator, d-band-operator, d-kernel-conditions, d-transition-kernel, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d
ROUTES: -
ROUTE_FOR: -
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L480-L483 | (a): kernelL is the operator 𝒰_𝐧
EDGE: d-band-operator | Fourier_Haar_Multiplers.tex#S3@L547-L550 | (a), (b): bandL is the band sum 𝒰^±_𝐧
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L480-L483 | premise: K1)-K4), used for the Schur class of K_n and of K^T
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L483-L486 | (c)-(e): the kernels K_{h_j,n_j}
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L480-L483 | kernelL, bandL are tensorL of Schur kernels
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L480-L483 | composition, for (c) and (d), and the adjoint with transposed kernels, for (b), applied to each term of the band sum
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L480-L486 | (i), (iv), (vi): haarKernel n, K_n and K_{h,n} are of Schur class; (v): the two one-dimensional compositions are transition kernels, of K and of K^T
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorHaarKernel.lean:FourierHaarMultipliers.coeFn_kernelL
LEAN_NOTE: with coeFn_bandL, integral_bandL_mul, haarL_kernelL, kernelL_haarL, isSchurKernel_transitionKernel; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: T_{𝐡,𝐧} = ΔH_𝐧∘𝒰_{𝐧+𝐡} and its product kernel (tex:480-486) are asserted without proof; (d) is the dual composite 𝒰_{𝐧+𝐡}∘ΔH_𝐧 that the paper uses implicitly through B_𝐡 and B_𝐡^* = A_𝐡 (tex:538). (c) is the kernel claim of (prodker) with the product written out, that is, with the formula that defines d-tensor-kernel (ruling R10); the proof works with the factors K_{h_j,n_j} only, so there is no edge to that definition.

NODE: s-tensor-vector-bound
KIND: claim
TITLE: Vector bound for the product transition kernels on ℝ^d: ∫(∑_{𝐧∈E}(∫∏_j|K_{h_j,n_j}(x_j,t_j)|φ_𝐧(t)dt)^2)^{p/2} ≤ C 2^{-c‖𝐡‖₁}∫(∑φ_𝐧^2)^{p/2} (TensorVectorBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L557
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L561
CONTRACT_ID: phase3.s_tensor_vector_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0, p > 1 real; d ∈ ℕ; μ > 0; K satisfies K1)-K4) with (μ,δ); E ⊂ ℤ^d finite; 𝐡 ∈ ℤ^d; φ_𝐧 : ℝ^d → [0,∞] measurable
SOURCE_QUANTIFIERS: ∃ c > 0 ∀ d, μ > 0 ∃ C ∈ [0,∞) ∀ K ∀ E, 𝐡, φ
SOURCE_CONCLUSION: (direct) ∫_{ℝ^d} (∑_{𝐧∈E} (∫ (∏_j |K_{h_j,n_j}(x_j,t_j)|) φ_𝐧(t) dt)^2)^{p/2} dx ≤ C 2^{-c‖𝐡‖₁} ∫(∑_{𝐧∈E} φ_𝐧^2)^{p/2}; (transposed) the same with ∏_j |K_{h_j,n_j}(x_j,t_j)| integrated in x against φ_𝐧(x) and the left side integrated in t
CONSTANT_SCOPE: c depends on (δ,p) only (not on d); C depends on (d, μ, δ, p); uniform in K, E, 𝐡, φ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tk-vector-bound, d-tensor-kernel, d-transition-kernel, d-dyadic-interval, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-tk-vector-bound | Fourier_Haar_Multiplers.tex#S3@L552-L557 | one coordinate at a time with the other coordinates frozen (Tonelli, induction on d)
EDGE: d-tensor-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L557 | ∏_j∣K_{h_j,n_j}(x_j,t_j)∣ is the absolute value of the product kernel K_{𝐡,𝐧} of (prodker)
EDGE: d-transition-kernel | Fourier_Haar_Multiplers.tex#S3@L552-L557 | the factors K_{h_j,n_j} are jointly measurable, so Tonelli applies one coordinate at a time
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L552-L557 | premise: K satisfies K1)-K4)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L552-L557 | the joint measurability of K_{h,n}(x,t) opens the averages over I_n(x) and I_{n-1}(x) in (y19)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorVectorBound.lean:FourierHaarMultipliers.lintegral_sum_sq_tensorTransition_le
LEAN_NOTE: with lintegral_sum_sq_tensorTransition_transpose_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces (pointd) (tex:487-491) and the application of the iterated Fefferman-Stein inequality (tex:556-557). The iteration is over the coordinates of a positive kernel (Tonelli), so no ℓ^2-valued Calderon-Zygmund theory is needed. The product kernel enters only through its absolute value.

NODE: s-tensor-lp-square
KIND: claim
TITLE: d-dimensional Haar Littlewood-Paley inequalities for the composed ΔH_𝐧: ‖sq_E(ΔH_𝐧 f)‖_p ≲ ‖f‖_p and ‖∑_E ΔH_𝐧 g_𝐧‖_p ≲ ‖sq_E(g_𝐧)‖_p (TensorLittlewoodPaley)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
CONTRACT_ID: phase3.s_tensor_lp_square
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞ real; d ∈ ℕ; E ⊂ ℤ^d finite; f, g_𝐧 : ℝ^d → ℂ strongly measurable (no integrability); ΔH_𝐧 = tensorHaarDifference
SOURCE_QUANTIFIERS: ∀ p, d ∃ C ∈ [0,∞) ∀ E, f, g
SOURCE_CONCLUSION: ∫(∑_{𝐧∈E} ‖ΔH_𝐧 f(x)‖^2)^{p/2} dx ≤ C ∫‖f‖^p, and ∫‖∑_{𝐧∈E} ΔH_𝐧 g_𝐧(x)‖^p dx ≤ C ∫(∑_{𝐧∈E} ‖g_𝐧(x)‖^2)^{p/2} dx
CONSTANT_SCOPE: C depends on (p,d) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-lp-upper, s-haar-lp-lower, d-tensor-haar-difference, s-dyadic-avg-hilbert, d-haar-difference, d-haar-average, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-lp-upper | Fourier_Haar_Multiplers.tex#S2@L396-L400 | applied in one coordinate with H = ℓ^2 of the already treated coordinates (blueprint RD section 2, upper LP step)
EDGE: s-haar-lp-lower | Fourier_Haar_Multiplers.tex#S2@L396-L400 | the lower LP step, peeling off coordinate 0 first with the inner sums as data
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the operators ΔH_𝐧 acting in the separate variables
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S2@L396-L400 | haarDifference is the case H = ℂ of D_n in each coordinate
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the factors ΔH_{n_j} act in one coordinate with the others frozen; a component of D_nG for an ℓ^2-valued G is ΔH_n of that component
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S2@L400-L400 | H_n is opened to an integral over I_n(x_j): the functions produced at each step are measurable in all coordinates, as Tonelli requires
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S2@L400-L400 | the same point: the set of (x,t) with t ∈ I_n(x) is measurable
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TensorLittlewoodPaley.lean:FourierHaarMultipliers.lintegral_tensorHaar_square_le
LEAN_NOTE: with lintegral_tensorHaar_sum_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:400 states the d-dimensional analogue 'follows from (y21) by iteration' without proof; here the iteration is done once for any finite index type and one coordinate, then over the coordinates. No cited (y21): the one-dimensional inequalities are s-haar-lp-upper and s-haar-lp-lower.

NODE: s-lp-square-calculus
KIND: step
TITLE: Calculus of the square function of an L^p family: shift invariance, monotonicity, partial sums, tails, Minkowski, Hölder pairing, converse of Hölder (LpSquareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L558-L562
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L558-L562
CONTRACT_ID: phase3.s_lp_square_calculus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 ≤ p < ∞ (1 < p < ∞ with p' conjugate in the last two items); F, G : ℤ^d → (ℝ^d → ℂ) a.e.-strongly measurable families; E ⊂ ℤ^d finite; 𝐡 ∈ ℤ^d; sq = squareFunction
SOURCE_QUANTIFIERS: ∀ such data (each item with its own hypotheses)
SOURCE_CONCLUSION: (a) sq F is a.e.-measurable and sq(F_{·+𝐡}) = sq F; (b) ‖F_𝐧‖ ≤ ‖G_𝐧‖ a.e. for all 𝐧 gives ‖sq F‖_p ≤ ‖sq G‖_p; (c) if ∫(∑_{𝐧∈E}‖F_𝐧‖^2)^{p/2} ≤ B^p for every finite E then ‖sq F‖_p ≤ B, and ∫(∑_E ‖F_𝐧‖^2)^{p/2} = ‖sq(F·1_E)‖_p^p; (d) ‖sq F‖_p < ∞ implies ‖sq(F·1_{E^c})‖_p → 0 along the finite sets E; (e) Minkowski: ‖F_𝐧‖ ≤ ∑'_i ‖G_{i,𝐧}‖ a.e. for all 𝐧 gives ‖sq F‖_p ≤ ∑'_i ‖sq G_i‖_p over a countable family; (f) if F_𝐧 ∈ L^p and G_𝐧 ∈ L^{p'} for all 𝐧 then ‖∑_{𝐧∈E}∫F_𝐧G_𝐧‖ ≤ ‖sq(F·1_E)‖_p ‖sq G‖_{p'}; (g) for F ∈ L^p, if ‖∫Fg‖ ≤ A‖g‖_{p'} for all g ∈ L^{p'} then ‖F‖_p ≤ A
CONSTANT_SCOPE: none (inequalities with constant 1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-square-function, d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S3@L558-L562 | all items concern sq F = (∑‖F_𝐧‖^2)^{1/2}
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S3@L558-L562 | (g) concerns L^p(ℝ^d) and its dual pairing with L^{p'}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/LpSquareFunction.lean:FourierHaarMultipliers.eLpNorm_squareFunction_le_tsum
LEAN_NOTE: with aemeasurable_squareFunction, squareFunction_comp_add, eLpNorm_squareFunction_mono, eLpNorm_squareFunction_le_of_finset, lintegral_finset_sq_eq, tendsto_eLpNorm_squareFunction_tail, enorm_sum_integral_mul_le, enorm_le_of_forall_integral_mul_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the chain (y23) at tex:558-562 shifts the index 𝐧 ↦ 𝐧+𝐡 inside a square function and uses the L^p norm of the square function as a norm without comment; the formal proof needs these structural facts of L^p(ℓ^2) (shift, Minkowski, tails, the converse of Hölder for the dual pairing) explicitly.

NODE: s-lp-sums
KIND: step
TITLE: Sums in L^p and in weak L^p: summability of 2^{-c‖𝐡‖₁}, domination of unconditional sums, Minkowski for maximal sums, weighted union bound (LpSums)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L615-L624
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L615-L624
CONTRACT_ID: phase3.s_lp_sums
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p ∈ [1,∞] (p < ∞ in the weak items); c > 0; u : ι → L^p(ℝ^d) with ι countable; Λ : ℕ → ℤ^d → ℂ; X_i : ℝ^d → [0,∞] a.e.-measurable; X_𝐡, M for the weak summation
SOURCE_QUANTIFIERS: ∀ d, c, p as indicated; the constant in (f) ∃ C ∈ [0,∞) depending on (d,p,c) only, ∀ X, M
SOURCE_CONCLUSION: (a) ∑'_{𝐡∈ℤ^d} 2^{-c‖𝐡‖₁} < ∞; (b) if (u_i) is unconditionally summable in L^p with sum U then ‖U(x)‖ ≤ ∑'_i ‖u_i(x)‖ a.e.; (c) maximalSum Λ u is a.e.-measurable; (d) ‖∑'_i X_i‖_p ≤ ∑'_i ‖X_i‖_p; (e) weakLpNorm is monotone under a.e. inequality; (f) if weakLpNorm(X_𝐡, p) ≤ M·2^{-c‖𝐡‖₁} for every 𝐡 then weakLpNorm(∑'_𝐡 X_𝐡, p) ≤ C·M
CONSTANT_SCOPE: C in (f) depends on (d,p,c) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-maximal-sum, d-weak-lp-norm, d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L615-L617 | (c): measurability of maximalSum
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L619-L624 | (e), (f): the weak L^p quasi-norm
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S3@L615-L617 | (b): sums in L^p(ℝ^d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/LpSums.lean:FourierHaarMultipliers.weakLpNorm_tsum_le
LEAN_NOTE: with tsum_two_rpow_neg_abs_ne_top, enorm_le_tsum_of_hasSum, aemeasurable_maximalSum, eLpNorm_tsum_le, weakLpNorm_mono_ae; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: (f) replaces the equivalent norm ‖f‖_{(p,∞)} = sup |E|^{-1/p'}∫_E|f| and the citation of Graf, Ch. 1 (tex:619-624) by a weighted union bound (blueprint section 6, weak type): |{∑X_𝐡 > λ}| ≤ ∑|{X_𝐡 > c_𝐡 λ}| with ∑c_𝐡 = 1 and c_𝐡 ≍ 2^{-c‖𝐡‖₁/2}. (a), (b), (d) are the 'sum over 𝐡' of tex:617.

NODE: s-dilation-shift
KIND: step
TITLE: Dilation covariance of the Haar family and shift invariance of the maximal bounds: ‖ℋ*_{Λ_𝐡}‖ = ‖ℋ*_Λ‖ (shiftinv) (LpDilation)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L512-L515
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L588-L593
CONTRACT_ID: phase3.s_dilation_shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; d ∈ ℕ; (i) the family 𝐧 ↦ haarL p 𝐧; (ii) T : LpFamily d p dilation covariant, Λ : ℕ → ℤ^d → ℂ, A ∈ [0,∞], 𝐡 ∈ ℤ^d, Λ_𝐡(k,𝐧) = Λ(k,𝐧+𝐡)
SOURCE_QUANTIFIERS: (i) a fact about the Haar family; (ii) ∀ T, Λ, A, 𝐡, f
SOURCE_CONCLUSION: (i) the Haar family is dilation covariant (IsDilationCovariant); (ii) if ‖maximalSum Λ (T_·f)‖_p ≤ A‖f‖_p for all f then ‖maximalSum Λ_𝐡 (T_·f)‖_p ≤ A‖f‖_p for all f and all 𝐡; the same for weakLpNorm(·,p)
CONSTANT_SCOPE: no constants lost: the factor 2^{-(h_1+…+h_d)/r} of σ_𝐡 cancels against that of its inverse (tex:514-515)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dilation-covariant, d-maximal-sum, d-weak-lp-norm, s-haar-block-ops, d-tensor-haar-difference, d-haar-difference, d-haar-average, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-dilation-covariant | Fourier_Haar_Multiplers.tex#S3@L588-L593 | (i) is this property for the Haar family; (ii) uses S_{𝐧+𝐡}σ_𝐡 = σ_𝐡S_𝐧
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L588-L593 | the maximal sums of the shifted array
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L592-L593 | the weak-type form of shiftinv
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): haarL 𝐧 f = tensorHaarDifference 𝐧 f a.e., so it is enough to scale the composition
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): the composition is scaled one variable at a time
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): ΔH_{n+h}(φ(2^h·))(x) = (ΔH_nφ)(2^h x), from the same identity for H_n and H_{n-1}
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): the averages H_n are opened and the variable is changed in the integral
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L512-L513 | (i): 2^h I_{n+h}(x) = I_n(2^h x), the grid statement of the source
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: director-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/LpDilation.lean:FourierHaarMultipliers.IsDilationCovariant.eLpNorm_maximalSum_shift
LEAN_NOTE: with IsDilationCovariant.weakLpNorm_maximalSum_shift, isDilationCovariant_haarL; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:512-515 state 'σ_𝐡 maps the dyadic grid of generation 𝐧+𝐡 onto that of 𝐧' and the norm of σ_𝐡 without proof; shiftinv (tex:591-593) is stated for both the strong and the weak norm. The dilation covariance of the Fourier family {𝒯_𝐧} (tex:513-514) is not part of this node; it is s-sharp-orthogonal-dilation.

NODE: s-haar-partial-sums
KIND: step
TITLE: Box partial sums of the Haar blocks converge: ∑_{‖𝐧‖_∞≤N} ΔH_𝐧 f → f in L^p(ℝ^d) (HaarPartialSums)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L214
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L595-L599
CONTRACT_ID: phase3.s_haar_partial_sums
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p, f
SOURCE_CONCLUSION: ∑_{𝐧 ∈ {-N,…,N}^d} haarL p 𝐧 f → f in L^p(ℝ^d) as N → ∞
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-block-ops, s-haar-kernel-1d, s-tensor-calculus, s-tensor-operator, s-max-theorem, s-dyadic-avg-enn, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L595-L599 | ΔH_𝐧 is the L^p operator haarL 𝐧 = tensorL of the kernels haarKernel (n_j)
EDGE: s-max-theorem | Fourier_Haar_Multiplers.tex#S3@L595-L599 | M1_{[-R,R]} ∈ L^p, giving a dominating function for dominated convergence
EDGE: s-dyadic-avg-enn | Fourier_Haar_Multiplers.tex#S3@L595-L599 | (vii): the averages e_N, e_{-N-1} of the indicator are ≤ 2M of it; the definition of E_n: its kernel has row and column integrals 1, which gives the uniform bound 2^d by the Schur test for the kernel ∏_j(e_N+e_{-N-1})
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L595-L599 | the formula haarKernel n = e_n - e_{n-1}, which telescopes to e_N - e_{-N-1}, and its Schur class
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L595-L599 | (c): the sum over the box is the tensorL of the one-variable sums of kernels
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L595-L599 | the a.e. representation of that tensorL by its kernel integral
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S3@L595-L599 | e_N(x,y) = 2^N 1_{I_N(x)}(y): for N → ∞ the intervals shrink to x, and e_{-N-1} ≤ 2^{-N-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarPartialSums.lean:FourierHaarMultipliers.tendsto_sum_box_haarL
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: 'using ∑_𝐦 ΔH_𝐦 = I' (tex:595) is invoked without proof (tex:211-212). Proved for continuous f with support in [-R,R]^d and |f| ≤ m by dominated convergence; the box sums are at most m∏4M1_{[-R,R]}(x_j), since each factor is a difference of two averages, each at most 2M1_{[-R,R]}(x_j). Then by density and the uniform bound 2^d of the operators.

NODE: s-haar-lp-bounds
KIND: step
TITLE: Littlewood-Paley bounds for ΔH_𝐧 on L^p(ℝ^d): ‖sq(ΔH_𝐧 f)‖_p ≲ ‖f‖_p, unconditional convergence of ∑ΔH_𝐧 u_𝐧, bounded Haar multipliers (HaarBlockEstimates)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L212-L213
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L542-L546
CONTRACT_ID: phase3.s_haar_lp_bounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; f ∈ L^p(ℝ^d); u : ℤ^d → L^p(ℝ^d); λ : ℤ^d → ℂ with ‖λ_𝐧‖ ≤ 1
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ f, u, λ
SOURCE_CONCLUSION: (i) ‖sq(haarL p 𝐧 f)‖_p ≤ C‖f‖_p; (ii) if ‖sq(haarL p 𝐧 (u_𝐧))‖_p < ∞ then (haarL p 𝐧 u_𝐧)_𝐧 is unconditionally summable in L^p and ‖∑'_𝐧 haarL p 𝐧 u_𝐧‖ ≤ C‖sq(haarL p 𝐧 u_𝐧)‖_p; (iii) (λ_𝐧 haarL p 𝐧 f)_𝐧 is unconditionally summable and ‖∑'_𝐧 λ_𝐧 haarL p 𝐧 f‖ ≤ C‖f‖_p
CONSTANT_SCOPE: C depends on (d,p) only (three constants in the three items)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tensor-lp-square, s-lp-square-calculus, s-haar-block-ops
ROUTES: -
ROUTE_FOR: -
EDGE: s-tensor-lp-square | Fourier_Haar_Multiplers.tex#S3@L542-L546 | the finite-set Littlewood-Paley bounds for both directions
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L542-L546 | finite partial sums determine the norm; tails of a finite square function tend to 0, giving unconditional convergence
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L542-L542 | ΔH_𝐧 = ΔH_𝐧ΔH_𝐧 (idempotence), so ∑ΔH_𝐧 u_𝐧 = ∑ΔH_𝐧(ΔH_𝐧 u_𝐧)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarBlockEstimates.lean:FourierHaarMultipliers.summable_haarL
LEAN_NOTE: with eLpNorm_squareFunction_haarL_le, norm_tsum_smul_haarL_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the use of the two-sided Littlewood-Paley inequality (y21) at tex:542-546 ('‖A_𝐡 f‖_p ∼ ‖sq(ΔH_𝐧S_{𝐧+𝐡}f)‖_p'): only the upper bound by the square function and the tails are needed, and convergence is proved instead of assumed (R18). (iii) is the Haar-multiplier bound used in T2.

NODE: s-haar-band-decay
KIND: claim
TITLE: Decay of the Haar square function of a band-reproduced sequence: ‖sq(ΔH_𝐧 u_{𝐧+𝐡})‖_p ≤ C 2^{-c‖𝐡‖₁}‖sq(u)‖_p (HaarBlockEstimates)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L547-L555
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L547-L555
CONTRACT_ID: phase3.s_haar_band_decay
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0; 1 < p < ∞; d ∈ ℕ; μ > 0; ν ∈ ℕ; K satisfies K1)-K4) with (μ,δ); u : ℤ^d → L^p(ℝ^d) with bandL p K ν 𝐧 (u_𝐧) = u_𝐧 for all 𝐧 (the L^p form of (S1)); 𝐡 ∈ ℤ^d
SOURCE_QUANTIFIERS: ∃ c > 0 ∀ d, μ, ν ∃ C ∈ [0,∞) ∀ K ∀ u, 𝐡
SOURCE_CONCLUSION: ‖sq(𝐧 ↦ haarL p 𝐧 (u_{𝐧+𝐡}))‖_p ≤ C · 2^{-c‖𝐡‖₁} · ‖sq(u)‖_p
CONSTANT_SCOPE: c depends on (δ,p) only; C depends on (d, μ, δ, p, ν); uniform in K, u, 𝐡
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tensor-vector-bound, s-kernel-band-ops, s-lp-square-calculus, s-haar-block-ops, s-tensor-operator, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-tensor-vector-bound | Fourier_Haar_Multiplers.tex#S3@L551-L555 | each term haarL 𝐧 𝒰_{𝐧+𝐡+𝐢} has the positive majorant ∏∣K_{h_j+i_j,n_j}∣ and is bounded with decay 2^{-c‖𝐡+𝐢‖₁}
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L547-L550 | ΔH_𝐧 u_{𝐧+𝐡} = ∑_{‖𝐢‖_∞≤ν} ΔH_𝐧 𝒰_{𝐧+𝐡+𝐢} u_{𝐧+𝐡} with the product transition kernels (tex:549)
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L551-L555 | Minkowski over the (2ν+1)^d band terms and the shift 𝐧 ↦ 𝐧+𝐡 inside the square function
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L547-L550 | haarL, the operator ΔH_𝐧 on L^p
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L551-L555 | pointwise a.e. representation of tensorL by its product-kernel integral, to dominate it by the positive operator
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L547-L555 | premise: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarBlockEstimates.lean:FourierHaarMultipliers.eLpNorm_squareFunction_haarL_band_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the pointwise bound |ΔH_𝐧S_{𝐧+𝐡}f| ≲_ν γ^{‖𝐡‖₁} M_q^S(S_{𝐧+𝐡}f) of tex:551-555 (from (pointd)) followed by (u41) is replaced by a vector bound that works for every sequence u with u_𝐧 = 𝒰^±_𝐧 u_𝐧 (not only for S_𝐧 f); the counting (2ν+1)^d terms and 2^{-c‖𝐡+𝐢‖₁} ≤ 2^{cdν}2^{-c‖𝐡‖₁} is kept (tex:551-552).

NODE: s-p1-forward
KIND: step
TITLE: P1 for A_𝐡 = ∑_𝐧 ΔH_𝐧 S_{𝐧+𝐡}: unconditional convergence and the bound C B 2^{-c‖𝐡‖₁}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L523-L535
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L541-L562
CONTRACT_ID: phase3.s_p1_forward
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the hypotheses of p-p1 (δ > 0, 1 < p < ∞, p' conjugate, d, μ > 0, ν, K with K1)-K4), B, S, S' with IsSubordinate K ν B S S', 𝐡)
SOURCE_QUANTIFIERS: ∃ c > 0 depending on (δ,p) ∀ d, μ, ν ∃ C ∀ K, B, S, S' ∀ 𝐡
SOURCE_CONCLUSION: there is a bounded operator A_𝐡 on L^p such that for all f ∈ L^p the family (ΔH_𝐧(S_{𝐧+𝐡}f))_𝐧 is unconditionally summable in L^p with sum A_𝐡 f, and ‖A_𝐡‖ ≤ C·B·2^{-c‖𝐡‖₁}
CONSTANT_SCOPE: c depends on (δ,p) only; C depends on (d, μ, δ, p, ν); B explicit (R17); only (S2) for S at r = p is used
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-band-decay, s-haar-lp-bounds, s-haar-block-ops, s-kernel-band-ops, d-is-subordinate, d-haar-block, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-band-decay | Fourier_Haar_Multiplers.tex#S3@L547-L555 | applied to u_𝐧 = S_𝐧 f, which satisfies u_𝐧 = 𝒰^±_𝐧 u_𝐧 by (S1)
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S3@L542-L546 | (ii): the series ∑ΔH_𝐧(S_{𝐧+𝐡}f) converges unconditionally with the bound by the square function
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L542-L542 | haarBlock = haarL, so P1's blocks are the operators of the estimates
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L547-L548 | S_𝐧 f =ᵐ 𝒰^±_𝐧(S_𝐧 f) is bandL (S_𝐧 f) = S_𝐧 f in L^p
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L558-L562 | (S1) left and (S2) for S at r = p: ‖sq(S_𝐧f)‖_p ≤ B‖f‖_p
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L526-L527 | the operators ΔH_𝐧
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L523-L525 | premise: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/HaarBlockDecay.lean:FourierHaarMultipliers.Internal.exists_left
LEAN_NOTE: private declaration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: Differs from the paper (tex:541-562) in replacing (y21), (pointd) and (u41) by s-haar-lp-bounds and s-haar-band-decay; no dense subspace (tex:519-521): A_𝐡 is defined on all of L^p as an unconditional sum. The step 'ΔH_𝐧A_𝐡f = ΔH_𝐧S_{𝐧+𝐡}f' of tex:542 is not needed for the existence of A_𝐡 but is used in the transference series (s-forward-series).

NODE: s-p1-dual
KIND: step
TITLE: P1 for B_𝐡 = ∑_𝐧 S_{𝐧+𝐡} ΔH_𝐧 by duality with the adjoint family: unconditional convergence and the bound C B 2^{-c‖𝐡‖₁}
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L523-L535
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L537-L540
CONTRACT_ID: phase3.s_p1_dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the hypotheses of p-p1
SOURCE_QUANTIFIERS: ∃ c > 0 depending on (δ,p) ∀ d, μ, ν ∃ C ∀ K, B, S, S' ∀ 𝐡
SOURCE_CONCLUSION: there is a bounded operator B_𝐡 on L^p such that for all f ∈ L^p the family (S_{𝐧+𝐡}(ΔH_𝐧 f))_𝐧 is unconditionally summable in L^p with sum B_𝐡 f, and ‖B_𝐡‖ ≤ C·B·2^{-c‖𝐡‖₁}
CONSTANT_SCOPE: c depends on (δ,p) only (it is the rate of s-haar-band-decay at p'; the minimum with the rate at p is taken in p-p1); C depends on (d, μ, δ, p, ν); B explicit (R17); only (S2) for S' at r = p' is used
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-band-decay, s-haar-lp-bounds, s-lp-square-calculus, s-kernel-band-ops, s-haar-block-ops, s-haar-kernel-1d, d-is-subordinate, d-haar-block, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-band-decay | Fourier_Haar_Multiplers.tex#S3@L538-L540 | applied to the family K^T at the exponent p' and u_𝐧 = S'_𝐧 g, which is reproduced by (𝒰^±)^T
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S3@L542-L546 | (i): the square function of the ΔH_𝐧 f has finite L^p norm, at most C‖f‖_p; that its tails vanish then follows from s-lp-square-calculus (d)
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L538-L540 | Hölder for the pairing of two square functions, tails, and the converse of Hölder (convergence and norm from the bounds on partial sums)
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L538-L540 | the adjoint of the band operator is the band operator of K^T
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L538-L540 | ΔH_𝐧 is self-adjoint for the pairing ∫fg
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L538-L540 | K^T satisfies K1)-K4) with the same (μ,δ), so the estimates apply to (K^T,p')
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L538-L540 | S_𝐧 = S_𝐧𝒰^±_𝐧 ((S1) right), the adjoint pairing and (S2) for the adjoint family at r = p'
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S3@L526-L527 | the operators ΔH_𝐧
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L523-L525 | premise: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/HaarBlockDecay.lean:FourierHaarMultipliers.Internal.exists_right
LEAN_NOTE: private declaration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: Differs from the paper on purpose. The source's argument (tex:538-540) is correct: B_𝐡^* = ∑ΔH_𝐧S^*_{𝐧+𝐡} is the operator A_𝐡 of the family {S^*_𝐧}, which is subordinate to {𝒰^*_𝐧} because (S1) and K4) pass to adjoints and (S2) is required for both families at r ∈ {p,p'} (tex:503-508). The formal proof argues directly with finite sums and the converse of Hölder (blueprint RD section 5), because convergence of the series B_𝐡 f (R18) does not follow from uniform bounds on its adjoint partial sums alone (blueprint review, section 6).

NODE: s-maximal-shift-sum
KIND: claim
TITLE: Abstract form of the two halves of T2: a series ∑_𝐡 g_𝐡-terms with geometric decay inherits the maximal bound, strongly and weakly (TransferenceSeries)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L609-L624
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L609-L624
CONTRACT_ID: phase3.s_maximal_shift_sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 ≤ p < ∞ with Fact(1 ≤ p); c > 0; T : LpFamily d p; Λ : ℕ → ℤ^d → ℂ; e : ℤ^d ≃ ℤ^d a bijection; g : ℤ^d → L^p; v : ℕ → L^p; A, M ∈ [0,∞]; ‖g_𝐡‖ ≤ M·2^{-c‖𝐡‖₁} for all 𝐡; for every k, HasSum (𝐡 ↦ ∑'_𝐧 Λ(k, 𝐧 + e(𝐡)) T_𝐧(g_𝐡)) (v_k) in L^p
SOURCE_QUANTIFIERS: ∃ C ∈ ℝ≥0 depending on (d,p,c) only ∀ T, Λ, e, g, v, A, M
SOURCE_CONCLUSION: (strong) if ‖maximalSum Λ_𝐡 (T_· f)‖_p ≤ A‖f‖_p for all 𝐡 and f (Λ_𝐡(k,𝐧) = Λ(k,𝐧+𝐡)) then ‖sup_k |v_k|‖_p ≤ C·A·M; (weak) if weakLpNorm(maximalSum Λ_𝐡 (T_· f), p) ≤ A‖f‖_p for all 𝐡 and f then weakLpNorm(sup_k |v_k|, p) ≤ C·A·M
CONSTANT_SCOPE: C depends on (d,p,c) only; independent of T, Λ, e, g, v, A, M
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-lp-sums, d-maximal-sum, d-weak-lp-norm, d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: s-lp-sums | Fourier_Haar_Multiplers.tex#S3@L609-L624 | pointwise domination of the L^p sum by the sum of the norms of the terms, Minkowski in L^p, the weighted union bound for weak L^p, summability of 2^{-c‖𝐡‖₁}
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S3@L609-L616 | the maximal sums of the shifted arrays and of T
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S3@L619-L624 | the weak-type conclusion
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S3@L609-L616 | T is a family of bounded operators on L^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransferenceSeries.lean:FourierHaarMultipliers.maximal_le_of_hasSum_shift
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the source sums 'termwise as above' over 𝐡 (tex:617, 623-624) for the strong and, via an equivalent norm, for the weak norm; here a single abstract lemma serves both T2 halves (forward: e = id, T = ΔH, g_𝐡 = A_𝐡 f; reverse: e = -id, T = S, g_𝐡 = B_𝐡 f). The a.e. step S*_Λ f ≤ ∑_𝐡 ℋ*_{Λ_𝐡}(A_𝐡 f) of tex:601-603 (y17) is the pointwise domination inside it.

NODE: s-forward-series
KIND: step
TITLE: Transference series, forward: ∑_𝐧 λ_k(𝐧) S_𝐧 f converges unconditionally with norm ≲ B‖f‖ and equals ∑_𝐡 ∑_𝐦 λ_k(𝐦+𝐡) ΔH_𝐦(A_𝐡 f)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L595-L608
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L595-L608
CONTRACT_ID: phase3.s_forward_series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the hypotheses of t-t2-forward (d, μ, δ, p, p', ν, K, B, S, S' with IsSubordinate K ν B S S', Λ with ‖Λ(k,𝐧)‖ ≤ 1); A_𝐡 the operators of p-p1; f ∈ L^p; k ∈ ℕ
SOURCE_QUANTIFIERS: ∃ C ∈ ℝ≥0 depending on (d, μ, δ, p, ν) ∀ K, B, S, S', Λ, f, k
SOURCE_CONCLUSION: (i) the family (Λ(k,𝐧) S_𝐧 f)_𝐧 is unconditionally summable in L^p and ‖∑'_𝐧 Λ(k,𝐧) S_𝐧 f‖_p ≤ C·B·‖f‖_p (the uniform multiplier bound for S); (ii) HasSum (𝐡 ↦ ∑'_𝐧 Λ(k,𝐧+𝐡) ΔH_𝐧(A_𝐡 f)) (∑'_𝐧 Λ(k,𝐧) S_𝐧 f) in L^p, and ΔH_𝐦(A_𝐡 f) = ΔH_𝐦(S_{𝐦+𝐡} f)
CONSTANT_SCOPE: C depends on (d, μ, δ, p, ν) only; B explicit (R17)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: p-p1, c-haar-resolution, s-haar-lp-bounds, s-lp-sums, s-haar-block-ops, d-is-subordinate, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: p-p1 | Fourier_Haar_Multiplers.tex#S3@L609-L616 | the operators A_𝐡, their convergence and the decay ‖A_𝐡‖ ≤ C B γ^{‖𝐡‖₁}
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S3@L595-L599 | S_𝐧 f = ∑_𝐦 ΔH_𝐦 S_𝐧 f unconditionally (the identity ∑ΔH_𝐦 = I used at tex:595-599)
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S3@L609-L616 | (iii): the uniform bound for the Haar multipliers with coefficients ≤ 1, to dominate the partial sums R_𝐡^E
EDGE: s-lp-sums | Fourier_Haar_Multiplers.tex#S3@L617-L617 | summability of 2^{-c‖𝐡‖₁} and domination of the series over 𝐡; only (a) is used: the dominating weights, a constant times γ^{‖𝐡‖₁}, are summable
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L604-L605 | continuity of haarL and orthogonality: ΔH_𝐦(A_𝐡 f) = ΔH_𝐦(S_{𝐦+𝐡}f) (tex:604-605)
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L573-L574 | S is subordinate (hypothesis, through P1)
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise of P1: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransferenceSeries.lean:FourierHaarMultipliers.forward_core
LEAN_NOTE: with summable_and_norm_sum_le_shift, hasSum_tsum_of_dominated, exists_haarL_decay_operators; forward_core is abstract (it assumes operators with summable norm bounds and the Haar multiplier bound); the instance for a subordinate S is the step hfwd of Internal/TransferenceForward.lean, and ΔH_𝐦(A_𝐡 f) = ΔH_𝐦(S_{𝐦+𝐡} f) is the step hF1 in the proof of forward_core; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the reduction to finite arrays by Fatou (tex:517-521) and the 'liminf' formulation: for every array |λ| ≤ 1 the series is shown to converge by dominated convergence of series over the finite sets E ↑ ℤ^d (blueprint RD section 6; the proof truncates in 𝐧 to a finite set E and keeps every 𝐡). The identity (identify) of tex:606-608 is the content of (ii).

NODE: s-reverse-series
KIND: step
TITLE: Transference series, reverse: ∑_𝐧 λ_k(𝐧) ΔH_𝐧 f = ∑_𝐡 ∑_𝐦 λ_k(𝐦-𝐡) S_𝐦(B_𝐡 f) for a resolution of the identity of orthogonal projections
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L626-L638
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L630-L638
CONTRACT_ID: phase3.s_reverse_series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the hypotheses of t-t2-reverse (S_𝐦(S_𝐧 f) = δ_{𝐦𝐧}S_𝐧 f, ∑_𝐧 S_𝐧 f = f in L^p, S subordinate with constant B, ‖Λ‖ ≤ 1); B_𝐡 the operators of p-p1; f ∈ L^p; k ∈ ℕ
SOURCE_QUANTIFIERS: ∀ K, B, S, S', Λ, f, k as above; no constant occurs
SOURCE_CONCLUSION: the family (Λ(k,𝐧) ΔH_𝐧 f)_𝐧 is unconditionally summable in L^p, and HasSum (𝐡 ↦ ∑'_𝐦 Λ(k,𝐦-𝐡) S_𝐦(B_𝐡 f)) (∑'_𝐧 Λ(k,𝐧) ΔH_𝐧 f) in L^p, with S_𝐦(B_𝐡 f) = S_𝐦(ΔH_{𝐦-𝐡} f)
CONSTANT_SCOPE: none (an identity; the constants of P1 and of s-forward-series enter only the proof)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: p-p1, s-forward-series, s-haar-block-ops, s-lp-sums, d-is-subordinate, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: p-p1 | Fourier_Haar_Multiplers.tex#S3@L639-L641 | the operators B_𝐡 = A', their convergence and the decay
EDGE: s-forward-series | Fourier_Haar_Multiplers.tex#S3@L630-L638 | (i): the uniform multiplier bound for S, which dominates the partial sums when the sums over 𝐧 and 𝐡 are interchanged
EDGE: s-lp-sums | Fourier_Haar_Multiplers.tex#S3@L643-L643 | summability of 2^{-c‖𝐡‖₁} and domination of the series over 𝐡; only (a) is used: the dominating weights, a constant times γ^{‖𝐡‖₁}, are summable
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S3@L573-L574 | S is subordinate (hypothesis, through P1)
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L630-L635 | haarBlock 𝐧 = haarL 𝐧: P1 is stated with the first, the series identity is proved for the second
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L573-L574 | premise of P1 and of s-forward-series: K satisfies K1)-K4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransferenceSeries.lean:FourierHaarMultipliers.reverse_core
LEAN_NOTE: with summable_and_norm_sum_le_shift, hasSum_tsum_of_dominated, exists_haarL_decay_operators; reverse_core is abstract (it assumes operators with summable norm bounds and the multiplier bound of S); the instance for a subordinate S is the step hrev of Internal/TransferenceReverse.lean, and S_𝐦(B_𝐡 f) = S_𝐦(ΔH_{𝐦-𝐡} f) is the step hF1 in the proof of reverse_core; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the reverse proof (tex:626-643) is 'inserting I = ∑_𝐦 S_𝐦' and 'the same'; the interchange of the sums over 𝐧 and 𝐡 needs the uniform multiplier bound for S, which is part of the forward conclusion (blueprint RD section 6, last sentence). The identity S_𝐦 g_𝐡 = S_𝐦ΔH_{𝐦-𝐡}f of tex:634-635 uses only S_𝐦S_𝐧 = δ_{𝐦𝐧}S_𝐧 and the continuity of S_𝐦.

NODE: s-kernel-square-function
KIND: claim
TITLE: Square function of the kernel operators: ‖(∑_𝐧|𝒰_𝐧 f|^2)^{1/2}‖_p ≤ C‖f‖_p from K1)-K4) alone, 1 < p < ∞ (KernelSquareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L659-L666
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L659-L666
CONTRACT_ID: phase3.s_kernel_square_function
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; μ, δ > 0; 1 < p < ∞; K satisfies K1)-K4) with (μ,δ); f : ℝ^d → ℂ with f ∈ L^p (no K5), no K6))
SOURCE_QUANTIFIERS: ∃ C ∈ ℝ≥0 ∀ K ∀ f
SOURCE_CONCLUSION: ‖squareFunction (𝐧 ↦ 𝒰_𝐧 f)‖_p ≤ C·‖f‖_p, with 𝒰_𝐧 = tensorKernelOperator K 𝐧
CONSTANT_SCOPE: C depends on (d, μ, δ, p) only (not on a constant η of K6))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-tensor-vector-bound, s-haar-lp-bounds, c-haar-resolution, s-lp-square-calculus, s-lp-sums, s-kernel-band-ops, s-haar-block-ops, s-haar-kernel-1d, s-tensor-operator, d-tensor-kernel-operator, d-square-function, d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: s-tensor-vector-bound | Fourier_Haar_Multiplers.tex#S3@L659-L661 | the transposed form for the transposed family K^T: 𝒰_{𝐦+𝐡}ΔH_𝐦 has the kernel K^T_{𝐡,𝐦}(t,x), so ‖sq_𝐦(𝒰_{𝐦+𝐡}ΔH_𝐦 g_𝐦)‖ ≲ 2^{-c‖𝐡‖₁}‖sq(g)‖
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S3@L659-L661 | (i): ‖sq(ΔH_𝐦 f)‖_p ≤ C‖f‖_p
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S3@L659-L661 | 𝒰_𝐧 f = ∑_𝐡 𝒰_𝐧 ΔH_{𝐧-𝐡} f in L^p (f = ∑ΔH_𝐦 f and continuity of 𝒰_𝐧)
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S3@L665-L666 | Minkowski over 𝐡 and the shift 𝐦 = 𝐧-𝐡 inside the square function
EDGE: s-lp-sums | Fourier_Haar_Multiplers.tex#S3@L665-L666 | summability of 2^{-c‖𝐡‖₁}
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L659-L661 | 𝒰_{𝐦+𝐡}ΔH_𝐦 = tensorL of the kernels K^T_{h_j,m_j}(t,x), and kernelL = 𝒰_𝐧 a.e.
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S3@L659-L661 | ΔH_𝐦 = ΔH_𝐦ΔH_𝐦 and the L^p operator haarL
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L665-L666 | K^T is again adapted, so the transposed vector bound applies to it
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L659-L666 | the operators 𝒰_𝐧 on ℝ^d
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S3@L659-L666 | the square function (S2)
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L659-L666 | premise: K satisfies K1)-K4)
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L659-L661 | pointwise a.e. representation of tensorL by its product-kernel integral, to dominate it by the positive operator
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelSquareFunction.lean:FourierHaarMultipliers.eLpNorm_squareFunction_tensorKernelOperator_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the vector-valued Calderon-Zygmund bound (y27) (tex:659-664; cited Graf Ch. 5 and KLN) and its iteration in each variable (tex:665); K6) (tex:650) is not needed since it follows from K1)-K4) (source-findings 4; blueprint review section 7). The smoothness condition (u2) with β = δ/2 is not used here directly; it enters only through Lemma 2.3 (e-y12, below s-tensor-vector-bound). The proof is blueprint section 7 in ℝ^d.

NODE: s-k5-tensorize
KIND: step
TITLE: K5) tensorizes: 𝒰^±_𝐧𝒰_𝐧 = 𝒰_𝐧 = 𝒰_𝐧𝒰^±_𝐧 on L^p(ℝ^d) (KernelSquareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S3@L649-L659
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S3@L659-L659
CONTRACT_ID: phase3.s_k5_tensorize
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: δ > 0; 1 < p < ∞; K satisfies K1)-K4) with (μ,δ); ν ∈ ℕ; the one-dimensional K5) on L^p(ℝ): for all n ∈ ℤ and f ∈ L^p(ℝ), 𝒰_n(∑_{|i|≤ν}𝒰_{n+i}f) =ᵐ 𝒰_nf and ∑_{|i|≤ν}𝒰_{n+i}(𝒰_nf) =ᵐ 𝒰_nf (kernelOperator); d ∈ ℕ; 𝐧 ∈ ℤ^d; f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, 𝐧, f
SOURCE_CONCLUSION: bandL p K ν 𝐧 (kernelL p K 𝐧 f) = kernelL p K 𝐧 f and kernelL p K 𝐧 (bandL p K ν 𝐧 f) = kernelL p K 𝐧 f in L^p(ℝ^d)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-operator, d-kernel-conditions, s-kernel-band-ops, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-operator | Fourier_Haar_Multiplers.tex#S3@L649-L649 | K5) is stated for the one-dimensional operators 𝒰_n
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S3@L649-L659 | premise: K1)-K4); each K_n is of Schur class, so the one-dimensional identity is an identity of integral kernels
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S3@L659-L659 | the definitions of kernelL and bandL, the operators of the conclusion; that they are 𝒰_𝐧 and 𝒰^±_𝐧 a.e., item (a) there, is needed only to read the conclusion
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S3@L659-L659 | composition of tensor operators and ∑_{𝐢∈{-ν..ν}^d}∏_j k_{j,i_j} = ∏_j∑_a k_{j,a}
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S3@L649-L659 | K_n is of Schur class (item iv)
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S3@L659-L659 | (a): the compositions K_n∘K_{n+i}, K_{n+i}∘K_n and their finite sums are of Schur class, the premise of s-tensor-calculus (c), (d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/KernelSquareFunction.lean:FourierHaarMultipliers.bandL_kernelL_of_forall
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: 'Condition (S1) is K5), tensorized' (tex:659) is the whole proof of (S1). The formal tensorization needs the kernel-level form of K5) (the difference of kernels (K_n∘∑K_{n+i})(x,·) - K_n(x,·) has integral 0 over every rational interval, for a.e. x, hence vanishes a.e.; blueprint RD section 7), the product of the one-variable compositions, and the box-sum identity.


NODE: d-dyadic-rectangle
KIND: definition
TITLE: Dyadic rectangle D_𝐧 = {ξ : 2^{n_j} < ‖ξ_j‖ ≤ 2^{n_j+1} for all j} (dyadicRectangle)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L207-L210
PROOF_SOURCE: -
CONTRACT_ID: paper.D_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐧 ∈ ℤ^d
SOURCE_QUANTIFIERS: ∀ d, ∀ 𝐧
SOURCE_CONCLUSION: dyadicRectangle 𝐧 = {ξ ∈ ℝ^d : for every j, 2^{n_j} < ‖ξ_j‖ and ‖ξ_j‖ ≤ 2^{n_j+1}}, a subset of Fin d → ℝ; powers of the real number 2 with integer exponents; ‖·‖ is the absolute value; this is the paper's (Dn)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/DyadicRectangle.lean
FROZEN_DECL: FourierHaarMultipliers.dyadicRectangle
FROZEN_ANCHOR_ID: dyadic_rectangle_v1
FROZEN_ABI_SHA256: 897e3b65bb44bc4d91fb3604bdedb7f2521100540c46af8c701a215a6d498fd0
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/DyadicRectangle.lean:FourierHaarMultipliers.dyadicRectangle
LEAN_NOTE: sealed anchor dyadic_rectangle_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The D_𝐧, 𝐧 ∈ ℤ^d, are pairwise disjoint and cover every ξ with all coordinates nonzero, and 2^𝐡 D_𝐧 = D_{𝐧+𝐡}; these facts are used in s-sharp-orthogonal-dilation and s-sharp-resolution and are not part of the definition.

NODE: d-fourier-transform
KIND: definition
TITLE: Fourier transform f^(ξ) = ∫ e^{-2πi x·ξ} f(x) dx on ℝ^d (fourierTransform)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L206
PROOF_SOURCE: -
CONTRACT_ID: paper.fourier_transform
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; f : ℝ^d → ℂ an arbitrary function (the transform is used for f ∈ L^1 ∩ L^p; integrability is not a hypothesis of the definition)
SOURCE_QUANTIFIERS: ∀ d, ∀ f, ∀ ξ ∈ ℝ^d
SOURCE_CONCLUSION: fourierTransform f ξ = ∫_{ℝ^d} exp(-(2πi ∑_j x_j ξ_j)) f(x) dx, a ℂ-valued Bochner integral for Lebesgue measure (value 0 if the integrand is not integrable, ruling R8)
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/FourierTransform.lean
FROZEN_DECL: FourierHaarMultipliers.fourierTransform
FROZEN_ANCHOR_ID: fourier_transform_v1
FROZEN_ABI_SHA256: 580a8a363f3bf3942f0e981100c07676134c71c611c25c8a858aee4ca68cd7c1
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/FourierTransform.lean:FourierHaarMultipliers.fourierTransform
LEAN_NOTE: sealed anchor fourier_transform_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R23: the paper does not fix the normalization on ℝ^d; the factor 2π is the one of tex:728 on the torus. T1 does not depend on it: without 2π the operators 𝒯_𝐧 are conjugated by the dilation x ↦ 2πx, which multiplies the L^p and the L^{p,∞} norm of every function by one constant. It is not Mathlib's 𝓕, which needs an inner product space.

NODE: d-block-multiplier
KIND: definition
TITLE: T is the block multiplier 𝒯_𝐧 on L^p(ℝ^d): 𝒯_𝐧 f is the inverse Fourier integral of 1_{D_𝐧} f^ for f ∈ L^1 ∩ L^p (IsBlockMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L206
PROOF_SOURCE: -
CONTRACT_ID: paper.T_n_sharpblock
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p); 𝐧 ∈ ℤ^d; T a continuous ℂ-linear map of L^p(ℝ^d) into itself
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, T (a Prop-valued predicate)
SOURCE_CONCLUSION: IsBlockMultiplier 𝐧 T holds iff for every f ∈ L^p(ℝ^d) that is integrable, T f =ᵐ (x ↦ ∫_{D_𝐧} e^{2πi x·ξ} f^(ξ) dξ), with f^ = fourierTransform f and x·ξ = ∑_j x_j ξ_j; the predicate asserts neither existence nor uniqueness (they are c-block-multiplier-resolution)
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsBlockMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.IsBlockMultiplier
FROZEN_ANCHOR_ID: is_block_multiplier_v1
FROZEN_ABI_SHA256: 40e1c2bee6dd3030d2c08055cd8db21d208ea0492f7df57ccb419e35ad348ade
DEPS: d-lp-space, d-dyadic-rectangle, d-fourier-transform
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S1@L204-L206 | the operators T act on L^p(ℝ^d) and the test functions f lie in L^p
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S1@L204-L206 | the integral runs over D_𝐧, the support of the multiplier in (sharpblock)
EDGE: d-fourier-transform | Fourier_Haar_Multiplers.tex#S1@L204-L206 | f^ is the Fourier transform of f in (sharpblock)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsBlockMultiplier.lean:FourierHaarMultipliers.IsBlockMultiplier
LEAN_NOTE: sealed anchor is_block_multiplier_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R24: (sharpblock) gives the Fourier transform of 𝒯_𝐧 f without saying for which f; here the formula is required on L^1 ∩ L^p, where all integrals converge absolutely. For p = 2 this is the operator of (sharpblock) with the L^2 Fourier transform.

NODE: d-haar-mother
KIND: definition
TITLE: The Haar function h of the real line (haarMother)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L182-L191
PROOF_SOURCE: -
CONTRACT_ID: paper.h
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x ∈ ℝ
SOURCE_QUANTIFIERS: ∀ x ∈ ℝ
SOURCE_CONCLUSION: haarMother x = 1 if 0 ≤ x < 1/2, = -1 if 1/2 ≤ x < 1, and = 0 otherwise; real-valued
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarMother.lean
FROZEN_DECL: FourierHaarMultipliers.haarMother
FROZEN_ANCHOR_ID: haar_mother_v1
FROZEN_ABI_SHA256: a9a84e8e59850d51d20d562adf9ff2f9b374e84cea1906e3f3e28401495a85c4
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarMother.lean:FourierHaarMultipliers.haarMother
LEAN_NOTE: sealed anchor haar_mother_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: -

NODE: d-haar-function
KIND: definition
TITLE: Haar functions h_{𝐧,𝐤}(𝐱) = ∏_j 2^{n_j/2} h(2^{n_j} x_j - k_j) on ℝ^d (haarFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L193-L200
PROOF_SOURCE: -
CONTRACT_ID: paper.h_nk_tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐧, 𝐤 ∈ ℤ^d; 𝐱 ∈ ℝ^d
SOURCE_QUANTIFIERS: ∀ d, 𝐧, 𝐤, 𝐱
SOURCE_CONCLUSION: haarFunction 𝐧 𝐤 𝐱 = ∏_{j<d} 2^{n_j/2} · haarMother (2^{n_j} x_j - k_j), real-valued, with 2^{n_j/2} the real power of 2 with exponent n_j/2; d = 1 is the one-dimensional h_{n,k} of tex:193-195 and general d the tensor product of tex:196-200
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarFunction.lean
FROZEN_DECL: FourierHaarMultipliers.haarFunction
FROZEN_ANCHOR_ID: haar_function_v1
FROZEN_ABI_SHA256: 098ae5ce1d4c315b396e829a553ad6c550bf6c7724e29b380c412f4401e2b309
DEPS: d-haar-mother
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S1@L193-L200 | each factor is h(2^{n_j} x_j - k_j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarFunction.lean:FourierHaarMultipliers.haarFunction
LEAN_NOTE: sealed anchor haar_function_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Orthonormality of the system (tex:192) is not part of the definition and is not used.

NODE: d-has-symbol
KIND: definition
TITLE: The bounded operator T on L^p(ℝ^d) is the Fourier multiplier with symbol m (HasSymbol, with planeWave and invFourier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L686
PROOF_SOURCE: -
CONTRACT_ID: phase4.has_symbol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p); T : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d); m : ℝ^d → ℂ; planeWave x ξ = exp(2πi ∑_j x_j ξ_j); invFourier g x = ∫ planeWave x ξ g(ξ) dξ (Bochner integral)
SOURCE_QUANTIFIERS: ∀ d, p, T, m (a Prop-valued structure)
SOURCE_CONCLUSION: HasSymbol T m is the conjunction of three clauses: m is measurable; m is bounded (∃ C ∀ ξ, ‖m ξ‖ ≤ C); and for every f ∈ L^p and every integrable g : ℝ^d → ℂ, if f =ᵐ invFourier g then T f =ᵐ invFourier (ξ ↦ m ξ · g ξ); the pair (f, g) is not required to determine g
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-lp-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S4@L686-L686 | T acts on L^p(ℝ^d) and f ranges over L^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/FourierSymbol.lean:FourierHaarMultipliers.HasSymbol
LEAN_NOTE: with planeWave, invFourier; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: formalization device for the phrase "the Fourier multiplier operator with symbol ψ_n" of tex:686 and for "ĝ supported in D_𝐧" (tex:692); the paper never defines it on L^p, p ≠ 2. Not a source definition: it models the notion the proof uses.

NODE: s-symbol-calculus
KIND: step
TITLE: Calculus of operators with a symbol: Fourier inversion for Schwartz functions, identity, composition, finite sums, scalar multiples, a.e. change of the symbol, uniqueness (FourierSymbol)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L696
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L696
CONTRACT_ID: phase4.symbol_calculus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p) (p < ∞ for (f)); T, S : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d); symbols m, m' : ℝ^d → ℂ; a finite index set s; f a Schwartz function on ℝ^d
SOURCE_QUANTIFIERS: ∀ d, p, T, S, m, m', s, f (each item with its own hypotheses)
SOURCE_CONCLUSION: (a) for a Schwartz f, ξ ↦ invFourier f (-ξ) is integrable and f x = invFourier (ξ ↦ invFourier f (-ξ)) x for every x; (b) the identity has symbol the constant 1; (c) if T has symbol m and S has symbol m' then T ∘ S has symbol m·m'; (d) if T_i has symbol m_i for i ∈ s then ∑_{i∈s} T_i has symbol ∑_{i∈s} m_i; if T has symbol m then c·T has symbol c·m; (e) if T has symbol m, m' is measurable and bounded and m =ᵐ m' then T has symbol m'; (f) if p < ∞ and S, T both have symbol m then S = T; also the elementary facts that planeWave has modulus one, is jointly continuous and additive in each variable, and that invFourier is linear on integrable functions, bounded by the L^1 norm, continuous and unchanged by a.e. modifications
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L691-L696 | all items concern HasSymbol, the formal Fourier multiplier
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/FourierSymbol.lean:FourierHaarMultipliers.schwartz_eq_invFourier
LEAN_NOTE: with hasSymbol_id, HasSymbol.comp, HasSymbol.sum, HasSymbol.const_smul, HasSymbol.congr, HasSymbol.ext, norm_planeWave, continuous_planeWave, planeWave_add_left, planeWave_add_right, norm_invFourier_le, continuous_invFourier, invFourier_congr_ae, invFourier_add, invFourier_smul, invFourier_sum; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the paper treats "the Fourier multiplier operator with symbol ψ_n", supports of Fourier transforms and compositions of multipliers as obvious (tex:686, 692-696), on all L^p; the formal proof needs this calculus, with uniqueness from the density of Schwartz functions in L^p, p < ∞ (blueprint section 0).

NODE: s-symbol-pairing
KIND: step
TITLE: Pairing, consistency and integrable symbols: ∫ (T f) g = ∫ f (T' g) for symbols m and m(-ξ); agreement of the operators on L^p and L^{p'}; (m f^)^∨ on L^1 ∩ L^p (SymbolPairing)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L704-L705
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L704-L705
CONTRACT_ID: phase4.symbol_pairing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ with p' the conjugate exponent (HolderConjugate p p'); T on L^p, T' on L^{p'}, bounded operators; m, m' : ℝ^d → ℂ; u, v integrable
SOURCE_QUANTIFIERS: ∀ d, p, p', T, T', m, m' (each item with its own hypotheses)
SOURCE_CONCLUSION: (a) Fubini: for integrable u, v, ∫ invFourier u · v = ∫ u · invFourier v; (b) if T has symbol m on L^p and T' has symbol m' on L^{p'} with m'(ξ) = m(-ξ) for all ξ, then ∫ (T f) g = ∫ f (T' g) for f ∈ L^p, g ∈ L^{p'}, with no complex conjugation; (c) if m is even and T, T' both have symbol m, then T f =ᵐ T' g whenever f ∈ L^p, g ∈ L^{p'} and f =ᵐ g; (d) under the hypotheses of (b), if also m is integrable and f ∈ L^p is integrable then T f =ᵐ invFourier (ξ ↦ m ξ · invFourier f (-ξ)); (e) if p < ∞, S has symbol m and T satisfies the formula of (d) for every integrable f ∈ L^p, then T = S
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-symbol-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L704-L705 | all items concern HasSymbol
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L704-L705 | Fourier inversion for Schwartz functions and uniqueness give the density arguments: the identities are checked on Schwartz functions and extended
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SymbolPairing.lean:FourierHaarMultipliers.HasSymbol.integral_mul_eq
LEAN_NOTE: with integral_invFourier_mul, HasSymbol.ae_eq_conj, HasSymbol.ae_eq_invFourier, HasSymbol.eq_of_integrable; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: "since each 𝒯_𝐧 is self-adjoint, (S2) holds for the adjoints as well" (tex:704-705) uses the adjoint, the independence of the operator of the exponent and the formula of (sharpblock) without proof. Here the adjoint family lives on L^{p'} and carries the same even symbol (ruling R15).

NODE: s-symbol-operations
KIND: step
TITLE: Operations on symbols: conjugation by modulations, unconditional series of operators, dilation covariance, product formula for sums over ℤ^d (SymbolOperations)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L709
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L709
CONTRACT_ID: phase4.symbol_operations
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p) (p < ∞ for (b), (c)); a ∈ ℝ^d; T on L^p; T : LpFamily d p with symbols m 𝐧; Q : L^p →L[ℂ] L^p; mQ : ℝ^d → ℂ; a_j : ℤ → ℝ
SOURCE_QUANTIFIERS: ∀ d, p, a, T, m, Q, mQ (each item with its own hypotheses)
SOURCE_CONCLUSION: (a) (modulation) M_a f(x) = e^{2πi a·x} f(x) defines a bounded operator modulate p a on L^p with modulate p a f =ᵐ (x ↦ planeWave x a · f x); if T has symbol m then M_a T M_{-a} has symbol ξ ↦ m(ξ - a); (b) (series) if every T_𝐧 has symbol m_𝐧, ∑_𝐧 T_𝐧 f = Q f unconditionally in L^p for every f, mQ is measurable and bounded, the finite partial sums ∑_{𝐧∈E} m_𝐧 are bounded by one constant C uniformly in E and ξ, and ∑_𝐧 m_𝐧(ξ) = mQ(ξ) (unconditionally) for almost every ξ, then Q has symbol mQ; (c) (dilation) if every T_𝐧 has symbol m_𝐧 with m_{𝐧+𝐡}((2^{h_j} ξ_j)_j) = m_𝐧(ξ) for all 𝐧, 𝐡, ξ then T is dilation covariant (IsDilationCovariant); (d) if a_j(n) ≥ 0 and ∑_n a_j(n) = A_j for every j < d then ∑_{𝐧∈ℤ^d} ∏_j a_j(n_j) = ∏_j A_j
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-symbol-calculus, d-dilation-covariant, d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L707-L709 | the operators carry symbols
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L707-L709 | (c): Fourier inversion for Schwartz functions, on which the two operators are compared before density extends the identity to L^p; (a), (b): planeWave is continuous and has modulus one
EDGE: d-dilation-covariant | Fourier_Haar_Multiplers.tex#S4@L708-L709 | (c) concludes IsDilationCovariant
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S4@L707-L709 | (b) and (c) concern a family of operators on L^p indexed by ℤ^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SymbolOperations.lean:FourierHaarMultipliers.HasSymbol.of_hasSum
LEAN_NOTE: with modulate, coeFn_modulate, HasSymbol.modulate_comp, isDilationCovariant_of_hasSymbol, hasSum_prod_pi; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: "the sets D_𝐧 partition ℝ^d up to a null set, so that ∑ 𝒯_𝐧 = I" and "σ_𝐡 dilates the Fourier transform by 2^𝐡" (tex:707-709) are used on L^p without proof; the symbol of an L^p-convergent series needs the uniform bound on the partial sums, which is the content of (b). Items (a) and (d) have no counterpart in the source: (a) serves the translated orthants of s-sharp-block-exists, (d) the sum of the symbols in s-orthant-projection.

NODE: s-multiplier-kernel
KIND: step
TITLE: Smooth Littlewood-Paley kernels: the bumps θ and φ, the kernels K_n(x,y) = 2^n Φ(2^n(x-y)) with Φ = χ^∨ reproduce χ(2^{-n}ξ) on plane waves and are an adapted family with δ = 1 (SmoothMultiplierKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L678-L689
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L689
CONTRACT_ID: phase4.multiplier_kernel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: χ : ℝ → ℂ smooth (ContDiff ℝ ∞) with compact support (and χ 0 = 0 in (d)); K_n = multiplierKernel χ n, K_n(x,y) = ∫ e^{2πi(x-y)ξ} χ(2^{-n}ξ) dξ; n ∈ ℤ; x, y, ξ ∈ ℝ
SOURCE_QUANTIFIERS: (a), (b): ∃ θ, φ; (c): ∀ χ, n, x, ξ; (d): ∀ χ ∃ μ
SOURCE_CONCLUSION: (a) there is a smooth, compactly supported θ : ℝ → ℝ with θ 0 = 0, θ ≥ 0, ∑_{n∈ℤ} θ(2^{-n}ξ) = 1 for ξ > 0 and = 0 for ξ ≤ 0 (unconditional), and θ(2^{-n}ξ) · ∑_{i∈{-1,0,1}} θ(2^{-(n+i)}ξ) = θ(2^{-n}ξ) for all n, ξ; (b) there is a smooth, compactly supported φ : ℝ → ℂ with φ 0 = 0 and φ ξ = 1 whenever 1 ≤ ‖ξ‖ ≤ 2; (c) ∫ K_n(x,y) e^{2πi y ξ} dy = χ(2^{-n}ξ) e^{2πi x ξ} for all n, x, ξ; (d) if χ 0 = 0 there is μ > 0 with IsAdaptedKernelFamily μ 1 K, that is K1)-K4) with δ = 1
CONSTANT_SCOPE: μ in (d) depends on χ only; no other constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-kernel-conditions
ROUTES: -
ROUTE_FOR: -
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S4@L686-L689 | conclusion (d) is the structure IsAdaptedKernelFamily μ 1 K, that is K1)-K4) with δ = 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothMultiplierKernel.lean:FourierHaarMultipliers.isAdaptedKernelFamily_multiplierKernel
LEAN_NOTE: with exists_halfLineBump, exists_blockBump, multiplierKernel, integral_multiplierKernel_mul_exp; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the paper fixes one even φ with 0 ≤ φ ≤ 1 and supp φ in {1/2 < ‖ξ‖ < 4} (tex:678-681); only the properties in (b) are used, and the second bump θ of (a), with exact telescoping sum, is not in the paper; s-orthant-projection uses it. The proof of (d) writes K_n(x,y) = 2^n Φ(2^n(x-y)) with Φ the inverse Fourier transform of χ, a Schwartz function (tex:682-685): K1), K2) come from the decay of order 2 of Φ and Φ', K3) from ∫ Φ_n = χ(0) = 0, K4) from the same bounds for the transposed kernel, so evenness of φ is not needed.

NODE: s-kernel-symbol
KIND: step
TITLE: The operator 𝒰_𝐧 of the kernel K_n = multiplierKernel χ on L^p(ℝ^d) has the symbol ∏_j χ(2^{-n_j} ξ_j) (OrthantProjection)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L686
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L689
CONTRACT_ID: phase4.kernel_symbol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; χ : ℝ → ℂ smooth with compact support and χ 0 = 0; 𝐧 ∈ ℤ^d; kernelL p (multiplierKernel χ) 𝐧 is the bounded operator on L^p(ℝ^d) that agrees a.e. with f ↦ ∫ ∏_j K_{n_j}(x_j,y_j) f(y) dy (tensorKernelOperator)
SOURCE_QUANTIFIERS: ∀ d, p, χ, 𝐧
SOURCE_CONCLUSION: HasSymbol (kernelL p (multiplierKernel χ) 𝐧) (ξ ↦ ∏_j χ(2^{-n_j} ξ_j))
CONSTANT_SCOPE: none (identity)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-multiplier-kernel, s-kernel-band-ops, s-tensor-operator, d-tensor-kernel-operator, s-haar-kernel-1d, s-symbol-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L686-L686 | the conclusion is HasSymbol
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L686-L689 | the kernels reproduce χ(2^{-n}ξ) e^{2πi xξ} on plane waves, and form an adapted family so that kernelL is defined and bounded
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L686-L686 | kernelL agrees a.e. with tensorKernelOperator for an adapted family
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S4@L686-L686 | the integral operator depends only on the a.e. class of f
EDGE: d-tensor-kernel-operator | Fourier_Haar_Multiplers.tex#S4@L686-L686 | the operator 𝒰_𝐧 on ℝ^d is the tensor kernel operator
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S4@L686-L686 | (iv): every K_n is of Schur class, so y ↦ ∏_j K_{n_j}(x_j,y_j) is integrable for every x, which Fubini needs
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L686-L686 | planeWave has modulus one and is jointly continuous, so the double integral in Fubini converges absolutely
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/OrthantProjection.lean:FourierHaarMultipliers.hasSymbol_kernelL_multiplierKernel
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: "𝒰_n is the Fourier multiplier operator with symbol ψ_n" (tex:686), in d variables and on L^p, by Fubini for the product kernel and the one-dimensional formula of s-multiplier-kernel (c).

NODE: s-subordinate-from-symbols
KIND: step
TITLE: A family with symbols satisfying the band relation, with the transposed family on L^{p'} and the four square function bounds, is subordinate to multiplierKernel χ (OrthantProjection)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L697-L697
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L697
CONTRACT_ID: phase4.subordinate_from_symbols
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p, p' conjugate with 1 < p < ∞; χ smooth with compact support and χ 0 = 0; ν ∈ ℕ; B ∈ ℝ≥0; S : LpFamily d p and S' : LpFamily d p' with HasSymbol (S 𝐧) (m 𝐧) and HasSymbol (S' 𝐧) (m' 𝐧); m'(𝐧, ξ) = m(𝐧, -ξ); band relation m(𝐧, ξ) · ∑_{𝐢∈{-ν..ν}^d} ∏_j χ(2^{-(n+i)_j} ξ_j) = m(𝐧, ξ) for all 𝐧, ξ; (h1) ‖sq(S_𝐧 f)‖_p ≤ B‖f‖_p for f ∈ L^p; (h2) ‖sq(S_𝐧 f)‖_{p'} ≤ B‖f‖_{p'} for f ∈ L^p with f ∈ L^{p'}; (h3) ‖sq(S'_𝐧 g)‖_p ≤ B‖g‖_p for g ∈ L^{p'} with g ∈ L^p; (h4) ‖sq(S'_𝐧 g)‖_{p'} ≤ B‖g‖_{p'} for g ∈ L^{p'}
SOURCE_QUANTIFIERS: ∀ d, p, p', χ, ν, B, S, S', m, m'
SOURCE_CONCLUSION: IsSubordinate (multiplierKernel χ) ν B S S' (all seven fields: the adjoint identity, (S1) on both sides, and the four (S2) bounds with the same constant B)
CONSTANT_SCOPE: B is passed through unchanged (explicit, ruling R17); no other constant
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-is-subordinate, d-has-symbol, d-band-operator, s-symbol-calculus, s-symbol-pairing, s-kernel-symbol, s-kernel-band-ops, s-multiplier-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S4@L697-L697 | the conclusion is IsSubordinate
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L691-L697 | the hypotheses are HasSymbol
EDGE: d-band-operator | Fourier_Haar_Multiplers.tex#S4@L697-L697 | (S1) is S_𝐧 = 𝒰^±_𝐧 S_𝐧 = S_𝐧 𝒰^±_𝐧
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L691-L697 | the two (S1) identities follow by uniqueness of symbols, the symbol of the composite being the product
EDGE: s-symbol-pairing | Fourier_Haar_Multiplers.tex#S4@L704-L705 | the adjoint identity ∫ (S_𝐧 f) g = ∫ f (S'_𝐧 g) is the pairing for the symbols m and m(-ξ)
EDGE: s-kernel-symbol | Fourier_Haar_Multiplers.tex#S4@L691-L697 | the symbol of 𝒰_{𝐧+𝐢}, summed over the band, is the band symbol
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L697-L697 | bandL is the sum of the operators kernelL, and agrees a.e. with the band operator
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L686-L689 | multiplierKernel χ is an adapted family, so that kernelL and bandL agree a.e. with the kernel operators
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/OrthantProjection.lean:FourierHaarMultipliers.isSubordinate_of_hasSymbol
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the support argument "ψ_n ≡ 1 on supp ĝ" of tex:691-697 by the band relation for symbols; (S2) is an input here (s-sharp-block-exists, s-sharp-subordinate).

NODE: s-sum-of-subordinate
KIND: step
TITLE: The sum of a subordinate family is a bounded operator on L^p whose symbol is the sum of the symbols (Theorem T2 first part with Λ ≡ 1) (OrthantProjection)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L708
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L708
CONTRACT_ID: phase4.sum_of_subordinate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p, p' conjugate with 1 < p < ∞; μ, δ > 0; K satisfies K1)-K4) with (μ,δ); ν ∈ ℕ; B ∈ ℝ≥0; S : LpFamily d p, S' : LpFamily d p' with IsSubordinate K ν B S S'; HasSymbol (S 𝐧) (m 𝐧) for all 𝐧; mQ : ℝ^d → ℂ measurable and bounded; a constant C with ‖∑_{𝐧∈E} m(𝐧, ξ)‖ ≤ C for all finite E and all ξ; ∑_𝐧 m(𝐧, ξ) = mQ(ξ) (unconditionally) for almost every ξ
SOURCE_QUANTIFIERS: ∀ d, p, p', μ, δ, K, ν, B, S, S', m, mQ, C
SOURCE_CONCLUSION: ∃ Q : L^p →L[ℂ] L^p with HasSymbol Q mQ and ∑_𝐧 S_𝐧 f = Q f unconditionally in L^p for every f
CONSTANT_SCOPE: none stated; the norm of Q is at most C_{T2} B with C_{T2} the constant of t-t2-forward
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: t-t2-forward, c-haar-resolution, d-is-subordinate, d-kernel-conditions, d-has-symbol, s-symbol-operations, d-maximal-sum, d-haar-block
ROUTES: -
ROUTE_FOR: -
EDGE: t-t2-forward | Fourier_Haar_Multiplers.tex#S4@L707-L708 | first part of T2 with Λ ≡ 1: the series ∑ S_𝐧 f converges unconditionally and the operator f ↦ ∑ S_𝐧 f is bounded by C B, given the Haar maximal bound with A = 1
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the Haar side of T2 holds with A = 1 because ∑ ΔH_𝐧 f = f unconditionally in L^p
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the hypothesis IsSubordinate K ν B S S'
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the hypothesis K1)-K4)
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the symbols m 𝐧 and mQ
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S4@L707-L708 | (b) series: the sum of the operators has the sum of the symbols
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S4@L707-L708 | with Λ ≡ 1, maximalSum is the pointwise modulus of the sum
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the Haar side of T2 is stated through haarBlock
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/OrthantProjection.lean:FourierHaarMultipliers.exists_hasSymbol_of_isSubordinate
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the sentence "so that ∑ 𝒯_𝐧 = I" (tex:707-708), which is a statement about symbols only; for p ≠ 2 the convergence in L^p is a consequence of T2.

NODE: s-orthant-projection
KIND: step
TITLE: The projection onto the orthant {ξ : ξ_j > 0 for all j} is bounded on L^p(ℝ^d), 1 < p < ∞ (OrthantProjection)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L704
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L704
CONTRACT_ID: phase4.orthant_projection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞
SOURCE_QUANTIFIERS: ∀ d, p ∃ P
SOURCE_CONCLUSION: ∃ P : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d) with HasSymbol P (the indicator function of {ξ : ξ_j > 0 for every j < d}, ξ ↦ 1 if all coordinates are positive and 0 otherwise)
CONSTANT_SCOPE: none (existence; P is unique by s-symbol-calculus (f))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-multiplier-kernel, s-kernel-symbol, s-kernel-square-function, s-subordinate-from-symbols, s-sum-of-subordinate, s-symbol-operations, d-has-symbol, s-kernel-band-ops, s-lp-square-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the half-line bump θ of (a), with telescoping sum and band relation of order 1, and the adapted family it generates
EDGE: s-kernel-symbol | Fourier_Haar_Multiplers.tex#S4@L702-L704 | 𝒰_𝐧 has symbol ∏_j θ(2^{-n_j}ξ_j)
EDGE: s-kernel-square-function | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the four square function bounds (S2) for the kernels of θ and of ξ ↦ θ(-ξ), at p and p'
EDGE: s-subordinate-from-symbols | Fourier_Haar_Multiplers.tex#S4@L702-L704 | {𝒰_𝐧} is subordinate to its own kernels with ν = 1
EDGE: s-sum-of-subordinate | Fourier_Haar_Multiplers.tex#S4@L702-L704 | T2 first part gives a bounded operator P = ∑_𝐧 𝒰_𝐧 with the sum of the symbols
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (d) the sum over 𝐧 ∈ ℤ^d of ∏_j θ(2^{-n_j}ξ_j) is ∏_j of the sums, equal to the indicator of the orthant
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the conclusion is HasSymbol
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (a): kernelL agrees a.e. with tensorKernelOperator, for which s-kernel-square-function is stated
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (b): families that agree a.e. have square functions of the same norm, so the bound passes to kernelL on L^p and on L^{p'}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/OrthantProjection.lean:FourierHaarMultipliers.exists_orthantProjection
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: this node and s-marcinkiewicz-zygmund replace the classical one-variable Littlewood-Paley-Marcinkiewicz theorem with its vector-valued form and iteration over the coordinates (tex:702-704). The orthant projection is bounded by Theorem T2 (first part) applied to a smooth one-sided partition of unity, not by the Hilbert transform, and no iteration over coordinates occurs.

NODE: s-marcinkiewicz-zygmund
KIND: step
TITLE: Marcinkiewicz-Zygmund extension: a bounded operator on L^p(ℝ^d) has the same bound on L^p(ℓ²): ‖(∑_𝐧 ‖T g_𝐧‖²)^{1/2}‖_p ≤ ‖T‖ ‖(∑_𝐧 ‖g_𝐧‖²)^{1/2}‖_p (MarcinkiewiczZygmund)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L704
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L704
CONTRACT_ID: phase4.marcinkiewicz_zygmund
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 ≤ p < ∞ (Fact (1 ≤ p), p < ∞); T : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d); g : ℤ^d → L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p, T, g
SOURCE_CONCLUSION: eLpNorm (squareFunction (𝐧 ↦ T (g 𝐧))) p ≤ ‖T‖ₑ · eLpNorm (squareFunction (𝐧 ↦ g 𝐧)) p in [0,∞], with ‖T‖ₑ the operator norm
CONSTANT_SCOPE: constant 1 times the operator norm; no dependence on p
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-square-function, d-lp-space, s-lp-square-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L702-L704 | both sides are square functions
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S4@L702-L704 | T acts on L^p(ℝ^d)
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the partial sums over finite sets of 𝐧 and measurability of the square function (items (c) and (a))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MarcinkiewiczZygmund.lean:FourierHaarMultipliers.eLpNorm_squareFunction_apply_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces "using the vector valued form of the one-dimensional inequality" and the iteration in d variables (tex:703-704); proof by integrating the bound for ∑ z_i g_i over z in the unit ball of ℂ^N and rotation invariance of ∫ ‖⟨z,a⟩‖^p dz (blueprint section 3).

NODE: e-reproduce
KIND: display
TITLE: Reproducing identity (reproduce): 1_{D_𝐧} ∏_j φ(2^{-n_j}ξ_j) = 1_{D_𝐧}, hence 𝒯_𝐧 = 𝒯_𝐧 𝒰_𝐧 = 𝒰_𝐧 𝒯_𝐧 for the operators with symbol 1_{D_𝐧} (SharpBlocks, SharpTransference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L696
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L696
CONTRACT_ID: phase4.reproduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; φ : ℝ → ℂ smooth with compact support, φ 0 = 0 and φ ξ = 1 for 1 ≤ ‖ξ‖ ≤ 2 (as in s-multiplier-kernel (b)); T : LpFamily d p with HasSymbol (T 𝐧) 1_{D_𝐧} for all 𝐧; 𝐧 ∈ ℤ^d; f ∈ L^p
SOURCE_QUANTIFIERS: ∀ φ, ∀ d, p, T, 𝐧, ξ, f
SOURCE_CONCLUSION: (a) 1_{D_𝐧}(ξ) · ∏_j φ(2^{-n_j}ξ_j) = 1_{D_𝐧}(ξ) for every ξ ∈ ℝ^d (blockSymbol 𝐧 is the indicator function of dyadicRectangle 𝐧); (b) T_𝐧 (𝒰_𝐧 f) = T_𝐧 f and 𝒰_𝐧 (T_𝐧 f) = T_𝐧 f, with 𝒰_𝐧 = kernelL p (multiplierKernel φ) 𝐧
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-rectangle, d-has-symbol, s-multiplier-kernel, s-kernel-symbol, s-symbol-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L691-L692 | D_𝐧 is where ψ_n ≡ 1 is needed: 2^{n_j} < ‖ξ_j‖ ≤ 2^{n_j+1} gives 1 ≤ ‖2^{-n_j}ξ_j‖ ≤ 2
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L692-L696 | T_𝐧 and 𝒰_𝐧 are multipliers with symbols 1_{D_𝐧} and ∏ ψ_{n_j}
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L691-L692 | φ = 1 on 1 ≤ ‖ξ‖ ≤ 2
EDGE: s-kernel-symbol | Fourier_Haar_Multiplers.tex#S4@L692-L696 | the symbol of 𝒰_𝐧
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L692-L696 | composition has the product symbol and operators with the same symbol are equal
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpBlocks.lean:FourierHaarMultipliers.blockSymbol_mul_prod
LEAN_NOTE: private declaration; with blockSymbol; clause (b) is not a declaration: hrep inside exists_sharpBlock and the fields band_right, band_left of exists_isSubordinate_sharpBlock; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the paper argues with supports of Fourier transforms ("since the Fourier transform of 𝒯_𝐧 f is supported in D_𝐧", tex:692-693); the formal argument multiplies symbols. In Lean only (a) is a declaration, the private lemma blockSymbol_mul_prod of SharpBlocks.lean (the same computation is repeated inline in exists_isSubordinate_sharpBlock). (b) is not a declaration: T_𝐧 𝒰_𝐧 = T_𝐧 is the local step hrep of exists_sharpBlock, for the family built there; for an arbitrary family both halves are the fields band_right and band_left of IsSubordinate with ν = 0, which s-sharp-subordinate obtains from (a) through s-subordinate-from-symbols.

NODE: s-sharp-block-exists
KIND: step
TITLE: Sharp dyadic blocks exist with symbol 1_{D_𝐧} and satisfy the upper square function bound ‖(∑_𝐧 ‖𝒯_𝐧 f‖²)^{1/2}‖_p ≤ C‖f‖_p (SharpBlocks)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L699-L704
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L704
CONTRACT_ID: phase4.sharp_block_exists
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; blockSymbol 𝐧 = indicator function of D_𝐧
SOURCE_QUANTIFIERS: ∀ d, p ∃ T ∃ C ∀ f
SOURCE_CONCLUSION: ∃ T : LpFamily d p with HasSymbol (T 𝐧) (blockSymbol 𝐧) for every 𝐧 ∈ ℤ^d, and ∃ C ∈ ℝ≥0 such that for every f ∈ L^p, eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p ≤ C · eLpNorm f p
CONSTANT_SCOPE: C depends on d and p only (4^d times the norm of P times the constant of the smooth square function bound)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-rectangle, d-has-symbol, d-lp-family, d-square-function, s-symbol-calculus, s-symbol-operations, s-orthant-projection, s-marcinkiewicz-zygmund, e-reproduce, s-kernel-square-function, s-lp-square-calculus, s-multiplier-kernel, s-kernel-band-ops
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L699-L704 | the symbol is the indicator of D_𝐧, the decomposition into 4^d shifted orthants is of this set
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L699-L704 | the operators are given by their symbols
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S4@L699-L704 | the conclusion is a family of operators on L^p
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L699-L704 | the bound is on the square function
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L699-L704 | sums and scalar multiples of symbols, a.e. change of the symbol
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S4@L699-L704 | (a): conjugation by the modulation M_a translates the symbol of P by a
EDGE: s-orthant-projection | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the operator P with the orthant symbol
EDGE: s-marcinkiewicz-zygmund | Fourier_Haar_Multiplers.tex#S4@L702-L704 | applied to P and g_𝐧 = M_{-a} 𝒰_𝐧 f for each of the 4^d shifts
EDGE: e-reproduce | Fourier_Haar_Multiplers.tex#S4@L691-L696 | 𝒯_𝐧 f = 𝒯_𝐧 (𝒰_𝐧 f)
EDGE: s-kernel-square-function | Fourier_Haar_Multiplers.tex#S4@L702-L704 | the square function bound for the smooth family 𝒰_𝐧 of φ
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S4@L702-L704 | Minkowski over the 4^d terms and monotonicity of the square function (items (b), (e))
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L678-L689 | the bump φ and the adapted kernel family of φ
EDGE: s-kernel-band-ops | Fourier_Haar_Multiplers.tex#S4@L702-L704 | (a): 𝒰_𝐧 f = kernelL p (multiplierKernel φ) 𝐧 f agrees a.e. with tensorKernelOperator, for which s-kernel-square-function is stated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpBlocks.lean:FourierHaarMultipliers.exists_sharpBlock
LEAN_NOTE: with blockSymbol; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: for the upper inequality of (sharpLP), which is (S2), the paper cites the one-variable theorem and iterates in d variables (tex:702-704); neither is used here. Proof: 1_{D_𝐧} = ∑_s ± 1_O(ξ - a(s,𝐧)) almost everywhere (4^d terms, O the orthant), T_𝐧 = ∑_s ± M_a P M_{-a} with P the orthant projection, T_𝐧 = T_𝐧 𝒰_𝐧, and the Marcinkiewicz-Zygmund extension of P. The paper also asserts the exact reproducing identities and the symbol of 𝒯_𝐧 without proving that an operator with this symbol exists on L^p.

NODE: s-sharp-subordinate
KIND: step
TITLE: Any families with symbol 1_{D_𝐧} on L^p and L^{p'} are subordinate to one adapted kernel family with band 0 (SharpTransference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L697-L705
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L705
CONTRACT_ID: phase4.sharp_subordinate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p, p' conjugate (HolderConjugate p p') with 1 < p < ∞
SOURCE_QUANTIFIERS: ∀ d, p, p' ∃ K, μ, B ∀ T : LpFamily d p ∀ T' : LpFamily d p'
SOURCE_CONCLUSION: ∃ K : ℤ → ℝ → ℝ → ℂ, μ > 0, B ∈ ℝ≥0 with IsAdaptedKernelFamily μ 1 K (K1)-K4) with δ = 1) such that for all T : LpFamily d p and T' : LpFamily d p' with HasSymbol (T 𝐧) 1_{D_𝐧} and HasSymbol (T' 𝐧) 1_{D_𝐧} for every 𝐧, IsSubordinate K 0 B T T'
CONSTANT_SCOPE: K, μ, B depend on d and p only and precede T and T'
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: e-reproduce, s-sharp-block-exists, s-subordinate-from-symbols, s-symbol-calculus, s-symbol-pairing, s-multiplier-kernel, d-is-subordinate, d-kernel-conditions, d-dyadic-rectangle, d-has-symbol, d-square-function
ROUTES: -
ROUTE_FOR: -
EDGE: e-reproduce | Fourier_Haar_Multiplers.tex#S4@L691-L697 | (S1) with ν = 0 is the band relation 1_{D_𝐧} ∏ φ = 1_{D_𝐧}
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the families on L^p and L^{p'} with symbol 1_{D_𝐧} and their upper square function bounds, which are the (S2) bounds at r = p and r = p'
EDGE: s-subordinate-from-symbols | Fourier_Haar_Multiplers.tex#S4@L697-L705 | assembles IsSubordinate from the symbols and the four square function bounds
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L697-L705 | uniqueness: any family with symbols 1_{D_𝐧} equals the family of s-sharp-block-exists
EDGE: s-symbol-pairing | Fourier_Haar_Multiplers.tex#S4@L704-L705 | consistency (c): the square function of T_𝐧 f on L^p and of T'_𝐧 g on L^{p'} agree for f =ᵐ g, giving the (S2) bounds at the other exponent
EDGE: s-multiplier-kernel | Fourier_Haar_Multiplers.tex#S4@L678-L689 | φ, its adapted kernel family and the property φ = 1 on 1 ≤ ‖ξ‖ ≤ 2
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the conclusion is IsSubordinate
EDGE: d-kernel-conditions | Fourier_Haar_Multiplers.tex#S4@L686-L689 | IsAdaptedKernelFamily μ 1 K
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the band relation holds on D_𝐧; D_𝐧 = -D_𝐧, so 1_{D_𝐧} is even, as s-subordinate-from-symbols and the consistency (c) of s-symbol-pairing require
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the hypotheses on T and T'
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L704-L705 | opened for (S2) at the other exponent: if T_𝐧 f = T'_𝐧 g a.e. for every 𝐧 then the two square functions agree a.e.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpTransference.lean:FourierHaarMultipliers.exists_isSubordinate_sharpBlock
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The paper states: (S1) with ν = 0 by (reproduce), (S2) is (sharpLP), and "since each 𝒯_𝐧 is self-adjoint, (S2) holds for the adjoints as well" (tex:697-705); the adjoint family T' is a family on L^{p'} with the same symbol (rulings R15, R16). In the proof K = multiplierKernel φ with φ of s-multiplier-kernel (b); the statement only asserts that K exists.

NODE: s-sharp-orthogonal-dilation
KIND: step
TITLE: The operators with symbol 1_{D_𝐧} are mutually orthogonal projections and dilation covariant (SharpTransference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L709
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L709
CONTRACT_ID: phase4.sharp_orthogonal_dilation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact (1 ≤ p) and p < ∞; T : LpFamily d p with HasSymbol (T 𝐧) 1_{D_𝐧} for all 𝐧
SOURCE_QUANTIFIERS: ∀ d, p, T, 𝐧, 𝐦, f
SOURCE_CONCLUSION: (a) T_𝐦 (T_𝐧 f) = T_𝐧 f if 𝐦 = 𝐧 and = 0 if 𝐦 ≠ 𝐧, for all f ∈ L^p; (b) IsDilationCovariant T
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, d-dyadic-rectangle, s-symbol-calculus, s-symbol-operations, d-dilation-covariant, d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L707-L709 | the hypotheses are HasSymbol
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L707-L709 | 1_{D_𝐦} 1_{D_𝐧} = δ_{𝐦𝐧} 1_{D_𝐧} and 2^𝐡 D_𝐧 = D_{𝐧+𝐡}
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L707-L707 | composition has the product symbol; uniqueness of symbols
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S4@L708-L709 | (c) dilation covariance from the dilation of symbols
EDGE: d-dilation-covariant | Fourier_Haar_Multiplers.tex#S4@L708-L709 | the conclusion (b) is IsDilationCovariant
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S4@L707-L709 | T is a family of operators on L^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpTransference.lean:FourierHaarMultipliers.sharpBlock_apply_apply
LEAN_NOTE: with isDilationCovariant_sharpBlock; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The paper says "the 𝒯_𝐧 are mutually orthogonal projections" and "σ_𝐡 dilates the Fourier transform by the factor 2^𝐡 and 2^𝐡 D_𝐧 = D_{𝐧+𝐡}" (tex:707-709) without argument.

NODE: s-sharp-resolution
KIND: step
TITLE: The operators with symbol 1_{D_𝐧} resolve the identity unconditionally in L^p, 1 < p < ∞ (SharpTransference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L708
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L708
CONTRACT_ID: phase4.sharp_resolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; T : LpFamily d p with HasSymbol (T 𝐧) 1_{D_𝐧} for all 𝐧; f ∈ L^p
SOURCE_QUANTIFIERS: ∀ d, p, T, f
SOURCE_CONCLUSION: ∑_{𝐧∈ℤ^d} T_𝐧 f = f unconditionally in L^p (HasSum (𝐧 ↦ T 𝐧 f) f)
CONSTANT_SCOPE: none (identity)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-sharp-subordinate, s-sharp-block-exists, s-sum-of-subordinate, s-symbol-calculus, d-dyadic-rectangle, d-has-symbol, d-lp-family
ROUTES: -
ROUTE_FOR: -
EDGE: s-sharp-subordinate | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the family is subordinate to the kernels of φ with ν = 0, the hypothesis of T2 first part
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S4@L707-L708 | a partner family on the conjugate exponent exists
EDGE: s-sum-of-subordinate | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the sum Q of the family is a bounded operator with symbol the sum of the symbols, which is 1 almost everywhere because the D_𝐧 partition the points with all coordinates nonzero; partial sums of the symbols have modulus at most 1
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S4@L707-L708 | Q has the symbol 1 of the identity, so Q = I by uniqueness
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the D_𝐧 are disjoint and cover every ξ with all ξ_j ≠ 0
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L707-L708 | the hypotheses are HasSymbol
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S4@L707-L708 | T is a family of operators on L^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpTransference.lean:FourierHaarMultipliers.hasSum_sharpBlock
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the paper concludes "so that ∑ 𝒯_𝐧 = I" from the partition of ℝ^d by the D_𝐧 (tex:707-708); that gives the symbol identity only. For p ≠ 2 the unconditional convergence in L^p is an additional fact, which the formal proof takes from the first part of T2 (it is not stated in the paper at this place).

NODE: s-sharp-lp-equiv
KIND: step
TITLE: Littlewood-Paley inequalities for the operators with symbol 1_{D_𝐧}: both inequalities with one constant (SharpTransference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L699-L704
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L705
CONTRACT_ID: phase4.sharp_lp_equiv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T : LpFamily d p with symbols 1_{D_𝐧} ∀ f ∈ L^p
SOURCE_CONCLUSION: eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p ≤ C · eLpNorm f p and eLpNorm f p ≤ C · eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p
CONSTANT_SCOPE: C depends on d and p only (it is the constant B of s-sharp-subordinate); one constant for both inequalities
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-sharp-subordinate, s-sharp-block-exists, s-sharp-orthogonal-dilation, s-sharp-resolution, s-lp-square-calculus, d-is-subordinate, d-square-function, d-has-symbol, d-dyadic-rectangle
ROUTES: -
ROUTE_FOR: -
EDGE: s-sharp-subordinate | Fourier_Haar_Multiplers.tex#S4@L699-L705 | the upper bound is the field square_le, the adjoint pairing and the bound adjoint_square_le_conj of IsSubordinate with the adapted family of φ
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S4@L702-L705 | a family on the conjugate exponent with the same symbols
EDGE: s-sharp-orthogonal-dilation | Fourier_Haar_Multiplers.tex#S4@L707-L707 | T_𝐧 T_𝐧 = T_𝐧, so ∫ T_𝐧 f g = ∫ T_𝐧 f T'_𝐧 g
EDGE: s-sharp-resolution | Fourier_Haar_Multiplers.tex#S4@L707-L708 | f = ∑ T_𝐧 f unconditionally in L^p, tested against g ∈ L^{p'}
EDGE: s-lp-square-calculus | Fourier_Haar_Multiplers.tex#S4@L702-L705 | Hölder pairing of square functions, monotonicity, and the converse of Hölder for the norm of f (items (b), (f), (g))
EDGE: d-is-subordinate | Fourier_Haar_Multiplers.tex#S4@L699-L705 | the fields of IsSubordinate are used
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L699-L705 | both sides are square functions
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S4@L699-L705 | the hypotheses are HasSymbol
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S4@L699-L705 | the symbol 1_{D_𝐧}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SharpTransference.lean:FourierHaarMultipliers.squareFunction_sharpBlock_equiv
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: this is (sharpLP) in symbol form. The paper cites the classical theorem and iterates in d variables (tex:702-704). Here the upper inequality is (S2) for the sharp blocks, the field square_le of s-sharp-subordinate, which rests on s-sharp-block-exists. The lower one is duality: ∫ f g = ∑_𝐧 ∫ (T_𝐧 f)(T'_𝐧 g) with T' on L^{p'}, Cauchy-Schwarz and Hölder with the upper bound at p', then the converse of Hölder. The proof of T1 uses only the upper bound, in s-sharp-subordinate.

NODE: s-block-multiplier-symbol
KIND: step
TITLE: For 1 < p < ∞, IsBlockMultiplier 𝐧 T holds if and only if T has the symbol 1_{D_𝐧} (BlockMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L206
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L210
CONTRACT_ID: phase4.block_multiplier_symbol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; 𝐧 ∈ ℤ^d; T : L^p(ℝ^d) →L[ℂ] L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, T
SOURCE_CONCLUSION: IsBlockMultiplier 𝐧 T ↔ HasSymbol T (blockSymbol 𝐧), where blockSymbol 𝐧 is the indicator function of D_𝐧
CONSTANT_SCOPE: none (equivalence)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-block-multiplier, d-dyadic-rectangle, d-fourier-transform, d-has-symbol, s-symbol-pairing, s-sharp-block-exists
ROUTES: -
ROUTE_FOR: -
EDGE: d-block-multiplier | Fourier_Haar_Multiplers.tex#S1@L204-L206 | one side of the equivalence is IsBlockMultiplier
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S1@L207-L210 | blockSymbol 𝐧 is the indicator function of D_𝐧, which is measurable, bounded and symmetric, so 1_{D_𝐧} is integrable and even, the premises of s-symbol-pairing (d)
EDGE: d-fourier-transform | Fourier_Haar_Multiplers.tex#S1@L204-L206 | f^ is the reflected invFourier
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S1@L204-L206 | the other side of the equivalence is HasSymbol
EDGE: s-symbol-pairing | Fourier_Haar_Multiplers.tex#S1@L204-L206 | (d) formula on L^1 ∩ L^p for an integrable symbol (needs a partner operator on the conjugate exponent) and (e) the converse by density
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S1@L204-L206 | operators with symbol 1_{D_𝐧} on L^p and on the conjugate exponent exist
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/BlockMultiplier.lean:FourierHaarMultipliers.isBlockMultiplier_iff_hasSymbol
LEAN_NOTE: with fourierTransform_eq_invFourier, setIntegral_dyadicRectangle, blockSymbol_eq_indicator, integrable_blockSymbol; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The paper writes (sharpblock) as a formula for the Fourier transform of 𝒯_𝐧 f without saying on which space it holds (ruling R24); this node ties the formula to the symbol notion. The proof uses fourierTransform f ξ = invFourier f (-ξ), the identity ∫_{D_𝐧} e^{2πi x·ξ} f^(ξ) dξ = invFourier (ξ ↦ 1_{D_𝐧}(ξ) invFourier f (-ξ)) x, and the families of s-sharp-block-exists on both exponents.

NODE: s-block-multiplier-selfadjoint
KIND: step
TITLE: Self-adjointness of the operators with symbol 1_{D_𝐧}: ∫ (T f) conj g = ∫ f conj(T g) on L^p ∩ L^2 (BlockMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L213
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L213
CONTRACT_ID: phase4.block_multiplier_selfadjoint
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ with p' conjugate; 𝐧 ∈ ℤ^d; T on L^p, T' on L^{p'}, R on L^2, all with symbol 1_{D_𝐧}; f, g ∈ L^p with f, g ∈ L^2
SOURCE_QUANTIFIERS: ∀ d, p, p', 𝐧, T, T', R, f, g
SOURCE_CONCLUSION: ∫ (T f)(x) conj(g(x)) dx = ∫ f(x) conj((T g)(x)) dx
CONSTANT_SCOPE: none (identity)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, d-dyadic-rectangle, s-symbol-pairing, s-symbol-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S1@L211-L213 | the hypotheses are HasSymbol
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S1@L211-L213 | the symbol 1_{D_𝐧} is real, even and integrable
EDGE: s-symbol-pairing | Fourier_Haar_Multiplers.tex#S1@L211-L213 | pairing (b) at the exponents (p,p') and (2,2); (d) for the integrable symbol 1_{D_𝐧}, which gives the commutation with complex conjugation on integrable functions
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S1@L211-L213 | Fourier inversion for Schwartz functions, so operators with the same symbol on different L^r agree on them, and the elementary facts on planeWave and invFourier used for the conjugation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/BlockMultiplier.lean:FourierHaarMultipliers.integral_mul_conj_blockSymbol
LEAN_NOTE: with HasSymbol.ae_eq_of_ae_eq, HasSymbol.ae_eq_star, HasSymbol.ae_eq_star_of_integrable, star_blockSymbol; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:211-213 says that {𝒯_𝐧} are mutually orthogonal projections summing to the identity; self-adjointness is part of "orthogonal projection" and is not argued (ruling R28 makes it a conclusion). The proof shows that T agrees a.e. with R on L^p ∩ L^2 (pairing against Schwartz functions) and that an operator with a real even integrable symbol commutes with complex conjugation; then (b) on L^2 gives the claim.

NODE: s-haar-mother-kernel
KIND: step
TITLE: The kernel of ΔH_n is h_{n-1,k}(x) h_{n-1,k}(y) with k = ⌊2^{n-1} x⌋: 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y) = h_{n-1,k}(x) h_{n-1,k}(y) (HaarBlockExpansion)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L201-L202
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L201-L202
CONTRACT_ID: phase4.haar_mother_kernel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℤ; x, y ∈ ℝ; haarKernel n x y = 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y); h = haarMother; in the last clause v ∈ ℝ and k ∈ ℤ
SOURCE_QUANTIFIERS: ∀ n, x, y; ∀ v, k with k ≠ ⌊v⌋
SOURCE_CONCLUSION: haarKernel n x y = (2^{(n-1)/2} h(2^{n-1} x - ⌊2^{n-1} x⌋)) · (2^{(n-1)/2} h(2^{n-1} y - ⌊2^{n-1} x⌋)), real numbers viewed in ℂ; and h(v - k) = 0 for every real v and every integer k ≠ ⌊v⌋, so at each x all but one of the values h_{n-1,k}(x), k ∈ ℤ, vanish
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-haar-mother, s-haar-kernel-1d, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S1@L182-L191 | h and its values on [0,1/2) and [1/2,1)
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S1@L201-L202 | haarKernel is the kernel of ΔH_n in the form 2^n 1_{I_n(x)} - 2^{n-1} 1_{I_{n-1}(x)}
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S1@L201-L202 | membership y ∈ I_n(x) is ⌊2^n y⌋ = ⌊2^n x⌋
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Internal/HaarBlockExpansion.lean:FourierHaarMultipliers.Internal.haarKernel_eq_mother
LEAN_NOTE: private declaration; with Internal.mother_identity, Internal.mother_of_ne; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the paper uses one name ΔH_𝐧 for the two descriptions of tex:201-202 and tex:285-289, 477-479, and does not compare them.

NODE: c-haar-block-expansion
KIND: claim
TITLE: ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤} for f ∈ L^p, 1 < p < ∞: haarBlock is the projection onto the Haar block (haarBlock_ae_eq_tsum_haarFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L201-L202
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L201-L202
CONTRACT_ID: paper.DeltaH_n_projection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); 𝐧 ∈ ℤ^d; f ∈ L^p(ℝ^d); 𝐧 - 𝟏 is the vector (n_j - 1)_j (the source states the projection on L^2; ruling R27 asks the statement on L^p)
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, f
SOURCE_CONCLUSION: haarBlock 𝐧 f =ᵐ (x ↦ ∑' over 𝐤 ∈ ℤ^d of (∫ haarFunction (𝐧 - 𝟏) 𝐤 y · f(y) dy) · haarFunction (𝐧 - 𝟏) 𝐤 x), the Bochner integral over ℝ^d of the product of the real function haarFunction (𝐧 - 𝟏) 𝐤 viewed in ℂ and f
CONSTANT_SCOPE: no constants
FROZEN_FILE: FourierHaarMultipliers/Frozen/HaarBlockExpansion.lean
FROZEN_DECL: FourierHaarMultipliers.haarBlock_ae_eq_tsum_haarFunction
FROZEN_ANCHOR_ID: haar_block_expansion_v1
FROZEN_ABI_SHA256: 7fd17c9c3ef3bd16e2bac5c2d9abef92aae78ed5ed7a76e0509e494f4683dcba
DEPS: d-haar-block, d-haar-function, d-lp-space, s-haar-mother-kernel, s-haar-block-ops, s-tensor-operator, s-haar-kernel-1d
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S1@L201-L202 | the left side is haarBlock 𝐧 f
EDGE: d-haar-function | Fourier_Haar_Multiplers.tex#S1@L193-L202 | the right side is built from the functions h_{𝐧-𝟏,𝐤}
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S1@L201-L202 | f ∈ L^p(ℝ^d)
EDGE: s-haar-mother-kernel | Fourier_Haar_Multiplers.tex#S1@L201-L202 | the one-dimensional kernel of ΔH_n is h_{n-1,k}(x) h_{n-1,k}(y) with k = ⌊2^{n-1}x⌋, and h_{n-1,k}(x) = 0 for every other k, which reduces the sum over 𝐤 to one term
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S1@L201-L202 | haarBlock 𝐧 = haarL p 𝐧, the bounded operator on L^p
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S1@L201-L202 | haarL p 𝐧 f agrees a.e. with the product-kernel integral
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S1@L201-L202 | haarKernel is of Schur class, the hypothesis of the tensor operator
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/HaarBlockExpansion.lean:FourierHaarMultipliers.haarBlock_ae_eq_tsum_haarFunction
LEAN_NOTE: sealed anchor haar_block_expansion_v1, provider FourierHaarMultipliers.Internal.HaarBlockExpansion; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: ΔH_𝐧 is defined twice, as the L^2 projection onto the Haar block (tex:201-202) and as the composition of one-dimensional operators (tex:285-289, 477-479); the paper does not say they agree. Ruling R27 / this claim supersedes the non-claim of ruling R14. At every x at most one term of the sum is not 0 (last clause of s-haar-mother-kernel), so the pointwise sum always converges; this is used in the proof and is not part of the statement. Orthonormality of the h_{𝐧-𝟏,𝐤} is not part of the statement; for p = 2 it makes the right side the orthogonal projection.

NODE: c-block-multiplier-resolution
KIND: claim
TITLE: The multipliers 𝒯_𝐧 exist on L^p, 1 < p < ∞, are unique, mutually orthogonal, self-adjoint on L^p ∩ L^2 and sum to I unconditionally (exists_unique_blockMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L214
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L204-L214
CONTRACT_ID: paper.T_n_orthogonal_resolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); the source states the orthogonal projections and the resolution of the identity for {𝒯_𝐧} without proof (tex:211-213; rulings R24, R28)
SOURCE_QUANTIFIERS: ∀ d, p ∃ T : LpFamily d p (one T for all five clauses): (i) ∀ 𝐧; (ii) ∀ 𝐧 ∀ R; (iii) ∀ 𝐦, 𝐧, f; (iv) ∀ 𝐧, f, g; (v) ∀ f
SOURCE_CONCLUSION: ∃ T : LpFamily d p with (i) IsBlockMultiplier 𝐧 (T 𝐧) for every 𝐧; (ii) every bounded operator R on L^p with IsBlockMultiplier 𝐧 R equals T 𝐧; (iii) T 𝐦 (T 𝐧 f) = T 𝐧 f if 𝐦 = 𝐧 and 0 otherwise; (iv) for f, g ∈ L^p with f, g ∈ L^2: ∫ (T 𝐧 f) conj g = ∫ f conj (T 𝐧 g); (v) ∑_𝐧 T_𝐧 f = f unconditionally in L^p for every f
CONSTANT_SCOPE: no constants
FROZEN_FILE: FourierHaarMultipliers/Frozen/BlockMultiplierExistence.lean
FROZEN_DECL: FourierHaarMultipliers.exists_unique_blockMultiplier
FROZEN_ANCHOR_ID: block_multiplier_existence_v1
FROZEN_ABI_SHA256: 499dbc5a2af5fb841d70a9c1126bc92b5e697b6f17832063dba129742d10cb9b
DEPS: d-block-multiplier, d-lp-family, s-sharp-block-exists, s-block-multiplier-symbol, s-symbol-calculus, s-sharp-orthogonal-dilation, s-sharp-resolution, s-block-multiplier-selfadjoint
ROUTES: -
ROUTE_FOR: -
EDGE: d-block-multiplier | Fourier_Haar_Multiplers.tex#S1@L204-L206 | the predicate IsBlockMultiplier in (i), (ii)
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S1@L204-L214 | T is a family of operators on L^p
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S1@L204-L214 | operators with symbol 1_{D_𝐧}, on L^p, on the conjugate exponent and on L^2
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S1@L204-L206 | IsBlockMultiplier is the same as having the symbol 1_{D_𝐧}: (i) and (ii)
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S1@L204-L214 | uniqueness of operators with the same symbol (ii)
EDGE: s-sharp-orthogonal-dilation | Fourier_Haar_Multiplers.tex#S1@L211-L212 | (iii) orthogonality
EDGE: s-sharp-resolution | Fourier_Haar_Multiplers.tex#S1@L211-L212 | (v) the resolution of the identity
EDGE: s-block-multiplier-selfadjoint | Fourier_Haar_Multiplers.tex#S1@L211-L212 | (iv) self-adjointness
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/BlockMultiplierExistence.lean:FourierHaarMultipliers.exists_unique_blockMultiplier
LEAN_NOTE: sealed anchor block_multiplier_existence_v1, provider FourierHaarMultipliers.Internal.BlockMultiplierExistence; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:211-213 asserts "{𝒯_𝐧} is a family of mutually orthogonal projections summing to the identity" without proof; here existence, uniqueness, orthogonality, self-adjointness and convergence in L^p are proved (rulings R24, R28). The Littlewood-Paley inequalities of the same sentence are e-sharplp.

NODE: e-sharplp
KIND: display
TITLE: The Littlewood-Paley inequality for the sharp dyadic decomposition (sharpLP): ‖(∑_𝐧 ‖𝒯_𝐧 f‖²)^{1/2}‖_p ∼ ‖f‖_p (blockMultiplier_squareFunction_equiv)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S4@L699-L704
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L704
CONTRACT_ID: paper.e_sharpLP
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p); the source writes r); T : LpFamily d p with IsBlockMultiplier 𝐧 (T 𝐧) for every 𝐧 (by c-block-multiplier-resolution there is exactly one such family); f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T (block multipliers) ∀ f ∈ L^p
SOURCE_CONCLUSION: eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p ≤ C · eLpNorm f p and eLpNorm f p ≤ C · eLpNorm (squareFunction (𝐧 ↦ T 𝐧 f)) p, in [0,∞]
CONSTANT_SCOPE: C depends on d and p only; one constant for both inequalities; stated for one p (ruling R26)
FROZEN_FILE: FourierHaarMultipliers/Frozen/SharpLittlewoodPaley.lean
FROZEN_DECL: FourierHaarMultipliers.blockMultiplier_squareFunction_equiv
FROZEN_ANCHOR_ID: sharp_lp_v1
FROZEN_ABI_SHA256: d5f3e5150cc0d26ec80d9a5a71192fe102c95bb489f9ead22e3a414f1408e347
DEPS: d-block-multiplier, d-square-function, d-lp-family, s-sharp-lp-equiv, s-block-multiplier-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: d-block-multiplier | Fourier_Haar_Multiplers.tex#S4@L699-L701 | the hypothesis IsBlockMultiplier on every T 𝐧
EDGE: d-square-function | Fourier_Haar_Multiplers.tex#S4@L699-L701 | the quantity (∑_𝐧 ‖𝒯_𝐧 f‖²)^{1/2}
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S4@L699-L701 | T is a family of operators on L^p
EDGE: s-sharp-lp-equiv | Fourier_Haar_Multiplers.tex#S4@L699-L705 | the same two inequalities for every family with symbol 1_{D_𝐧}
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S4@L699-L705 | every block multiplier family has the symbols 1_{D_𝐧}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/SharpLittlewoodPaley.lean:FourierHaarMultipliers.blockMultiplier_squareFunction_equiv
LEAN_NOTE: sealed anchor sharp_lp_v1, provider FourierHaarMultipliers.Internal.SharpLittlewoodPaley; orchestrator-verified build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the paper cites the one-variable theorem of Littlewood-Paley and Marcinkiewicz (Zygmund Ch. XV, Stein Ch. IV) and iterates in d variables with the vector-valued form (tex:702-704); here (sharpLP) is proved from the first part of T2 for a smooth one-sided partition of unity, the Marcinkiewicz-Zygmund extension and duality, with no external input and no iteration. T1 does not consume this node.

NODE: t-t1
KIND: theorem
TITLE: Theorem T1: ‖𝒯*_Λ‖ ∼ ‖ℋ*_Λ‖ in L^p → L^p and L^p → L^{p,∞}, for each coefficient array Λ with ‖λ_k(𝐧)‖ ≤ 1 (maximalSum_blockMultiplier_equiv_haar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L221-L232
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S4@L677-L711
CONTRACT_ID: paper.t_T1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); T : LpFamily d p with IsBlockMultiplier 𝐧 (T 𝐧) for every 𝐧 (unique by c-block-multiplier-resolution); Λ : ℕ → ℤ^d → ℂ with ‖Λ k 𝐧‖ ≤ 1 for all k, 𝐧; A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T ∀ Λ: (i), (ii) for all k, f; then ∀ A ∈ [0,∞]: four implications, each for all f
SOURCE_CONCLUSION: (i) for every k and f ∈ L^p the family (Λ k 𝐧 • T_𝐧 f)_𝐧 is unconditionally summable in L^p; (ii) the same for (Λ k 𝐧 • ΔH_𝐧 f)_𝐧; (iii) for every A: if eLpNorm (maximalSum Λ (ΔH_· f)) p ≤ A · eLpNorm f p for all f then eLpNorm (maximalSum Λ (T_· f)) p ≤ C · A · eLpNorm f p for all f; and conversely with the roles exchanged; and the same two implications with weakLpNorm (·) p in place of eLpNorm (·) p on the maximal sums
CONSTANT_SCOPE: C depends on d and p only; not on T, Λ or A; one constant for the four implications, each comparing 𝒯*_Λ and ℋ*_Λ for the same Λ (ruling R25); k ranges over {0,1,…} in place of k ≥ 1; the operator-norm statements are the implications for every bound A (ruling R19)
FROZEN_FILE: FourierHaarMultipliers/Frozen/MaximalEquivalence.lean
FROZEN_DECL: FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar
FROZEN_ANCHOR_ID: t1_v1
FROZEN_ABI_SHA256: 254b2d03b36ced1947d9aefc64831c92e1b780ce1047535d0b371d7750038327
DEPS: d-block-multiplier, d-lp-family, d-maximal-sum, d-weak-lp-norm, d-haar-block, c-haar-resolution, t-t2-forward, t-t2-reverse, s-sharp-subordinate, s-sharp-block-exists, s-sharp-orthogonal-dilation, s-sharp-resolution, s-block-multiplier-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: d-block-multiplier | Fourier_Haar_Multiplers.tex#S1@L221-L232 | T 𝐧 is the multiplier 𝒯_𝐧
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S1@L221-L232 | T is a family of operators on L^p
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S1@L224-L226 | 𝒯*_Λ and ℋ*_Λ are maximalSum Λ (T_· f) and maximalSum Λ (ΔH_· f)
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S1@L228-L231 | the weak type inequality (T1-weak)
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S1@L224-L226 | the blocks ΔH_𝐧 defining ℋ*_Λ
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S4@L710-L710 | clause (ii): bounded multipliers of the Haar blocks are summable (hasSum_haarBlock part (c))
EDGE: t-t2-forward | Fourier_Haar_Multiplers.tex#S4@L710-L710 | the first part of T2, applied to the sharp blocks: summability (i) and the inequality of (iii) in the direction ℋ* to 𝒯*
EDGE: t-t2-reverse | Fourier_Haar_Multiplers.tex#S4@L710-L710 | the second part of T2 ("all hypotheses of the second part are met"): the inequality in the direction 𝒯* to ℋ*
EDGE: s-sharp-subordinate | Fourier_Haar_Multiplers.tex#S4@L697-L705 | the sharp blocks are subordinate to the kernels of φ with ν = 0 (S1), (S2), adjoints
EDGE: s-sharp-block-exists | Fourier_Haar_Multiplers.tex#S4@L697-L705 | a family on the conjugate exponent to serve as the adjoint family S'
EDGE: s-sharp-orthogonal-dilation | Fourier_Haar_Multiplers.tex#S4@L707-L709 | orthogonal projections and dilation covariance, hypotheses of the second part of T2
EDGE: s-sharp-resolution | Fourier_Haar_Multiplers.tex#S4@L707-L708 | ∑ 𝒯_𝐧 f = f in L^p, hypothesis of the second part of T2
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S1@L204-L206 | every family of block multipliers has the symbols 1_{D_𝐧}, so the above applies to it
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/MaximalEquivalence.lean:FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar
LEAN_NOTE: sealed anchor t1_v1, provider FourierHaarMultipliers.Internal.MaximalEquivalence; with maximalSum_sharpBlock_equiv; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Differs from the paper's proof on purpose: (sharpLP) is proved, not cited (e-sharplp is a root but is not consumed here; only its upper half, inside s-sharp-subordinate, is); the boundedness of the projection onto the positive orthant comes from the first part of T2 applied to a smooth one-sided partition of unity (s-orthant-projection), where the paper cites the classical theorem; the vector-valued form is the Marcinkiewicz-Zygmund extension; no iteration over coordinates; φ need not be even. T2 is frozen as two theorems with a constant each (t-t2-forward, t-t2-reverse); C is the maximum of the two times the constant B of s-sharp-subordinate.

NODE: d-torus-measure
KIND: definition
TITLE: Haar probability measure of 𝕋^d = (ℝ/ℤ)^d (torusMeasure)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L728
PROOF_SOURCE: -
CONTRACT_ID: paper.torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ (d = 0 is allowed); 𝕋^d is UnitAddTorus (Fin d), the functions Fin d → ℝ/ℤ
SOURCE_QUANTIFIERS: ∀ d
SOURCE_CONCLUSION: torusMeasure d is the product over j < d of the Haar measure of ℝ/ℤ of total mass 1 (AddCircle.haarAddCircle), a probability measure on 𝕋^d
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusMeasure.lean
FROZEN_DECL: FourierHaarMultipliers.torusMeasure
FROZEN_ANCHOR_ID: torus_measure_v1
FROZEN_ABI_SHA256: e1fbe262874240ab12ffdd9c757550e6229f7e2ba91085167fbb057863ee5f50
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusMeasure.lean:FourierHaarMultipliers.torusMeasure
LEAN_NOTE: sealed anchor torus_measure_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R29. The source writes ∫_𝕋 and L^p(𝕋^d) and does not name the measure; it is the normalized Lebesgue measure of [0,1)^d (s-torus-cube).

NODE: d-torus-lp
KIND: definition
TITLE: The complex space L^p(𝕋^d) (TorusLp)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L738
PROOF_SOURCE: -
CONTRACT_ID: paper.Lp_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, p
SOURCE_CONCLUSION: TorusLp d p = Lp ℂ p (torusMeasure d): the classes, modulo equality almost everywhere, of complex functions on 𝕋^d with finite L^p norm
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusLp.lean
FROZEN_DECL: FourierHaarMultipliers.TorusLp
FROZEN_ANCHOR_ID: torus_lp_v1
FROZEN_ABI_SHA256: a345df1963575a73654fcbeedd732e11900887bc1921dc52aca2075a6e760dde
DEPS: d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L728-L738 | the measure on 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusLp.lean:FourierHaarMultipliers.TorusLp
LEAN_NOTE: sealed anchor torus_lp_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R29. Operators on L^p(𝕋^d) are maps of these classes; the norms are eLpNorm (·) p (torusMeasure d).

NODE: d-frequency-block
KIND: definition
TITLE: Dyadic blocks Δ_0 = {0}, Δ_n = {j ∈ ℤ : 2^{n-1} ≤ ‖j‖ < 2^n}, n ≥ 1 (pblocks; frequencyBlock)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L726
PROOF_SOURCE: -
CONTRACT_ID: paper.Delta_n_blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℕ = {0, 1, 2, …}
SOURCE_QUANTIFIERS: ∀ n
SOURCE_CONCLUSION: frequencyBlock n is the finite set of integers {0} for n = 0 and {j : -2^n < j < 2^n, 2^{n-1} ≤ ‖j‖} for n ≥ 1, ‖·‖ the absolute value
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/FrequencyBlock.lean
FROZEN_DECL: FourierHaarMultipliers.frequencyBlock
FROZEN_ANCHOR_ID: frequency_block_v1
FROZEN_ABI_SHA256: 59a1fa30d488568621803fa62a76481496c81e9a53535e77438ee0a1a0d4db54
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/FrequencyBlock.lean:FourierHaarMultipliers.frequencyBlock
LEAN_NOTE: sealed anchor frequency_block_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: These half-open blocks are closed at the end near 0, while the blocks D_𝐧 of Section 1 (d-dyadic-rectangle) are closed at the outer end. The two are compared, off the integers, in s-cell-index. The partition of ℤ is also proved there; the cardinality 2^n (tex:726) is not used. The product block Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d} (tex:726-727) is not a separate declaration; it is written out in d-torus-block as Fintype.piFinset (i ↦ frequencyBlock (n_i)).

NODE: d-torus-block
KIND: definition
TITLE: 𝒯_𝐧 f = ∑_{𝐣 ∈ Δ_𝐧} f^(𝐣) e^{2πi 𝐣·𝐱} on L^p(𝕋^d) (torusBlock)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L728
PROOF_SOURCE: -
CONTRACT_ID: paper.T_n_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p); 𝐧 ∈ ℕ^d; f ∈ L^p(𝕋^d)
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, f
SOURCE_CONCLUSION: torusBlock 𝐧 f = ∑_{𝐣 ∈ Δ_𝐧} f^(𝐣) · e_𝐣 as an element of L^p(𝕋^d), a finite sum over the product block Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d} (Fintype.piFinset of the sets frequencyBlock (n_i)), where f^(𝐣) = ∫ e^{-2πi 𝐣·𝐱} f(𝐱) d𝐱 is the Fourier coefficient (UnitAddTorus.mFourierCoeff) and e_𝐣 is the class of the character e^{2πi 𝐣·𝐱}
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusBlock.lean
FROZEN_DECL: FourierHaarMultipliers.torusBlock
FROZEN_ANCHOR_ID: torus_block_v1
FROZEN_ABI_SHA256: a3e61f3b8fba87de5a8ce880f3db081b31ee9c62762c80deb98abe2110df65d3
DEPS: d-torus-lp, d-torus-measure, d-frequency-block
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L726-L728 | f and 𝒯_𝐧 f are elements of L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L726-L728 | the Fourier coefficients are integrals over 𝕋^d
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S5@L726-L728 | the sum is over the product block Δ_𝐧
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusBlock.lean:FourierHaarMultipliers.torusBlock
LEAN_NOTE: sealed anchor torus_block_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R30: the source defines 𝒯_𝐧 as the projection of L^2(𝕋^d) onto the span of the characters with 𝐣 ∈ Δ_𝐧; the sum is finite, so the formula is taken as the definition on L^p for every p ≥ 1. That the 𝒯_𝐧 are mutually orthogonal projections is c-torus-block-resolution.

NODE: d-torus-haar-average
KIND: definition
TITLE: Haar averaging operators H_n, n ≥ 0, on 𝕋 (torusHaarAverage)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L730
PROOF_SOURCE: -
CONTRACT_ID: paper.H_n_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℕ; f : 𝕋 → ℂ; x ∈ 𝕋; x~ is the representative of x in [0,1)
SOURCE_QUANTIFIERS: ∀ n, f, x
SOURCE_CONCLUSION: torusHaarAverage n f x = H_n(t ↦ f(t mod 1))(x~), the mean value of f over the dyadic interval of length 2^{-n} of [0,1) that contains x~; a divergent integral has the value 0
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarAverage.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarAverage
FROZEN_ANCHOR_ID: torus_haar_average_v1
FROZEN_ABI_SHA256: ecc7dc8bad86c3dedc8b5a67d3b9057ce63849d1968d6ba7ba3156e44a3d33ff
DEPS: d-haar-average
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S5@L728-L730 | H_n of the real line applied to the periodic lift of f
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarAverage.lean:FourierHaarMultipliers.torusHaarAverage
LEAN_NOTE: sealed anchor torus_haar_average_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R31. For n ≥ 0 and x~ ∈ [0,1) the interval I_n(x~) is contained in [0,1) (s-unit-haar-ops), so only the values of f on one period occur.

NODE: d-torus-haar-difference
KIND: definition
TITLE: One-dimensional Haar operators on 𝕋: ΔH_0 f = ∫ f, ΔH_n = H_n - H_{n-1} for n ≥ 1 (torusHaarDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L730
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n_torus_1d
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℕ; f : 𝕋 → ℂ; x ∈ 𝕋
SOURCE_QUANTIFIERS: ∀ n, f, x
SOURCE_CONCLUSION: torusHaarDifference 0 f x = ∫_𝕋 f; torusHaarDifference n f x = torusHaarAverage n f x - torusHaarAverage (n-1) f x for n ≥ 1
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarDifference.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarDifference
FROZEN_ANCHOR_ID: torus_haar_difference_v1
FROZEN_ABI_SHA256: bf114c706655c280f08098b04302bd89a5047fe0caa33093ef141c167f389e34
DEPS: d-torus-haar-average
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-average | Fourier_Haar_Multiplers.tex#S5@L728-L730 | ΔH_n = H_n - H_{n-1} for n ≥ 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarDifference.lean:FourierHaarMultipliers.torusHaarDifference
LEAN_NOTE: sealed anchor torus_haar_difference_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R31: the source has "the averaging operator f ↦ ∫_𝕋 f" for n = 0 and "the usual Haar block projections on [0,1)" for n ≥ 1; the latter are rendered by the differences of averages of (r15), as on ℝ. That the tensor products are the projections onto the Haar blocks is c-torus-haar-expansion. The integral for n = 0 is against the Haar measure of ℝ/ℤ itself.

NODE: d-torus-tensor-haar-difference
KIND: definition
TITLE: Tensor products of the operators ΔH_{n_j} on 𝕋^d as functions (torusTensorHaarDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L730-L731
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n_torus_tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐧 ∈ ℕ^d; f : 𝕋^d → ℂ; 𝐱 ∈ 𝕋^d
SOURCE_QUANTIFIERS: ∀ d, 𝐧, f, 𝐱
SOURCE_CONCLUSION: torusTensorHaarDifference 𝐧 f is the composition over j < d of the operators that apply torusHaarDifference n_j in the variable x_j with the other variables frozen, the first variable outermost; it is defined at every point 𝐱
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusTensorHaarDifference.lean
FROZEN_DECL: FourierHaarMultipliers.torusTensorHaarDifference
FROZEN_ANCHOR_ID: torus_tensor_haar_difference_v1
FROZEN_ABI_SHA256: f5610629185dbb771cad819a5a81ac79528787012ee7d34ab52652d6f5984532
DEPS: d-torus-haar-difference
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-difference | Fourier_Haar_Multiplers.tex#S5@L730-L731 | the one-dimensional factors
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusTensorHaarDifference.lean:FourierHaarMultipliers.torusTensorHaarDifference
LEAN_NOTE: sealed anchor torus_tensor_haar_difference_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R31: the same rendering of the tensor product as on ℝ^d (ruling R14, d-tensor-haar-difference).

NODE: d-torus-haar-block
KIND: definition
TITLE: ΔH_𝐧 f as an element of L^p(𝕋^d) (torusHaarBlock)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
PROOF_SOURCE: -
CONTRACT_ID: paper.DeltaH_n_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p ∈ [0,∞]; 𝐧 ∈ ℕ^d; f ∈ L^p(𝕋^d)
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, f
SOURCE_CONCLUSION: torusHaarBlock 𝐧 f is the L^p class of torusTensorHaarDifference 𝐧 f if that function lies in L^p(𝕋^d), and 0 otherwise; the second case does not occur for 1 < p < ∞ (first claim of c-torus-haar-resolution)
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarBlock.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarBlock
FROZEN_ANCHOR_ID: torus_haar_block_v1
FROZEN_ABI_SHA256: 5325cf3f0472582e394bc02d3e4c840a8aa5f95c6baad45db2469796f9fad571
DEPS: d-torus-tensor-haar-difference, d-torus-lp, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S5@L730-L731 | the function whose class is taken
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L728-L731 | f and ΔH_𝐧 f are elements of L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L728-L731 | membership in L^p is with respect to this measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarBlock.lean:FourierHaarMultipliers.torusHaarBlock
LEAN_NOTE: sealed anchor torus_haar_block_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R31; the analogue of d-haar-block.

NODE: d-torus-haar-function
KIND: definition
TITLE: The Haar system of [0,1)^d as functions on 𝕋^d (torusHaarFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
PROOF_SOURCE: -
CONTRACT_ID: paper.h_nk_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐧, 𝐤 ∈ ℕ^d; 𝐱 ∈ 𝕋^d with coordinates represented by x~_j ∈ [0,1)
SOURCE_QUANTIFIERS: ∀ d, 𝐧, 𝐤, 𝐱
SOURCE_CONCLUSION: torusHaarFunction 𝐧 𝐤 𝐱 = ∏_j φ_j, a real number, with φ_j = 1 if n_j = 0 and φ_j = 2^{(n_j-1)/2} h(2^{n_j-1} x~_j - k_j) = h_{n_j-1,k_j}(x~_j) if n_j ≥ 1, h the Haar function of the line
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarFunction.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarFunction
FROZEN_ANCHOR_ID: torus_haar_function_v1
FROZEN_ABI_SHA256: 988fbbb4a0aff6bf6862f8ee2994235262ba46677c38cd59ac87687a04b561ef
DEPS: d-haar-mother
ROUTES: -
ROUTE_FOR: -
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S5@L728-L731 | each factor with n_j ≥ 1 is a dilated and translated copy of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarFunction.lean:FourierHaarMultipliers.torusHaarFunction
LEAN_NOTE: sealed anchor torus_haar_function_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R31. The functions of the 𝐧-th block are those with 0 ≤ k_j < 2^{n_j-1} for n_j ≥ 1; for n_j = 0 the value does not depend on k_j and one index is used (c-torus-haar-expansion). Orthonormality is neither stated nor used.

NODE: d-torus-maximal-sum
KIND: definition
TITLE: Maximal sum sup_k ‖∑_𝐧 λ_k(𝐧) u_𝐧‖ on 𝕋^d (𝒯*_Λ, ℋ*_Λ; torusMaximalSum)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: -
CONTRACT_ID: paper.maximal_operators_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p); Λ : ℕ → ℕ^d → ℂ (no bound on Λ in the definition); u : ℕ^d → L^p(𝕋^d)
SOURCE_QUANTIFIERS: ∀ Λ, u, 𝐱
SOURCE_CONCLUSION: torusMaximalSum Λ u (𝐱) = sup_{k ∈ ℕ} ‖(∑'_𝐧 Λ(k,𝐧) u_𝐧)(𝐱)‖ₑ ∈ [0,∞], the inner sum being the unconditional sum in L^p(𝕋^d) (0 if not summable) evaluated through the coercion of the class to a function; with u_𝐧 = 𝒯_𝐧 f it is 𝒯*_Λ f, with u_𝐧 = ΔH_𝐧 f it is ℋ*_Λ f
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusMaximalSum.lean
FROZEN_DECL: FourierHaarMultipliers.torusMaximalSum
FROZEN_ANCHOR_ID: torus_maximal_sum_v1
FROZEN_ABI_SHA256: 0cf252996980d1ed82a7b33109811146867e888ce4a2c8df85bc6183a0de89d4
DEPS: d-torus-lp
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L734-L741 | u is a family in L^p(𝕋^d) and the sums are taken there
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusMaximalSum.lean:FourierHaarMultipliers.torusMaximalSum
LEAN_NOTE: sealed anchor torus_maximal_sum_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The analogue of d-maximal-sum with indices in ℕ^d. Section 5 does not repeat the definition of tex:224-226; the value is defined up to a null set and every statement uses it only through its strong or weak norm. Ruling R33: k ranges over {0,1,…}.

NODE: d-torus-weak-lp-norm
KIND: definition
TITLE: Quasi-norm of weak L^p(𝕋^d) (torusWeakLpNorm)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: -
CONTRACT_ID: paper.weak_Lp_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F : 𝕋^d → [0,∞]; p ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ F, p
SOURCE_CONCLUSION: torusWeakLpNorm F p = sup_{t ∈ ℝ≥0} t · μ{𝐱 : F(𝐱) > t}^{1/p.toReal} ∈ [0,∞], μ = torusMeasure d
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusWeakLpNorm.lean
FROZEN_DECL: FourierHaarMultipliers.torusWeakLpNorm
FROZEN_ANCHOR_ID: torus_weak_lp_norm_v1
FROZEN_ABI_SHA256: e09ea74772ca949e96d8e52c8075fc0945f5f6269a42f23dd1dfc5e06db2cef8
DEPS: d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the measure of the level sets
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusWeakLpNorm.lean:FourierHaarMultipliers.torusWeakLpNorm
LEAN_NOTE: sealed anchor torus_weak_lp_norm_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The quasi-norm of L^{p,∞}(𝕋^d) in (T3-weak), the analogue of d-weak-lp-norm. The operator norms are rendered as the bound torusWeakLpNorm (Tf) ≤ A ‖f‖_p for all f (ruling R19).

NODE: d-shift-array
KIND: definition
TITLE: Shifted array Λ_𝐡 = {λ_k(𝐧+𝐡)} with λ_k(𝐦) = 0 for 𝐦 ∉ ℕ^d (shiftArray)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L805-L807
PROOF_SOURCE: -
CONTRACT_ID: paper.Lambda_h
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 𝐡 ∈ ℤ^d; Λ : ℕ → ℕ^d → ℂ; k ∈ ℕ; 𝐧 ∈ ℕ^d
SOURCE_QUANTIFIERS: ∀ 𝐡, Λ, k, 𝐧
SOURCE_CONCLUSION: shiftArray 𝐡 Λ k 𝐧 = Λ k (𝐧+𝐡) if n_i + h_i ≥ 0 for every i < d, and = 0 otherwise
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/ShiftArray.lean
FROZEN_DECL: FourierHaarMultipliers.shiftArray
FROZEN_ANCHOR_ID: shift_array_v1
FROZEN_ABI_SHA256: 5a35fed8a83d4fc48d4fde627d1714fd1d64650bbc05a8e02bf0623dbf7fd284
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/ShiftArray.lean:FourierHaarMultipliers.shiftArray
LEAN_NOTE: sealed anchor shift_array_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Λ_𝐡 with 𝐡 ≥ 0 is the downward shift, Λ_{-𝐡} the upward one (tex:806-807). If ‖Λ‖ ≤ 1 then ‖Λ_𝐡‖ ≤ 1; for d = 1 and h ≥ 0, Λ_h(k,n) = Λ(k,n+h) without a case distinction.

NODE: s-weak-norm
KIND: step
TITLE: Weak L^p norm on a measure space, and closure of maximal bounds under L^p limits (WeakNorm)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L1004-L1005
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L819-L821
CONTRACT_ID: phase5.s_weak_norm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: μ, ν measures; F, G, F_i functions with values in [0,∞] on the measure space; weakNorm F p μ = sup_{t ∈ ℝ≥0} t · μ{F > t}^{1/p.toReal}; in (f), (g) p with Fact(1 ≤ p) and p < ∞, and 𝒩 is one of the two functionals F ↦ eLpNorm F p, F ↦ weakNorm F p
SOURCE_QUANTIFIERS: universal in all data; in (g) A ∈ [0,∞], the value ∞ is allowed
SOURCE_CONCLUSION: (a) weakLpNorm F p = weakNorm F p (Lebesgue measure) and torusWeakLpNorm F p = weakNorm F p (torusMeasure d); (b) weakNorm is monotone in F under inequality a.e. and monotone in the measure; (c) weakNorm (c·F) p μ = c · weakNorm F p μ for 1 ≤ p < ∞ and c ∈ [0,∞); (d) weakNorm (F∘φ) p μ = weakNorm F p ν if φ is measure preserving from μ to ν and F is a.e. measurable for ν; (e) for 1 ≤ p < ∞: weakNorm (∑_{i∈s} F_i) p μ ≤ #s · ∑_{i∈s} weakNorm F_i p μ for every finite set s, and μ{F > t} ≤ (weakNorm F p μ / t)^p for 0 < t < ∞; (f) if u_{N,k} → v_k in L^p(μ) as N → ∞ for every k ∈ ℕ, and 𝒩(sup_k ‖u_{N,k}‖) ≤ b_N with b_N → B in [0,∞], then 𝒩(sup_k ‖v_k‖) ≤ B; (g) if L_k : L^p(μ) → L^p(ν), k ∈ ℕ, are bounded operators and 𝒩(sup_k ‖L_k f‖) ≤ A ‖f‖_p for all f in a dense subset of L^p(μ), then for all f ∈ L^p(μ)
CONSTANT_SCOPE: no constants except the factor #s in (e); in (f), (g) the bound is kept exactly
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-weak-lp-norm, d-torus-weak-lp-norm
ROUTES: -
ROUTE_FOR: -
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S5@L1004-L1005 | (a): the quasi-norm on ℝ^d is the case of Lebesgue measure
EDGE: d-torus-weak-lp-norm | Fourier_Haar_Multiplers.tex#S5@L1004-L1005 | (a): the quasi-norm on 𝕋^d is the case of torusMeasure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/WeakNorm.lean:FourierHaarMultipliers.weakNorm
LEAN_NOTE: with weakLpNorm_eq_weakNorm, torusWeakLpNorm_eq_weakNorm, weakNorm_mono_ae, weakNorm_mono_measure, weakNorm_const_mul, weakNorm_comp_measurePreserving, weakNorm_sum_le, measure_lt_le_of_weakNorm, eLpNorm_iSup_le_of_tendsto, weakNorm_iSup_le_of_tendsto, eLpNorm_iSup_le_of_dense, weakNorm_iSup_le_of_dense; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source treats (T3-weak) by passing to the equivalent norm ‖f‖_{(p,∞)} (tex:1004-1005) and the general array by "Fatou's lemma" (tex:819-821); here the quasi-norm itself is used in all transference steps, with finite sums only, and (f), (g) are the precise form of the Fatou and density arguments. (g) does not need A < ∞.

NODE: s-torus-cube
KIND: step
TITLE: 𝕋^d and the unit cube [0,1)^d: measure preserving identification, tiling of ℝ^d, Fourier coefficients as integrals over the cube (TorusCube)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L728
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L728
CONTRACT_ID: phase5.s_torus_cube
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; Q = [0,1)^d (unitCube d); π : ℝ^d → 𝕋^d the projection (torusMk); t~ ∈ Q the representative of t ∈ 𝕋^d (torusRep); planeWave x ξ = e^{2πi x·ξ}; F : ℝ^d → [0,∞] arbitrary
SOURCE_QUANTIFIERS: ∀ d; universal in all data
SOURCE_CONCLUSION: (a) Q is measurable, t~ ∈ Q, π(t~) = t, the representative of π(x) is x for x ∈ Q, and π(x + 𝐥) = π(x) for 𝐥 ∈ ℤ^d; (b) π is measure preserving from Lebesgue measure on Q to torusMeasure d, and t ↦ t~ is measurable and measure preserving in the other direction; (c) ∫_{ℝ^d} F = ∑_{𝐥∈ℤ^d} ∫_Q F(x+𝐥) dx in [0,∞], F not assumed measurable, and for a null measurable set E ⊂ ℝ^d: vol(E) = ∑_𝐥 vol{x ∈ Q : x+𝐥 ∈ E}; (d) the character e^{2πi 𝐣·} at π(x) is planeWave x 𝐣, and for every f : 𝕋^d → ℂ the Fourier coefficient f^(𝐣) is ∫_Q e^{-2πi 𝐣·x} f(π(x)) dx
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-measure, d-has-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L721-L728 | (b), (d): the Haar measure is identified with Lebesgue measure on Q
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L726-L728 | (d): planeWave x ξ = e^{2πi x·ξ} is the notation of the symbol calculus on ℝ^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusCube.lean:FourierHaarMultipliers.measurePreserving_torusMk
LEAN_NOTE: with unitCube, torusMk, torusRep, measurableSet_unitCube, torusRep_mem, torusMk_torusRep, torusRep_torusMk_of_mem, torusMk_add_intCast, measurable_torusRep, measurePreserving_torusRep, lintegral_eq_tsum_unitCube, volume_eq_tsum_unitCube, mFourier_torusMk, mFourierCoeff_eq_setIntegral; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the source uses 𝕋 = ℝ/ℤ and [0,1) as one space without comment (tex:721, 728-730). (c) is the tiling of ℝ^d by the cubes 𝐥 + Q, used in every comparison of norms on 𝕋^d and ℝ^d.

NODE: s-cell-index
KIND: step
TITLE: The block index ν(j) of an integer and the block index c(j) of the cell (j, j+1) (DyadicIndex)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L723-L727
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L723-L727
CONTRACT_ID: phase5.s_cell_index
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: j ∈ ℤ; n ∈ ℕ; m ∈ ℤ; ξ ∈ ℝ; ν(j) = the number of binary digits of ‖j‖ (freqIndex; ν(0) = 0), c(j) = ν(j) for j ≥ 0 and c(j) = the number of binary digits of -j-1 for j < 0 (cellIndex); ν, c act on ℤ^d coordinatewise; Δ_𝐧 = Δ_{n_1} × … × Δ_{n_d} ⊂ ℤ^d for 𝐧 ∈ ℕ^d
SOURCE_QUANTIFIERS: universal in j, n, m, ξ, 𝐣, 𝐧
SOURCE_CONCLUSION: (a) j ∈ Δ_n ⟺ ν(j) = n, hence 𝐣 ∈ Δ_𝐧 ⟺ ν(𝐣) = 𝐧 and the Δ_𝐧 partition ℤ^d; every Δ_n is nonempty; (b) c(j) = ν(j) for j ≥ 0, and for j < 0: c(j-1) = ν(j) and c(j) = ν(j+1); (c) if 2^m < ‖ξ‖ ≤ 2^{m+1} and ξ is not an integer then c(⌊ξ⌋) = max(m+1, 0)
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-frequency-block
ROUTES: -
ROUTE_FOR: -
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S5@L723-L727 | the blocks Δ_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/DyadicIndex.lean:FourierHaarMultipliers.cellIndex_floor
LEAN_NOTE: with freqIndex, cellIndex, mem_frequencyBlock_iff, cellIndex_of_nonneg, cellIndex_sub_one_of_neg, cellIndex_of_neg, mem_piFinset_frequencyBlock_iff, exists_mem_frequencyBlock; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: (c) says that the open cube 𝐣 + (0,1)^d lies in the union of the rectangles D_𝐦 of T1 with (𝐦+𝟏)^+ = c(𝐣), so the line multiplier with the array λ((𝐦+𝟏)^+) is constant on the unit cubes; (b) is the discrepancy of one unit between ν and c on the negative half-line, which forces the splitting into 2^d orthants. The source has no such step. tex:726 also gives #Δ_n = 2^n, which is not used.

NODE: s-schwartz-tiles
KIND: step
TITLE: Two Schwartz functions adapted to the unit cube, and bounded sums over x + ℤ^d (SchwartzTiles)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
CONTRACT_ID: phase5.s_schwartz_tiles
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; Q = [0,1)^d; planeWave x ξ = e^{2πi x·ξ}; invFourier B x = ∫ e^{2πi x·ξ} B(ξ) dξ
SOURCE_QUANTIFIERS: ∀ d ∃ ψ; ∀ d ∃ η, B, c; ∀ ψ Schwartz ∃ K ∀ x
SOURCE_CONCLUSION: (a) there is a Schwartz function ψ : ℝ^d → ℂ with ∫ ψ(z) e^{-2πi z·θ} dz = 1 for every θ ∈ [0,1]^d; (b) there are a Schwartz function η, an integrable B : ℝ^d → ℂ that vanishes outside (-1/2,1/2)^d, and c > 0 with η(x) = invFourier B x for all x and ‖η(x)‖ ≥ c for x ∈ Q; (c) for every Schwartz function ψ there is K < ∞ with ∑_{𝐥∈ℤ^d} ‖ψ(x+𝐥)‖ ≤ K for all x ∈ ℝ^d
CONSTANT_SCOPE: ψ, η, B, c depend on d only; K depends on the function only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-torus-cube
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L802 | planeWave and invFourier are the notation of the symbol calculus
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the cube Q on which η is bounded below
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SchwartzTiles.lean:FourierHaarMultipliers.exists_schwartz_bandlimited
LEAN_NOTE: with exists_schwartz_reproducing, exists_tsum_enorm_schwartz_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: these functions take the place of the de la Vallée Poussin kernels W_M, V_n of tex:767-796. ψ reproduces functions with frequencies in the unit cube (used in s-band-split and s-transfer-to-line), η localizes a trigonometric polynomial without leaving the frequency cubes 𝐣 + (0,1)^d (used in s-transfer-to-torus). No kernel on 𝕋 is estimated.

NODE: s-averaging
KIND: step
TITLE: Averages ∫ k(x,z) S(Φ(x,z)) dρ(z) are bounded from L^p to L^p and from weak L^p to weak L^p, 1 < p < ∞ (AveragingOperator)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L1006
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L1003-L1005
CONTRACT_ID: phase5.s_averaging
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; M, K ∈ [0,∞); X, Z, Y measurable spaces; μ on X and ρ on Z s-finite measures, ν any measure on Y; k : X × Z → [0,∞] and Φ : X × Z → Y measurable; ∫ k(x,z) dρ(z) ≤ M for every x; ∫∫ k(x,z) H(Φ(x,z)) dρ(z) dμ(x) ≤ K ∫ H dν for every measurable H : Y → [0,∞]; S : Y → [0,∞] measurable
SOURCE_QUANTIFIERS: ∀ p, M, K ∃ C ∈ ℝ≥0 ∀ spaces, μ, ρ, ν, k, Φ with these bounds, ∀ S
SOURCE_CONCLUSION: with TS(x) = ∫ k(x,z) S(Φ(x,z)) dρ(z): eLpNorm (TS) p μ ≤ C · eLpNorm S p ν and weakNorm (TS) p μ ≤ C · weakNorm S p ν
CONSTANT_SCOPE: C depends on p, M and K only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-weak-norm
ROUTES: -
ROUTE_FOR: -
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L1004-L1005 | weakNorm, and the bound ν{S > u} ≤ (weakNorm S p ν / u)^p of the level sets
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/AveragingOperator.lean:FourierHaarMultipliers.exists_averaging_bounds
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source passes from the strong to the weak type by the equivalent norm ‖f‖_{(p,∞)} (tex:1004-1005). Here the strong bound is Hölder for each row, and the weak bound is a direct estimate: for a level t one takes s a small multiple of t (depending on M) and H = ∑_{i≥0} 2^{i+1} s · 1_{S > 2^i s}; then S ≤ s + H, the average of S is at most t/2 plus the average of H, and the L^1 bound is applied to H. This uses p > 1. In Lean the spaces are types in the lowest universe.

NODE: s-step-symbols
KIND: step
TITLE: Step symbols ξ ↦ a(⌊ξ⌋) on ℝ^d: integer translations, the unit cube projection, the 2^d orthant projections (StepSymbols)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L908-L911
CONTRACT_ID: phase5.s_step_symbols
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p), in (c) 1 < p < ∞; a : ℤ^d → ℂ; ⌊ξ⌋ = (⌊ξ_i⌋)_i (floorVec); stepSymbol a ξ = a(⌊ξ⌋); σ ∈ {true,false}^d; 1_σ(𝐣) = 1 if for every i (j_i ≥ 0 ⟺ σ_i = true), and 0 otherwise (signIndicator); M_v f(x) = e^{2πi v·x} f(x) (modulate)
SOURCE_QUANTIFIERS: universal in a, σ, 𝐥, T; in (c) ∀ d, p, a finitely supported, σ ∃ operators
SOURCE_CONCLUSION: (a) stepSymbol a is measurable, and ∑_σ 1_σ(𝐣) = 1 for every 𝐣; (b) if T has symbol stepSymbol a and 𝐥 ∈ ℤ^d then M_𝐥 T M_{-𝐥} has symbol stepSymbol (𝐣 ↦ a(𝐣-𝐥)); (c) there are bounded operators on L^p(ℝ^d) with the symbols 1_{[0,1)^d}, stepSymbol a for every a of finite support, and stepSymbol 1_σ for every σ; (d) if 𝒩 is a functional on [0,∞]-valued functions with 𝒩(F) ≤ 𝒩(G) whenever F is a.e. measurable and F ≤ G a.e., R_k and P are bounded operators on L^p(ℝ^d), v ∈ ℝ^d, and 𝒩(sup_k ‖R_k f‖) ≤ A ‖f‖_p for all f, then 𝒩(sup_k ‖M_v R_k M_{-v} P f‖) ≤ A ‖P‖ ‖f‖_p for all f
CONSTANT_SCOPE: no constants in (a), (b), (d); the norms of the operators in (c) are not estimated (for the cube and orthant projections they depend on d and p only, since the operators do)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-symbol-calculus, s-symbol-operations, s-orthant-projection, s-torus-cube
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the operators are described by their symbols
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (c): sums and multiples of symbols and change of the symbol on a null set; (d): plane waves have modulus one
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S5@L743-L802 | item (a) there: M_v T M_{-v} translates the symbol by v
EDGE: s-orthant-projection | Fourier_Haar_Multiplers.tex#S5@L908-L911 | (c): 1_{[0,1)^d} is a.e. a signed sum of 2^d translates of the orthant symbol, and 1_σ is its reflection
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the unit cube
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/StepSymbols.lean:FourierHaarMultipliers.exists_signProjection
LEAN_NOTE: with floorVec, stepSymbol, signIndicator, measurable_stepSymbol, sum_signIndicator, HasSymbol.modulate_stepSymbol, exists_unitCubeProjection, exists_hasSymbol_stepSymbol, iSup_modulate_comp_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source separates positive and negative frequencies on 𝕋 by the Riesz projections, cited as bounded on L^p(𝕋) (tex:908-911); here only the orthant projection on ℝ^d of Phase 4 is used, and all splitting is done on ℝ^d. The symbol 1_σ of the half-open orthants agrees with the reflected open orthant off a null set.

NODE: s-line-operator
KIND: step
TITLE: Line operators ∑_𝐧 b((𝐧+𝟏)^+) 𝒯_𝐧 for bounded b on ℕ^d: step symbol b(c(𝐣)) and a uniform bound, from Theorem T1 (StepSymbols, TorusSeries)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
CONTRACT_ID: phase5.s_line_operator
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; T : LpFamily d p such that T_𝐧 has symbol 1_{D_𝐧} for every 𝐧 ∈ ℤ^d; in (a) γ : ℤ^d → ℂ with ‖γ(𝐧)‖ ≤ 1 and m : ℝ^d → ℂ measurable, bounded, with m = γ(𝐧) at almost every point of D_𝐧 for every 𝐧; in (b) b : ℕ^d → ℂ with ‖b(𝐧)‖ ≤ 1; c is the cell index (s-cell-index), (𝐧+𝟏)^+ = (max(n_i+1, 0))_i
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T: (a) ∀ γ, m ∃ R; (b) ∀ b ∃ R
SOURCE_CONCLUSION: (a) there is a bounded operator R on L^p(ℝ^d) with symbol m such that for every f the family (γ(𝐧) T_𝐧 f)_𝐧 is unconditionally summable with sum R f, and ‖R f‖_p ≤ C ‖f‖_p; (b) the same for γ(𝐧) = b((𝐧+𝟏)^+) and m = stepSymbol (𝐣 ↦ b(c(𝐣)))
CONSTANT_SCOPE: C depends on d and p only; not on T, γ, m or b
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: t-t1, s-block-multiplier-symbol, s-haar-lp-bounds, s-haar-block-ops, s-symbol-operations, s-symbol-calculus, s-step-symbols, s-cell-index, d-dyadic-rectangle, d-has-symbol, d-lp-family, d-maximal-sum, d-haar-block
ROUTES: -
ROUTE_FOR: -
EDGE: t-t1 | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the strong bound for a one-row array γ, from the Haar side to the 𝒯 side, and the summability of (γ(𝐧) T_𝐧 f)_𝐧
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S5@L734-L741 | operators with the symbols 1_{D_𝐧} are the block multipliers for which T1 is stated
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (iii): bounded Haar multipliers are bounded on L^p, the hypothesis of T1 for a one-row array
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S5@L743-L802 | haarBlock 𝐧 f = haarL p 𝐧 f, to read that bound as one for ℋ*
EDGE: s-symbol-operations | Fourier_Haar_Multiplers.tex#S5@L743-L802 | item (b) there: the symbol of an unconditionally convergent series of operators
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the symbol of γ(𝐧) T_𝐧
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (b): stepSymbol and its measurability
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L723-L727 | (b): on D_𝐧, off the points with an integer coordinate, c(⌊ξ⌋) = (𝐧+𝟏)^+
EDGE: d-dyadic-rectangle | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the D_𝐧 are disjoint and cover almost every ξ, so ∑_𝐧 γ(𝐧) 1_{D_𝐧} = m a.e. and partial sums are bounded by 1
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L802 | hypotheses and conclusion are stated with HasSymbol
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S5@L743-L802 | T is a family of operators on L^p
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | for a one-row array the maximal sum is the modulus of the sum
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the blocks on the Haar side of T1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/StepSymbols.lean:FourierHaarMultipliers.exists_hasSymbol_of_blocks
LEAN_NOTE: with exists_lineOp, ae_forall_ne_intCast; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: this is how Theorem T1 enters the bounds of single operators on 𝕋^d; the paper repeats the proof of Section 4 with periodic kernels instead. In Lean the symbol form maximalSum_sharpBlock_equiv of T1, from which the frozen theorem is read off, is applied directly.

NODE: s-torus-multiplier
KIND: step
TITLE: Finitely supported multipliers on 𝕋^d, the algebra of 𝒯_𝐧, trigonometric polynomials (TorusFourier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L728
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L728
CONTRACT_ID: phase5.s_torus_multiplier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p), in (d) also p < ∞; s a finite subset of ℤ^d; a, c : ℤ^d → ℂ; f, g ∈ L^p(𝕋^d); e_𝐣 ∈ L^p(𝕋^d) the class of e^{2πi 𝐣·𝐱} (torusChar); ν the block index of s-cell-index, taken coordinatewise
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) f ↦ ∑_{𝐣∈s} a(𝐣) f^(𝐣) e_𝐣 is a bounded linear operator torusMultiplier p s a of L^p(𝕋^d), it agrees a.e. with the corresponding sum of characters, and the 𝐣-th Fourier coefficient of its value is a(𝐣) f^(𝐣) for 𝐣 ∈ s and 0 otherwise; the coefficient of ∑_{𝐢∈s} c(𝐢) e_𝐢 at 𝐣 is c(𝐣) for 𝐣 ∈ s and 0 otherwise; (b) 𝒯_𝐧 = torusMultiplier p Δ_𝐧 1; 𝒯_𝐧 (∑_{𝐣∈s} c(𝐣) e_𝐣) is the sum over the 𝐣 ∈ s with ν(𝐣) = 𝐧, and for every b : ℕ^d → ℂ the family (b(𝐧) 𝒯_𝐧 (∑_{𝐣∈s} c(𝐣) e_𝐣))_𝐧 has the sum ∑_{𝐣∈s} b(ν(𝐣)) c(𝐣) e_𝐣; (c) 𝒯_𝐦 𝒯_𝐧 f = 𝒯_𝐧 f if 𝐦 = 𝐧 and 0 otherwise, and ∫ (𝒯_𝐧 f) g¯ = ∫ f (𝒯_𝐧 g)¯ for all f, g ∈ L^p(𝕋^d), ¯ the complex conjugate; (d) the trigonometric polynomials ∑_{𝐣∈s} c(𝐣) e_𝐣 are dense in L^p(𝕋^d)
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-block, d-torus-lp, d-torus-measure, d-frequency-block, s-cell-index
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L726-L728 | 𝒯_𝐧 is the object of (b), (c)
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L726-L728 | the operators act on L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L726-L728 | Fourier coefficients and the pairing are integrals over 𝕋^d
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S5@L726-L728 | the multiplier of 𝒯_𝐧 is the indicator of Δ_𝐧
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L723-L728 | 𝐣 ∈ Δ_𝐧 ⟺ ν(𝐣) = 𝐧, so the Δ_𝐧 are disjoint and each 𝐣 is in one of them
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusFourier.lean:FourierHaarMultipliers.torusMultiplier
LEAN_NOTE: with torusChar, coeFn_torusChar, torusMultiplier_apply, coeFn_torusMultiplier, mFourierCoeff_sum_torusChar, mFourierCoeff_torusMultiplier, torusBlock_eq_torusMultiplier, torusBlock_torusBlock, integral_torusBlock_mul_conj, dense_trigPolynomial, torusBlockCLM, torusBlockCLM_apply, torusBlock_trig, hasSum_torusBlock_trig, coeFn_sum_smul_torusChar; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: In (c) both integrals are finite for every p ≥ 1, because 𝒯_𝐧 f and 𝒯_𝐧 g are trigonometric polynomials; this is why ruling R32 can ask self-adjointness for all f, g ∈ L^p.

NODE: s-transfer-to-torus
KIND: step
TITLE: Transference of maximal multiplier bounds from ℝ^d to 𝕋^d on trigonometric polynomials (TransferenceToTorus)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L875-L880
CONTRACT_ID: phase5.s_transfer_to_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 ≤ p < ∞; a_k : ℤ^d → ℂ and R_k bounded operators on L^p(ℝ^d) with symbol stepSymbol a_k, k ∈ ℕ; A ∈ [0,∞]; 𝒩 is the strong norm eLpNorm (·) p or the weak norm weakNorm (·) p, for Lebesgue measure on ℝ^d and for torusMeasure on 𝕋^d
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ (a_k), (R_k) ∀ A, for each of the two choices of 𝒩: (hypothesis for all f ∈ L^p(ℝ^d)) ⇒ conclusion for all finite s ⊂ ℤ^d and c : ℤ^d → ℂ
SOURCE_CONCLUSION: if 𝒩(sup_k ‖R_k f‖) ≤ A ‖f‖_p for all f ∈ L^p(ℝ^d) then 𝒩(sup_k ‖∑_{𝐣∈s} a_k(𝐣) c(𝐣) e^{2πi 𝐣·𝐱}‖) ≤ C · A · ‖∑_{𝐣∈s} c(𝐣) e^{2πi 𝐣·𝐱}‖_{L^p(𝕋^d)}
CONSTANT_SCOPE: C depends on d and p only; one constant for the strong and the weak statement; not on a_k, R_k, A, s, c
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-has-symbol, s-step-symbols, s-symbol-calculus, s-schwartz-tiles, s-torus-cube, s-weak-norm, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L802 | R_k acts on functions with integrable Fourier transform through its symbol (third clause of HasSymbol)
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the symbol a_k(⌊ξ⌋) is constant on the cubes 𝐣 + [0,1)^d
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L743-L802 | linearity of invFourier on integrable functions and the algebra of plane waves
EDGE: s-schwartz-tiles | Fourier_Haar_Multiplers.tex#S5@L743-L802 | η with Fourier transform in (-1/2,1/2)^d and ‖η‖ ≥ c on Q, and the bound of ∑_𝐥 ‖η(x+𝐥)‖
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L743-L802 | norms on 𝕋^d as norms on Q, tiling of ℝ^d, periodicity of the polynomial
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L743-L802 | weak norm: monotonicity in the function and in the measure, homogeneity, invariance under π
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L743-L802 | the norms on 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransferenceToTorus.lean:FourierHaarMultipliers.exists_torus_le_line
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: with s-torus-le-line-cell and s-torus-maximal-from-line this takes the place of the periodic version of the proof of the forward inequality (tex:747-802, 875-880). Proof: for g = ∑ c(𝐣) e^{2πi 𝐣·x} put f(x) = g(x) e^{2πi x·(1/2,…,1/2)} η(x); the Fourier transform of the 𝐣-th term is supported in 𝐣 + (0,1)^d, so R_k f is exactly the same expression with a_k(𝐣) c(𝐣) in place of c(𝐣); then compare norms on Q and on ℝ^d.

NODE: s-band-split
KIND: step
TITLE: The splitting u(x,y) of a Schwartz function along 𝕋^d × ℝ^d: periodicity, Fourier coefficients, L^p bound (BandDecomposition)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L1006
CONTRACT_ID: phase5.s_band_split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; f : ℝ^d → ℂ a Schwartz function; Q = [0,1)^d; G(θ,x) = ∑_{𝐥∈ℤ^d} f(x+𝐥) e^{-2πi (x+𝐥)·θ} (zakSum f θ x) and u(x,y) = ∫_Q G(θ,x) e^{2πi y·θ} dθ (bandSplit f y x); f^(ξ) = invFourier f (-ξ); in (c) 1 < p < ∞
SOURCE_QUANTIFIERS: (a), (b): ∀ f, x, y, 𝐥, 𝐣; (c): ∀ d, p ∃ C ∈ ℝ≥0 ∀ f
SOURCE_CONCLUSION: (a) u(x+𝐥,y) = u(x,y) for 𝐥 ∈ ℤ^d, and (x,y) ↦ u(x,y) is continuous; (b) for every y the 𝐣-th Fourier coefficient of the function u(·,y) on 𝕋^d is ∫_Q f^(𝐣+θ) e^{2πi y·θ} dθ; (c) ∫_{ℝ^d} ∫_Q ‖u(x,y)‖^p dx dy ≤ (C ‖f‖_p)^p
CONSTANT_SCOPE: C depends on d and p only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-cube, s-schwartz-tiles, s-step-symbols, s-symbol-calculus, d-has-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (b): Fourier coefficients as integrals over Q and the tiling of ℝ^d; (c): the tiling
EDGE: s-schwartz-tiles | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (a) boundedness of the sums over x + ℤ^d; (c): the function ψ with Fourier transform 1 on the unit cube and the bound of ∑_𝐥 ‖ψ(y-𝐥)‖
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (c): the projection of L^p(ℝ^d) to frequencies in the unit cube is bounded; u(x,·) is its value at h_x(y) = ∑_𝐥 f(x+𝐥) ψ(y-x-𝐥)
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L743-L802 | Fourier inversion for Schwartz functions, continuity of inverse Fourier integrals, algebra of plane waves
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L802 | (c): the projection acts on h_x through its symbol; planeWave and invFourier
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/BandDecomposition.lean:FourierHaarMultipliers.exists_lintegral_bandSplit_le
LEAN_NOTE: with zakSum, bandSplit, bandSplit_add_intCast, continuous_bandSplit, mFourierCoeff_bandSplit; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: part of the direct comparison with ℝ^d that replaces the reverse inequality of the paper (tex:979-1006). For each y the function u(·,y) lives on 𝕋^d, where the hypothesis can be used, and for each x the function u(x,·) has frequencies in the unit cube. In Lean the frozen variable y is written first.

NODE: s-transfer-to-line
KIND: step
TITLE: Transference of maximal multiplier bounds from 𝕋^d to ℝ^d for finitely supported multipliers (TransferenceToLine)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L802
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L1006
CONTRACT_ID: phase5.s_transfer_to_line
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; s ⊂ ℤ^d finite; a_k : ℤ^d → ℂ with a_k(𝐣) = 0 for 𝐣 ∉ s, k ∈ ℕ; W_k bounded operators on L^p(ℝ^d) with symbol stepSymbol a_k; A ∈ [0,∞]; 𝒩 is the strong norm eLpNorm (·) p or the weak norm weakNorm (·) p, for torusMeasure and for Lebesgue measure
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ s, (a_k), (W_k) ∀ A, for each of the two choices of 𝒩: (hypothesis for all g ∈ L^p(𝕋^d)) ⇒ (conclusion for all f ∈ L^p(ℝ^d))
SOURCE_CONCLUSION: if 𝒩(sup_k ‖torusMultiplier p s a_k g‖) ≤ A ‖g‖_p for all g ∈ L^p(𝕋^d), torusMultiplier p s a_k g = ∑_{𝐣∈s} a_k(𝐣) g^(𝐣) e^{2πi 𝐣·𝐱}, then 𝒩(sup_k ‖W_k f‖) ≤ C · A · ‖f‖_p for all f ∈ L^p(ℝ^d)
CONSTANT_SCOPE: C depends on d and p only; one constant for the strong and the weak statement; not on s, a_k, W_k or A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-band-split, s-averaging, s-schwartz-tiles, s-torus-cube, s-torus-multiplier, s-step-symbols, s-weak-norm, s-symbol-calculus, d-has-symbol, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: s-band-split | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the splitting u(x,y) of a Schwartz function f, its Fourier coefficients and its L^p bound
EDGE: s-averaging | Fourier_Haar_Multiplers.tex#S5@L1003-L1005 | applied to sup_k ‖W_k f(x)‖ ≤ ∫ ‖ψ(z)‖ S(x mod 1, x-z) dz, S(x,y) = sup_k ‖V_k(x,y)‖
EDGE: s-schwartz-tiles | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | ψ with Fourier transform 1 on the unit cube reproduces V_k(x,·); the sums ∑_𝐥 ‖ψ(x+𝐥)‖ are bounded, which gives the L^1 hypothesis of the averaging step
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | passage between 𝕋^d and Q, tiling of ℝ^d
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the torus operators, and their values on u(·,y)
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the symbol of W_k is the constant a_k(𝐣) on 𝐣 + [0,1)^d, so W_k f(x) = V_k(x,x)
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | level sets on the product space, invariance, monotonicity; density of Schwartz functions and closure of maximal bounds
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | Fourier inversion for Schwartz functions and the algebra of plane waves
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | W_k acts on Schwartz functions through its symbol
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | for fixed y the bounded function u(·,y) is an element of L^p(𝕋^d) because the measure is finite, and its Fourier coefficients are integrals over 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TransferenceToLine.lean:FourierHaarMultipliers.exists_line_le_torus
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: with s-line-le-torus-cell and s-line-maximal-from-torus this replaces the reverse inequality of the paper: (needT), (bda), (bdb) and the bootstrap (tex:979-1006). Proof for a Schwartz function f: V_k(x,y) = ∑_{𝐣∈s} a_k(𝐣) e^{2πi 𝐣·x} ∫_Q f^(𝐣+θ) e^{2πi y·θ} dθ is the torus operator applied to u(·,y); W_k f(x) = V_k(x,x) = ∫ ψ(z) V_k(x,x-z) dz; then s-averaging, the hypothesis for each y and the bound of u. The finite support is essential here and is removed in s-line-maximal-from-torus.

NODE: s-torus-le-line-cell
KIND: step
TITLE: From ℝ^d to 𝕋^d with the block indices: bounds for symbols b_k(c(𝐣)) give bounds for multipliers b_k(ν(𝐣)) (TorusSeries)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L875-L880
CONTRACT_ID: phase5.s_torus_le_line_cell
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; b_k : ℕ^d → ℂ and R_k bounded operators on L^p(ℝ^d) with symbol stepSymbol (𝐣 ↦ b_k(c(𝐣))), k ∈ ℕ; A ∈ [0,∞]; ν, c the indices of s-cell-index; 𝒩 the strong or the weak norm, as in s-transfer-to-torus
SOURCE_QUANTIFIERS: for each of the two choices of 𝒩: ∀ d, p ∃ C ∈ ℝ≥0 ∀ (b_k), (R_k) ∀ A: (hypothesis for all f ∈ L^p(ℝ^d)) ⇒ conclusion for all finite s ⊂ ℤ^d, c' : ℤ^d → ℂ
SOURCE_CONCLUSION: if 𝒩(sup_k ‖R_k f‖) ≤ A ‖f‖_p for all f ∈ L^p(ℝ^d) then 𝒩(sup_k ‖∑_{𝐣∈s} b_k(ν(𝐣)) c'(𝐣) e^{2πi 𝐣·𝐱}‖) ≤ C · A · ‖∑_{𝐣∈s} c'(𝐣) e^{2πi 𝐣·𝐱}‖_{L^p(𝕋^d)}
CONSTANT_SCOPE: C depends on d, p and on the choice of 𝒩 only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-transfer-to-torus, s-step-symbols, s-cell-index, s-symbol-calculus, s-weak-norm, d-has-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: s-transfer-to-torus | Fourier_Haar_Multiplers.tex#S5@L875-L880 | applied, for each of the 2^d sign patterns σ, to the operators M_{-τ_σ} R_k M_{τ_σ} P_σ
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L875-L880 | integer modulations translate step symbols, the orthant projections P_σ exist, ∑_σ 1_σ = 1, and maximal bounds survive modulation and composition with P_σ
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L875-L880 | b(ν(𝐣)) 1_σ(𝐣) = b(c(𝐣+τ_σ)) 1_σ(𝐣) with τ_i = 0 where σ_i = + and τ_i = -1 where σ_i = -
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the symbol of a composition is the product of the symbols
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L875-L880 | monotonicity and the sum over the 2^d sign patterns, for the weak norm
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the operators are given by their symbols
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusSeries.lean:FourierHaarMultipliers.exists_torus_le_line_cell
LEAN_NOTE: with NormPair, normPair_strong, normPair_weak, signShift, hasSymbol_cell_to_freq, freqVec, cellVec; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the correction for the discrepancy between ν and c on negative frequencies; no counterpart in the source, whose blocks (pblocks) are treated directly on 𝕋^d. In Lean the two norms are handled at once by the structure NormPair, which lists the properties of the pair of norms that are used (normPair_strong, normPair_weak).

NODE: s-line-le-torus-cell
KIND: step
TITLE: From 𝕋^d to ℝ^d with the block indices: bounds for multipliers b_k(ν(𝐣)) of finite support give bounds for symbols b_k(c(𝐣)) (TorusMaximal)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L1006
CONTRACT_ID: phase5.s_line_le_torus_cell
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; s ⊂ ℤ^d finite; ν, c the indices of s-cell-index; b_k : ℕ^d → ℂ with b_k(ν(𝐣)) = 0 for 𝐣 ∉ s, k ∈ ℕ; R_k bounded operators on L^p(ℝ^d) with symbol stepSymbol (𝐣 ↦ b_k(c(𝐣))); A ∈ [0,∞]; 𝒩 the strong or the weak norm, as in s-transfer-to-line
SOURCE_QUANTIFIERS: for each of the two choices of 𝒩: ∀ d, p ∃ C ∈ ℝ≥0 ∀ s, (b_k), (R_k) ∀ A: (hypothesis for all g ∈ L^p(𝕋^d)) ⇒ (conclusion for all f ∈ L^p(ℝ^d))
SOURCE_CONCLUSION: if 𝒩(sup_k ‖∑_{𝐣∈s} b_k(ν(𝐣)) g^(𝐣) e^{2πi 𝐣·𝐱}‖) ≤ A ‖g‖_p for all g ∈ L^p(𝕋^d) then 𝒩(sup_k ‖R_k f‖) ≤ C · A · ‖f‖_p for all f ∈ L^p(ℝ^d)
CONSTANT_SCOPE: C depends on d, p and on the choice of 𝒩 only; not on s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-transfer-to-line, s-step-symbols, s-cell-index, s-symbol-calculus, s-torus-multiplier, s-weak-norm, d-has-symbol
ROUTES: -
ROUTE_FOR: -
EDGE: s-transfer-to-line | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | applied once, to the operators W_k with symbol stepSymbol (𝐣 ↦ b_k(ν(𝐣)))
EDGE: s-step-symbols | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the operators W_k exist because b_k∘ν has finite support; the orthant projections P_σ; integer modulations; maximal bounds survive modulation and composition with P_σ
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | b(c(𝐣)) 1_σ(𝐣) = b(ν(𝐣-τ_σ)) 1_σ(𝐣) with τ_i = 0 where σ_i = + and τ_i = -1 where σ_i = -
EDGE: s-symbol-calculus | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | R_k = ∑_σ M_{τ_σ} W_k M_{-τ_σ} P_σ by uniqueness of the operator with a given symbol
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the torus operators in the hypothesis are torusMultiplier p s (b_k∘ν)
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | monotonicity and the sum over the 2^d sign patterns, for the weak norm
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the operators are given by their symbols
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusMaximal.lean:FourierHaarMultipliers.exists_line_le_torus_cell
LEAN_NOTE: with NormPairL, normPairL_strong, normPairL_weak, hasSymbol_freq_to_cell, eq_sum_of_hasSymbol_signIndicator; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the converse of s-torus-le-line-cell; no projection on 𝕋^d is used, the orthants are cut on ℝ^d only. In Lean it is stated for the structure NormPairL, which adds the conclusion of s-transfer-to-line to NormPair.

NODE: s-torus-series
KIND: step
TITLE: Unconditional convergence on 𝕋^d: ∑_𝐧 𝒯_𝐧 f = f in L^p(𝕋^d), and ∑_𝐧 λ(𝐧) 𝒯_𝐧 f converges with a bound uniform in ‖λ‖ ≤ 1 (TorusSeries)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L731-L732
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L731-L732
CONTRACT_ID: phase5.s_torus_series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; f ∈ L^p(𝕋^d); λ : ℕ^d → ℂ with ‖λ(𝐧)‖ ≤ 1 for every 𝐧
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ f: (a); ∀ λ: (b)
SOURCE_CONCLUSION: (a) the family (𝒯_𝐧 f)_{𝐧∈ℕ^d} is unconditionally summable in L^p(𝕋^d) with sum f; (b) the family (λ(𝐧) 𝒯_𝐧 f)_𝐧 is unconditionally summable and ‖∑_𝐧 λ(𝐧) 𝒯_𝐧 f‖_p ≤ C ‖f‖_p; for fixed λ the sum is a bounded linear operator of f
CONSTANT_SCOPE: C depends on d and p only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: c-block-multiplier-resolution, s-block-multiplier-symbol, s-line-operator, s-torus-le-line-cell, s-torus-multiplier, d-torus-block
ROUTES: -
ROUTE_FOR: -
EDGE: c-block-multiplier-resolution | Fourier_Haar_Multiplers.tex#S5@L731-L732 | on ℝ^d a family T of block multipliers exists
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S5@L731-L732 | T_𝐧 has the symbol 1_{D_𝐧}
EDGE: s-line-operator | Fourier_Haar_Multiplers.tex#S5@L731-L732 | the line operator with symbol λ(c(𝐣)), bounded uniformly in λ
EDGE: s-torus-le-line-cell | Fourier_Haar_Multiplers.tex#S5@L731-L732 | transfers this bound (one operator, strong norm) to ∑ λ(ν(𝐣)) c'(𝐣) e_𝐣 for every trigonometric polynomial ∑ c'(𝐣) e_𝐣
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L731-L732 | ∑_𝐧 λ(𝐧) 𝒯_𝐧 on a trigonometric polynomial is that finite sum; density of trigonometric polynomials; 𝒯_𝐧 is a bounded operator
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L731-L732 | the operators 𝒯_𝐧
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusSeries.lean:FourierHaarMultipliers.exists_summable_torusBlock
LEAN_NOTE: with exists_sharpBlockFamily, exists_norm_trig_le, exists_norm_finset_sum_torusBlock_le, summable_of_dense_of_finset_bound, exists_torusSeriesCLM; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:731-732 asserts for L^2(𝕋^d) that the 𝒯_𝐧 are a complete family; for p ≠ 2 the unconditional convergence, which T3 needs to give a meaning to 𝒯*_Λ f, is not mentioned. The proof bounds the finite sums over 𝐧 ∈ E uniformly in E and λ and uses density; there is no periodic Littlewood-Paley inequality.

NODE: s-torus-maximal-from-line
KIND: step
TITLE: Maximal bounds for ∑ λ_k((𝐧+𝟏)^+) 𝒯_𝐧 on ℝ^d give maximal bounds for ∑ λ_k(𝐧) 𝒯_𝐧 on 𝕋^d (TorusMaximal)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L875-L880
CONTRACT_ID: phase5.s_torus_maximal_from_line
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; T : LpFamily d p such that T_𝐧 has symbol 1_{D_𝐧} for every 𝐧 ∈ ℤ^d; Λ : ℕ → ℕ^d → ℂ with ‖Λ(k,𝐧)‖ ≤ 1; Λ'(k,𝐧) = Λ(k,(𝐧+𝟏)^+) for 𝐧 ∈ ℤ^d (lineArray); A ∈ [0,∞]; 𝒩 the strong norm eLpNorm (·) p or the weak norm weakNorm (·) p on ℝ^d and on 𝕋^d
SOURCE_QUANTIFIERS: for each of the two choices of 𝒩: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T, Λ, A: (hypothesis for all f ∈ L^p(ℝ^d)) ⇒ (conclusion for all f ∈ L^p(𝕋^d))
SOURCE_CONCLUSION: if 𝒩(maximalSum Λ' (T_· f)) ≤ A ‖f‖_p for all f ∈ L^p(ℝ^d) then 𝒩(torusMaximalSum Λ (𝒯_· f)) ≤ C · A · ‖f‖_p for all f ∈ L^p(𝕋^d)
CONSTANT_SCOPE: C depends on d, p and on the choice of 𝒩 only; not on T, Λ or A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-line-operator, s-torus-le-line-cell, s-torus-series, s-torus-multiplier, s-weak-norm, d-has-symbol, d-lp-family, d-maximal-sum, d-torus-maximal-sum, d-torus-block
ROUTES: -
ROUTE_FOR: -
EDGE: s-line-operator | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the k-th sum on ℝ^d is an operator R_k with symbol λ_k(c(𝐣))
EDGE: s-torus-le-line-cell | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the bound on trigonometric polynomials
EDGE: s-torus-series | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the k-th sum on 𝕋^d is a bounded operator of f
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L875-L880 | that sum on a trigonometric polynomial, and density of trigonometric polynomials
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L875-L880 | (g): the maximal bound passes from a dense set to L^p(𝕋^d)
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L875-L880 | the hypothesis on T
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S5@L875-L880 | T is a family of operators on L^p(ℝ^d)
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the maximal operator on ℝ^d
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the maximal operator on 𝕋^d
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the operators 𝒯_𝐧 on 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusMaximal.lean:FourierHaarMultipliers.exists_torusMaximalSum_block_le
LEAN_NOTE: with lineArray; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: half of what (fwdper) gives in the paper (tex:875-880); the other ingredients of the forward inequality are s-torus-haar-norms, T1 and the shift of the array by 𝟏 on ℝ^d (s-dilation-shift), combined in t-t3. There is no additive constant.

NODE: s-line-maximal-from-torus
KIND: step
TITLE: Maximal bounds for ∑ λ_k(𝐧) 𝒯_𝐧 on 𝕋^d give maximal bounds for ∑ λ_k((𝐧+𝟏)^+) 𝒯_𝐧 on ℝ^d (TorusMaximal)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L1006
CONTRACT_ID: phase5.s_line_maximal_from_torus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; T : LpFamily d p such that T_𝐧 has symbol 1_{D_𝐧} for every 𝐧 ∈ ℤ^d; Λ : ℕ → ℕ^d → ℂ with ‖Λ(k,𝐧)‖ ≤ 1; Λ'(k,𝐧) = Λ(k,(𝐧+𝟏)^+); A ∈ [0,∞]; 𝒩 the strong or the weak norm, as in s-torus-maximal-from-line
SOURCE_QUANTIFIERS: for each of the two choices of 𝒩: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T, Λ, A: (hypothesis for all f ∈ L^p(𝕋^d)) ⇒ (conclusion for all f ∈ L^p(ℝ^d))
SOURCE_CONCLUSION: if 𝒩(torusMaximalSum Λ (𝒯_· f)) ≤ A ‖f‖_p for all f ∈ L^p(𝕋^d) then 𝒩(maximalSum Λ' (T_· f)) ≤ C · A · ‖f‖_p for all f ∈ L^p(ℝ^d)
CONSTANT_SCOPE: C depends on d, p and on the choice of 𝒩 only; not on T, Λ or A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-line-le-torus-cell, s-line-operator, s-torus-series, s-torus-multiplier, s-cell-index, s-weak-norm, d-has-symbol, d-lp-family, d-maximal-sum, d-torus-maximal-sum, d-torus-block, d-frequency-block
ROUTES: -
ROUTE_FOR: -
EDGE: s-line-le-torus-cell | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | applied to the truncated arrays Λ_N = Λ 1_{𝐧 ∈ E_N}, E_N = {0,…,N}^d
EDGE: s-line-operator | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the sums on ℝ^d for Λ and for Λ_N are operators with symbols λ_k(c(𝐣)), and the series converges
EDGE: s-torus-series | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | g ↦ ∑_{𝐧∈E_N} 𝒯_𝐧 g is bounded on L^p(𝕋^d) uniformly in N
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | 𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧, so 𝒯*_{Λ_N} g = 𝒯*_Λ(∑_{𝐧∈E_N} 𝒯_𝐧 g); the truncated sums are finitely supported multipliers
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the Δ_𝐧, 𝐧 ∈ E_N, are disjoint and their union is the finite set of 𝐣 with ν(𝐣) ∈ E_N
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L819-L821 | (f): passage to the limit N → ∞ in the maximal bound on ℝ^d
EDGE: d-has-symbol | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the hypothesis on T
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | T is a family of operators on L^p(ℝ^d)
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the maximal operator on ℝ^d
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the maximal operator on 𝕋^d
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the operators 𝒯_𝐧 on 𝕋^d
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | the finite set of frequencies of the truncated multipliers is a union of product blocks
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusMaximal.lean:FourierHaarMultipliers.exists_maximalSum_sharp_le
LEAN_NOTE: with lineArray, tendsto_tsum_indicator; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: with the shift of the array by -𝟏 on ℝ^d (s-dilation-shift), T1 and s-torus-haar-norms this replaces (needT), (bda), (bdb) and the bootstrap (tex:979-1006). The arrays are cut off because s-line-le-torus-cell needs finite support; the other direction, s-torus-maximal-from-line, does not cut them off. The uniform bound for cut-off arrays, which the reduction "by Fatou's lemma" of tex:819-821 needs and does not mention (source-findings 5), is proved here from s-torus-series. Finiteness of the norms (tex:819-821) is not needed, A = ∞ is allowed.

NODE: s-unit-haar-ops
KIND: step
TITLE: The operators U_𝐧 on ℝ^d with factors H_0 (n_j = 0) and ΔH_{n_j} (n_j ≥ 1): kernels, U_𝐧 = ∑_{𝐚^+ = 𝐧} ΔH_𝐚, resolution of the identity (TorusHaarKernel)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
CONTRACT_ID: phase5.s_unit_haar_ops
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ in (b); u_0(x,y) = 1_{I_0(x)}(y) and u_n = haarKernel n for n ≥ 1 (torusLineKernel); U_𝐧 = the operator haarPlusL p 𝐧 on L^p(ℝ^d) with the product kernel ∏_j u_{n_j}(x_j,y_j), 𝐧 ∈ ℕ^d; ΔH_𝐚 = haarL p 𝐚, 𝐚 ∈ ℤ^d; 𝐚^+ = (max(a_j,0))_j; f ∈ L^p(ℝ^d); λ : ℕ^d → ℂ with ‖λ‖ ≤ 1
SOURCE_QUANTIFIERS: universal in n, x, y, 𝐧, 𝐦, 𝐚, f, λ
SOURCE_CONCLUSION: (a) u_n is of Schur class, symmetric, satisfies u_n(x+a,y+a) = u_n(x,y) for a ∈ ℤ, and u_n(x,y) = 0 if x ∈ [0,1) and y ∉ [0,1); also I_0(x) = [0,1) and I_m(x) ⊂ [0,1) for x ∈ [0,1), m ≥ 0; (b) U_𝐧 ΔH_𝐚 f = ΔH_𝐚 f if 𝐚^+ = 𝐧 and 0 otherwise; U_𝐦 U_𝐧 f = U_𝐧 f if 𝐦 = 𝐧 and 0 otherwise; the family (λ(𝐧) U_𝐧 f)_{𝐧∈ℕ^d} is unconditionally summable with sum ∑_{𝐚∈ℤ^d} λ(𝐚^+) ΔH_𝐚 f; in particular ∑_𝐧 U_𝐧 f = f
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-haar-kernel-1d, s-tensor-operator, s-tensor-calculus, s-haar-block-ops, s-haar-lp-bounds, c-haar-resolution, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S5@L728-L730 | haarKernel n is of Schur class and symmetric, and its composition with haarKernel m is δ_{mn} haarKernel n
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S5@L730-L731 | U_𝐧 is the operator of a product of Schur kernels
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S5@L730-L731 | composition of product-kernel operators: U_𝐧 ΔH_𝐚 has the composed kernels
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S5@L730-L731 | ΔH_𝐚 as the product-kernel operator haarL p 𝐚
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S5@L731-L732 | (iii): (λ(𝐚^+) ΔH_𝐚 f)_𝐚 is unconditionally summable
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S5@L731-L732 | ∑_𝐚 ΔH_𝐚 f = f in L^p(ℝ^d)
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S5@L728-L730 | the kernels are built from the intervals I_n(x); nesting and integer translation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusHaarKernel.lean:FourierHaarMultipliers.haarPlusL
LEAN_NOTE: with torusLineKernel, unitKernel, posPart, isSchurKernel_torusLineKernel, torusLineKernel_comm, torusLineKernel_add_intCast, torusLineKernel_eq_zero_of_notMem, dyadicInterval_zero_of_mem, dyadicInterval_subset_Ico, kernelComp_torusLineKernel_haarKernel, haarPlusL_haarL, haarPlusL_haarPlusL, hasSum_smul_haarPlusL_of_norm_le, hasSum_haarPlusL; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the operator H_0 on ℝ, the sum of ΔH_a over a ≤ 0, takes the place of ΔH_0 f = ∫_𝕋 f. The source does not relate the Haar operators of 𝕋^d to those of ℝ^d. The kernel identity behind (b) is u_0 ∘ haarKernel a = haarKernel a for a ≤ 0 and 0 for a ≥ 1.

NODE: s-torus-haar-line
KIND: step
TITLE: ΔH_𝐧 on 𝕋^d is the restriction of U_𝐧 to the unit cube: ΔH_𝐧 f = U_𝐧(E f) on Q, ΔH_𝐧 J_𝐥 = J_𝐥 U_𝐧; orthogonality and convergence on L^p(𝕋^d) (TorusHaar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L732
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L732
CONTRACT_ID: phase5.s_torus_haar_line
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p with Fact(1 ≤ p), in (b)-(d) 1 < p < ∞; f ∈ L^p(𝕋^d); F ∈ L^p(ℝ^d); 𝐥 ∈ ℤ^d; J_𝐥 F(t) = F(t~+𝐥) (torusLift p 𝐥 F), t~ the representative of t in Q = [0,1)^d; E f = f∘π on Q and 0 off Q (torusExt f); λ : ℕ^d → ℂ with ‖λ‖ ≤ 1
SOURCE_QUANTIFIERS: universal in f, F, 𝐥, 𝐦, 𝐧, λ
SOURCE_CONCLUSION: (a) J_𝐥 : L^p(ℝ^d) → L^p(𝕋^d) is a bounded operator of norm at most 1, ‖E f‖_p = ‖f‖_p, J_0 E f = f, and for p < ∞: ∑_{𝐥∈ℤ^d} ‖J_𝐥 F‖_p^p = ‖F‖_p^p; (b) torusHaarBlock 𝐧 f =ᵐ torusTensorHaarDifference 𝐧 f (so ΔH_𝐧 f ∈ L^p(𝕋^d)) and torusHaarBlock 𝐧 f = J_0 U_𝐧 E f; (c) torusHaarBlock 𝐧 (J_𝐥 F) = J_𝐥 (U_𝐧 F); (d) ΔH_𝐦 ΔH_𝐧 f = ΔH_𝐧 f if 𝐦 = 𝐧 and 0 otherwise, the family (ΔH_𝐧 f)_{𝐧∈ℕ^d} is unconditionally summable in L^p(𝕋^d) with sum f, and (λ(𝐧) ΔH_𝐧 f)_𝐧 is unconditionally summable
CONSTANT_SCOPE: none (identities; the constants are 1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-haar-block, d-torus-tensor-haar-difference, d-torus-haar-difference, d-torus-haar-average, d-torus-lp, d-torus-measure, d-lp-space, d-haar-average, d-haar-difference, s-unit-haar-ops, s-torus-cube, s-tensor-operator, s-tensor-calculus, s-haar-kernel-1d
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the operators ΔH_𝐧 on L^p(𝕋^d)
EDGE: d-torus-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S5@L730-L731 | (b): the composition over the variables is compared with the iterated operators on the line
EDGE: d-torus-haar-difference | Fourier_Haar_Multiplers.tex#S5@L728-L730 | (b): the one-dimensional factors on [0,1), n = 0 and n ≥ 1
EDGE: d-torus-haar-average | Fourier_Haar_Multiplers.tex#S5@L728-L730 | (b): H_n on 𝕋 is H_n of ℝ at the representative
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L728-L732 | the space L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L728-L732 | norms on 𝕋^d; the integral for n = 0
EDGE: d-lp-space | Fourier_Haar_Multiplers.tex#S5@L728-L732 | F, E f and U_𝐧 F are in L^p(ℝ^d)
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S5@L728-L730 | H_n of ℝ, with the integral over I_n
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S5@L728-L730 | ΔH_n of ℝ for n ≥ 1
EDGE: s-unit-haar-ops | Fourier_Haar_Multiplers.tex#S5@L728-L732 | the operators U_𝐧: kernels, support, integer translation, orthogonality, convergence
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L728-L732 | measure preserving passage between 𝕋^d and Q, tiling of ℝ^d
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S5@L730-L731 | U_𝐧 agrees a.e. with the product-kernel integral, which depends only on the class of the function
EDGE: s-tensor-calculus | Fourier_Haar_Multiplers.tex#S5@L730-L731 | item (e) there: the operators applied one variable at a time give the product-kernel integral
EDGE: s-haar-kernel-1d | Fourier_Haar_Multiplers.tex#S5@L728-L730 | ΔH_n φ(x) = ∫ haarKernel n (x,s) φ(s) ds
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusHaar.lean:FourierHaarMultipliers.torusHaarBlock_eq
LEAN_NOTE: with torusLift, torusExt, coeFn_torusLift, coeFn_torusExt, eLpNorm_torusExt, torusLift_zero_torusExt, tsum_eLpNorm_torusLift_rpow, coeFn_torusHaarBlock, torusHaarBlock_ae_eq, torusHaarBlock_torusLift, torusHaarBlock_torusHaarBlock, hasSum_torusHaarBlock; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:731-732 asserts orthogonality and completeness of {ΔH_𝐧} on L^2(𝕋^d) without proof. (c) is the fact that the dyadic structure of ℝ^d of generations ≥ 0 is the union of translates of that of the unit cube.

NODE: s-torus-haar-norms
KIND: step
TITLE: The Haar maximal operators on 𝕋^d and on ℝ^d have the same norms: ‖ℋ*_Λ‖ on 𝕋^d = ‖ℋ*_{Λ~}‖ on ℝ^d, Λ~(𝐧) = Λ(𝐧^+), strong and weak (TorusHaar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L853-L872
CONTRACT_ID: phase5.s_torus_haar_norms
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; Λ : ℕ → ℕ^d → ℂ with ‖Λ(k,𝐧)‖ ≤ 1; Λ~(k,𝐧) = Λ(k,𝐧^+) for 𝐧 ∈ ℤ^d, 𝐧^+ = (max(n_j,0))_j (extendArray); A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, p, Λ, A: two equivalences
SOURCE_CONCLUSION: (eLpNorm (torusMaximalSum Λ (ΔH_· f)) p ≤ A ‖f‖_p for all f ∈ L^p(𝕋^d)) ⟺ (eLpNorm (maximalSum Λ~ (ΔH_· F)) p ≤ A ‖F‖_p for all F ∈ L^p(ℝ^d)); and the same equivalence with torusWeakLpNorm (·) p and weakLpNorm (·) p on the left sides of the inequalities
CONSTANT_SCOPE: the same A on both sides (no constant)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-haar-line, s-unit-haar-ops, s-haar-block-ops, s-torus-cube, d-torus-haar-block, d-haar-block, d-torus-maximal-sum, d-maximal-sum, d-torus-weak-lp-norm, d-weak-lp-norm
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L853-L872 | ℋ*_Λ(J_𝐥 F) is ℋ*_{Λ~} F restricted to 𝐥 + Q, by ΔH_𝐧 J_𝐥 = J_𝐥 U_𝐧; the isometry E; ∑_𝐥 ‖J_𝐥 F‖_p^p = ‖F‖_p^p
EDGE: s-unit-haar-ops | Fourier_Haar_Multiplers.tex#S5@L853-L872 | ∑_𝐧 λ(𝐧) U_𝐧 F = ∑_𝐚 λ(𝐚^+) ΔH_𝐚 F
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S5@L853-L872 | haarBlock 𝐚 F = haarL p 𝐚 F
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L853-L872 | norms and measures of level sets on ℝ^d as sums over the cubes 𝐥 + Q
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the blocks on 𝕋^d
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the blocks on ℝ^d
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | ℋ*_Λ on 𝕋^d
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | ℋ*_{Λ~} on ℝ^d
EDGE: d-torus-weak-lp-norm | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the weak norm on 𝕋^d
EDGE: d-weak-lp-norm | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the weak norm on ℝ^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusHaar.lean:FourierHaarMultipliers.torusHaar_le_iff
LEAN_NOTE: with extendArray, torusMaximalSum_torusLift, torusMaximalSum_ae_torusExt; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: takes the place of the self-similarity argument (loc) of tex:853-872, which compares 𝕋 with a dyadic subinterval; here the array on 𝕋^d is compared with its extension to ℤ^d on ℝ^d, where the dilations are invertible. Used in t-t3 and, for negative shifts, in l-haarshift.

NODE: s-torus-haar-kernel
KIND: step
TITLE: On the unit cube the kernel of U_𝐧 is ∑_𝐤 h_{𝐧,𝐤}(x) h_{𝐧,𝐤}(y) over the 𝐧-th Haar block of [0,1)^d (TorusHaarFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
CONTRACT_ID: phase5.s_torus_haar_kernel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; m ∈ ℕ; s, y ∈ [0,1); φ_{0,k} = 1 and φ_{m,k}(s) = 2^{(m-1)/2} h(2^{m-1} s - k) for m ≥ 1, h = haarMother; p with Fact(1 ≤ p); f ∈ L^p(𝕋^d); 𝐧, 𝐤 ∈ ℕ^d; h_{𝐧,𝐤} = torusHaarFunction 𝐧 𝐤; x ∈ Q = [0,1)^d; K(𝐧) = {𝐤 ∈ ℕ^d : k_j < 2^{n_j-1} for all j}, where n_j - 1 is read as 0 for n_j = 0, so that then k_j = 0
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) torusLineKernel m s y = ∑_{k < 2^{m-1}} φ_{m,k}(s) φ_{m,k}(y) (one term for m = 0); (b) h_{𝐧,𝐤} is real, measurable and bounded, so h_{𝐧,𝐤} f is integrable on 𝕋^d; (c) the product-kernel integral ∫ ∏_j u_{n_j}(x_j,y_j) 1_Q(y) f(π(y)) dy equals ∑_{𝐤∈K(𝐧)} (∫_{𝕋^d} h_{𝐧,𝐤} f) h_{𝐧,𝐤}(π(x)) at every x ∈ Q
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-haar-function, d-haar-mother, s-haar-mother-kernel, s-unit-haar-ops, s-torus-cube, d-torus-lp, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-function | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the functions h_{𝐧,𝐤} on 𝕋^d are products of the φ_{n_j,k_j}
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S5@L728-L731 | h is measurable, bounded by 1 and vanishes off [0,1)
EDGE: s-haar-mother-kernel | Fourier_Haar_Multiplers.tex#S5@L728-L731 | haarKernel m (s,y) = φ_{m,k}(s) φ_{m,k}(y) with k = ⌊2^{m-1} s⌋, and the terms with other k vanish
EDGE: s-unit-haar-ops | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the kernels u_m, and I_0(s) = [0,1) for m = 0
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L728-L731 | (c): integrals over Q as integrals over 𝕋^d
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L728-L731 | f ∈ L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the integrals over 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusHaarFunction.lean:FourierHaarMultipliers.torusLineKernel_eq_sum
LEAN_NOTE: private declaration; with lineFun, haarKernel_eq_mother', measurable_torusHaarFunction, exists_norm_torusHaarFunction_le, integrable_torusHaarFunction_mul, tensorIntegral_torusLineKernel_eq_sum; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the source calls ΔH_n "the usual Haar block projections on [0,1)" (tex:730) and does not compare this with the averages of (r15); see c-torus-haar-expansion. In Lean the one-dimensional identity of s-haar-mother-kernel is proved again as a private lemma of this module (haarKernel_eq_mother'), because the first copy is private to another file.

NODE: s-torus-dilation
KIND: step
TITLE: The dilation σ_h f(x) = f(2^h x) on L^p(𝕋) and the abstract shift principle with the loss 2 (TorusShifts)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L835-L851
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L835-L851
CONTRACT_ID: phase5.s_torus_dilation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h ∈ ℕ; p with Fact(1 ≤ p); in (c) μ a measure, φ measure preserving for μ, σ a bounded operator of L^p(μ) with σf =ᵐ f∘φ and ‖σf‖_p = ‖f‖_p; B_n : L^p(μ) → L^p(μ), n ∈ ℕ, any maps with B_{n+1+h} σ = σ B_{n+1} for n ≥ 0, B_m σ = 0 for 1 ≤ m ≤ h, B_0 σ = B_0 and ‖B_0 f‖_p ≤ ‖f‖_p; Λ : ℕ → ℕ → ℂ with ‖Λ(k,n)‖ ≤ 1; (Λ(k,m) B_m g)_m unconditionally summable for all k, g, and (Λ(k,n+h) B_n f)_n for all k; A ∈ [0,∞]
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) x ↦ 2^h x preserves the Haar measure of 𝕋, and σ_h is a bounded operator of L^p(𝕋) with ‖σ_h f‖_p = ‖f‖_p; σ_h maps the character of frequency j to that of frequency 2^h j; (b) the constant function ∫_𝕋 f satisfies ‖∫_𝕋 f‖_p ≤ ‖f‖_p; (c) if ‖sup_k ‖∑_n Λ(k,n) B_n(σf)‖‖_p ≤ A ‖σf‖_p then ‖sup_k ‖∑_n Λ(k,n+h) B_n f‖‖_p ≤ (A+2) ‖f‖_p
CONSTANT_SCOPE: the loss is the number 2; it does not depend on h, p, Λ or the operators
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-lp, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L835-L837 | σ_h acts on L^p(𝕋)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L835-L837 | the measure preserved by x ↦ 2^h x
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusShifts.lean:FourierHaarMultipliers.eLpNorm_shift_dilation
LEAN_NOTE: with torusDilMap, measurePreserving_torusDilMap, torusDil, coeFn_torusDil, eLpNorm_torusDil, torusDil_torusChar, eLpNorm_const_integral_le; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The source proves this for ΔH_n (tex:843-851) and says that the proof for 𝒯_n is "word for word" the same (tex:892-893); (c) is the common argument. ‖Λ‖ ≤ 1 is used twice, for the two terms of index 0 (source-findings 9). (c) is stated for the strong norm only (ruling R34). 𝕋 is the one-dimensional torus UnitAddTorus (Fin 1).

NODE: e-haardil
KIND: display
TITLE: ΔH_m(σ_h f) = σ_h(ΔH_{m-h} f) for m > h, ΔH_m(σ_h f) = 0 for 1 ≤ m ≤ h, ΔH_0(σ_h f) = ΔH_0 f (haardil)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L836-L842
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L836-L842
CONTRACT_ID: phase5.e_haardil
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 < p < ∞; h ∈ ℕ; f ∈ L^p(𝕋); σ_h f(x) = f(2^h x); ΔH_m = torusHaarBlock m
SOURCE_QUANTIFIERS: ∀ p, h, f; ∀ n ≥ 0 in (a); ∀ m with 1 ≤ m ≤ h in (b)
SOURCE_CONCLUSION: (a) ΔH_{n+1+h}(σ_h f) = σ_h(ΔH_{n+1} f) for n ≥ 0; (b) ΔH_m(σ_h f) = 0 for 1 ≤ m ≤ h; (c) ΔH_0(σ_h f) = ΔH_0 f; (d) ‖ΔH_0 f‖_p ≤ ‖f‖_p; all equalities in L^p(𝕋)
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-dilation, s-torus-haar-line, d-torus-haar-block, d-torus-tensor-haar-difference, d-torus-haar-difference, d-torus-haar-average, d-torus-measure, d-haar-average, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-dilation | Fourier_Haar_Multiplers.tex#S5@L835-L837 | σ_h and its action on classes; (d): ΔH_0 f is the constant ∫ f
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L838-L842 | for 1 < p < ∞ the class ΔH_m f is that of the function torusTensorHaarDifference m f, so the identities may be checked for functions
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L838-L842 | the operators ΔH_m on L^p(𝕋)
EDGE: d-torus-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S5@L838-L842 | for d = 1 it is the one-dimensional operator
EDGE: d-torus-haar-difference | Fourier_Haar_Multiplers.tex#S5@L838-L842 | ΔH_m = H_m - H_{m-1}, and ΔH_0 f = ∫ f
EDGE: d-torus-haar-average | Fourier_Haar_Multiplers.tex#S5@L836-L842 | H_m(σ_h f)(x) = H_{max(m-h,0)} f(2^h x) for integrable f
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S5@L836-L842 | that identity is proved with the averages of ℝ of the periodic lift; averages over an interval of integer length are the mean
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S5@L836-L838 | 2^h I_m(x) = I_{m-h}(2^h x)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L838-L842 | opened for d = 1: it is the Haar measure of ℝ/ℤ, so f as a function on ℝ/ℤ is defined a.e. and integrable, and its mean there, ΔH_0 f, is the integral of f over 𝕋
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusShiftsHaar.lean:FourierHaarMultipliers.torusHaarBlock_dil_shift
LEAN_NOTE: with torusHaarBlock_dil_mid, torusHaarBlock_dil_zero, eLpNorm_torusHaarBlock_zero_le, torusHaarAverage_dil, torusHaarDifference_dil_succ, torusHaarDifference_dil_mid, torusHaarDifference_dil_zero, torusHaarDifference_congr_ae; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The text before the display says that a dyadic interval of generation m pulls back under σ_h to the intervals of generation m - h; the generation should be m + h (the preimage of an interval of length 2^{-m} consists of 2^h intervals of length 2^{-m-h}). The display itself is correct: for m > h the image of an interval of generation m has generation m - h.

NODE: e-trigdil
KIND: display
TITLE: 𝒯_{n+h}(σ_h f) = σ_h(𝒯_n f) for n ≥ 1, 𝒯_m(σ_h f) = 0 for 1 ≤ m ≤ h, 𝒯_0(σ_h f) = 𝒯_0 f (trigdil)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L886-L892
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L886-L892
CONTRACT_ID: phase5.e_trigdil
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 ≤ p < ∞; h ∈ ℕ; f ∈ L^p(𝕋); σ_h f(x) = f(2^h x)
SOURCE_QUANTIFIERS: ∀ p, h, f; ∀ n ≥ 1 in (a); ∀ m with 1 ≤ m ≤ h in (b)
SOURCE_CONCLUSION: (a) 𝒯_{n+h}(σ_h f) = σ_h(𝒯_n f) for n ≥ 1; (b) 𝒯_m(σ_h f) = 0 for 1 ≤ m ≤ h; (c) 𝒯_0(σ_h f) = 𝒯_0 f; (d) ‖𝒯_0 f‖_p ≤ ‖f‖_p
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-dilation, s-torus-multiplier, s-cell-index, d-torus-block, d-frequency-block
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-dilation | Fourier_Haar_Multiplers.tex#S5@L886-L888 | σ_h is a bounded operator that maps the character of frequency j to that of frequency 2^h j; (d): 𝒯_0 f is the constant ∫ f
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L886-L892 | 𝒯_n is a bounded operator with a finitely supported multiplier; trigonometric polynomials are dense, so the identities may be checked on characters
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L887-L888 | (a): j ∈ Δ_n ⟺ ν(j) = n; from the definition of ν by binary digits this node proves ν(2^h j) = ν(j) + h for j ≠ 0, and ν(j) = 0 only for j = 0
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L889-L892 | the operators 𝒯_n
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S5@L887-L892 | Δ_0 = {0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusShifts.lean:FourierHaarMultipliers.torusBlock_dil_shift
LEAN_NOTE: with torusBlock_dil_mid, torusBlock_dil_zero, eLpNorm_torusBlock_zero_le, clm_ext_torusChar, freqIndex_two_pow_mul; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The source compares Fourier coefficients of σ_h f; here the two sides are bounded operators that agree on every character, and the characters span a dense subspace. The bound (d) holds for p = ∞ too.

NODE: s-line-haar-shift-up
KIND: step
TITLE: Upward shifts on the extended array: the bound A for ℋ*_{Λ~} on ℝ gives the bound A + C for the array of Λ_{-r} (TorusShiftsHaar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L853-L872
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L853-L872
CONTRACT_ID: phase5.s_line_haar_shift_up
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 < p < ∞; r ≥ 1 an integer; Λ : ℕ → ℕ → ℂ with ‖Λ(k,n)‖ ≤ 1; Λ~(k,n) = Λ(k,max(n,0)) for n ∈ ℤ; Λ_{-r} the upward shift (d-shift-array); A ∈ [0,∞]; C the constant of s-haar-lp-bounds (iii) for d = 1
SOURCE_QUANTIFIERS: ∀ p, with one C: ∀ r, Λ, A: (hypothesis for all F ∈ L^p(ℝ)) ⇒ (conclusion for all F ∈ L^p(ℝ))
SOURCE_CONCLUSION: (Λ_{-r})~(k,n) = Λ~(k,n-r) - Λ~(k,0) · 1_{n<r} for all n ∈ ℤ; and if eLpNorm (maximalSum Λ~ (ΔH_· F)) p ≤ A ‖F‖_p for all F then eLpNorm (maximalSum (Λ_{-r})~ (ΔH_· F)) p ≤ (A + C) ‖F‖_p for all F
CONSTANT_SCOPE: C depends on p only; not on r, Λ or A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-dilation-shift, s-haar-lp-bounds, s-haar-block-ops, d-shift-array, d-maximal-sum, d-haar-block
ROUTES: -
ROUTE_FOR: -
EDGE: s-dilation-shift | Fourier_Haar_Multiplers.tex#S5@L853-L872 | on ℝ the array Λ~(·-r) has the same maximal bound A as Λ~ (shiftinv for the Haar family)
EDGE: s-haar-lp-bounds | Fourier_Haar_Multiplers.tex#S5@L870-L872 | (iii): the Haar multiplier with the coefficients 1_{n<r} is bounded by C, and the series converge
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S5@L853-L872 | haarBlock n F = haarL p n F
EDGE: d-shift-array | Fourier_Haar_Multiplers.tex#S5@L805-L807 | the array Λ_{-r}, which is 0 for indices below r
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L853-L872 | the maximal operators on ℝ
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S5@L853-L872 | the blocks ΔH_n on ℝ
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusShiftsHaar.lean:FourierHaarMultipliers.line_bound_neg
LEAN_NOTE: private declaration; with extendArray_shift_neg; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: replaces the localization (loc) to the 2^h dyadic intervals of length 2^{-h} and the treatment of the remaining term λ_k(0) ΔH_h g (tex:853-872). On ℝ the upward shift is a dilation, and the correction term is λ_k(0) ∑_{n<r} ΔH_n F = λ_k(0) H_{r-1} F, a bounded Haar multiplier times a number of modulus at most 1; this is where ‖Λ‖ ≤ 1 is used.

NODE: s-array-bound
KIND: step
TITLE: Testing on characters: if ‖𝒯*_Λ f‖_p ≤ A ‖f‖_p for all f ∈ L^p(𝕋) then ‖λ_k(n)‖ ≤ A (TorusShiftsHaar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L812-L818
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L813-L815
CONTRACT_ID: phase5.s_array_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; p with Fact(1 ≤ p); Λ : ℕ → ℕ → ℂ with no bound; A ∈ [0,∞]; eLpNorm (torusMaximalSum Λ (𝒯_· f)) p ≤ A ‖f‖_p for all f ∈ L^p(𝕋)
SOURCE_QUANTIFIERS: ∀ p, Λ, A ∀ k, n
SOURCE_CONCLUSION: ‖Λ(k,n)‖ ≤ A for all k ∈ ℕ, n ∈ ℕ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-multiplier, s-cell-index, d-torus-maximal-sum, d-torus-block, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L813-L815 | 𝒯_m e_j = e_j if j ∈ Δ_m and 0 otherwise; e_j has modulus one
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S5@L813-L815 | Δ_n contains some j, and j is in no other block
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L813-L815 | the maximal operator in the hypothesis
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L813-L815 | the operators 𝒯_n
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L813-L815 | a probability measure, so ‖e_j‖_p = 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/TorusShiftsHaar.lean:FourierHaarMultipliers.enorm_array_le
LEAN_NOTE: with eLpNorm_torusChar, torusBlock_torusChar; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: This is the test on a character of tex:813-815, which gives the source Y ≥ 1 after the normalization sup ‖λ_k(𝐧)‖ = 1. Here it removes the hypothesis ‖Λ‖ ≤ 1 from Lemma up. The corresponding test of ℋ*_Λ on a Haar function is not needed.

NODE: c-torus-block-resolution
KIND: claim
TITLE: {𝒯_𝐧}, 𝐧 ∈ ℕ^d, is a complete family of mutually orthogonal projections on L^p(𝕋^d), 1 < p < ∞ (torusBlock_resolution)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L732
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L732
CONTRACT_ID: paper.T_n_torus_resolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); f, g ∈ L^p(𝕋^d); 𝐦, 𝐧 ∈ ℕ^d (the source states the case p = 2)
SOURCE_QUANTIFIERS: ∀ d, p: (i) ∀ 𝐦, 𝐧, f; (ii) ∀ 𝐧, f, g; (iii) ∀ f
SOURCE_CONCLUSION: (i) torusBlock 𝐦 (torusBlock 𝐧 f) = torusBlock 𝐧 f if 𝐦 = 𝐧 and 0 otherwise; (ii) ∫ (torusBlock 𝐧 f) g¯ = ∫ f (torusBlock 𝐧 g)¯ over 𝕋^d, ¯ the complex conjugate; (iii) the family (torusBlock 𝐧 f)_{𝐧∈ℕ^d} is unconditionally summable in L^p(𝕋^d) with sum f
CONSTANT_SCOPE: none
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusBlockResolution.lean
FROZEN_DECL: FourierHaarMultipliers.torusBlock_resolution
FROZEN_ANCHOR_ID: torus_block_resolution_v1
FROZEN_ABI_SHA256: bc27a81017681513f5f3ab7331260d3763072bc99d448a18849eaddbde791175
DEPS: d-torus-block, d-torus-lp, d-torus-measure, s-torus-multiplier, s-torus-series
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L726-L728 | the operators 𝒯_𝐧
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L731-L732 | f, g ∈ L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L731-L732 | the pairing in (ii)
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L731-L732 | (i) and (ii) are item (c) there
EDGE: s-torus-series | Fourier_Haar_Multiplers.tex#S5@L731-L732 | (iii) is item (a) there
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusBlockResolution.lean:FourierHaarMultipliers.torusBlock_resolution
LEAN_NOTE: sealed anchor torus_block_resolution_v1, provider FourierHaarMultipliers.Internal.TorusBlockResolution; with torusBlock_torusBlock, integral_torusBlock_mul_conj, exists_summable_torusBlock; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:731-732 asserts the case p = 2 without proof. Ruling R32: for p = 2 the three claims say that the 𝒯_𝐧 are mutually orthogonal projections with sum I.

NODE: c-torus-haar-expansion
KIND: claim
TITLE: ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤} on 𝕋^d: the composition of one-dimensional operators is the projection onto the 𝐧-th Haar block of [0,1)^d (torusHaarBlock_ae_eq_sum_torusHaarFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
CONTRACT_ID: paper.DeltaH_n_torus_projection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); 𝐧 ∈ ℕ^d; f ∈ L^p(𝕋^d); K(𝐧) = {𝐤 ∈ ℕ^d : k_j < 2^{n_j-1} for all j} with n_j - 1 read as 0 for n_j = 0, so that then k_j = 0
SOURCE_QUANTIFIERS: ∀ d, p, 𝐧, f
SOURCE_CONCLUSION: torusHaarBlock 𝐧 f =ᵐ (x ↦ ∑_{𝐤∈K(𝐧)} (∫_{𝕋^d} torusHaarFunction 𝐧 𝐤 (y) f(y) dy) · torusHaarFunction 𝐧 𝐤 (x)), a finite sum, the real functions viewed in ℂ
CONSTANT_SCOPE: none (identity)
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarBlockExpansion.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarBlock_ae_eq_sum_torusHaarFunction
FROZEN_ANCHOR_ID: torus_haar_block_expansion_v1
FROZEN_ABI_SHA256: f8434e0fefeab10df87fb380272b59e41309d08250b116e28aa2cb8d0e7f4038
DEPS: d-torus-haar-block, d-torus-haar-function, d-torus-lp, d-torus-measure, s-torus-haar-kernel, s-torus-haar-line, s-unit-haar-ops, s-tensor-operator, s-torus-cube
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the left side
EDGE: d-torus-haar-function | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the right side
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L728-L731 | f ∈ L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the coefficients are integrals over 𝕋^d
EDGE: s-torus-haar-kernel | Fourier_Haar_Multiplers.tex#S5@L728-L731 | item (c) there: the product-kernel integral of E f on the unit cube is the sum over the Haar block
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L728-L731 | ΔH_𝐧 f(t) = U_𝐧(E f)(t~) a.e.
EDGE: s-unit-haar-ops | Fourier_Haar_Multiplers.tex#S5@L728-L731 | U_𝐧 is the operator of the product of the kernels u_{n_j}, which are of Schur class
EDGE: s-tensor-operator | Fourier_Haar_Multiplers.tex#S5@L728-L731 | U_𝐧(E f) agrees a.e. with the product-kernel integral, which depends only on the class of E f
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S5@L728-L731 | statements a.e. on the unit cube and on 𝕋^d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarBlockExpansion.lean:FourierHaarMultipliers.torusHaarBlock_ae_eq_sum_torusHaarFunction
LEAN_NOTE: sealed anchor torus_haar_block_expansion_v1, provider FourierHaarMultipliers.Internal.TorusHaarBlockExpansion; with torusHaarBlock_eq_sum_torusHaarFunction; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: the source speaks of "the usual Haar block projections on [0,1)" and of their tensor products (tex:729-731) without comparing the two descriptions; ruling R31. The analogue of c-haar-block-expansion. Orthonormality of the Haar functions is not part of the statement.

NODE: c-torus-haar-resolution
KIND: claim
TITLE: {ΔH_𝐧}, 𝐧 ∈ ℕ^d, is a complete family of mutually orthogonal projections on L^p(𝕋^d), 1 < p < ∞ (torusHaarBlock_resolution)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L732
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L732
CONTRACT_ID: paper.DeltaH_n_torus_resolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); f, g ∈ L^p(𝕋^d); 𝐦, 𝐧 ∈ ℕ^d (the source states the case p = 2)
SOURCE_QUANTIFIERS: ∀ d, p: (i) ∀ 𝐧, f; (ii) ∀ 𝐦, 𝐧, f; (iii) ∀ 𝐧, f, g; (iv) ∀ f
SOURCE_CONCLUSION: (i) torusHaarBlock 𝐧 f =ᵐ torusTensorHaarDifference 𝐧 f (so ΔH_𝐧 f ∈ L^p and the value 0 of the definition does not occur); (ii) torusHaarBlock 𝐦 (torusHaarBlock 𝐧 f) = torusHaarBlock 𝐧 f if 𝐦 = 𝐧 and 0 otherwise; (iii) ∫ (torusHaarBlock 𝐧 f) g¯ = ∫ f (torusHaarBlock 𝐧 g)¯ over 𝕋^d; (iv) the family (torusHaarBlock 𝐧 f)_{𝐧∈ℕ^d} is unconditionally summable in L^p(𝕋^d) with sum f
CONSTANT_SCOPE: none
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarBlockResolution.lean
FROZEN_DECL: FourierHaarMultipliers.torusHaarBlock_resolution
FROZEN_ANCHOR_ID: torus_haar_block_resolution_v1
FROZEN_ABI_SHA256: b73c16927bf6ba14e31af0a8791ed6ef5e27d824530c3eeaa8ab246781043c29
DEPS: d-torus-haar-block, d-torus-tensor-haar-difference, d-torus-lp, d-torus-measure, s-torus-haar-line, c-torus-haar-expansion, s-torus-haar-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L728-L731 | the operators ΔH_𝐧
EDGE: d-torus-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S5@L730-L731 | the right side of (i)
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L731-L732 | f, g ∈ L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L731-L732 | the pairing in (iii)
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L728-L732 | (i), (ii), (iv) are items (b), (d) there
EDGE: c-torus-haar-expansion | Fourier_Haar_Multiplers.tex#S5@L731-L732 | (iii): ΔH_𝐧 is a finite sum of terms ⟨f, h⟩ h with real h
EDGE: s-torus-haar-kernel | Fourier_Haar_Multiplers.tex#S5@L731-L732 | (iii): the functions h are bounded and measurable, so all pairings are finite for f, g ∈ L^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarBlockResolution.lean:FourierHaarMultipliers.torusHaarBlock_resolution
LEAN_NOTE: sealed anchor torus_haar_block_resolution_v1, provider FourierHaarMultipliers.Internal.TorusHaarBlockResolution; with coeFn_torusHaarBlock, torusHaarBlock_torusHaarBlock, integral_torusHaarBlock_mul_conj_of_lp, hasSum_torusHaarBlock; orchestrator-verified build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:731-732 asserts the case p = 2 without proof. Ruling R32. Self-adjointness holds for all f, g ∈ L^p(𝕋^d), not only on L^p ∩ L^2, because ΔH_𝐧 f is bounded.

NODE: t-t3
KIND: theorem
TITLE: Theorem T3: ‖𝒯*_Λ‖ ∼ ‖ℋ*_Λ‖ on L^p(𝕋^d) → L^p(𝕋^d) and L^p(𝕋^d) → L^{p,∞}(𝕋^d), for each array Λ with ‖λ_k(𝐧)‖ ≤ 1 (torusMaximalSum_torusBlock_equiv_haar)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L1006
CONTRACT_ID: paper.t_T3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); Λ : ℕ → ℕ^d → ℂ with ‖Λ k 𝐧‖ ≤ 1 for all k, 𝐧; A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ Λ: (i), (ii) for all k, f ∈ L^p(𝕋^d); then ∀ A ∈ [0,∞]: four implications, each for all f
SOURCE_CONCLUSION: (i) for every k and f ∈ L^p(𝕋^d) the family (Λ k 𝐧 • 𝒯_𝐧 f)_𝐧 is unconditionally summable in L^p(𝕋^d); (ii) the same for (Λ k 𝐧 • ΔH_𝐧 f)_𝐧; (iii) for every A: if eLpNorm (torusMaximalSum Λ (ΔH_· f)) p ≤ A · eLpNorm f p for all f then eLpNorm (torusMaximalSum Λ (𝒯_· f)) p ≤ C · A · eLpNorm f p for all f; and conversely with the roles exchanged; and the same two implications with torusWeakLpNorm (·) p in place of eLpNorm (·) p on the maximal sums
CONSTANT_SCOPE: C depends on d and p only; not on Λ or A; one constant for the four implications, each comparing 𝒯*_Λ and ℋ*_Λ for the same Λ (ruling R33); k ranges over {0,1,…}; no normalization sup ‖λ_k(𝐧)‖ = 1 and no additive constant
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusMaximalEquivalence.lean
FROZEN_DECL: FourierHaarMultipliers.torusMaximalSum_torusBlock_equiv_haar
FROZEN_ANCHOR_ID: t3_v1
FROZEN_ABI_SHA256: 09ea4a3b7581d083bcf2732f3bf4fa8d1d57171c11278f35f7aaf67fd64a0f02
DEPS: d-torus-block, d-torus-haar-block, d-torus-maximal-sum, d-torus-weak-lp-norm, d-torus-lp, d-torus-measure, t-t1, c-block-multiplier-resolution, s-block-multiplier-symbol, s-torus-haar-norms, s-dilation-shift, s-sharp-orthogonal-dilation, s-torus-maximal-from-line, s-line-maximal-from-torus, s-torus-series, s-torus-haar-line, s-weak-norm
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the blocks defining 𝒯*_Λ
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the blocks defining ℋ*_Λ
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L734-L741 | 𝒯*_Λ f and ℋ*_Λ f
EDGE: d-torus-weak-lp-norm | Fourier_Haar_Multiplers.tex#S5@L739-L739 | the weak type inequality (T3-weak)
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L734-L741 | f ∈ L^p(𝕋^d)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L734-L741 | the strong norms on 𝕋^d
EDGE: t-t1 | Fourier_Haar_Multiplers.tex#S5@L743-L745 | Theorem T1 on ℝ^d for the extended array Λ~(𝐧) = Λ(𝐧^+), all four implications
EDGE: c-block-multiplier-resolution | Fourier_Haar_Multiplers.tex#S5@L743-L745 | a family T of block multipliers on ℝ^d exists, to which T1 is applied
EDGE: s-block-multiplier-symbol | Fourier_Haar_Multiplers.tex#S5@L743-L745 | T_𝐧 has the symbol 1_{D_𝐧}, the hypothesis of the transference steps
EDGE: s-torus-haar-norms | Fourier_Haar_Multiplers.tex#S5@L760-L765 | ℋ*_Λ on 𝕋^d and ℋ*_{Λ~} on ℝ^d have the same strong and weak bounds
EDGE: s-dilation-shift | Fourier_Haar_Multiplers.tex#S5@L760-L765 | on ℝ^d the arrays Λ~ and Λ'(𝐧) = Λ~(𝐧+𝟏) have the same bounds for 𝒯* (shiftinv with 𝐡 = ±𝟏, strong and weak)
EDGE: s-sharp-orthogonal-dilation | Fourier_Haar_Multiplers.tex#S5@L760-L765 | the family T is dilation covariant, the hypothesis of shiftinv
EDGE: s-torus-maximal-from-line | Fourier_Haar_Multiplers.tex#S5@L875-L880 | from 𝒯*_{Λ'} on ℝ^d to 𝒯*_Λ on 𝕋^d, strong and weak
EDGE: s-line-maximal-from-torus | Fourier_Haar_Multiplers.tex#S5@L979-L1006 | from 𝒯*_Λ on 𝕋^d to 𝒯*_{Λ'} on ℝ^d, strong and weak
EDGE: s-torus-series | Fourier_Haar_Multiplers.tex#S5@L734-L741 | (i)
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L734-L741 | (ii)
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S5@L1004-L1005 | weakLpNorm and torusWeakLpNorm are the weak norms used in the transference steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusMaximalEquivalence.lean:FourierHaarMultipliers.torusMaximalSum_torusBlock_equiv_haar
LEAN_NOTE: sealed anchor t3_v1, provider FourierHaarMultipliers.Internal.TorusMaximalEquivalence; with torusMaximalSum_equiv; orchestrator-verified build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the paper reruns Sections 2-4 on 𝕋^d with periodic kernels, a cited periodic Littlewood-Paley inequality, three shift lemmas and a bootstrap (tex:743-1006). Here T3 is deduced from T1 by transference between 𝕋^d and ℝ^d in both directions: ‖ℋ*_Λ‖ on 𝕋^d = ‖ℋ*_{Λ~}‖ on ℝ^d ∼ ‖𝒯*_{Λ~}‖ = ‖𝒯*_{Λ'}‖ on ℝ^d ∼ ‖𝒯*_Λ‖ on 𝕋^d. The lemmas haarshift, down and up are roots and are not consumed here (source-findings 12). C is the sum of the four products of the constants of T1 and of the two transference steps.

NODE: l-haarshift
KIND: lemma
TITLE: Lemma haarshift: ‖ℋ*_{Λ_h}‖ ≤ ‖ℋ*_Λ‖ + C_p on L^p(𝕋) for every h ∈ ℤ and every array with ‖λ_k(n)‖ ≤ 1 (torusMaximalSum_haar_shiftArray_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L827-L833
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L834-L873
CONTRACT_ID: paper.l_haarshift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 < p < ∞ (Fact (1 ≤ p)); h ∈ ℤ; Λ : ℕ → ℕ → ℂ with ‖Λ k n‖ ≤ 1 for all k, n (the source: every array); A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ ℝ≥0 ∀ h, Λ, A: (hypothesis for all f ∈ L^p(𝕋)) ⇒ (conclusion for all f ∈ L^p(𝕋))
SOURCE_CONCLUSION: if eLpNorm (torusMaximalSum Λ (ΔH_· f)) p ≤ A ‖f‖_p for all f then eLpNorm (torusMaximalSum (shiftArray h Λ) (ΔH_· f)) p ≤ (A + C) ‖f‖_p for all f
CONSTANT_SCOPE: C depends on p only; not on h, Λ or A; the factor of A is 1
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusHaarShift.lean
FROZEN_DECL: FourierHaarMultipliers.torusMaximalSum_haar_shiftArray_le
FROZEN_ANCHOR_ID: haarshift_v1
FROZEN_ABI_SHA256: 17570e2d69cb930b39f6052374c97192a3970396d1a827052a46aa7ffc749261
DEPS: d-shift-array, d-torus-maximal-sum, d-torus-haar-block, d-torus-lp, d-torus-measure, e-haardil, s-torus-dilation, s-torus-haar-line, s-torus-haar-norms, s-line-haar-shift-up
ROUTES: -
ROUTE_FOR: -
EDGE: d-shift-array | Fourier_Haar_Multiplers.tex#S5@L805-L807 | the array Λ_h; ‖Λ_h‖ ≤ 1 if ‖Λ‖ ≤ 1
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L827-L833 | ℋ*_Λ and ℋ*_{Λ_h}
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S5@L827-L833 | the blocks ΔH_n on 𝕋
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L827-L833 | f ∈ L^p(𝕋)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L827-L833 | the norms on 𝕋
EDGE: e-haardil | Fourier_Haar_Multiplers.tex#S5@L838-L842 | h ≥ 0: the relations between ΔH_m and σ_h, and ‖ΔH_0 f‖_p ≤ ‖f‖_p
EDGE: s-torus-dilation | Fourier_Haar_Multiplers.tex#S5@L843-L851 | h ≥ 0: the shift principle, with the loss 2
EDGE: s-torus-haar-line | Fourier_Haar_Multiplers.tex#S5@L843-L851 | h ≥ 0: the series ∑ λ_k(n) ΔH_n f converge for ‖λ‖ ≤ 1
EDGE: s-torus-haar-norms | Fourier_Haar_Multiplers.tex#S5@L853-L872 | h < 0: passage from 𝕋 to ℝ for Λ and back for Λ_h
EDGE: s-line-haar-shift-up | Fourier_Haar_Multiplers.tex#S5@L853-L872 | h < 0: the bound A + C for the extended arrays on ℝ
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusHaarShift.lean:FourierHaarMultipliers.torusMaximalSum_haar_shiftArray_le
LEAN_NOTE: sealed anchor haarshift_v1, provider FourierHaarMultipliers.Internal.TorusHaarShift; with torusHaar_shift, torusHaar_shift_nat, norm_shiftArray_le, shiftArray_const_nat, torusMaximalSum_eq_nat; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The source says "every array Λ"; the bound ‖λ_k(n)‖ ≤ 1 of tex:812-814 is needed and cannot be dropped (source-findings 9, ruling R34). For h ≥ 0 the proof is that of the source; for h < 0 the localization (loc) is REPLACED by the comparison with ℝ, where the shift is a dilation (the inequality of tex:865-868 would lose the factor 1, source-findings 10). C is the maximum of 2 and the constant of s-haar-lp-bounds (iii). The case d > 1 and the weak norm are not stated (ruling R34). T3 does not use this lemma; Lemma up does.

NODE: l-down
KIND: lemma
TITLE: Lemma down: ‖𝒯*_{Λ_h}‖ ≤ ‖𝒯*_Λ‖ + 2 on L^p(𝕋) for every h ≥ 0 and every array with ‖λ_k(n)‖ ≤ 1 (torusMaximalSum_shiftArray_le_add_two)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L881-L884
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L885-L894
CONTRACT_ID: paper.l_down
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 < p < ∞ (Fact (1 ≤ p)); h ∈ ℕ; Λ : ℕ → ℕ → ℂ with ‖Λ k n‖ ≤ 1 for all k, n (the source: every array); A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ p, h, Λ, A: (hypothesis for all f ∈ L^p(𝕋)) ⇒ (conclusion for all f ∈ L^p(𝕋))
SOURCE_CONCLUSION: if eLpNorm (torusMaximalSum Λ (𝒯_· f)) p ≤ A ‖f‖_p for all f then eLpNorm (torusMaximalSum (shiftArray h Λ) (𝒯_· f)) p ≤ (A + 2) ‖f‖_p for all f
CONSTANT_SCOPE: the additive constant is the number 2, for all h, p, Λ, A
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusShiftDown.lean
FROZEN_DECL: FourierHaarMultipliers.torusMaximalSum_shiftArray_le_add_two
FROZEN_ANCHOR_ID: down_v1
FROZEN_ABI_SHA256: 13b09fe21700424a23615db4bab691458195af627b1089008743fc56024197a1
DEPS: d-shift-array, d-torus-maximal-sum, d-torus-block, d-torus-lp, d-torus-measure, e-trigdil, s-torus-dilation, s-torus-series
ROUTES: -
ROUTE_FOR: -
EDGE: d-shift-array | Fourier_Haar_Multiplers.tex#S5@L805-L807 | the array Λ_h, for h ≥ 0 the array λ_k(n+h)
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L881-L884 | 𝒯*_Λ and 𝒯*_{Λ_h}
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L881-L884 | the blocks 𝒯_n on 𝕋
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L881-L884 | f ∈ L^p(𝕋)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L881-L884 | the norms on 𝕋
EDGE: e-trigdil | Fourier_Haar_Multiplers.tex#S5@L889-L892 | the relations between 𝒯_m and σ_h, and ‖𝒯_0 f‖_p ≤ ‖f‖_p
EDGE: s-torus-dilation | Fourier_Haar_Multiplers.tex#S5@L892-L893 | the shift principle ("word for word that of the first half of Lemma haarshift")
EDGE: s-torus-series | Fourier_Haar_Multiplers.tex#S5@L892-L893 | the series ∑ λ_k(n) 𝒯_n f converge for ‖λ‖ ≤ 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusShiftDown.lean:FourierHaarMultipliers.torusMaximalSum_shiftArray_le_add_two
LEAN_NOTE: sealed anchor down_v1, provider FourierHaarMultipliers.Internal.TorusShiftDown; with torusBlock_shift_down, norm_shiftArray_le, shiftArray_const_nat, torusMaximalSum_eq_nat, summable_nat_torusBlock; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The source says "every array Λ"; the bound ‖λ_k(n)‖ ≤ 1 is needed and cannot be dropped (source-findings 9, ruling R34). The proof is that of the source. Not consumed by T3 or by Lemma up in this formalization.

NODE: l-up
KIND: lemma
TITLE: Lemma up: ‖𝒯*_{Λ_{-h}}‖ ≤ C_p (‖𝒯*_Λ‖ + 1) on L^p(𝕋) for every h ≥ 0 and every array Λ, with one constant for all h (torusMaximalSum_shiftArray_neg_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S5@L900-L906
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S5@L907-L954
CONTRACT_ID: paper.l_up
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; 1 < p < ∞ (Fact (1 ≤ p)); h ∈ ℕ; Λ : ℕ → ℕ → ℂ, no bound on Λ; A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ ℝ≥0 ∀ h, Λ, A: (hypothesis for all f ∈ L^p(𝕋)) ⇒ (conclusion for all f ∈ L^p(𝕋))
SOURCE_CONCLUSION: if eLpNorm (torusMaximalSum Λ (𝒯_· f)) p ≤ A ‖f‖_p for all f then eLpNorm (torusMaximalSum (shiftArray (-h) Λ) (𝒯_· f)) p ≤ C (A + 1) ‖f‖_p for all f
CONSTANT_SCOPE: C depends on p only; not on h (the source has C_p for h = 1 and C_p^h for h ≥ 0), Λ or A
FROZEN_FILE: FourierHaarMultipliers/Frozen/TorusShiftUp.lean
FROZEN_DECL: FourierHaarMultipliers.torusMaximalSum_shiftArray_neg_le
FROZEN_ANCHOR_ID: up_v1
FROZEN_ABI_SHA256: 6ce5751be150c83088d437fea2ad371632d2493692053486ee43c19f8e9b3b3a
DEPS: d-shift-array, d-torus-maximal-sum, d-torus-block, d-torus-lp, d-torus-measure, t-t3, l-haarshift, s-array-bound, s-torus-multiplier
ROUTES: -
ROUTE_FOR: -
EDGE: d-shift-array | Fourier_Haar_Multiplers.tex#S5@L805-L807 | the array Λ_{-h}; it is homogeneous in Λ and ‖Λ_{-h}‖ ≤ 1 if ‖Λ‖ ≤ 1
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S5@L900-L906 | 𝒯*_Λ and 𝒯*_{Λ_{-h}}, homogeneous in Λ
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S5@L900-L906 | the blocks 𝒯_n on 𝕋
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S5@L900-L906 | f ∈ L^p(𝕋)
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S5@L900-L906 | the norms on 𝕋
EDGE: t-t3 | Fourier_Haar_Multiplers.tex#S5@L907-L954 | for d = 1, twice: from 𝒯*_Λ to ℋ*_Λ, and from ℋ*_{Λ_{-h}} to 𝒯*_{Λ_{-h}}
EDGE: l-haarshift | Fourier_Haar_Multiplers.tex#S5@L907-L954 | from ℋ*_Λ to ℋ*_{Λ_{-h}} with an additive constant
EDGE: s-array-bound | Fourier_Haar_Multiplers.tex#S5@L812-L818 | if A < ∞ then ‖Λ‖ ≤ A, so the normalized case applies to Λ / max(A,1)
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S5@L900-L906 | (a), (b): 𝒯_𝐧 is linear, so 𝒯_𝐧 0 = 0; this settles A = ∞, f = 0, the one case that s-array-bound does not reach and that is not trivial
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/TorusShiftUp.lean:FourierHaarMultipliers.torusMaximalSum_shiftArray_neg_le
LEAN_NOTE: sealed anchor up_v1, provider FourierHaarMultipliers.Internal.TorusShiftUp; with torusBlock_shift_up, torusBlock_shift_up_of_all; orchestrator-verified build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source proves Lemma up by decimation of frequencies after a splitting by the Riesz projections (tex:908-953) and uses it for T3; here the order is reversed, T3 and Lemma haarshift give Lemma up, with a constant that does not grow with h (ruling R35, source-findings 11). Both inequalities of the source follow from the stated one, with C_p = max(C,1).

NODE: d-smooth-space
KIND: definition
TITLE: D-smooth space: ‖x+y‖² + ‖x-y‖² ≤ 2‖x‖² + 2D²‖y‖² (Dsmooth; IsSmoothSpace)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1047-L1050
PROOF_SOURCE: -
CONTRACT_ID: paper.Dsmooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D ∈ ℝ; X a normed abelian group (in the applications a real or complex Banach space)
SOURCE_QUANTIFIERS: ∀ D, X; in the definition ∀ x, y ∈ X
SOURCE_CONCLUSION: IsSmoothSpace D X holds if and only if ‖x+y‖² + ‖x-y‖² ≤ 2‖x‖² + 2D²‖y‖² for all x, y ∈ X
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsSmoothSpace.lean
FROZEN_DECL: FourierHaarMultipliers.IsSmoothSpace
FROZEN_ANCHOR_ID: smooth_space_v1
FROZEN_ABI_SHA256: 63f2148c2c8271ba3eb9830bbfbfedc5ba184cfa9a2cf8470b6c342e33f63028
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsSmoothSpace.lean:FourierHaarMultipliers.IsSmoothSpace
LEAN_NOTE: sealed anchor smooth_space_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R38. The definition uses only the norm and the addition; completeness, the scalars and D ≥ 0 are hypotheses of the statements that need them. Only D² enters.

NODE: d-martingale-difference
KIND: definition
TITLE: Martingale difference sequence (g_n)_{n∈ℤ} for a filtration (ℱ_n)_{n∈ℤ} (IsMartingaleDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1023-L1023
PROOF_SOURCE: -
CONTRACT_ID: paper.martingale_difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ω a measurable space with a measure μ (not necessarily finite or σ-finite); ℱ a filtration of Ω indexed by ℤ; E a real normed space; g_n : Ω → E for n ∈ ℤ
SOURCE_QUANTIFIERS: ∀ Ω, μ, ℱ, E, g; in the definition ∀ n ∈ ℤ and ∀ A ∈ ℱ_{n-1} with μ(A) < ∞
SOURCE_CONCLUSION: IsMartingaleDifference ℱ μ g holds if and only if for every n: g_n is equal μ-almost everywhere to a strongly ℱ_n-measurable function, and for every A ∈ ℱ_{n-1} with μ(A) < ∞ the function g_n is integrable over A with ∫_A g_n dμ = 0
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsMartingaleDifference.lean
FROZEN_DECL: FourierHaarMultipliers.IsMartingaleDifference
FROZEN_ANCHOR_ID: martingale_difference_v1
FROZEN_ABI_SHA256: 7d5cf3cd24c0394ecbf6ce897b2333a8d61f47a546f5e1d46e9161864d511388
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsMartingaleDifference.lean:FourierHaarMultipliers.IsMartingaleDifference
LEAN_NOTE: sealed anchor martingale_difference_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R36. At tex:1023 the source names neither the filtration nor the sense of "martingale difference" for functions on ℝ that need not be integrable; its proof of T5 uses the filtration generated by the sequence (tex:1108), here ℱ is any filtration (source-findings 17). If μ is σ-finite on ℱ_{n-1} the condition is E[g_n given ℱ_{n-1}] = 0 in the form that makes sense in L^p; σ-finiteness is not assumed, and then the definition admits more sequences than the usual one. The conditional expectation of Mathlib is not used in the definition.

NODE: d-product-system
KIND: definition
TITLE: Tensor product system g_𝐧(𝐱) = g^{(1)}_{n_1}(x_1) ⋯ g^{(d)}_{n_d}(x_d) ((t2); productSystem)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1023-L1027
PROOF_SOURCE: -
CONTRACT_ID: paper.t2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; g^{(j)}_n : ℝ → 𝕜 for j < d and n ∈ ℤ, with values in a commutative monoid 𝕜 (in the applications ℝ or ℂ)
SOURCE_QUANTIFIERS: ∀ d, g, 𝐧 ∈ ℤ^d, 𝐱 ∈ ℝ^d
SOURCE_CONCLUSION: productSystem g 𝐧 𝐱 = ∏_{j<d} g^{(j)}_{n_j}(x_j); for d = 0 it is the constant 1
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/ProductSystem.lean
FROZEN_DECL: FourierHaarMultipliers.productSystem
FROZEN_ANCHOR_ID: product_system_v1
FROZEN_ABI_SHA256: 95f3fdaa2e8dfdc6ce5579129f8d72ee8599a9121b80aed4554183cf4c3a8447
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/ProductSystem.lean:FourierHaarMultipliers.productSystem
LEAN_NOTE: sealed anchor product_system_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The martingale property of the factors is not part of the definition; it is a hypothesis of t-t5 and t-t8. Coordinates are numbered 0, …, d-1.

NODE: d-bounded-arrays
KIND: definition
TITLE: The set 𝕃_N^d of arrays Λ = {λ_k(𝐧)} of N rows with ‖λ_k(𝐧)‖ ≤ 1 (boundedArrays)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L245-L247
PROOF_SOURCE: -
CONTRACT_ID: paper.L_N_d
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N, d ∈ ℕ; arrays Λ : ℕ → ℤ^d → ℂ, the row index k is the first argument
SOURCE_QUANTIFIERS: ∀ N, d; in the definition ∀ k ∈ ℕ, 𝐧 ∈ ℤ^d
SOURCE_CONCLUSION: Λ ∈ boundedArrays N d if and only if ‖Λ(k,𝐧)‖ ≤ 1 for all k and 𝐧, and the row Λ(k,·) is 0 for every k ≥ N
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/BoundedArrays.lean
FROZEN_DECL: FourierHaarMultipliers.boundedArrays
FROZEN_ANCHOR_ID: bounded_arrays_v1
FROZEN_ABI_SHA256: 0d35b430865cb9949cfda82ac7565fc438bd15fcc7fb2d7048fc14858963e42f
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/BoundedArrays.lean:FourierHaarMultipliers.boundedArrays
LEAN_NOTE: sealed anchor bounded_arrays_v1; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Ruling R39. N is finite; the rows are numbered 0, …, N-1 and continued by zero rows, so that ℋ*_Λ and 𝒯*_Λ are the operators d-maximal-sum of T1. Entries are complex. The index set is ℤ^d; the arrays over ℕ_0^d of the periodic setting (tex:246-247) and N = ∞ are not modeled.

NODE: d-multi-martingale-difference
KIND: definition
TITLE: Family (G_𝐧)_{𝐧∈ℤ^d} that is a martingale difference sequence in each index n_j separately (IsMultiMartingaleDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
PROOF_SOURCE: -
CONTRACT_ID: phase6.d_multi_martingale_difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; Ω a measurable space with a measure μ; 𝒢_j, j < d, filtrations of Ω indexed by ℤ, with no relation between them; E a real normed space; G_𝐧 : Ω → E for 𝐧 ∈ ℤ^d
SOURCE_QUANTIFIERS: ∀ d, 𝒢, μ, G; in the definition ∀ j < d and ∀ 𝐧 ∈ ℤ^d
SOURCE_CONCLUSION: IsMultiMartingaleDifference 𝒢 μ G holds if and only if for every j and 𝐧 the sequence i ↦ G_{𝐧 with n_j replaced by i}, i ∈ ℤ, is a martingale difference sequence for 𝒢_j and μ
CONSTANT_SCOPE: none (definition); for d = 0 the condition is empty
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the condition in each single index
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleDifference.lean:FourierHaarMultipliers.IsMultiMartingaleDifference
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: not a source definition. It is the property of the family λ_𝐧 g_𝐧 that the proof of T5 uses, without product structure. tex:1107-1112 says: for fixed values of the variables other than x_j, a martingale in x_j; here the other indices are fixed, and the sequence is a martingale difference sequence on all of Ω. This generality is needed for T4 (source-findings 15, ruling R41): (ΔH_𝐧 f)_𝐧 has the property for every f ∈ L^p (s-haar-block-md) and is a product system only if f is a product.

NODE: s-sigma-finite-support
KIND: step
TITLE: σ-finite support: a function that vanishes off countably many sets of a σ-algebra of finite measure; partial sums of martingale differences in L^p have this property (MartingaleDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1023-L1023
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1107-L1108
CONTRACT_ID: phase6.s_sigma_finite_support
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space, m_0 a sub-σ-algebra; a function u on Ω with values in a normed abelian group has σ-finite support in m_0 if there are B_k ∈ m_0, k ∈ ℕ, with μ(B_k) < ∞ and u = 0 almost everywhere off ⋃_k B_k (HasSigmaFiniteSupport); in (a), (b), (d) u, the u_i and v have values in normed abelian groups, one for all u_i, possibly another one for v; in (c), (d) (g_n) is a martingale difference sequence for a filtration ℱ and μ with values in a real normed space, and s ⊂ ℤ is finite
SOURCE_QUANTIFIERS: universal in all data, each item with its own hypotheses
SOURCE_CONCLUSION: (a) if countably many functions u_i have σ-finite support in m_0 and, at almost every point, v vanishes as soon as all u_i vanish, then v has σ-finite support in m_0; (b) if u is m_0-measurable up to a null set and ∫ ‖u‖^q dμ < ∞ for some 0 < q < ∞, then u has σ-finite support in m_0; (c) for n ≤ k the function g_n is ℱ_k-measurable up to a null set, hence so are ∑_{n∈s} g_n and ∑_{n∈s} ‖g_n‖² if n ≤ k for all n ∈ s; (d) if 0 < p < ∞, ∫ ‖g_n‖^p dμ < ∞ for all n, n ≤ k for all n ∈ s, and v vanishes at every point where all g_n, n ∈ s, vanish, then v has σ-finite support in ℱ_k
CONSTANT_SCOPE: no constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1023-L1023 | (c): g_n is ℱ_n-measurable and the σ-algebras increase; (d)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleDifference.lean:FourierHaarMultipliers.HasSigmaFiniteSupport
LEAN_NOTE: with HasSigmaFiniteSupport.of_forall_eq_zero, HasSigmaFiniteSupport.of_lintegral_lt_top, IsMartingaleDifference.aestronglyMeasurable, IsMartingaleDifference.hasSigmaFiniteSupport, IsMartingaleDifference.aestronglyMeasurable_sum_lt, IsMartingaleDifference.aestronglyMeasurable_sumsq_lt; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source speaks of a martingale "adapted to the filtration generated by" the sequence (tex:1108). On this filtration Lebesgue measure is in general not σ-finite, so that conditional expectations are not defined (source-findings 17). This step supplies what is needed in their place and makes it unnecessary to assume σ-finiteness (ruling R36).

NODE: s-weighted-jensen
KIND: claim
TITLE: Weighted conditional Jensen inequality (Lemma J): ∫ w‖u‖^r ≤ ∫ w‖u+g‖^r if ∫_A g = 0 for A ∈ m_0 and u, w are m_0-measurable (MartingaleDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1058
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1059
CONTRACT_ID: phase6.s_weighted_jensen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space, m_0 a sub-σ-algebra; E a real Banach space; u : Ω → E m_0-measurable up to a null set and with σ-finite support in m_0 (s-sigma-finite-support); g : Ω → E measurable up to a null set, integrable over every A ∈ m_0 with μ(A) < ∞, with ∫_A g dμ = 0; w : Ω → [0,∞] m_0-measurable up to a null set of the restriction of μ to m_0; r ≥ 1 real
SOURCE_QUANTIFIERS: ∀ Ω, μ, m_0, E, u, g, w, r
SOURCE_CONCLUSION: ∫ w ‖u‖^r dμ ≤ ∫ w ‖u+g‖^r dμ in [0,∞]
CONSTANT_SCOPE: constant 1; both sides may be infinite
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-sigma-finite-support
ROUTES: -
ROUTE_FOR: -
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the hypothesis on u: μ is replaced by its restriction to the support, where it is σ-finite on m_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleDifference.lean:FourierHaarMultipliers.lintegral_mul_enorm_rpow_le_add
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the common tool behind the replacements of (bdg) and of the product Littlewood-Paley inequality; no source counterpart. In a martingale step u is built from the g_n with n < a and g is -g_a (the smooth martingale inequalities; for p ≤ 2 as the pair (-g_a, 0)) or g_a/2, once also g_a (the square function bounds); in s-doob u = ∑_{n≤b} g_n and g = ∑_{n>b} g_n. Proved from the conditional Jensen inequality of Mathlib on sets of finite measure on which u is bounded; the conditional expectation occurs in this proof only.

NODE: s-md-closure
KIND: step
TITLE: Closure properties of martingale difference sequences: linear images, finite sums, ℓ²-valued sequences, omission of terms (MartingaleDifference)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
CONTRACT_ID: phase6.s_md_closure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ℱ a filtration of Ω indexed by ℤ, μ a measure; E, F real normed spaces; (g_n) and (g^i_n) martingale difference sequences for ℱ and μ with values in E
SOURCE_QUANTIFIERS: universal in all data, each item with its own hypotheses
SOURCE_CONCLUSION: the following are martingale difference sequences for ℱ and μ: (a) (L g_n)_n for a bounded real-linear L : E → F, E and F complete; (b) (∑_{i∈S} g^i_n)_n for a finite set S; (c) ((g^i_n)_{i∈ι})_n with values in ℓ²(ι;E) for a finite set ι, E complete; (d) (1_{n∈P} g_n)_n for every P ⊂ ℤ
CONSTANT_SCOPE: no constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (a), (b) and (d) are checked on the two conditions of the definition; (c) follows from (a) for the coordinate embeddings E → ℓ²(ι;E) and (b)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleDifference.lean:FourierHaarMultipliers.IsMartingaleDifference.clm_comp
LEAN_NOTE: with IsMartingaleDifference.finset_sum, IsMartingaleDifference.piLp, IsMartingaleDifference.ite; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The source uses (a)-(c) without mention when it calls G a W-valued martingale (tex:1107-1112). (d) is used in t-t5 to replace the terms of a family in a cube by 0.

NODE: s-doob
KIND: claim
TITLE: Doob's maximal inequality: ∫ sup_b ‖∑_{n∈s, n≤b} g_n‖^p ≤ C ∫ ‖∑_{n∈s} g_n‖^p, 1 < p < ∞ (MartingaleMaximal)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1058
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1059
CONTRACT_ID: phase6.s_doob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p < ∞; (Ω, μ) any measure space; E a real Banach space; (g_n) an E-valued martingale difference sequence for a filtration ℱ with ∫ ‖g_n‖^p dμ < ∞ for all n; s ⊂ ℤ finite
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ [0,∞) ∀ Ω, μ, E, ℱ, (g_n), s
SOURCE_CONCLUSION: ∫ (sup_{b∈ℤ} ‖∑_{n∈s, n≤b} g_n‖)^p dμ ≤ C ∫ ‖∑_{n∈s} g_n‖^p dμ
CONSTANT_SCOPE: C depends on p only (the proof gives (p/(p-1))^p); not on E, ℱ, s or the sequence
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference, s-sigma-finite-support, s-weighted-jensen
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the sums ∑_{n>b} g_n have integral 0 over the sets of ℱ_b of finite measure
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (c), (d): ∑_{n≤b} g_n is ℱ_b-measurable with σ-finite support
EDGE: s-weighted-jensen | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | with r = 1 and w the indicator of the set where b is the first index with ‖∑_{n≤b} g_n‖ > λ; with r = p and w = 1 for the finiteness of the left side
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleMaximal.lean:FourierHaarMultipliers.exists_lintegral_iSup_partialSum_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: (bdg) is an estimate of the maximal function M* (tex:1054-1058); here M* is used only as a tool, in s-smooth-martingale-large and in the two square function nodes, and is bounded by Doob's inequality, proved directly. Finite sums only.

NODE: s-smooth-basics
KIND: step
TITLE: Elementary facts on D-smooth spaces: Hilbert spaces and the scalars are 1-smooth, 1-smooth implies the parallelogram law, D ≥ 1 unless X = 0 (SmoothSpace)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1051
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1051
CONTRACT_ID: phase6.s_smooth_basics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝕜 = ℝ or ℂ; H an inner product space over 𝕜; in (b) H_1 a real normed space; in (c), (d) X a normed abelian group
SOURCE_QUANTIFIERS: universal in all data, each item with its own hypotheses
SOURCE_CONCLUSION: (a) H is 1-smooth, in particular 𝕜 is; (b) if H_1 is 1-smooth then ‖x+y‖² + ‖x-y‖² = 2‖x‖² + 2‖y‖² for all x, y ∈ H_1; (c) if X is D-smooth with D ≥ 0 and X contains some y ≠ 0, then D ≥ 1; (d) if X is 0-smooth then X = 0
CONSTANT_SCOPE: none (exact)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-smooth-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1051-L1051 | the inequality for suitable x and y; for (b) also for x+y and x-y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothSpace.lean:FourierHaarMultipliers.isSmoothSpace_one_of_innerProductSpace
LEAN_NOTE: with isSmoothSpace_one_rclike, IsSmoothSpace.parallelogram, IsSmoothSpace.one_le, isSmoothSpace_zero_eq; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: (a) is the sentence of the source, with equality. (b)-(d) are not in the source: (b) replaces the inner product in the two square function nodes, so that they apply to every 1-smooth space; (c) is used for p ≥ 2 and (d) for p ≤ 2 in the smooth martingale inequality.

NODE: s-finite-l2-smooth
KIND: step
TITLE: Lemma ell2smooth for finite index sets: if X is D-smooth then so is ℓ²(ι;X), ι finite (SmoothSpace)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1060-L1062
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1063-L1070
CONTRACT_ID: phase6.s_finite_l2_smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D ∈ ℝ; X a normed abelian group that is D-smooth; ι a finite set; ℓ²(ι;X) is the set of families (x_i)_{i∈ι} with the norm (∑_i ‖x_i‖²)^{1/2} (PiLp 2)
SOURCE_QUANTIFIERS: ∀ ι, X, D
SOURCE_CONCLUSION: ℓ²(ι;X) is D-smooth
CONSTANT_SCOPE: the same D
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-smooth-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1063-L1070 | the inequality in X, summed over the coordinates
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothSpace.lean:FourierHaarMultipliers.IsSmoothSpace.piLp_two
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The form of l-ell2smooth that the proof of T5 uses, since all sums are finite there (s-multi-smooth). It is proved directly and not deduced from l-ell2smooth: ℓ²(ι;X) is another type in Lean (PiLp instead of lp).

NODE: s-even-lq-smooth
KIND: claim
TITLE: ℓ^{2m} over a finite set is √(2m-1)-smooth, m ≥ 1 (SmoothSpace)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1053
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1053
CONTRACT_ID: phase6.s_even_lq_smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m ≥ 1 an integer; ι a finite set; ℓ^{2m}(ι;ℂ) the space of complex families (x_i)_{i∈ι} with the norm (∑_i ‖x_i‖^{2m})^{1/(2m)}
SOURCE_QUANTIFIERS: ∀ m, ι
SOURCE_CONCLUSION: ℓ^{2m}(ι;ℂ) is √(2m-1)-smooth
CONSTANT_SCOPE: the constant √(2m-1) = √(q-1) for q = 2m does not depend on the number of elements of ι
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-smooth-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1051-L1053 | the inequality to be proved
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothSpace.lean:FourierHaarMultipliers.isSmoothSpace_piLp_even
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source cites Ball, Carlen and Lieb for ℓ^q with every real q ≥ 2 and for the optimality of q-1; even exponents and finite sets suffice for T8 (s-multi-maximal), and optimality is not needed (ruling R42). Proof: for complex numbers ‖x+y‖^{2m} + ‖x-y‖^{2m} ≤ 2(‖x‖² + (2m-1)‖y‖²)^m; by the parallelogram law and the convexity of t ↦ t^m the left side is at most (‖x‖+‖y‖)^{2m} + (‖x‖-‖y‖)^{2m}, and then binomial coefficients are compared. From this, for families, by Minkowski's inequality in ℓ^m and the convexity of t ↦ t^m.

NODE: l-ell2smooth
KIND: lemma
TITLE: Lemma ell2smooth: if X is D-smooth then so is ℓ²(X), with the same constant D (isSmoothSpace_lp_two)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1060-L1062
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1063-L1070
CONTRACT_ID: paper.l_ell2smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D ∈ ℝ; X a normed abelian group that is D-smooth; ι any index set; ℓ²(ι;X) the space of families with ∑_i ‖x_i‖² < ∞ (lp (fun _ : ι ↦ X) 2)
SOURCE_QUANTIFIERS: ∀ ι, X, D
SOURCE_CONCLUSION: ℓ²(ι;X) is D-smooth
CONSTANT_SCOPE: the same D
FROZEN_FILE: FourierHaarMultipliers/Frozen/SmoothSpaceLpTwo.lean
FROZEN_DECL: FourierHaarMultipliers.isSmoothSpace_lp_two
FROZEN_ANCHOR_ID: ell2smooth_v1
FROZEN_ABI_SHA256: 6321f6482bb7b24269f945171644d6edc69fa0397a74428202df72979bda3f96
DEPS: d-smooth-space
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1063-L1070 | hypothesis and conclusion; the inequality is summed over the coordinates
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/SmoothSpaceLpTwo.lean:FourierHaarMultipliers.isSmoothSpace_lp_two
LEAN_NOTE: sealed anchor ell2smooth_v1, provider FourierHaarMultipliers.Internal.SmoothSpaceLpTwo; with IsSmoothSpace.lp_two; orchestrator-verified build and axiom audit 2026-12-12
NOTE: The proof is that of the source (which writes Z for X at tex:1064-1069, source-findings 20). The proof of T5 here uses the finite form s-finite-l2-smooth, so this root has no consumer.

NODE: s-smooth-martingale-small
KIND: claim
TITLE: Smooth martingale inequality, linear in D, 1 ≤ p ≤ 2: ∫ ‖∑ g_n‖^p ≤ C D^p ∫ (∑ ‖g_n‖²)^{p/2} (SmoothMartingale)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1058
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1059
CONTRACT_ID: phase6.s_smooth_martingale_small
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 ≤ p ≤ 2; (Ω, μ) any measure space; X a real Banach space, D ≥ 0 real, X D-smooth; (g_n) an X-valued martingale difference sequence for a filtration ℱ with ∫ ‖g_n‖^p dμ < ∞ for all n; s ⊂ ℤ finite
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ [0,∞) ∀ Ω, μ, X, D, ℱ, (g_n), s
SOURCE_CONCLUSION: ∫ ‖∑_{n∈s} g_n‖^p dμ ≤ C D^p ∫ (∑_{n∈s} ‖g_n‖²)^{p/2} dμ in [0,∞]
CONSTANT_SCOPE: C depends on p only (the proof gives C = 4); not on X, D, ℱ or s; D enters as the factor D^p
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-smooth-space, d-martingale-difference, s-sigma-finite-support, s-weighted-jensen, s-md-closure, s-smooth-basics
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the inequality for x = ∑_{n<a} g_n and y = g_a
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the conditions at the step n = a
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (c), (d): the sums over n < a are ℱ_{a-1}-measurable with σ-finite support
EDGE: s-weighted-jensen | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | in the space X ⊕ ℝ with the ℓ² norm, for u = (∑_{n<a} g_n, D(∑_{n<a} ‖g_n‖²)^{1/2}) and the difference (-g_a, 0), with r = p and w = 1
EDGE: s-md-closure | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (a): (-g_n, 0) is a martingale difference sequence
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (d): the case D = 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothMartingale.lean:FourierHaarMultipliers.exists_lintegral_smooth_sum_le_of_le_two
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: with s-smooth-martingale-large it takes the place of (bdg), cited from Zorin-Kranich and Pisier (tex:1053-1059). The left side has the sum itself and not the maximal function M*, which is all that the proof of T5 uses (tex:1094). Induction over s, adding the largest index; the concavity of t ↦ t^{p/2}. No maximal inequality is needed.

NODE: s-smooth-martingale-large
KIND: claim
TITLE: Smooth martingale inequality, linear in D, 2 ≤ p < ∞: ∫ ‖∑ g_n‖^p ≤ C D^p ∫ (∑ ‖g_n‖²)^{p/2} (SmoothMartingaleLarge)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1058
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1059
CONTRACT_ID: phase6.s_smooth_martingale_large
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 ≤ p < ∞; (Ω, μ) any measure space; X a real Banach space, D ≥ 0 real, X D-smooth; (g_n) an X-valued martingale difference sequence for a filtration ℱ with ∫ ‖g_n‖^p dμ < ∞ for all n; s ⊂ ℤ finite
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ [0,∞) ∀ Ω, μ, X, D, ℱ, (g_n), s
SOURCE_CONCLUSION: ∫ ‖∑_{n∈s} g_n‖^p dμ ≤ C D^p ∫ (∑_{n∈s} ‖g_n‖²)^{p/2} dμ in [0,∞]
CONSTANT_SCOPE: C depends on p only; not on X, D, ℱ or s; D enters as the factor D^p
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-smooth-space, d-martingale-difference, s-sigma-finite-support, s-weighted-jensen, s-md-closure, s-doob, s-smooth-basics
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | used in the pointwise inequality (‖x+y‖^p + ‖x-y‖^p)/2 ≤ ‖x‖^p + K D²‖y‖²(‖x‖ + D‖y‖)^{p-2}, D ≥ 1
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the conditions at the step n = a
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (c), (d): the sums over n < a are ℱ_{a-1}-measurable with σ-finite support
EDGE: s-weighted-jensen | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | ∫ ‖∑_{n<a} g_n‖^p ≤ ∫ ‖∑_{n<a} g_n - g_a‖^p
EDGE: s-md-closure | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (a): (-g_n) is a martingale difference sequence
EDGE: s-doob | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | the maximal partial sum in the summed inequality ∫ ‖∑ g_n‖^p ≤ C D² ∫ (∑‖g_n‖²)(M* + D(∑‖g_n‖²)^{1/2})^{p-2}
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1053-L1059 | (c): D ≥ 1 unless X = 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/SmoothMartingaleLarge.lean:FourierHaarMultipliers.exists_lintegral_smooth_sum_le_of_two_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the second half of the replacement of (bdg) (tex:1053-1059), see s-smooth-martingale-small; the two ranges overlap at p = 2. After summing the pointwise inequality over the steps the term with ‖∑ g_n‖_p is absorbed by Young's inequality, which is possible because the norm is finite.

NODE: s-square-function-small
KIND: claim
TITLE: Martingale square function bound, 1 < p ≤ 2: ∫ (∑ ‖g_n‖²)^{p/2} ≤ C ∫ ‖∑ g_n‖^p in a Hilbert space (MartingaleSquareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1125-L1128
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1125-L1128
CONTRACT_ID: phase6.s_square_function_small
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < p ≤ 2; (Ω, μ) any measure space; H a real Banach space that is 1-smooth; (g_n) an H-valued martingale difference sequence for a filtration ℱ with ∫ ‖g_n‖^p dμ < ∞ for all n; s ⊂ ℤ finite
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ [0,∞) ∀ Ω, μ, H, ℱ, (g_n), s
SOURCE_CONCLUSION: ∫ (∑_{n∈s} ‖g_n‖²)^{p/2} dμ ≤ C ∫ ‖∑_{n∈s} g_n‖^p dμ
CONSTANT_SCOPE: C depends on p only; not on H, ℱ or s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference, d-smooth-space, s-smooth-basics, s-sigma-finite-support, s-weighted-jensen, s-doob
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the conditions at the step n = a; passage to ℱ_n-measurable versions
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the hypothesis on H, with D = 1
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | (b): the parallelogram law, from which the two-point inequality with the constant p(p-1)/4 is proved
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | (d): the sums over n < a have σ-finite support
EDGE: s-weighted-jensen | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | ∫ ‖∑_{n<a} g_n‖^p ≤ ∫ ‖∑_{n<a} g_n + g_a/2‖^p
EDGE: s-doob | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | ∫ (M*)^p ≤ C ∫ ‖∑ g_n‖^p for the maximal partial sum M*; used for p < 2, after Hölder's inequality has bounded ∫ (∑‖g_n‖²)^{p/2} by powers of ∫ (∑‖g_n‖²)(M*)^{p-2} ≤ C ∫ ‖∑ g_n‖^p and of ∫ (M*)^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleSquareFunction.lean:FourierHaarMultipliers.exists_lintegral_square_le_of_le_two
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: with s-square-function-large and the induction in s-multi-smooth it takes the place of "the product Littlewood-Paley inequality for real-valued martingales" (tex:1128), which the source uses without reference. The two-point inequality is proved here for real normed spaces with the parallelogram law; s-two-point (Phase 3), which is for complex inner product spaces, is not used. Hilbert space values are needed for the induction over the parameters.

NODE: s-square-function-large
KIND: claim
TITLE: Martingale square function bound, 2 ≤ p < ∞: ∫ (∑ ‖g_n‖²)^{p/2} ≤ C ∫ ‖∑ g_n‖^p in a Hilbert space (MartingaleSquareFunction)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1125-L1128
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1125-L1128
CONTRACT_ID: phase6.s_square_function_large
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 ≤ p < ∞; (Ω, μ) any measure space; H a real Banach space that is 1-smooth; (g_n) an H-valued martingale difference sequence for a filtration ℱ with ∫ ‖g_n‖^p dμ < ∞ for all n; s ⊂ ℤ finite
SOURCE_QUANTIFIERS: ∀ p ∃ C ∈ [0,∞) ∀ Ω, μ, H, ℱ, (g_n), s
SOURCE_CONCLUSION: ∫ (∑_{n∈s} ‖g_n‖²)^{p/2} dμ ≤ C ∫ ‖∑_{n∈s} g_n‖^p dμ
CONSTANT_SCOPE: C depends on p only; not on H, ℱ or s (the proof gives C = 2 for p = 2)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference, d-smooth-space, s-smooth-basics, s-sigma-finite-support, s-weighted-jensen, s-doob
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the conditions at each step; passage to ℱ_n-measurable versions
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the hypothesis on H, with D = 1
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | (b): the parallelogram law for ∑_{j<n<a} g_n + g_a/2 and g_a/2
EDGE: s-sigma-finite-support | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | (d): the sums over j < n < a have σ-finite support
EDGE: s-weighted-jensen | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | with r = 2 and an ℱ_j-measurable weight w: ∫ w ∑_{n>j} ‖g_n‖² ≤ 2 ∫ w ‖∑_{n>j} g_n‖²
EDGE: s-doob | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | for p > 2: ∫ (M*)^p ≤ C ∫ ‖∑ g_n‖^p for the maximal partial sum M*, after Hölder's inequality and absorption have turned ∫ S^p ≤ C ∫ S^{p-2}(M*)², S² = ∑‖g_n‖², into ∫ S^p ≤ C ∫ (M*)^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MartingaleSquareFunction.lean:FourierHaarMultipliers.exists_lintegral_square_le_of_two_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: see s-square-function-small. The weights are the increments of S_j^{p-2}; the factor ∫ S^p is absorbed, which is possible because it is finite. For p = 2 the tail estimate with w = 1 is the assertion.

NODE: s-multi-smooth
KIND: claim
TITLE: T5 for finite boxes without product structure: ∫ ‖∑_{𝐧∈I} G_𝐧 c_𝐧‖^p ≤ C D^{dp} ∫ ‖∑_{𝐧∈I} G_𝐧‖^p for a multi-parameter martingale difference family (MultiMartingale)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1072-L1077
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1078-L1129
CONTRACT_ID: phase6.s_multi_smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; (Ω, μ) any measure space; 𝕜 = ℝ or ℂ; X a Banach space over 𝕜, D ≥ 0 real, X D-smooth; 𝒢_j, j < d, filtrations of Ω; (G_𝐧)_{𝐧∈ℤ^d} a 𝕜-valued multi-parameter martingale difference family for 𝒢 and μ, each G_𝐧 measurable up to a null set with ∫ ‖G_𝐧‖^p dμ < ∞; I = I_1 × ⋯ × I_d with I_j ⊂ ℤ finite; c_𝐧 ∈ X with ‖c_𝐧‖ ≤ 1 for all 𝐧
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ Ω, μ, 𝕜, X, D, 𝒢, G, I, c
SOURCE_CONCLUSION: ∫ ‖∑_{𝐧∈I} G_𝐧 c_𝐧‖^p dμ ≤ C D^{dp} ∫ ‖∑_{𝐧∈I} G_𝐧‖^p dμ
CONSTANT_SCOPE: C depends on d and p only; not on X, D, the filtrations, I or c
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-multi-martingale-difference, d-martingale-difference, d-smooth-space, s-smooth-martingale-small, s-smooth-martingale-large, s-square-function-small, s-square-function-large, s-finite-l2-smooth, s-smooth-basics, s-md-closure
ROUTES: -
ROUTE_FOR: -
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the hypothesis on G; split into the first index and the others
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (G_𝐧 c_𝐧) is a martingale difference family in each index
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1072-L1077 | the hypothesis on X
EDGE: s-smooth-martingale-small | Fourier_Haar_Multiplers.tex#S6@L1089-L1120 | the inequality in the first index, p ≤ 2
EDGE: s-smooth-martingale-large | Fourier_Haar_Multiplers.tex#S6@L1089-L1120 | the inequality in the first index, p ≥ 2
EDGE: s-square-function-small | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the square function bound in the first index, p ≤ 2
EDGE: s-square-function-large | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | the square function bound in the first index, p ≥ 2
EDGE: s-finite-l2-smooth | Fourier_Haar_Multiplers.tex#S6@L1113-L1113 | ℓ²(I_1;X) is D-smooth, so the induction hypothesis applies to the family (G_{(i,𝐧')})_{i∈I_1}
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1125-L1128 | (a): the scalars are 1-smooth, so the square function bound applies to G
EDGE: s-md-closure | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (b) for ∑_{𝐧'} G_{(i,𝐧')}, (c) for the ℓ²-valued family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MultiMartingale.lean:FourierHaarMultipliers.exists_multiMartingale_smooth_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT of the proof of T5 for finite sums. Induction on d, for all X at once, of (A_d): ∫ ‖∑_I G_𝐧‖^p ≤ C D^{dp} ∫ (∑_I ‖G_𝐧‖²)^{p/2} for X-valued families, and of (B_d): ∫ (∑_I ‖G_𝐧‖²)^{p/2} ≤ C ∫ ‖∑_I G_𝐧‖^p for families in a 1-smooth space; both are private in Lean. Then (A_d) for G_𝐧 c_𝐧, ‖G_𝐧 c_𝐧‖ ≤ ‖G_𝐧‖, and (B_d). The norms S_j of tex:1079-1084 are the intermediate quantities. No variable is frozen and no Fubini theorem is used: the filtrations live on Ω. The family need not be a product system (source-findings 15).

NODE: s-multi-maximal
KIND: claim
TITLE: T8 for finite boxes without product structure: ∫ sup_k ‖∑_{𝐧∈I} λ_k(𝐧) G_𝐧‖^p ≤ C (1+log N)^{dp/2} ∫ ‖∑_{𝐧∈I} G_𝐧‖^p (MultiMartingale)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1028-L1033
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1130-L1146
CONTRACT_ID: phase6.s_multi_maximal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; (Ω, μ) any measure space; 𝒢_j, j < d, filtrations of Ω; (G_𝐧)_{𝐧∈ℤ^d} a complex multi-parameter martingale difference family for 𝒢 and μ, each G_𝐧 measurable up to a null set with ∫ ‖G_𝐧‖^p dμ < ∞; I = I_1 × ⋯ × I_d with I_j ⊂ ℤ finite; N ≥ 1; Λ ∈ 𝕃_N^d (boundedArrays N d)
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ Ω, μ, 𝒢, G, I, N, Λ
SOURCE_CONCLUSION: ∫ (sup_{k∈ℕ} ‖∑_{𝐧∈I} Λ(k,𝐧) G_𝐧‖)^p dμ ≤ C (1 + log N)^{dp/2} ∫ ‖∑_{𝐧∈I} G_𝐧‖^p dμ
CONSTANT_SCOPE: C depends on d and p only; not on N, Λ, the filtrations or I; log is the natural logarithm
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-bounded-arrays, d-multi-martingale-difference, s-multi-smooth, s-even-lq-smooth
ROUTES: -
ROUTE_FOR: -
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S6@L1131-L1137 | the entries are bounded by 1 and only the rows k < N are not 0
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the hypothesis on G
EDGE: s-multi-smooth | Fourier_Haar_Multiplers.tex#S6@L1141-L1144 | with X = ℓ^{2m} over {0,…,N-1}, D = √(2m-1) and c_𝐧 = e^{-1}(Λ(k,𝐧))_{k<N}
EDGE: s-even-lq-smooth | Fourier_Haar_Multiplers.tex#S6@L1131-L1132 | ℓ^{2m} over N points is √(2m-1)-smooth
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/MultiMartingale.lean:FourierHaarMultipliers.exists_multiMartingale_maximal_le
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: Follows tex:1130-1146 with q = 2m, m = max(1, ⌈(log N)/2⌉), in place of q = max(2, log N): then log N ≤ 2m, so N^{1/(2m)} ≤ e, and 2m-1 ≤ 1 + log N. The factor e^{-1} gives vectors of norm at most 1, as T5 requires (source-findings 18). It is applied to product systems in t-t8 and to (ΔH_𝐧 f)_𝐧 in s-haar-log-upper.

NODE: d-coord-filtration
KIND: definition
TITLE: The filtration of ℝ^d given by ℱ_n in the variable x_j and all Borel sets in the other variables (coordFiltration)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1107-L1108
PROOF_SOURCE: -
CONTRACT_ID: phase6.d_coord_filtration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; j < d; ℱ = (ℱ_n)_{n∈ℤ} a filtration of the Borel sets of ℝ
SOURCE_QUANTIFIERS: ∀ d, j, ℱ, n
SOURCE_CONCLUSION: coordFiltration ℱ j n is the product σ-algebra on ℝ^d with the factor ℱ_n in the coordinate j and the Borel σ-algebra in every other coordinate; these σ-algebras increase with n and consist of Borel sets of ℝ^d
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ProductFiltration.lean:FourierHaarMultipliers.coordFiltration
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT: the source fixes the variables other than x_j and uses the filtration generated by {g^{(j)}_n} (tex:1107-1108); here the filtration lives on ℝ^d and ℱ_j is any filtration for which (g^{(j)}_n) is a martingale difference sequence (source-findings 17).

NODE: s-product-system-md
KIND: step
TITLE: A product system of martingale difference sequences in L^p is a multi-parameter martingale difference family in L^p(ℝ^d) (ProductFiltration)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
CONTRACT_ID: phase6.s_product_system_md
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; p ∈ [1,∞]; 𝕜 = ℝ or ℂ; ℱ_j, j < d, filtrations of the Borel sets of ℝ; (g^{(j)}_n)_n for each j a 𝕜-valued martingale difference sequence for ℱ_j and Lebesgue measure; g^{(j)}_n ∈ L^p(ℝ) for all j, n; g_𝐧 = productSystem g 𝐧
SOURCE_QUANTIFIERS: ∀ d, p, 𝕜, ℱ, g; (a) ∀ 𝐧
SOURCE_CONCLUSION: (a) g_𝐧 ∈ L^p(ℝ^d) (for this the martingale property is not needed); (b) (g_𝐧)_𝐧 is a multi-parameter martingale difference family for the filtrations coordFiltration ℱ_j j, j < d, and Lebesgue measure on ℝ^d
CONSTANT_SCOPE: no constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-product-system, d-martingale-difference, d-multi-martingale-difference, d-coord-filtration
ROUTES: -
ROUTE_FOR: -
EDGE: d-product-system | Fourier_Haar_Multiplers.tex#S6@L1023-L1027 | g_𝐧 is g^{(j)}_{n_j}(x_j) times a function of the other variables
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the hypothesis on the factors, and the conditions to be checked for g_𝐧
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the conclusion (b)
EDGE: d-coord-filtration | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the filtrations in (b); the sections in x_j of a set of coordFiltration ℱ_j j n are in ℱ_{j,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ProductFiltration.lean:FourierHaarMultipliers.isMultiMartingaleDifference_productSystem
LEAN_NOTE: with memLp_productSystem; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The formal version of "for fixed values of the variables other than x_j, G is a one-dimensional martingale in x_j" (tex:1107-1112). Proof by Fubini's theorem on sections, almost all of which have finite measure.

NODE: t-t5
KIND: theorem
TITLE: Theorem T5: ‖∑ λ_𝐧 g_𝐧‖_{L^p(ℝ^d,X)} ≲ D^d ‖∑ g_𝐧‖_{L^p(ℝ^d)} for a D-smooth Banach space X and a product martingale difference system (exists_productSystem_smooth_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1072-L1077
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1078-L1129
CONTRACT_ID: paper.t_T5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; 𝕜 = ℝ or ℂ; X a Banach space over 𝕜, D ≥ 0 real, X D-smooth; for each j < d a filtration ℱ_j of the Borel sets of ℝ and a 𝕜-valued martingale difference sequence (g^{(j)}_n)_{n∈ℤ} for ℱ_j and Lebesgue measure, with g^{(j)}_n ∈ L^p(ℝ); g_𝐧 the product system; f ∈ L^p(ℝ^d) with ‖f - ∑_{𝐧∈[-N,N]^d} g_𝐧‖_p → 0 as N → ∞; λ_𝐧 ∈ X, 𝐧 ∈ ℤ^d, with ‖λ_𝐧‖ ≤ 1
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ 𝕜, X, D, ℱ, g, f, λ ∃ F
SOURCE_CONCLUSION: there is F ∈ L^p(ℝ^d;X) with ‖F - ∑_{𝐧∈s} λ_𝐧 g_𝐧‖_p → 0 along the finite sets s ⊂ ℤ^d ordered by inclusion, and ‖F‖_p ≤ C D^d ‖f‖_p
CONSTANT_SCOPE: C depends on d and p only; not on X, D, the filtrations, g or λ (ruling R38)
FROZEN_FILE: FourierHaarMultipliers/Frozen/ProductSystemSmooth.lean
FROZEN_DECL: FourierHaarMultipliers.exists_productSystem_smooth_le
FROZEN_ANCHOR_ID: t5_v1
FROZEN_ABI_SHA256: bd0afcf8d9f6a9a4d9ca8af5cbda7662d659887d77e66f742f2973aa8825ad12
DEPS: d-smooth-space, d-martingale-difference, d-product-system, d-multi-martingale-difference, s-product-system-md, s-multi-smooth, s-md-closure
ROUTES: -
ROUTE_FOR: -
EDGE: d-smooth-space | Fourier_Haar_Multiplers.tex#S6@L1072-L1077 | the hypothesis on X
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1072-L1077 | the hypothesis on the factors g^{(j)}
EDGE: d-product-system | Fourier_Haar_Multiplers.tex#S6@L1072-L1077 | the functions g_𝐧
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | the family with the terms in a cube replaced by 0 is again of this type, checked index by index
EDGE: s-product-system-md | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (g_𝐧) is a multi-parameter martingale difference family in L^p(ℝ^d)
EDGE: s-multi-smooth | Fourier_Haar_Multiplers.tex#S6@L1078-L1129 | the inequality for finite sums, applied to (g_𝐧) with the terms in a cube replaced by 0
EDGE: s-md-closure | Fourier_Haar_Multiplers.tex#S6@L1103-L1112 | (d): the family (1_{𝐧∉A} g_𝐧) for a cube A
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/ProductSystemSmooth.lean:FourierHaarMultipliers.exists_productSystem_smooth_le
LEAN_NOTE: sealed anchor t5_v1, provider FourierHaarMultipliers.Internal.ProductSystemSmooth; with productSystem_smooth_bound; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Rulings R37, R38: the range of p is not given in the source, and the sense of the infinite sums is not either (source-findings 17); the sum f is the limit over cubes, a hypothesis, and unconditional convergence of ∑ λ_𝐧 g_𝐧 is a conclusion. It follows from s-multi-smooth for the family 1_{𝐧∉[-N,N]^d} g_𝐧, which makes the sums Cauchy; this step has no counterpart in the source. l-ell2smooth is used in its finite form s-finite-l2-smooth, inside s-multi-smooth.

NODE: t-t8
KIND: theorem
TITLE: Theorem T8: ‖max_{k≤N} ‖∑ λ_k(𝐧) g_𝐧‖‖_p ≲ (1+log N)^{d/2} ‖∑ g_𝐧‖_p for a product martingale difference system and Λ ∈ 𝕃_N^d (exists_productSystem_maximal_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1028-L1033
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1130-L1146
CONTRACT_ID: paper.t_T8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; for each j < d a filtration ℱ_j of the Borel sets of ℝ and a complex martingale difference sequence (g^{(j)}_n)_{n∈ℤ} for ℱ_j and Lebesgue measure, with g^{(j)}_n ∈ L^p(ℝ); g_𝐧 the product system; f ∈ L^p(ℝ^d) with ‖f - ∑_{𝐧∈[-N',N']^d} g_𝐧‖_p → 0 as N' → ∞; N ≥ 1; Λ ∈ 𝕃_N^d (boundedArrays N d)
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ ℱ, g, f, N, Λ ∃ (F_k)_{k∈ℕ}
SOURCE_CONCLUSION: there are F_k ∈ L^p(ℝ^d), k ∈ ℕ, with ‖F_k - ∑_{𝐧∈s} Λ(k,𝐧) g_𝐧‖_p → 0 along the finite sets s ⊂ ℤ^d for every k, and ‖sup_{k∈ℕ} ‖F_k‖‖_p ≤ C (1 + log N)^{d/2} ‖f‖_p
CONSTANT_SCOPE: C depends on d and p only; not on N, Λ, the filtrations or g; log is the natural logarithm; the rows k ≥ N are 0, so the supremum is the maximum over N rows
FROZEN_FILE: FourierHaarMultipliers/Frozen/ProductSystemMaximal.lean
FROZEN_DECL: FourierHaarMultipliers.exists_productSystem_maximal_le
FROZEN_ANCHOR_ID: t8_v1
FROZEN_ABI_SHA256: 94d19ca5d409e7e05f7399af1110742ae2455081bde28d98f642cf2537b182f6
DEPS: d-martingale-difference, d-product-system, d-bounded-arrays, s-product-system-md, s-multi-maximal, t-t5, s-smooth-basics, s-weak-norm
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1028-L1033 | the hypothesis on the factors g^{(j)}
EDGE: d-product-system | Fourier_Haar_Multiplers.tex#S6@L1028-L1033 | the functions g_𝐧
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S6@L1028-L1033 | Λ ∈ 𝕃_N^d
EDGE: s-product-system-md | Fourier_Haar_Multiplers.tex#S6@L1135-L1137 | (g_𝐧) is a multi-parameter martingale difference family in L^p(ℝ^d)
EDGE: s-multi-maximal | Fourier_Haar_Multiplers.tex#S6@L1141-L1145 | the inequality for the sums over the cubes
EDGE: t-t5 | Fourier_Haar_Multiplers.tex#S6@L1141-L1141 | with X = ℂ and D = 1 for each row: the sums ∑ Λ(k,𝐧) g_𝐧 converge unconditionally
EDGE: s-smooth-basics | Fourier_Haar_Multiplers.tex#S6@L1141-L1141 | (a): ℂ is 1-smooth
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S6@L1141-L1145 | (f): the maximal bound passes to the limit of the sums over the cubes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/ProductSystemMaximal.lean:FourierHaarMultipliers.exists_productSystem_maximal_le
LEAN_NOTE: sealed anchor t8_v1, provider FourierHaarMultipliers.Internal.ProductSystemMaximal; with productSystem_maximal_bound; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Rulings R37, R39, R41. In the source T8 is T5 with X = ℓ^q_N. Here that argument is in s-multi-maximal, for finite sums; T5 itself is used only for the convergence of the rows. T8 is not used in the proof of T4: for d ≥ 2 the functions ΔH_𝐧 f are in general not a product system (source-findings 15), and t-t4 goes through s-multi-maximal.

NODE: s-dyadic-filtration
KIND: step
TITLE: The dyadic filtration of ℝ: ℱ_n is generated by the dyadic intervals of length 2^{-n} (HaarMartingale)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L213
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L213
CONTRACT_ID: phase6.s_dyadic_filtration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ∈ ℤ; dyadicFiltration n is the σ-algebra of the preimages of subsets of ℤ under x ↦ ⌊2^n x⌋; I_n(x) the dyadic interval of length 2^{-n} containing x
SOURCE_QUANTIFIERS: ∀ n; (b) ∀ A ⊂ ℝ; (c) ∀ topological spaces Y and h : ℝ → Y
SOURCE_CONCLUSION: (a) (dyadicFiltration n)_{n∈ℤ} is a filtration of the Borel sets of ℝ; (b) A ∈ dyadicFiltration n if and only if A = {x : ⌊2^n x⌋ ∈ S} for some S ⊂ ℤ, that is, A is a union of dyadic intervals of length 2^{-n}; (c) if h(y) = h(x) for all x and all y ∈ I_n(x), then h is strongly dyadicFiltration n-measurable
CONSTANT_SCOPE: no constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S1@L211-L213 | the hypothesis of (c): h is constant on each I_n(x)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarMartingale.lean:FourierHaarMultipliers.dyadicFiltration
LEAN_NOTE: with measurableSet_dyadicFiltration_iff, stronglyMeasurable_dyadicFiltration; orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: The source calls the Haar blocks "a product martingale decomposition" (tex:212-213) and does not name the filtration.

NODE: s-haar-block-md
KIND: claim
TITLE: (ΔH_𝐧 f)_𝐧 is a multi-parameter martingale difference family for every f ∈ L^p(ℝ^d), 1 < p < ∞ (HaarMartingale)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L213
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1147
CONTRACT_ID: phase6.s_haar_block_md
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; f ∈ L^p(ℝ^d), not assumed to be a product of functions of one variable
SOURCE_QUANTIFIERS: ∀ d, p, f
SOURCE_CONCLUSION: (ΔH_𝐧 f)_{𝐧∈ℤ^d} (haarBlock 𝐧 f) is a multi-parameter martingale difference family for the filtrations coordFiltration dyadicFiltration j, j < d, and Lebesgue measure on ℝ^d
CONSTANT_SCOPE: no constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-multi-martingale-difference, d-martingale-difference, d-haar-block, d-coord-filtration, s-dyadic-filtration, c-haar-block-expansion, s-product-system-md, d-product-system, d-haar-function, d-haar-mother, d-dyadic-interval
ROUTES: -
ROUTE_FOR: -
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | the conclusion
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | checked for the one-variable Haar functions h_{n-1,k}, n ∈ ℤ
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S1@L211-L213 | the functions ΔH_𝐧 f
EDGE: d-coord-filtration | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | the filtrations on ℝ^d
EDGE: s-dyadic-filtration | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | (b), (c): the filtration in one variable
EDGE: c-haar-block-expansion | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤}, a sum with at most one term ≠ 0 at each point
EDGE: s-product-system-md | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | for the functions h_{𝐧-𝟏,𝐤}, 𝐤 fixed, which form a product system
EDGE: d-product-system | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | h_{𝐧-𝟏,𝐤} is the product system of the functions h_{n-1,k_j}
EDGE: d-haar-function | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | h_{𝐧,𝐤} as a product of functions of one variable
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | h_{n-1,k} is constant on dyadic intervals of length 2^{-n}, with mean 0 on those of length 2^{-n+1}; at most one 𝐤 has h_{𝐧,𝐤}(x) ≠ 0
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | the level sets of ⌊2^n x⌋ are dyadic intervals, of measure 2^{-n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/HaarMartingale.lean:FourierHaarMultipliers.isMultiMartingaleDifference_haarBlock
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: SOURCE_GAP: tex:1147 deduces the upper bound of T4 from T8, which is stated for product systems; for d ≥ 2 and general f the family (ΔH_𝐧 f) is not one (source-findings 15). This step and the form s-multi-maximal of T8 close the gap. The sum over 𝐤 is interchanged with the integral by dominated convergence. The one-variable statement for f ∈ L^p(ℝ), 1 ≤ p < ∞ (isMartingaleDifference_haarDifference) is proved in the same module and not used.

NODE: s-haar-log-upper
KIND: claim
TITLE: Upper bound (t4): ‖ℋ*_Λ f‖_p ≤ C (1+log N)^{d/2} ‖f‖_p for every Λ ∈ 𝕃_N^d (LogUpperBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1017-L1021
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1147
CONTRACT_ID: phase6.s_haar_log_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; N ≥ 1; Λ ∈ 𝕃_N^d (boundedArrays N d); f ∈ L^p(ℝ^d)
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ N, Λ, f
SOURCE_CONCLUSION: eLpNorm (maximalSum Λ (ΔH_· f)) p ≤ C (1 + log N)^{d/2} eLpNorm f p
CONSTANT_SCOPE: C depends on d and p only; not on N or Λ; log is the natural logarithm
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-bounded-arrays, d-maximal-sum, d-haar-block, s-haar-block-md, s-multi-maximal, c-haar-resolution, s-weak-norm
ROUTES: -
ROUTE_FOR: -
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S6@L1017-L1021 | Λ ∈ 𝕃_N^d
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S6@L1017-L1021 | ℋ*_Λ f = maximalSum Λ (ΔH_· f)
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S6@L1017-L1021 | the blocks ΔH_𝐧 f
EDGE: s-haar-block-md | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | (ΔH_𝐧 f) is a multi-parameter martingale difference family
EDGE: s-multi-maximal | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | the inequality for the sums over the cubes [-L,L]^d
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | the sums over the cubes converge in L^p: ∑ ΔH_𝐧 f = f and ∑ Λ(k,𝐧) ΔH_𝐧 f for each k
EDGE: s-weak-norm | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | (f): the maximal bound passes to the limit L → ∞
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/LogUpperBound.lean:FourierHaarMultipliers.exists_maximalSum_haarBlock_le_log
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT of "the upper bound follows from T8" (tex:1147), see s-haar-block-md. Proved for N ≥ 1; T4 uses N ≥ 2.

NODE: s-rademacher-lower
KIND: claim
TITLE: Lower bound for ℋ*_Λ: for every N ≥ 2 some Λ ∈ 𝕃_N^d with entries 0 and 1 and some f ≠ 0 satisfy (1+log N)^{d/2} ‖f‖_p ≤ C ‖ℋ*_Λ f‖_p (RademacherExample)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1021-L1021
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1195
CONTRACT_ID: phase6.s_rademacher_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞; N ≥ 2
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ [0,∞) ∀ N ≥ 2 ∃ Λ, f
SOURCE_CONCLUSION: there are Λ ∈ 𝕃_N^d (boundedArrays N d) with Λ(k,𝐧) ∈ {0,1} for all k, 𝐧, and f ∈ L^p(ℝ^d), f ≠ 0, with (1 + log N)^{d/2} eLpNorm f p ≤ C · eLpNorm (maximalSum Λ (ΔH_· f)) p
CONSTANT_SCOPE: C depends on d and p only; not on N; Λ and f depend on N, d and p; log is the natural logarithm
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-bounded-arrays, d-maximal-sum, d-haar-block, c-haar-resolution, d-tensor-haar-difference, d-haar-difference, d-haar-average, d-dyadic-interval, s-dyadic-avg-hilbert, s-haar-lp-lower, s-haar-block-ops
ROUTES: -
ROUTE_FOR: -
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S6@L1170-L1177 | Λ has at most N rows with entries bounded by 1
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S6@L1148-L1152 | the value of ℋ*_Λ f at a point is the supremum over the rows
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S6@L1177-L1181 | the blocks ΔH_𝐧 f
EDGE: c-haar-resolution | Fourier_Haar_Multiplers.tex#S6@L1177-L1181 | (a): ΔH_𝐧 f is the iterated one-dimensional difference a.e.; (b): ∑ ΔH_𝐧 f = f for the row ≡ 1
EDGE: d-tensor-haar-difference | Fourier_Haar_Multiplers.tex#S6@L1177-L1181 | ΔH_𝐧 of a product F(x_1)⋯F(x_d) is the product of the ΔH_{n_j}F(x_j)
EDGE: d-haar-difference | Fourier_Haar_Multiplers.tex#S6@L1170-L1175 | ΔH_n on one-dimensional functions, its linearity
EDGE: d-haar-average | Fourier_Haar_Multiplers.tex#S6@L1170-L1175 | the averages of the Rademacher function r_l: H_l r_l = r_l and H_{l-1} r_l = 0
EDGE: d-dyadic-interval | Fourier_Haar_Multiplers.tex#S6@L1170-L1175 | r_l is constant on the dyadic intervals of length 2^{-l} and changes sign between the halves of those of length 2^{-l+1}
EDGE: s-dyadic-avg-hilbert | Fourier_Haar_Multiplers.tex#S6@L1170-L1175 | (i), (v): ΔH_n r_l = ΔH_nΔH_l r_l = δ_{nl} r_l
EDGE: s-haar-lp-lower | Fourier_Haar_Multiplers.tex#S6@L1187-L1193 | for H = ℂ and G_n = r_n: ‖r_1 + ⋯ + r_m‖_p ≤ C√m (Khintchine's inequality)
EDGE: s-haar-block-ops | Fourier_Haar_Multiplers.tex#S6@L1148-L1148 | ΔH_𝐧 0 = 0, to see that f ≠ 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/RademacherExample.lean:FourierHaarMultipliers.exists_boundedArrays_haarBlock_ge_log
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-12
NOTE: REPLACEMENT of tex:1147-1169 (the theorem of Nikishin and Ul'yanov for p = 2 and Marcinkiewicz interpolation for p ≠ 2), source-findings 16; the tensorization follows tex:1170-1195. F = r_1 + ⋯ + r_m with the Rademacher functions r_l on [0,1), f(𝐱) = F(x_1)⋯F(x_d), and the (2^m)^d ≤ N rows are indexed by d-tuples of subsets of {1,…,m}, m = ⌊log_2 N / d⌋; at every point of [0,1)^d some row gives at least (m/2)^d. For N < 2^d or d = 0 one row ≡ 1. The blueprint obtains Khintchine's inequality from the smooth martingale inequality; the Lean proof takes it from s-haar-lp-lower, and the Lean is followed. Fubini for product functions is proved inside the module.

NODE: t-t4
KIND: theorem
TITLE: Theorem T4: max_{Λ∈𝕃_N^d} ‖ℋ*_Λ‖ ∼ max_{Λ∈𝕃_N^d} ‖𝒯*_Λ‖ ∼ (1+log N)^{d/2} on L^p(ℝ^d) (maximalSum_boundedArrays_equiv_log)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S1@L248-L255
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1195
CONTRACT_ID: paper.t_T4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; 1 < p < ∞ (Fact (1 ≤ p)); T : LpFamily d p with IsBlockMultiplier 𝐧 (T 𝐧) for every 𝐧, that is, T_𝐧 = 𝒯_𝐧; N ≥ 2; in (iii) A ∈ [0,∞]
SOURCE_QUANTIFIERS: ∀ d, p ∃ C ∈ ℝ≥0 ∀ T ∀ N ≥ 2: (i), (ii) ∀ Λ ∈ 𝕃_N^d ∀ f; (iii) ∃ Λ ∈ 𝕃_N^d ∀ A, two implications, each with a hypothesis for all f
SOURCE_CONCLUSION: (i) for every Λ ∈ 𝕃_N^d and f ∈ L^p: eLpNorm (maximalSum Λ (ΔH_· f)) p ≤ C (1 + log N)^{d/2} eLpNorm f p; (ii) the same for maximalSum Λ (T_· f); (iii) there is Λ ∈ 𝕃_N^d with Λ(k,𝐧) ∈ {0,1} for all k, 𝐧 such that for every A: if eLpNorm (maximalSum Λ (ΔH_· f)) p ≤ A · eLpNorm f p for all f then (1 + log N)^{d/2} ≤ C · A, and if eLpNorm (maximalSum Λ (T_· f)) p ≤ A · eLpNorm f p for all f then (1 + log N)^{d/2} ≤ C · A
CONSTANT_SCOPE: C depends on d and p only; not on T, N or Λ; the same C in all clauses and the same Λ for both operators in (iii) (ruling R40); log is the natural logarithm
FROZEN_FILE: FourierHaarMultipliers/Frozen/LogarithmicBound.lean
FROZEN_DECL: FourierHaarMultipliers.maximalSum_boundedArrays_equiv_log
FROZEN_ANCHOR_ID: t4_v1
FROZEN_ABI_SHA256: b827d6a67cccd210c5e85663e1f5114803406d5700e6c4ec1b3969d19cba6e04
DEPS: d-bounded-arrays, d-maximal-sum, d-haar-block, d-block-multiplier, d-lp-family, s-haar-log-upper, s-rademacher-lower, t-t1
ROUTES: -
ROUTE_FOR: -
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S1@L248-L255 | the set 𝕃_N^d
EDGE: d-maximal-sum | Fourier_Haar_Multiplers.tex#S1@L248-L255 | ℋ*_Λ and 𝒯*_Λ
EDGE: d-haar-block | Fourier_Haar_Multiplers.tex#S1@L248-L255 | the blocks ΔH_𝐧 defining ℋ*_Λ
EDGE: d-block-multiplier | Fourier_Haar_Multiplers.tex#S1@L248-L255 | T 𝐧 is the multiplier 𝒯_𝐧
EDGE: d-lp-family | Fourier_Haar_Multiplers.tex#S1@L248-L255 | T is a family of operators on L^p
EDGE: s-haar-log-upper | Fourier_Haar_Multiplers.tex#S6@L1147-L1147 | clause (i)
EDGE: s-rademacher-lower | Fourier_Haar_Multiplers.tex#S6@L1147-L1195 | clause (iii) for ℋ*_Λ
EDGE: t-t1 | Fourier_Haar_Multiplers.tex#S6@L1017-L1021 | clause (ii) from (i), and clause (iii) for 𝒯*_Λ from that for ℋ*_Λ, with the same Λ
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/LogarithmicBound.lean:FourierHaarMultipliers.maximalSum_boundedArrays_equiv_log
LEAN_NOTE: sealed anchor t4_v1, provider FourierHaarMultipliers.Internal.LogarithmicBound; with maximalSum_boundedArrays_log_bounds; orchestrator-verified build and axiom audit 2026-12-12
NOTE: Rulings R39, R40. The second ∼ is stated as upper bounds for every Λ and lower bounds for one Λ; the first ∼ follows. That the maxima are attained is not claimed (source-findings 21); convergence of the sums is in t-t1 and not repeated. d = 0 is allowed. T4 rests neither on t-t8 nor on t-t5 (source-findings 15).

NODE: d-weyl-multiplier
KIND: definition
TITLE: a.e. convergence Weyl multiplier w for a sequence φ in L²(μ) (IsWeylMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1208-L1217
PROOF_SOURCE: -
CONTRACT_ID: paper.Weyl_multiplier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) any measure space; φ = (φ_n)_{n∈ℕ} a sequence in the complex space L²(μ); w : ℕ → ℝ; ℕ = {0, 1, 2, …}
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, w; in the definition ∀ a : ℕ → ℂ, then for μ-almost every x
SOURCE_CONCLUSION: w is a Weyl multiplier for φ if and only if for every a : ℕ → ℂ for which the series ∑_n ‖a_n‖² w_n converges absolutely, the partial sums ∑_{n<N} a_n φ_n(x) converge in ℂ as N → ∞ for μ-almost every x
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsWeylMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.IsWeylMultiplier
FROZEN_ANCHOR_ID: weyl_multiplier_v1
FROZEN_ABI_SHA256: 68c0570dda84c4e9096044339a650e13cbd2cf07306164d3e4b306e74007ce6a
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsWeylMultiplier.lean:FourierHaarMultipliers.IsWeylMultiplier
LEAN_NOTE: sealed anchor weyl_multiplier_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Rulings R43, R44. The source has L²(0,1), real or complex coefficients without saying which, sequences numbered from 1, and asks that w be positive and increase to ∞ and that φ be orthonormal; the definition asks for none of the last three, they are hypotheses where they are needed. For w ≥ 0 absolute convergence is ∑ ‖a_n‖² w_n < ∞, that is (t7). Because of the numbering the weight log n of the paper is log(n+1); that log 1 = 0 is not positive is harmless (source-findings 28).

NODE: d-rc-multiplier
KIND: definition
TITLE: RC-multiplier: a Weyl multiplier for every subsequence in an arbitrary order (IsRCMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1221-L1222
PROOF_SOURCE: -
CONTRACT_ID: paper.RC_multiplier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) any measure space; φ = (φ_n)_{n∈ℕ} a sequence in L²(μ), complex; w : ℕ → ℝ
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, w; in the definition ∀ σ : ℕ → ℕ injective
SOURCE_CONCLUSION: w is an RC-multiplier for φ if and only if for every injective σ : ℕ → ℕ it is a Weyl multiplier (d-weyl-multiplier) for the sequence (φ_{σ(k)})_{k∈ℕ}; the weight w_k belongs to the k-th member φ_{σ(k)} of the new sequence
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsRCMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.IsRCMultiplier
FROZEN_ANCHOR_ID: rc_multiplier_v1
FROZEN_ABI_SHA256: b570339700d3f44723a4955681a70ee1fa21d1ff16bed1df4e9cda17107ae8c1
DEPS: d-weyl-multiplier
ROUTES: -
ROUTE_FOR: -
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1221-L1222 | the definition is by this notion for the sequences (φ_{σ(k)})_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsRCMultiplier.lean:FourierHaarMultipliers.IsRCMultiplier
LEAN_NOTE: sealed anchor rc_multiplier_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Ruling R45: a subsequence in an arbitrary order is an injective σ, not necessarily increasing or onto. As in d-weyl-multiplier, φ need not be orthonormal.

NODE: d-uc-multiplier
KIND: definition
TITLE: UC-multiplier: under (t7) the series converges a.e. after every rearrangement (IsUCMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1222-L1224
PROOF_SOURCE: -
CONTRACT_ID: paper.UC_multiplier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) any measure space; φ = (φ_n)_{n∈ℕ} a sequence in L²(μ), complex; w : ℕ → ℝ
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, w; in the definition ∀ a : ℕ → ℂ, ∀ σ a permutation of ℕ, then for μ-almost every x
SOURCE_CONCLUSION: w is a UC-multiplier for φ if and only if for every a : ℕ → ℂ for which ∑_n ‖a_n‖² w_n converges absolutely and for every permutation σ of ℕ the sums ∑_{n<N} a_{σ(n)} φ_{σ(n)}(x) converge in ℂ as N → ∞ for μ-almost every x; the exceptional null set may depend on σ
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsUCMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.IsUCMultiplier
FROZEN_ANCHOR_ID: uc_multiplier_v1
FROZEN_ABI_SHA256: 1177de0d2773df57ec8aab57be886888bdbe15e6abd9dd0f5ff72d6acc514d2a
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsUCMultiplier.lean:FourierHaarMultipliers.IsUCMultiplier
LEAN_NOTE: sealed anchor uc_multiplier_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Ruling R45: the weight w_n stays with the term a_n φ_n, so the condition on a does not change with σ; this is the difference from d-rc-multiplier. The definition does not refer to d-weyl-multiplier; the case σ = identity is the defining property there.

NODE: d-pc-multiplier
KIND: definition
TITLE: PC-multiplier: a Weyl multiplier for every orthonormal system of non-overlapping polynomials (IsPCMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1256-L1262
PROOF_SOURCE: -
CONTRACT_ID: paper.PC_multiplier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) any measure space; φ = (φ_j)_{j∈ℕ} a sequence in L²(μ), complex; w : ℕ → ℝ
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, w; in the definition ∀ G : ℕ → {finite subsets of ℕ} with pairwise disjoint values, ∀ a : ℕ → ℂ
SOURCE_CONCLUSION: w is a PC-multiplier for φ if and only if for all pairwise disjoint finite sets G_m ⊂ ℕ, m ∈ ℕ, and every a : ℕ → ℂ such that the polynomials p_m = ∑_{j∈G_m} a_j φ_j form an orthonormal sequence in L²(μ), w is a Weyl multiplier (d-weyl-multiplier) for (p_m)_{m∈ℕ}
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsPCMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.IsPCMultiplier
FROZEN_ANCHOR_ID: pc_multiplier_v1
FROZEN_ABI_SHA256: c1b479cd90e5ba96ef035783487294b93b4698a190511fca9b76e6aa63e3940e
DEPS: d-weyl-multiplier
ROUTES: -
ROUTE_FOR: -
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1256-L1262 | the definition is by this notion for the sequences (p_m)_m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsPCMultiplier.lean:FourierHaarMultipliers.IsPCMultiplier
LEAN_NOTE: sealed anchor pc_multiplier_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Rulings R44, R45: infinite systems, complex coefficients. In the source φ is orthonormal; here this is not part of the definition, and for some φ there is no system (p_m) at all, so that every w is a PC-multiplier; the statements that use the notion have orthonormal φ. Orthonormality of (p_m) excludes G_m = ∅. That log n is optimal for the Haar system is not part of the graph (source-findings 27).

NODE: d-rectangle-shell
KIND: definition
TITLE: The shells U_l of an increasing sequence of coordinate rectangles ((rect); rectangleShell)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1270-L1275
PROOF_SOURCE: -
CONTRACT_ID: paper.rect
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d any sequence, r(m) = (r_i(m))_{i<d}; ℕ = {0, 1, 2, …}; ≤ on ℕ^d is coordinatewise; R_m = {𝐧 ∈ ℕ^d : 𝐧 ≤ r(m)}
SOURCE_QUANTIFIERS: ∀ d, r, m
SOURCE_CONCLUSION: rectangleShell r 0 = U_0 = R_0 = {𝐧 : 𝐧 ≤ r(0)} and rectangleShell r (m+1) = U_{m+1} = R_{m+1} ∖ R_m = {𝐧 : 𝐧 ≤ r(m+1) and not 𝐧 ≤ r(m)}, finite subsets of ℕ^d
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/RectangleShell.lean
FROZEN_DECL: FourierHaarMultipliers.rectangleShell
FROZEN_ANCHOR_ID: rectangle_shell_v1
FROZEN_ABI_SHA256: 9da44f258df5e80baabacb0d6430823a5bb4172bec7405c5dd414f0562202a72
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/RectangleShell.lean:FourierHaarMultipliers.rectangleShell
LEAN_NOTE: sealed anchor rectangle_shell_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Ruling R43: shells are numbered from 0, the paper has U_1 = R_1 because R_0 = ∅; U_l here is U_{l+1} there. That each r_i is nondecreasing and tends to ∞ is not part of this definition but of d-shell-polynomial-system; some shells may be empty. The example r_i(m) = m of tex:1277 is misnumbered in the paper (source-findings 28).

NODE: d-shell-polynomial-system
KIND: definition
TITLE: The systems of Corollary C1: orthonormal trigonometric polynomials P_m = ∑_{𝐣∈G_m} c_𝐣 e^{2πi 𝐣·𝐱}, G_m disjoint unions of shells of blocks ((r33); IsShellPolynomialSystem)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1270-L1305
PROOF_SOURCE: -
CONTRACT_ID: paper.r33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d; P = (P_m)_{m∈ℕ} a sequence in L²(𝕋^d); U_l = rectangleShell r l; Δ_𝐧 = Δ_{n_1} × ⋯ × Δ_{n_d} ⊂ ℤ^d the product of the dyadic blocks (d-frequency-block); e_𝐣 ∈ L²(𝕋^d) the class of the character e^{2πi 𝐣·𝐱}
SOURCE_QUANTIFIERS: ∀ d, r, P; in the definition ∃ G, c, then ∀ m ∃ 𝓛_m ⊂ ℕ
SOURCE_CONCLUSION: IsShellPolynomialSystem r P holds if and only if: m ↦ r_i(m) is nondecreasing and tends to ∞ for every i; P is orthonormal in L²(𝕋^d); and there are finite sets G_m ⊂ ℤ^d, m ∈ ℕ, pairwise disjoint, and one function c : ℤ^d → ℂ such that for every m, G_m = ⋃_{l∈𝓛_m} ⋃_{𝐧∈U_l} Δ_𝐧 for some set 𝓛_m ⊂ ℕ, and P_m = ∑_{𝐣∈G_m} c_𝐣 e_𝐣
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: FourierHaarMultipliers/Frozen/IsShellPolynomialSystem.lean
FROZEN_DECL: FourierHaarMultipliers.IsShellPolynomialSystem
FROZEN_ANCHOR_ID: shell_polynomial_system_v1
FROZEN_ABI_SHA256: 4f9ef362b30720d01dafa92111440fb2058f45710bdf59830145dddc76eb60e5
DEPS: d-rectangle-shell, d-frequency-block, d-torus-lp, d-torus-measure
ROUTES: -
ROUTE_FOR: -
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1270-L1275 | the shells U_l
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S7@L1299-L1301 | the blocks Δ_𝐧
EDGE: d-torus-lp | Fourier_Haar_Multiplers.tex#S7@L1302-L1305 | P_m ∈ L²(𝕋^d), orthonormal there
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S7@L1302-L1305 | e_𝐣 is the class of the character for this measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/IsShellPolynomialSystem.lean:FourierHaarMultipliers.IsShellPolynomialSystem
LEAN_NOTE: sealed anchor shell_polynomial_system_v1; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Ruling R46. The anchor has the source ranges 1270-1275 and 1298-1305; the locator is their hull. One c for all m is no restriction, since the G_m are disjoint. The coefficients are complex. 𝓛_m may be infinite, because shells can be empty; G_m is finite. r_i(m) → ∞ is kept as in the source, although the proofs of C1 and C2 do not use it (source-findings 28). For d = 0 there is no such system, since G_m ≠ ∅ for every m by orthonormality and ℤ^0 has one point.

NODE: d-log-maximal-bound
KIND: definition
TITLE: The maximal inequality (t8) for all finite sequences of distinct members of φ, with constant C for the squares (HasLogMaximalBound)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1313
PROOF_SOURCE: -
CONTRACT_ID: phase7.d_log_maximal_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) any measure space; φ = (φ_n)_{n∈ℕ} a sequence in L²(μ), complex; C ∈ [0,∞)
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, C; in the definition ∀ N ≥ 1, ∀ τ : ℕ → ℕ injective on {0, …, N-1}, ∀ a : ℕ → ℂ
SOURCE_CONCLUSION: HasLogMaximalBound φ C holds if and only if ∫ (sup_{M≤N} ‖∑_{i<M} a_i φ_{τ(i)}‖)² dμ ≤ C (1 + log N) ∑_{i<N} ‖a_i‖² for all N ≥ 1, all a and all τ injective on {0, …, N-1}
CONSTANT_SCOPE: none (definition); C is a parameter
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/LogMaximalBound.lean:FourierHaarMultipliers.HasLogMaximalBound
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Not frozen; ruling R48. The paper states (t8) for the first n members in their given order, n ≥ 2 and with √(log n), and proves it for one system at a time; since the hypotheses on {P_m} do not depend on the order, the form with τ says the same there. It is the only property of the system, besides orthonormality, that the passage to a.e. convergence uses. C bounds the square of the norm; 1 + log N ≤ 3 log N for N ≥ 2 gives the printed form.

NODE: s-log-bound-basics
KIND: step
TITLE: (t8) for subsequences in any order and for the partial sums over a finite set of indices (LogMaximalBound, WeylMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1313
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1310
CONTRACT_ID: phase7.s_log_bound_basics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space; φ a sequence in L²(μ) and C ∈ [0,∞) with HasLogMaximalBound φ C; in (a) σ : ℕ → ℕ injective; in (b) s ⊂ ℕ finite and nonempty, #s the number of its elements, a : ℕ → ℂ
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) HasLogMaximalBound (φ_{σ(k)})_k C, with the same C; (b) ∫ (sup_{N∈ℕ} ‖∑_{n<N, n∈s} a_n φ_n‖)² dμ ≤ C (1 + log #s) ∑_{n∈s} ‖a_n‖²
CONSTANT_SCOPE: the constant C of the hypothesis
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-log-maximal-bound
ROUTES: -
ROUTE_FOR: -
EDGE: d-log-maximal-bound | Fourier_Haar_Multiplers.tex#S7@L1310-L1313 | hypothesis and conclusion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/WeylMultiplier.lean:FourierHaarMultipliers.HasLogMaximalBound.lintegral_iSup_filter_le
LEAN_NOTE: with HasLogMaximalBound.comp; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: (b) is a step of the passage from (t8) to almost everywhere convergence, the "standard argument" that the source cites without giving it (s-log-weyl), and is also used for C2; (a) is used for C2 only (s-log-uc). (a): σ∘τ is injective on {0, …, N-1} if τ is. (b): apply the definition with N = #s and τ the increasing enumeration of s; every sum over {n < N, n ∈ s} is a sum of the first terms in this enumeration.

NODE: s-log-blocks
KIND: step
TITLE: Doubly exponential blocks B_k = {n : 2^{2^k} ≤ n+1 < 2^{2^{k+1}}} and the convergence criterion for them (WeylMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1310
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1310
CONTRACT_ID: phase7.s_log_blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B_k = {n ∈ ℕ : 2^{2^k} ≤ n+1 < 2^{2^{k+1}}} for k ∈ ℕ (dblBlock); log the natural logarithm; in (c) u : ℕ → ℂ
SOURCE_QUANTIFIERS: universal in k, n, u
SOURCE_CONCLUSION: (a) every B_k is finite and nonempty and has at most 2^{2^{k+1}} elements, the B_k are pairwise disjoint, and every n ≥ 1 lies in one of them; (b) for n ∈ B_k: 2^k ≤ 2 log(n+1) and 1 + log #B_k ≤ 4 log(n+1); (c) if sup_N ‖∑_{n<N, n∈B_k} u_n‖ → 0 as k → ∞ and ∑_k ‖∑_{n∈B_k} u_n‖ < ∞, then the partial sums ∑_{n<N} u_n converge in ℂ
CONSTANT_SCOPE: absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/WeylMultiplier.lean:FourierHaarMultipliers.exists_tendsto_of_dblBlock
LEAN_NOTE: with dblStart, dblBlock, dblStart_zero, dblStart_strictMono, mem_dblBlock, dblBlock_nonempty, pairwise_disjoint_dblBlock, exists_mem_dblBlock, card_dblBlock_le, two_pow_le_two_mul_log, one_add_log_card_le; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Elementary. The index n = 0, with log(n+1) = 0, is in no block. With the blocks 2^k ≤ n < 2^{k+1} the "standard argument" would need the Menshov-Rademacher theorem for the block sums, because the weight is log n and not log² n; with these blocks it does not (source-findings 26).

NODE: s-log-weyl
KIND: claim
TITLE: From (t8) to the Weyl multiplier log(n+1) (HasLogMaximalBound.isWeylMultiplier_log)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1313
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1310
CONTRACT_ID: phase7.s_log_weyl
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space; φ an orthonormal sequence in L²(μ), complex; C ∈ [0,∞) with HasLogMaximalBound φ C
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, C
SOURCE_CONCLUSION: n ↦ log(n+1) is a Weyl multiplier for φ
CONSTANT_SCOPE: qualitative
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-log-maximal-bound, d-weyl-multiplier, s-log-bound-basics, s-log-blocks
ROUTES: -
ROUTE_FOR: -
EDGE: d-log-maximal-bound | Fourier_Haar_Multiplers.tex#S7@L1310-L1313 | the hypothesis
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1357-L1358 | the conclusion, proved from its definition
EDGE: s-log-bound-basics | Fourier_Haar_Multiplers.tex#S7@L1310-L1310 | (b) for the finite set s = B_k
EDGE: s-log-blocks | Fourier_Haar_Multiplers.tex#S7@L1310-L1310 | (a), (b) for the estimates on B_k, (c) for the convergence at almost every point
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: director-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/WeylMultiplier.lean:FourierHaarMultipliers.HasLogMaximalBound.isWeylMultiplier_log
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: REPLACEMENT: proves what the source calls "the standard argument" and cites (tex:1310; Kar1, KaKa). Let ∑ ‖a_n‖² log(n+1) < ∞, M_k = sup_N ‖∑_{n<N, n∈B_k} a_n φ_n‖, E_k = ∑_{n∈B_k} a_n φ_n. Then ∑_k ∫ M_k² ≤ 4C ∑ ‖a_n‖² log(n+1), so M_k → 0 a.e.; by orthonormality ∑_k 2^k ∫ ‖E_k‖² ≤ 2 ∑ ‖a_n‖² log(n+1), and ‖E_k‖ ≤ 2^{-k} + 2^k ‖E_k‖² gives ∑ ‖E_k‖ < ∞ a.e. No theorem of Menshov-Rademacher type is used (source-findings 26).

NODE: s-pc-rc-weyl
KIND: claim
TITLE: PC-multiplier ⟹ RC-multiplier ⟹ Weyl multiplier (WeylMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1262-L1263
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1262-L1263
CONTRACT_ID: phase7.s_pc_rc_weyl
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space; φ a sequence in L²(μ), complex, in (a) orthonormal; w : ℕ → ℝ
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, w
SOURCE_CONCLUSION: (a) if φ is orthonormal and w is a PC-multiplier for φ, then w is an RC-multiplier for φ; (b) if w is an RC-multiplier for φ, then w is a Weyl multiplier for φ
CONSTANT_SCOPE: none (qualitative)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-pc-multiplier, d-rc-multiplier, d-weyl-multiplier
ROUTES: -
ROUTE_FOR: -
EDGE: d-pc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1262-L1263 | (a): used with G_m = {σ(m)} and all coefficients 1
EDGE: d-rc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1262-L1263 | conclusion of (a), hypothesis of (b)
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1358-L1360 | conclusion of (b)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/WeylMultiplier.lean:FourierHaarMultipliers.IsPCMultiplier.isRCMultiplier
LEAN_NOTE: with IsRCMultiplier.isWeylMultiplier; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: (a) is as in the source (tex:1262-1263, recalled at tex:1358-1359): singletons. (b) is not stated there: the source obtains the Weyl property from the PC-property too, with singletons Γ_i (tex:1359-1360); here it follows from the RC-property with σ = identity. Orthonormality of φ, hence of (φ_{σ(m)})_m, is what makes (a) applicable; (b) does not need it.

NODE: s-a4-blocks
KIND: step
TITLE: The condition (a4) on doubly exponential blocks, and convergence of a series from summable block maxima (UCMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1238-L1242
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1362-L1362
CONTRACT_ID: phase7.s_a4_blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_0 = {0} and D_{k+1} = {n ∈ ℕ : 2^{2^k} ≤ n+1 < 2^{2^{k+1}}}, with first elements lo(0) = 0 and lo(k+1) = 2^{2^k} - 1; in (b) w : ℕ → ℝ; in (c) f : ℕ → ℂ and s_k ⊂ ℕ, k ∈ ℕ, finite sets such that every n ∈ ℕ lies in exactly one s_k
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) every n ∈ ℕ lies in exactly one D_k, and D_k has at most 2^{2^k} elements; (b) if w_n > 0 for all n, w is nondecreasing and ∑_n 1/((n+1) w_n) < ∞, then ∑_k (1 + 2^k)/w_{lo(k)} < ∞; (c) if ∑_k sup_N ‖∑_{n<N, n∈s_k} f_n‖ < ∞, then the partial sums ∑_{n<N} f_n converge in ℂ
CONSTANT_SCOPE: absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/UCMultiplier.lean:FourierHaarMultipliers.summable_blockWeights
LEAN_NOTE: private declaration; with lo, lo_strictMono, blk, mem_Ico_lo_iff, harm, cauchy_of_blocks, sum_le_tail; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Elementary. (b): for k ≥ 2 the sum of 1/(n+1) over D_{k-1} is at least 2^{k-2}/2, and w_n ≤ w_{lo(k)} there. In (c) the s_k need not be intervals; in s-log-uc they are the preimages of the D_k under a permutation. The blocks are those of s-log-blocks with {0} added, defined separately in the Lean file. The source has no such step, because it deduces C2 from a theorem of Poleshchuk.

NODE: s-log-uc
KIND: claim
TITLE: From (t8) to UC-multipliers: a positive nondecreasing w with (a4) is a UC-multiplier (HasLogMaximalBound.isUCMultiplier)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1244-L1246
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1362-L1362
CONTRACT_ID: phase7.s_log_uc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (Ω, μ) a measure space; φ a sequence in L²(μ), complex, not necessarily orthonormal; C ∈ [0,∞) with HasLogMaximalBound φ C; w : ℕ → ℝ with w_n > 0 for all n, nondecreasing, and ∑_n 1/((n+1) w_n) < ∞
SOURCE_QUANTIFIERS: ∀ Ω, μ, φ, C, w
SOURCE_CONCLUSION: w is a UC-multiplier for φ
CONSTANT_SCOPE: qualitative
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-log-maximal-bound, d-uc-multiplier, s-log-bound-basics, s-a4-blocks
ROUTES: -
ROUTE_FOR: -
EDGE: d-log-maximal-bound | Fourier_Haar_Multiplers.tex#S7@L1244-L1246 | the hypothesis
EDGE: d-uc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1244-L1246 | the conclusion, proved from its definition
EDGE: s-log-bound-basics | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | (a) for σ, then (b) for the finite sets s_k = σ^{-1}(D_k)
EDGE: s-a4-blocks | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | (a) for the number of elements of s_k, (b) for ∑_k 1/d_k < ∞, (c) for the convergence at almost every point
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: director-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/UCMultiplier.lean:FourierHaarMultipliers.HasLogMaximalBound.isUCMultiplier
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: REPLACEMENT: replaces the theorem of Poleshchuk that the source quotes in the remark after Theorem OT1, which was not consulted (source-findings 25); that remark is false as printed, since (a4) is only sufficient (source-findings 22), and only the sufficiency is proved. Proof: let ∑ ‖a_n‖² w_n < ∞, σ a permutation, s_k = σ^{-1}(D_k), M_k the supremum over N of ‖∑_{n<N, n∈s_k} a_{σ(n)} φ_{σ(n)}‖ and d_k = w_{lo(k)}/(1+2^k). Then ∑_k d_k ∫ M_k² ≤ C ∑ ‖a_n‖² w_n, and 2 M_k ≤ 1/d_k + d_k M_k² gives ∑ M_k < ∞ a.e.

NODE: d-shell-filtration
KIND: definition
TITLE: The filtration of 𝕋^d generated by the dyadic rectangles with sides 2^{-r_i(l)} (shellFiltration)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1279-L1286
PROOF_SOURCE: -
CONTRACT_ID: phase7.d_shell_filtration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d with m ↦ r_i(m) nondecreasing for every i; t~ ∈ [0,1)^d the representative of t ∈ 𝕋^d (s-torus-cube); l^+ = max(l,0)
SOURCE_QUANTIFIERS: ∀ d, r; in the definition ∀ l ∈ ℤ
SOURCE_CONCLUSION: the filtration indexed by ℤ whose l-th σ-algebra consists of the sets {t ∈ 𝕋^d : (⌊2^{r_i(l^+)} t~_i⌋)_{i<d} ∈ S}, S ⊂ ℤ^d arbitrary; these σ-algebras increase with l and consist of Borel sets
CONSTANT_SCOPE: none (definition)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: s-torus-cube
ROUTES: -
ROUTE_FOR: -
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S7@L1283-L1286 | t~ and its measurability, so that the sets are Borel
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellFiltration.lean:FourierHaarMultipliers.shellFiltration
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Not frozen. For l ≥ 0 it is the σ-algebra generated by the dyadic rectangles I_{r_1(l)} × ⋯ × I_{r_d(l)}, numbered from 0; for l < 0 it is the one for l = 0. It increases because ⌊2^a x⌋ is determined by ⌊2^b x⌋ for a ≤ b. The index set is ℤ to fit d-martingale-difference. The operators 𝔼_m and H_{r_1} ⊗ ⋯ ⊗ H_{r_d} of the source are not modeled (ruling R48); what increases is the sequence of σ-algebras, not that of the operators (source-findings 28).

NODE: s-torus-haar-cells
KIND: step
TITLE: The Haar functions of [0,1)^d and the dyadic cells: constant on fine cells, mean zero on coarse ones (ShellFiltration)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1295-L1296
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1279-L1296
CONTRACT_ID: phase7.s_torus_haar_cells
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; q, 𝐧, 𝐤 ∈ ℕ^d (𝐤 arbitrary); h_{𝐧,𝐤} = torusHaarFunction 𝐧 𝐤 : 𝕋^d → ℝ; c_q(t) = (⌊2^{q_i} t~_i⌋)_{i<d} ∈ ℤ^d with t~ ∈ [0,1)^d the representative of t ∈ 𝕋^d (s-torus-cube)
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) h_{𝐧,𝐤} is Borel measurable and integrable on 𝕋^d; (b) if 𝐧 ≤ q and c_q(t) = c_q(t') then h_{𝐧,𝐤}(t) = h_{𝐧,𝐤}(t'); (c) if q_i < n_i for some i, then ∫_{t : c_q(t)∈S} h_{𝐧,𝐤}(t) dt = 0 for every S ⊂ ℤ^d; (d) a function f : 𝕋^d → ℂ with f(t) = f(t') whenever c_q(t) = c_q(t') is strongly measurable for the σ-algebra of the sets {t : c_q(t) ∈ S}, S ⊂ ℤ^d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-haar-function, d-haar-mother, d-torus-measure, s-torus-cube
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-function | Fourier_Haar_Multiplers.tex#S7@L1283-L1296 | h_{𝐧,𝐤} as a product of one-dimensional factors
EDGE: d-haar-mother | Fourier_Haar_Multiplers.tex#S7@L1283-L1296 | values of h on the half intervals, and its integral 0 between integers
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S7@L1283-L1296 | a product measure: the integral over a cell factors
EDGE: s-torus-cube | Fourier_Haar_Multiplers.tex#S7@L1283-L1296 | t~ ∈ [0,1)^d and its measurability; in each coordinate the Haar measure is Lebesgue measure on [0,1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellFiltration.lean:FourierHaarMultipliers.integral_preimage_zero
LEAN_NOTE: private declaration; with cellMap, measurable_cellMap, facHaar, torusHaarFunction_eq, measurable_torusHaarFunction, integrable_torusHaarFunction, torusHaarFunction_congr, integral_cell, integral_cell_circle, integral_cell_torus, stronglyMeasurable_of_cellMap; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: In the source this is the sentence that φ in the range of ΔH_𝐧 with 𝐧 ∈ U_m satisfies 𝔼_m φ = φ and 𝔼_{m-1} φ = 0. (c): on a cell of c_q the factor with q_i < n_i is a Haar function (not the constant, since n_i ≥ 1) and has integral 0 over a dyadic interval of length 2^{-q_i}; then sum over countably many cells.

NODE: s-shell-md
KIND: claim
TITLE: The shell sums ∑_{𝐧∈U_l} ΔH_𝐧 g, l ≥ 1, are a martingale difference sequence for the shell filtration (isMartingaleDifference_shell)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1290-L1296
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1279-L1296
CONTRACT_ID: phase7.s_shell_md
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d with m ↦ r_i(m) nondecreasing for every i; U_l = rectangleShell r l; g ∈ L²(𝕋^d)
SOURCE_QUANTIFIERS: ∀ d, r, g
SOURCE_CONCLUSION: the sequence indexed by l ∈ ℤ that is the function ∑_{𝐧∈U_l} ΔH_𝐧 g for l ≥ 1 and 0 for l ≤ 0 is a martingale difference sequence for shellFiltration r and the measure torusMeasure d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-martingale-difference, d-shell-filtration, d-rectangle-shell, d-torus-haar-block, d-torus-measure, c-torus-haar-expansion, s-torus-haar-cells
ROUTES: -
ROUTE_FOR: -
EDGE: d-martingale-difference | Fourier_Haar_Multiplers.tex#S7@L1295-L1296 | the conclusion, proved from its definition
EDGE: d-shell-filtration | Fourier_Haar_Multiplers.tex#S7@L1283-L1286 | the σ-algebras
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1295-L1296 | 𝐧 ∈ U_l implies 𝐧 ≤ r(l), and n_i > r_i(l-1) for some i if l ≥ 1
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S7@L1279-L1283 | ΔH_𝐧 g
EDGE: d-torus-measure | Fourier_Haar_Multiplers.tex#S7@L1292-L1296 | the measure of the conclusion; it is finite, so the elements of L²(𝕋^d) are integrable
EDGE: c-torus-haar-expansion | Fourier_Haar_Multiplers.tex#S7@L1290-L1296 | ΔH_𝐧 g is a.e. a finite linear combination of the h_{𝐧,𝐤}
EDGE: s-torus-haar-cells | Fourier_Haar_Multiplers.tex#S7@L1283-L1296 | (a)-(d) with q = r(l) for the measurability and q = r(l-1) for the integrals
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellFiltration.lean:FourierHaarMultipliers.isMartingaleDifference_shell
LEAN_NOTE: with le_of_mem_rectangleShell, exists_lt_of_mem_rectangleShell; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: REPLACEMENT: replaces the system 𝓓 of (ONMDS) by one function for each σ-algebra instead of an orthonormal basis of the range of each ΔH_𝐧; 𝓓 has several functions for one σ-algebra and is in general not a martingale difference sequence one function at a time (source-findings 23). The first shell, l = 0, contains the mean of g and is not part of the sequence; s-shell-maximal treats it separately (source-findings 24). r_i(m) → ∞ is not needed.

NODE: s-torus-haar-sum-contraction
KIND: step
TITLE: A finite sum of Haar blocks ΔH_𝐧 is a contraction of L²(𝕋^d) (norm_sum_torusHaarBlock_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1340-L1343
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1340-L1343
CONTRACT_ID: phase7.s_torus_haar_sum_contraction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; F ⊂ ℕ^d finite; g ∈ L²(𝕋^d)
SOURCE_QUANTIFIERS: ∀ d, F, g
SOURCE_CONCLUSION: ‖∑_{𝐧∈F} ΔH_𝐧 g‖_2 ≤ ‖g‖_2
CONSTANT_SCOPE: constant 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-torus-haar-block, c-torus-haar-resolution
ROUTES: -
ROUTE_FOR: -
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S7@L1337-L1343 | the operators ΔH_𝐧
EDGE: c-torus-haar-resolution | Fourier_Haar_Multiplers.tex#S7@L1340-L1343 | (ii) and (iii) at p = 2: the ΔH_𝐧 are mutually orthogonal and symmetric
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellMaximal.lean:FourierHaarMultipliers.norm_sum_torusHaarBlock_le
LEAN_NOTE: with inner_torusHaarBlock; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Bessel's inequality of the source without the basis φ_j: with Q the sum, ‖Q‖² = ⟨g, Q⟩ ≤ ‖g‖ ‖Q‖.

NODE: s-shell-maximal
KIND: claim
TITLE: The Haar side of C1: the maximal function of N sums of ΔH_𝐧 g over sets of shells has square integral ≤ C (1 + log N) ‖g‖² (exists_shell_maximal_le)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1331-L1331
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1333-L1350
CONTRACT_ID: phase7.s_shell_maximal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d with m ↦ r_i(m) nondecreasing for every i; U_l = rectangleShell r l; N ≥ 1; L ∈ ℕ; J_k ⊂ {0, …, L-1} for k ∈ ℕ, with J_k = ∅ for k ≥ N; g ∈ L²(𝕋^d)
SOURCE_QUANTIFIERS: ∃ C ∈ [0,∞) ∀ d, r, N, L, J, g
SOURCE_CONCLUSION: ∫_{𝕋^d} (sup_{k∈ℕ} ‖∑_{l∈J_k} ∑_{𝐧∈U_l} ΔH_𝐧 g‖)² ≤ C (1 + log N) ∫_{𝕋^d} ‖g‖²
CONSTANT_SCOPE: C is absolute: one constant for all d, r, N, L, J and g
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-rectangle-shell, d-torus-haar-block, s-multi-maximal, d-multi-martingale-difference, d-bounded-arrays, s-shell-md, s-torus-haar-sum-contraction
ROUTES: -
ROUTE_FOR: -
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1336 | the shells U_l, finite and pairwise disjoint because r is nondecreasing
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S7@L1337-L1339 | the operators ΔH_𝐧
EDGE: s-multi-maximal | Fourier_Haar_Multiplers.tex#S7@L1343-L1350 | for one index (its d = 1) and p = 2, on the measure space 𝕋^d, for the shells l ≥ 1 and the array λ_k(l) = 1 if l ≥ 1 and l ∈ J_k, and 0 otherwise
EDGE: d-multi-martingale-difference | Fourier_Haar_Multiplers.tex#S7@L1343-L1350 | for one index it is the property of s-shell-md
EDGE: d-bounded-arrays | Fourier_Haar_Multiplers.tex#S7@L1343-L1350 | the array λ_k(l) is in 𝕃_N^1
EDGE: s-shell-md | Fourier_Haar_Multiplers.tex#S7@L1333-L1336 | the sums over the shells l ≥ 1 are a martingale difference sequence
EDGE: s-torus-haar-sum-contraction | Fourier_Haar_Multiplers.tex#S7@L1340-L1343 | for the first shell and for the sum over the shells 1, …, L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellMaximal.lean:FourierHaarMultipliers.exists_shell_maximal_le
LEAN_NOTE: with lintegral_enorm_sq_lt_top, add_sq_le, sum_piFinset_one; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: SOURCE_GAP: tex:1343-1344 deduces (t8) for the normalized q~_k from the statement of [Kar1] that log n is a PC-multiplier for every orthonormal system of martingale differences; that statement is qualitative and gives no inequality with a constant independent of g (source-findings 24), and the system 𝓓 has to be replaced (source-findings 23). REPLACEMENT: [Kar1] is not used; T8 in the form s-multi-maximal, valid on every measure space, is applied to the shell sums, and the first shell l = 0, which contains the mean of g, is estimated separately by ‖g‖_2. The proof gives C = 2 + 2C_1 with C_1 the constant of s-multi-maximal for one index and p = 2. The sets J_k need not be nested.

NODE: s-shell-index-sets
KIND: step
TITLE: The sets of shells J_k that belong to the first k+1 polynomials (exists_shell_sets)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1315-L1322
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1315-L1336
CONTRACT_ID: phase7.s_shell_index_sets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d with m ↦ r_i(m) nondecreasing for every i; U_l = rectangleShell r l; G_m ⊂ ℤ^d, m ∈ ℕ, finite and pairwise disjoint, each of the form G_m = ⋃_{l∈𝓛_m} ⋃_{𝐧∈U_l} Δ_𝐧 with 𝓛_m ⊂ ℕ; N ∈ ℕ; τ : ℕ → ℕ injective on {0, …, N-1}; ν(𝐣) ∈ ℕ^d the block index of 𝐣 ∈ ℤ^d, that is 𝐣 ∈ Δ_{ν(𝐣)} (s-cell-index)
SOURCE_QUANTIFIERS: ∀ d, r, G, N, τ ∃ L ∈ ℕ and J_k ⊂ ℕ for k ∈ ℕ
SOURCE_CONCLUSION: J_k ⊂ {0, …, L-1} for all k, J_k = ∅ for k ≥ N, and for all k, i < N and all 𝐣 ∈ G_{τ(i)}: ν(𝐣) ∈ ⋃_{l∈J_k} U_l ⟺ i ≤ k
CONSTANT_SCOPE: none (combinatorial)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-rectangle-shell, d-frequency-block, s-cell-index
ROUTES: -
ROUTE_FOR: -
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1336 | the shells are pairwise disjoint because r is nondecreasing
EDGE: d-frequency-block | Fourier_Haar_Multiplers.tex#S7@L1315-L1316 | the blocks Δ_𝐧
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S7@L1315-L1322 | (a): 𝐣 ∈ Δ_𝐧 ⟺ ν(𝐣) = 𝐧, and every Δ_𝐧 is nonempty
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellPolynomials.lean:FourierHaarMultipliers.exists_shell_sets
LEAN_NOTE: private declaration; with exists_freqIndex_eq, exists_freqVec_eq, rectangleShell_subset_Iic, rectangleShell_disjoint, mem_blockUnion_iff; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: J_k, k < N, is the set of the l with U_l ≠ ∅ that lie in some 𝓛_{τ(i)} with i ≤ k; it is finite because the G_m are finite, the blocks are not empty and the shells are pairwise disjoint, and empty shells have to be left out. In the source the sets of blocks are B_1 ∪ ⋯ ∪ B_m with B_k = {𝐧 : Δ_𝐧 ⊂ G_k}; the remark on the A_k, "each is a union of shells of 𝓓" (tex:1335-1336), is the same observation.

NODE: s-shell-window
KIND: step
TITLE: The array 1_J(𝐧) of a set J of shells: shell sums on the Haar side, partial sums on the trigonometric side (ShellPolynomials)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1318-L1325
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1322-L1339
CONTRACT_ID: phase7.s_shell_window
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d; U_l = rectangleShell r l; J ⊂ ℕ finite; 1_J(𝐧) = 1 if 𝐧 ∈ ⋃_{l∈J} U_l and 0 otherwise; in (b) m ↦ r_i(m) nondecreasing for every i, and g ∈ L²(𝕋^d); in (c) G_m ⊂ ℤ^d finite, c : ℤ^d → ℂ, P_m = ∑_{𝐣∈G_m} c_𝐣 e_𝐣 ∈ L²(𝕋^d) with e_𝐣 the character e^{2πi 𝐣·𝐱}, N ∈ ℕ, τ : ℕ → ℕ, a : ℕ → ℂ, k < N, and for all i < N and 𝐣 ∈ G_{τ(i)}: ν(𝐣) ∈ ⋃_{l∈J} U_l ⟺ i ≤ k, with ν the block index of s-cell-index
SOURCE_QUANTIFIERS: universal in all data
SOURCE_CONCLUSION: (a) ‖1_J(𝐧)‖ ≤ 1 for all 𝐧 ∈ ℕ^d; (b) ∑_𝐧 1_J(𝐧) ΔH_𝐧 g = ∑_{l∈J} ∑_{𝐧∈U_l} ΔH_𝐧 g; (c) ∑_𝐧 1_J(𝐧) 𝒯_𝐧 (∑_{i<N} a_i P_{τ(i)}) = ∑_{i≤k} a_i P_{τ(i)}; the sums over 𝐧 ∈ ℕ^d have only finitely many nonzero terms
CONSTANT_SCOPE: none (identities)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-rectangle-shell, d-torus-haar-block, d-torus-block, s-cell-index, s-torus-multiplier
ROUTES: -
ROUTE_FOR: -
EDGE: d-rectangle-shell | Fourier_Haar_Multiplers.tex#S7@L1335-L1339 | the shells, pairwise disjoint in (b)
EDGE: d-torus-haar-block | Fourier_Haar_Multiplers.tex#S7@L1337-L1339 | (b)
EDGE: d-torus-block | Fourier_Haar_Multiplers.tex#S7@L1322-L1325 | (c)
EDGE: s-cell-index | Fourier_Haar_Multiplers.tex#S7@L1322-L1325 | the block index ν in (c)
EDGE: s-torus-multiplier | Fourier_Haar_Multiplers.tex#S7@L1322-L1325 | (b) there: a block array acts on ∑ c'(𝐣) e_𝐣 by multiplying c'(𝐣) with its value at ν(𝐣)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellPolynomials.lean:FourierHaarMultipliers.tsum_block_window
LEAN_NOTE: private declaration; with shellWindow, norm_shellWindow_le, tsum_shellWindow_haar, sum_exchange; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: (c) is the sentence "clearly we have" of the source; it holds for any finite sets G_m, also overlapping ones. The array of the source is 1_{J_k} with J_k of s-shell-index-sets. The characters e_𝐣 are those of s-torus-multiplier.

NODE: s-shell-log-bound
KIND: claim
TITLE: (t8) for the systems of Corollary C1, with a constant that depends on d only (exists_hasLogMaximalBound_shellPolynomials)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1310-L1313
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1315-L1350
CONTRACT_ID: phase7.s_shell_log_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d and P : ℕ → L²(𝕋^d) with IsShellPolynomialSystem r P
SOURCE_QUANTIFIERS: ∀ d ∃ C ∈ [0,∞) ∀ r, P
SOURCE_CONCLUSION: HasLogMaximalBound P C; that is, ∫_{𝕋^d} (sup_{M≤N} ‖∑_{i<M} a_i P_{τ(i)}‖)² ≤ C (1 + log N) ∑_{i<N} ‖a_i‖² for all N ≥ 1, all τ : ℕ → ℕ injective on {0, …, N-1} and all a : ℕ → ℂ
CONSTANT_SCOPE: C depends on d only, not on r, P, N, τ, a
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-shell-polynomial-system, d-log-maximal-bound, s-shell-index-sets, s-shell-window, d-torus-maximal-sum, t-t3, s-shell-maximal
ROUTES: -
ROUTE_FOR: -
EDGE: d-shell-polynomial-system | Fourier_Haar_Multiplers.tex#S7@L1298-L1305 | the hypothesis
EDGE: d-log-maximal-bound | Fourier_Haar_Multiplers.tex#S7@L1310-L1313 | the conclusion, proved from its definition
EDGE: s-shell-index-sets | Fourier_Haar_Multiplers.tex#S7@L1315-L1322 | the sets J_k for given N and τ
EDGE: s-shell-window | Fourier_Haar_Multiplers.tex#S7@L1318-L1325 | (a): the array is admissible in T3; (b): the Haar side is a sum over shells; (c): the trigonometric side is a partial sum
EDGE: d-torus-maximal-sum | Fourier_Haar_Multiplers.tex#S7@L1326-L1331 | the maximal sums of T3 for the array 1_{J_k}(𝐧)
EDGE: t-t3 | Fourier_Haar_Multiplers.tex#S7@L1326-L1330 | (iii), strong type at p = 2, from the Haar side to the trigonometric side
EDGE: s-shell-maximal | Fourier_Haar_Multiplers.tex#S7@L1331-L1331 | the bound for the Haar side
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellPolynomials.lean:FourierHaarMultipliers.exists_hasLogMaximalBound_shellPolynomials
LEAN_NOTE: with eLpNorm_two_sq, eLpNorm_two_sq_lp, eNorm_sq_sum, le_of_sq_le; orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: Ruling R48: a theorem of the library, not frozen. The reduction to the Haar side is the one of the paper. T3 is applied to f = ∑_{i<N} a_i P_{τ(i)}, whose norm is (∑_{i<N} ‖a_i‖²)^{1/2} by orthonormality. T3 enters as an implication between bounds with a finite constant A, so no operator norm has to be finite beforehand. C is the square of the constant of T3 for p = 2 times the constant of s-shell-maximal. r_i(m) → ∞ is not used (source-findings 28).

NODE: s-shell-stability
KIND: claim
TITLE: The hypotheses of C1 are stable under passing to non-overlapping polynomials (IsShellPolynomialSystem.sum_smul)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1352-L1357
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1352-L1357
CONTRACT_ID: phase7.s_shell_stability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d and P : ℕ → L²(𝕋^d) with IsShellPolynomialSystem r P; Γ_i ⊂ ℕ, i ∈ ℕ, finite and pairwise disjoint; a : ℕ → ℂ; p_i = ∑_{m∈Γ_i} a_m P_m, the sequence (p_i)_{i∈ℕ} orthonormal in L²(𝕋^d)
SOURCE_QUANTIFIERS: ∀ d, r, P, Γ, a
SOURCE_CONCLUSION: IsShellPolynomialSystem r (p_i)_i, with the same r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: d-shell-polynomial-system
ROUTES: -
ROUTE_FOR: -
EDGE: d-shell-polynomial-system | Fourier_Haar_Multiplers.tex#S7@L1352-L1357 | hypothesis and conclusion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/ShellPolynomials.lean:FourierHaarMultipliers.IsShellPolynomialSystem.sum_smul
LEAN_NOTE: orchestrator-verified sorry-free build and axiom audit 2026-12-13
NOTE: As in the source: the frequency sets are ⋃_{m∈Γ_i} G_m, and the coefficient at 𝐣 ∈ G_m is a_m c_𝐣. Orthonormality of (p_i) is a hypothesis here; the source has it from ∑_{m∈Γ_i} α_m² = 1 (for complex α_m read ‖α_m‖², source-findings 28).

NODE: cor-c1
KIND: corollary
TITLE: Corollary C1: log n is a PC-multiplier, a Weyl multiplier and an RC-multiplier for every system (r33) (isPCMultiplier_log_of_isShellPolynomialSystem)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1298-L1308
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1309-L1361
CONTRACT_ID: paper.c_C1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d and P : ℕ → L²(𝕋^d) with IsShellPolynomialSystem r P: r_i nondecreasing and tending to ∞, P an orthonormal system of trigonometric polynomials P_m = ∑_{𝐣∈G_m} c_𝐣 e^{2πi 𝐣·𝐱} with G_m pairwise disjoint finite unions of the sets ⋃_{𝐧∈U_l} Δ_𝐧
SOURCE_QUANTIFIERS: ∀ d, r, P
SOURCE_CONCLUSION: the sequence n ↦ log(n+1), n ∈ ℕ, is a PC-multiplier for P, a Weyl multiplier for P and an RC-multiplier for P
CONSTANT_SCOPE: none (qualitative)
FROZEN_FILE: FourierHaarMultipliers/Frozen/LogPCMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.isPCMultiplier_log_of_isShellPolynomialSystem
FROZEN_ANCHOR_ID: c1_v1
FROZEN_ABI_SHA256: 9be65bc0c34f7f6fb56bad43d40e49853abcda14ee4c7aabb82cc41499ac9b7d
DEPS: d-shell-polynomial-system, d-pc-multiplier, d-weyl-multiplier, d-rc-multiplier, s-shell-stability, s-shell-log-bound, s-log-weyl, s-pc-rc-weyl
ROUTES: -
ROUTE_FOR: -
EDGE: d-shell-polynomial-system | Fourier_Haar_Multiplers.tex#S7@L1298-L1305 | the hypothesis; its orthonormality is used for PC ⟹ RC
EDGE: d-pc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1305-L1307 | conclusion, proved from its definition
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1305-L1307 | conclusion
EDGE: d-rc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1305-L1307 | conclusion
EDGE: s-shell-stability | Fourier_Haar_Multiplers.tex#S7@L1352-L1357 | a system (p_i) of non-overlapping polynomials is again a system of the same kind
EDGE: s-shell-log-bound | Fourier_Haar_Multiplers.tex#S7@L1357-L1357 | (t8) for (p_i)
EDGE: s-log-weyl | Fourier_Haar_Multiplers.tex#S7@L1357-L1358 | from (t8) to the Weyl multiplier log(n+1) for (p_i)
EDGE: s-pc-rc-weyl | Fourier_Haar_Multiplers.tex#S7@L1358-L1360 | PC ⟹ RC ⟹ Weyl for P
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/LogPCMultiplier.lean:FourierHaarMultipliers.isPCMultiplier_log_of_isShellPolynomialSystem
LEAN_NOTE: sealed anchor c1_v1, provider FourierHaarMultipliers.Internal.LogPCMultiplier; with shellPolynomials_log_multiplier; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Rulings R43-R46. The paper has w(n) = log n for n ≥ 1; numbered from 0 this is log(n+1). The frame of the proof is that of the source; the steps it cites are proved: the passage from (t8) to a.e. convergence (s-log-weyl, source-findings 26) and the Haar side (s-shell-maximal, source-findings 23, 24). The theorem of [Kar1] on PC-multipliers is not used. The statement is one of sufficiency: that log n is best possible is neither claimed in C1 nor proved (source-findings 27).

NODE: cor-c2
KIND: corollary
TITLE: Corollary C2: a positive nondecreasing w with (a4) is a UC-multiplier for every system (r33) (isUCMultiplier_of_isShellPolynomialSystem)
STATEMENT_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1363-L1366
PROOF_SOURCE: Fourier_Haar_Multiplers.tex#S7@L1362-L1362
CONTRACT_ID: paper.c_C2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d ∈ ℕ; r : ℕ → ℕ^d and P : ℕ → L²(𝕋^d) with IsShellPolynomialSystem r P (the hypothesis of cor-c1); w : ℕ → ℝ with w_n > 0 for all n, nondecreasing, and ∑_{n∈ℕ} 1/((n+1) w_n) < ∞
SOURCE_QUANTIFIERS: ∀ d, r, P, w
SOURCE_CONCLUSION: w is a UC-multiplier for P
CONSTANT_SCOPE: none (qualitative)
FROZEN_FILE: FourierHaarMultipliers/Frozen/ShellUCMultiplier.lean
FROZEN_DECL: FourierHaarMultipliers.isUCMultiplier_of_isShellPolynomialSystem
FROZEN_ANCHOR_ID: c2_v1
FROZEN_ABI_SHA256: a440d303c47b7d10ccb8809e9a747348675bc62131d68aa1af59753a045cc351
DEPS: d-shell-polynomial-system, d-uc-multiplier, s-shell-log-bound, s-log-uc
ROUTES: -
ROUTE_FOR: -
EDGE: d-shell-polynomial-system | Fourier_Haar_Multiplers.tex#S7@L1363-L1366 | the hypothesis on P
EDGE: d-uc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1363-L1366 | the conclusion
EDGE: s-shell-log-bound | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | (t8) for P
EDGE: s-log-uc | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | from (t8) to UC-multipliers
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
LEAN_STATUS: PROVED
LEAN_REF: FourierHaarMultipliers/Frozen/ShellUCMultiplier.lean:FourierHaarMultipliers.isUCMultiplier_of_isShellPolynomialSystem
LEAN_NOTE: sealed anchor c2_v1, provider FourierHaarMultipliers.Internal.ShellUCMultiplier; with shellPolynomials_unconditional_multiplier; orchestrator-verified build and axiom audit 2026-12-13
NOTE: Ruling R47; w is numbered from 0 (ruling R43), so (a4) is ∑ 1/((n+1) w_n) < ∞. The source combines Theorem OT1, which is about the Haar system, with the remark after it (Poleshchuk); here C2 follows directly from (t8), and neither OT1 nor the theorem of Poleshchuk is used (source-findings 25). C1 is not a prerequisite, only (t8) is. The converse, necessity of (a4), is not claimed and is false for some of these systems (source-findings 22).

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **215**
* Frozen anchors: **74**
* Versioned statement contracts: **215**
* Total edges: **879**
* Root-closure nodes: **215**
* Dependency leaves in root closure: **28**
* Assumption boundary leaves: **0**
* External boundary leaves: **0**
* Alternative routes: **0**
* Topology review queue: **0**
* Explicit source gaps: **39**
* Coverage items: **315**; excluded: **71**

### Roots

* `l-pointwise` [REVIEWED; frozen] — contract `paper.l_pointwise@1`
* `l-pointwise-op` [REVIEWED; frozen] — contract `paper.l_pointwise_operator@1`
* `e-pointd` [REVIEWED; frozen] — contract `paper.e_pointd@1`
* `c-haar-resolution` [REVIEWED; frozen] — contract `paper.haar_resolution@1`
* `p-p1` [REVIEWED; frozen] — contract `paper.p_P1@1`
* `t-t2-forward` [REVIEWED; frozen] — contract `paper.t_T2_forward@1`
* `t-t2-reverse` [REVIEWED; frozen] — contract `paper.t_T2_reverse@1`
* `cor-c-smooth` [REVIEWED; frozen] — contract `paper.c_C_smooth@1`
* `c-haar-block-expansion` [REVIEWED; frozen] — contract `paper.DeltaH_n_projection@1`
* `c-block-multiplier-resolution` [REVIEWED; frozen] — contract `paper.T_n_orthogonal_resolution@1`
* `e-sharplp` [REVIEWED; frozen] — contract `paper.e_sharpLP@1`
* `t-t1` [REVIEWED; frozen] — contract `paper.t_T1@1`
* `c-torus-block-resolution` [REVIEWED; frozen] — contract `paper.T_n_torus_resolution@1`
* `c-torus-haar-resolution` [REVIEWED; frozen] — contract `paper.DeltaH_n_torus_resolution@1`
* `c-torus-haar-expansion` [REVIEWED; frozen] — contract `paper.DeltaH_n_torus_projection@1`
* `t-t3` [REVIEWED; frozen] — contract `paper.t_T3@1`
* `l-haarshift` [REVIEWED; frozen] — contract `paper.l_haarshift@1`
* `l-down` [REVIEWED; frozen] — contract `paper.l_down@1`
* `l-up` [REVIEWED; frozen] — contract `paper.l_up@1`
* `l-ell2smooth` [REVIEWED; frozen] — contract `paper.l_ell2smooth@1`
* `t-t5` [REVIEWED; frozen] — contract `paper.t_T5@1`
* `t-t8` [REVIEWED; frozen] — contract `paper.t_T8@1`
* `t-t4` [REVIEWED; frozen] — contract `paper.t_T4@1`
* `cor-c1` [REVIEWED; frozen] — contract `paper.c_C1@1`
* `cor-c2` [REVIEWED; frozen] — contract `paper.c_C2@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `d-bounded-arrays` [REVIEWED] — The set 𝕃_N^d of arrays Λ = {λ_k(𝐧)} of N rows with ‖λ_k(𝐧)‖ ≤ 1 (boundedArrays)
* `d-coord-filtration` [REVIEWED] — The filtration of ℝ^d given by ℱ_n in the variable x_j and all Borel sets in the other variables (coordFiltration)
* `d-dyadic-left` [REVIEWED] — Left endpoint of the dyadic interval of scale 2^{-n} containing x
* `d-dyadic-rectangle` [REVIEWED] — Dyadic rectangle D_𝐧 = {ξ : 2^{n_j} < ‖ξ_j‖ ≤ 2^{n_j+1} for all j} (dyadicRectangle)
* `d-fourier-transform` [REVIEWED] — Fourier transform f^(ξ) = ∫ e^{-2πi x·ξ} f(x) dx on ℝ^d (fourierTransform)
* `d-frequency-block` [REVIEWED] — Dyadic blocks Δ_0 = {0}, Δ_n = {j ∈ ℤ : 2^{n-1} ≤ ‖j‖ < 2^n}, n ≥ 1 (pblocks; frequencyBlock)
* `d-grid-distance` [REVIEWED] — Grid distance d_n(t) = dist(t, 2^{-n}ℤ)
* `d-haar-mother` [REVIEWED] — The Haar function h of the real line (haarMother)
* `d-kernel-conditions` [REVIEWED] — Adapted kernel family — L∞ kernel sequence satisfying K1)-K4) (IsAdaptedKernelFamily)
* `d-kernel-operator` [REVIEWED] — Kernel operators U_n f(x) = ∫ K_n(x,y) f(y) dy (y26)
* `d-log-maximal-bound` [REVIEWED] — The maximal inequality (t8) for all finite sequences of distinct members of φ, with constant C for the squares (HasLogMaximalBound)
* `d-lp-space` [REVIEWED] — The complex space L^p(ℝ^d) (LpSpace)
* `d-martingale-difference` [REVIEWED] — Martingale difference sequence (g_n)_{n∈ℤ} for a filtration (ℱ_n)_{n∈ℤ} (IsMartingaleDifference)
* `d-maximal-function` [REVIEWED] — Maximal function M_q (one-dimensional; M = M_1)
* `d-product-system` [REVIEWED] — Tensor product system g_𝐧(𝐱) = g^{(1)}_{n_1}(x_1) ⋯ g^{(d)}_{n_d}(x_d) ((t2); productSystem)
* `d-rectangle-shell` [REVIEWED] — The shells U_l of an increasing sequence of coordinate rectangles ((rect); rectangleShell)
* `d-shift-array` [REVIEWED] — Shifted array Λ_𝐡 = {λ_k(𝐧+𝐡)} with λ_k(𝐦) = 0 for 𝐦 ∉ ℕ^d (shiftArray)
* `d-smooth-space` [REVIEWED] — D-smooth space: ‖x+y‖² + ‖x-y‖² ≤ 2‖x‖² + 2D²‖y‖² (Dsmooth; IsSmoothSpace)
* `d-square-function` [REVIEWED] — Square function (∑_𝐧 |F_𝐧|²)^{1/2} with values in [0,∞] (squareFunction)
* `d-tensor-kernel-operator` [REVIEWED] — Tensor kernel operators 𝒰_𝐧 f(𝐱) = ∫ K_𝐧(𝐱,𝐲) f(𝐲) d𝐲 (tensorKernelOperator)
* `d-torus-measure` [REVIEWED] — Haar probability measure of 𝕋^d = (ℝ/ℤ)^d (torusMeasure)
* `d-uc-multiplier` [REVIEWED] — UC-multiplier: under (t7) the series converges a.e. after every rearrangement (IsUCMultiplier)
* `d-weak-lp-norm` [REVIEWED] — Quasi-norm of weak L^p (L^{p,∞}; weakLpNorm)
* `d-weyl-multiplier` [REVIEWED] — a.e. convergence Weyl multiplier w for a sequence φ in L²(μ) (IsWeylMultiplier)
* `s-a4-blocks` [REVIEWED] — The condition (a4) on doubly exponential blocks, and convergence of a series from summable block maxima (UCMultiplier)
* `s-log-blocks` [REVIEWED] — Doubly exponential blocks B_k = {n : 2^{2^k} ≤ n+1 < 2^{2^{k+1}}} and the convergence criterion for them (WeylMultiplier)
* `s-positive-kernel-sq` [REVIEWED] — Square functions of positive kernels: the p = 2, p > 2 and duality bounds (PositiveKernel)
* `s-two-point` [REVIEWED] — Two-point inequality for 1 < p ≤ 2 in a complex inner product space, with the parallelogram law (TwoPointInequality)

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* _(none)_

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `c-block-multiplier-resolution` [REVIEWED] — The multipliers 𝒯_𝐧 exist on L^p, 1 < p < ∞, are unique, mutually orthogonal, self-adjoint on L^p ∩ L^2 and sum to I unconditionally (exists_unique_blockMultiplier)
* `c-haar-block-expansion` [REVIEWED] — ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤} for f ∈ L^p, 1 < p < ∞: haarBlock is the projection onto the Haar block (haarBlock_ae_eq_tsum_haarFunction)
* `c-haar-resolution` [REVIEWED] — ∑_𝐧 ΔH_𝐧 = I unconditionally in L^p(ℝ^d), and bounded Haar multipliers converge (hasSum_haarBlock)
* `c-torus-block-resolution` [REVIEWED] — {𝒯_𝐧}, 𝐧 ∈ ℕ^d, is a complete family of mutually orthogonal projections on L^p(𝕋^d), 1 < p < ∞ (torusBlock_resolution)
* `c-torus-haar-expansion` [REVIEWED] — ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤} on 𝕋^d: the composition of one-dimensional operators is the projection onto the 𝐧-th Haar block of [0,1)^d (torusHaarBlock_ae_eq_sum_torusHaarFunction)
* `c-torus-haar-resolution` [REVIEWED] — {ΔH_𝐧}, 𝐧 ∈ ℕ^d, is a complete family of mutually orthogonal projections on L^p(𝕋^d), 1 < p < ∞ (torusHaarBlock_resolution)
* `e-repn` [REVIEWED] — Integral representation (repn): T_{h,n} f(x) = ∫ K_{h,n}(x,t) f(t) dt
* `s-approx-id` [REVIEWED] — Approximate-identity domination: ∫ 2^m |g(t)| (1+2^m|x−t|)^{-(1+δ)} dt ≲ M g(x)
* `s-block-multiplier-selfadjoint` [REVIEWED] — Self-adjointness of the operators with symbol 1_{D_𝐧}: ∫ (T f) conj g = ∫ f conj(T g) on L^p ∩ L^2 (BlockMultiplier)
* `s-dilation-shift` [REVIEWED] — Dilation covariance of the Haar family and shift invariance of the maximal bounds: ‖ℋ*_{Λ_𝐡}‖ = ‖ℋ*_Λ‖ (shiftinv) (LpDilation)
* `s-dyadic-avg-enn` [REVIEWED] — Algebra of the dyadic averages E_n φ = 2^n ∫_{I_n(x)} φ of [0,∞]-valued functions (DyadicAverage, eDyadicAverage)
* `s-dyadic-avg-hilbert` [REVIEWED] — Algebra of the Hilbert-space valued dyadic averages E_n G and differences D_n G (DyadicAverage)
* `s-enn-transfer` [REVIEWED] — Transfer of a one-dimensional kernel bound from ℂ-valued to [0,∞]-valued functions
* `s-haar-block-md` [REVIEWED] — (ΔH_𝐧 f)_𝐧 is a multi-parameter martingale difference family for every f ∈ L^p(ℝ^d), 1 < p < ∞ (HaarMartingale)
* `s-haar-block-ops` [REVIEWED] — ΔH_𝐧 as a bounded operator haarL on L^p(ℝ^d): agreement with haarBlock and with tensorHaarDifference, orthogonality, self-adjointness (TensorHaarKernel)
* `s-haar-kernel-1d` [REVIEWED] — One-dimensional kernel identities: the kernel of ΔH_n, K^T adapted, ΔH_n∘U_{n+h} and U_{n+h}∘ΔH_n have the transition kernels (TensorHaarKernel)
* `s-haar-mother-kernel` [REVIEWED] — The kernel of ΔH_n is h_{n-1,k}(x) h_{n-1,k}(y) with k = ⌊2^{n-1} x⌋: 2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y) = h_{n-1,k}(x) h_{n-1,k}(y) (HaarBlockExpansion)
* `s-haar-partial-sums` [REVIEWED] — Box partial sums of the Haar blocks converge: ∑_{‖𝐧‖_∞≤N} ΔH_𝐧 f → f in L^p(ℝ^d) (HaarPartialSums)
* `s-k5-tensorize` [REVIEWED] — K5) tensorizes: 𝒰^±_𝐧𝒰_𝐧 = 𝒰_𝐧 = 𝒰_𝐧𝒰^±_𝐧 on L^p(ℝ^d) (KernelSquareFunction)
* `s-kernel-band-ops` [REVIEWED] — The operators 𝒰_𝐧 and 𝒰^±_𝐧 on L^p(ℝ^d): a.e. identification, adjoint of the band operator, and the composites ΔH_𝐧∘𝒰_{𝐧+𝐡}, 𝒰_{𝐧+𝐡}∘ΔH_𝐧 (TensorHaarKernel)
* `s-lp-square-calculus` [REVIEWED] — Calculus of the square function of an L^p family: shift invariance, monotonicity, partial sums, tails, Minkowski, Hölder pairing, converse of Hölder (LpSquareFunction)
* `s-maximal-shift-sum` [REVIEWED] — Abstract form of the two halves of T2: a series ∑_𝐡 g_𝐡-terms with geometric decay inherits the maximal bound, strongly and weakly (TransferenceSeries)
* `s-mq-mono` [REVIEWED] — Monotonicity M ≤ M_q for q ≥ 1
* `s-ms-congr` [REVIEWED] — M_q^S(g)(𝐱) depends only on the a.e. class of g, at every 𝐱
* `s-ms-measurable` [REVIEWED] — Measurability of the inner iterated maximal function in an outer variable
* `s-op-convergence` [REVIEWED] — If M_q(g)(x) < ∞ then g satisfies the integrability hypothesis of (repn)
* `s-reverse-series` [REVIEWED] — Transference series, reverse: ∑_𝐧 λ_k(𝐧) ΔH_𝐧 f = ∑_𝐡 ∑_𝐦 λ_k(𝐦-𝐡) S_𝐦(B_𝐡 f) for a resolution of the identity of orthogonal projections
* `s-sharp-resolution` [REVIEWED] — The operators with symbol 1_{D_𝐧} resolve the identity unconditionally in L^p, 1 < p < ∞ (SharpTransference)
* `s-shell-maximal` [REVIEWED] — The Haar side of C1: the maximal function of N sums of ΔH_𝐧 g over sets of shells has square integral ≤ C (1 + log N) ‖g‖² (exists_shell_maximal_le)
* `s-symbol-calculus` [REVIEWED] — Calculus of operators with a symbol: Fourier inversion for Schwartz functions, identity, composition, finite sums, scalar multiples, a.e. change of the symbol, uniqueness (FourierSymbol)
* `s-symbol-operations` [REVIEWED] — Operations on symbols: conjugation by modulations, unconditional series of operators, dilation covariance, product formula for sums over ℤ^d (SymbolOperations)
* `s-symbol-pairing` [REVIEWED] — Pairing, consistency and integrable symbols: ∫ (T f) g = ∫ f (T' g) for symbols m and m(-ξ); agreement of the operators on L^p and L^{p'}; (m f^)^∨ on L^1 ∩ L^p (SymbolPairing)
* `s-tensor-calculus` [REVIEWED] — Calculus of the tensor integral operators: composition, adjoint, sums over a box, null sets, separate variables (TensorOperator)
* `s-tensor-lp-square` [REVIEWED] — d-dimensional Haar Littlewood-Paley inequalities for the composed ΔH_𝐧: ‖sq_E(ΔH_𝐧 f)‖_p ≲ ‖f‖_p and ‖∑_E ΔH_𝐧 g_𝐧‖_p ≲ ‖sq_E(g_𝐧)‖_p (TensorLittlewoodPaley)
* `s-tensor-operator` [REVIEWED] — Schur-class kernels and the bounded operator f ↦ ∫∏_j k_j(x_j,y_j) f(y) dy on L^p(ℝ^d) (TensorOperator)
* `s-torus-cube` [REVIEWED] — 𝕋^d and the unit cube [0,1)^d: measure preserving identification, tiling of ℝ^d, Fourier coefficients as integrals over the cube (TorusCube)
* `s-torus-haar-kernel` [REVIEWED] — On the unit cube the kernel of U_𝐧 is ∑_𝐤 h_{𝐧,𝐤}(x) h_{𝐧,𝐤}(y) over the 𝐧-th Haar block of [0,1)^d (TorusHaarFunction)
* `s-torus-haar-line` [REVIEWED] — ΔH_𝐧 on 𝕋^d is the restriction of U_𝐧 to the unit cube: ΔH_𝐧 f = U_𝐧(E f) on Q, ΔH_𝐧 J_𝐥 = J_𝐥 U_𝐧; orthogonality and convergence on L^p(𝕋^d) (TorusHaar)
* `s-torus-series` [REVIEWED] — Unconditional convergence on 𝕋^d: ∑_𝐧 𝒯_𝐧 f = f in L^p(𝕋^d), and ∑_𝐧 λ(𝐧) 𝒯_𝐧 f converges with a bound uniform in ‖λ‖ ≤ 1 (TorusSeries)
<!-- END PROOF DEPGRAPH GENERATED -->
