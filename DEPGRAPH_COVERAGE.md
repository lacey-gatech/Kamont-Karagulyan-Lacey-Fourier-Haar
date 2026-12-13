# Proof-source coverage manifest — FourierHaarMultipliers (Phases 1-7)

CORPUS: Fourier_Haar_Multiplers.tex | sha256:b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2

Every theorem-like source unit, definition, reused display, citation, and
candidate substantive proof paragraph receives exactly one disposition.
Slices: tex:263-467 (Section 2 through Remark 2.4), tex:470-491 (Section 3.1), and Phase 3: tex:493-667
(rest of Section 3) with the earlier displays tex:196-232 and the recalled tex:387-400 (u41, y21).
REASON prefixes of Phase 3, 4, 5, 6 and 7 items: USED (a node models the step), REPLACED (the source step is
replaced by the listed nodes), NOT NEEDED (no node; excluded).
Phase 4 (writer-phase4-2026-12-12): tex:182-232 (Haar system, Haar block projection, sharp blocks, D_n, Theorem T1)
and Section 4, tex:668-711 (proof of T1). Twelve older items (cov-haar-block-projection-remark-h-n and eleven
cov3-* items on tex:196-232 and 513-514) were revised because they said that the Haar-block projection,
the sharp blocks, the maximal operator of the Fourier multipliers or Theorem T1 were not needed. The new
items have ids cov4-*. The twelve and the new items were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md and
docs/GLOBAL-REVIEW-PHASE4-2026-12-12.md.
Phase 5 (writer-phase5-2026-12-12): Section 5, tex:717-1012 (the periodic case: the blocks of Z, Theorem T3, the
modifications to the proof, the three shift lemmas, the proof of T3). The formal proof of T3 is not the
paper's, so most items on its proof are REPLACED or NOT NEEDED. The new items have ids cov5-*; no older item
was changed. The new items were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE5-2026-12-12.md.
Phase 6 (writer-phase6-2026-12-12): Theorem T4 in the introduction, tex:243-255, and Section 6, tex:1014-1205 (T8, D-smooth
spaces, Lemma ell2smooth, T5 and the proof of T4). No earlier item covered tex:233-262, so none was revised; the
overview passages tex:233-241 and 256-262 have three items, all EXCLUDED. Each result that Section 6 cites is REPLACED by proved
nodes or NOT NEEDED. The new items have ids cov6-*; they were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md.
Phase 7 (writer-phase7-2026-12-13): Section 7, tex:1207-1366 (Weyl multipliers, the shells, Corollaries C1 and C2), the abstract
(tex:131-140), Section 1.1 with the headings (tex:142-181) and the comment tex:402-404, which had no items before. The
whole mathematical text, tex:131-1366, is now covered; the lines of Sections 2-6 outside every item are headings,
typesetting commands and connecting words between displays. The results of the literature quoted in Section 7 are
REPLACED by proved nodes or NOT NEEDED; none is an external leaf. One older item was revised,
cov6-intro-organization, because it said that Section 7 is not part of the graph. The new items have ids cov7-*; they and
the revised item were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md,
docs/GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md and docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md.

## Inventory

ITEM: cov-r37-kernel-family-data-l-sequence
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L265-L268
DISPOSITION: NODE d-kernel-conditions
REASON: carrier data of IsAdaptedKernelFamily [r37 kernel-family data (L∞ sequence)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-k1-k4-kernel-conditions
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L270-L276
DISPOSITION: NODE d-kernel-conditions
REASON: modeled as one structure node per instruction (docs/frozen-structures.json) [K1)-K4) kernel conditions]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y26-operators-u-n
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L277-L280
DISPOSITION: NODE d-kernel-operator
REASON: frozen anchor paper.U_n, Phase 2 [y26 operators U_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-uniform-l-p-boundedness-of-u
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L281-L283
DISPOSITION: NODE s-tensor-operator, s-haar-kernel-1d
REASON: USED in part: U_n is bounded on L^p, 1 < p < ∞, because K_n is of Schur class (s-haar-kernel-1d (iv)) and s-tensor-operator (b) applies with d = 1; the uniformity in n, the endpoints p = 1, ∞ and the pointwise bound |U_nf| ≲ μ M f are not used [uniform L^p boundedness of U_n and |U_nf| ≲ μ M f]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-r15-haar-operators-h-n-h
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L285-L289
DISPOSITION: NODE d-haar-average, d-haar-difference
REASON: frozen anchors paper.H_n and paper.DeltaH_n, Phase 2 [r15 Haar operators H_n, ΔH_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12

ITEM: cov-dyadic-interval-i-n-x
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L289-L289
DISPOSITION: NODE d-dyadic-interval, d-dyadic-left
REASON: frozen anchors paper.I_n / paper.I_n_left; half-open convention [dyadic interval I_n(x)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-haar-block-projection-remark-h-n
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L289-L290
DISPOSITION: NODE s-dyadic-avg-hilbert, s-haar-block-ops, c-haar-block-expansion
REASON: USED in part: ΔH_mΔH_n = δ_{mn}ΔH_n and the self-adjointness of ΔH_n are s-dyadic-avg-hilbert (v), (vi) and s-haar-block-ops (b), (c); that the range is the span of the n-th Haar block is c-haar-block-expansion (Phase 4, ruling R27; it was not used before) [Haar-block projection remark (ΔH_n orthogonal projection)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov-thn-transition-operators-t-h-n
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L292-L293
DISPOSITION: NODE d-transition-operator
REASON: frozen anchor paper.T_hn, Phase 2 [Thn transition operators T_{h,n}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-y1-operator-t-h-n-t
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L294-L295
DISPOSITION: EXCLUDED
REASON: not consumed by root closure (used in later sections) [y1 operator T_h = Σ_n T_{h,n}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-repn-integral-representation-t-h-n
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L301-L304
DISPOSITION: NODE e-repn
REASON: operator identity consumed by l-pointwise-op; asserted without proof in the source, ruling R12 [repn integral representation T_{h,n}f = ∫K_{h,n}(·,t)f(t)dt]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-y19-kernel-formula-for-k-h
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L305-L309
DISPOSITION: NODE d-transition-kernel
REASON: frozen anchor paper.K_hn; the formula is the definition [y19 kernel formula for K_{h,n}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-osc-oscillation-bound
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L310-L314
DISPOSITION: NODE e-osc
REASON: reused basic estimate feeding both far-field bounds [osc oscillation bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-constancy-of-k-h-n-t
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L315-L315
DISPOSITION: EXCLUDED
REASON: not used in the proof of any root; false as printed, the correct length is 2^{-n}, since the first average in (y19) changes between the two halves of I_{n-1}(x) (docs/SOURCE-FINDINGS.md, 1) [constancy of K_{h,n}(·,t) on dyadic intervals of length 2^{-n+1}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-wlog-reduction-of-k2-to-2
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L317-L323
DISPOSITION: NODE e-u2
REASON: single node; the WLOG is realized as the internal case split of e-u2's proof (not as an axiom modification) [WLOG reduction of K2) to 2^n|y−y'| ≤ 1, and u2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-j0-near-field-definition
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L325-L330
DISPOSITION: NODE d-near-field
REASON: reused construction (statement hypotheses of y12/y14, base of the J_k dilates, domain of the Hölder step) [J0 near-field definition]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-farcond-far-field-geometry
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L330-L336
DISPOSITION: NODE e-farcond
REASON: enabling geometric lemma for u2 applicability, reused by y12 and y14 [farcond far-field geometry]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y12-far-field-bound-h-0
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L338-L345
DISPOSITION: NODE e-y12
REASON: substantive estimate consumed by s-y7 [y12 far-field bound (h ≥ 0)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y14-far-field-bound-h-0
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L346-L351
DISPOSITION: NODE e-y14
REASON: substantive estimate consumed by s-y15 [y14 far-field bound (h < 0)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-trivbd-trivial-bound
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L352-L358
DISPOSITION: NODE e-trivbd
REASON: consumed by s-y15a [trivbd trivial bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y22-interval-integral-bound
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L360-L373
DISPOSITION: NODE e-y22
REASON: substantive estimate (only use of K3)) consumed by e-y13; its internal three-way case split kept inside the node [y22 interval integral bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-endpoints-of-i-n-x-i
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L374-L375
DISPOSITION: NODE s-grid-endpoints
REASON: the dyadicLeft grid fact bridging y22 to y13; plausible independent Lean lemma on the frozen dyadic definitions [endpoints of I_n(x), I_{n-1}(x) lie in 2^{-n}ℤ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y13-grid-distance-kernel-bound
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L374-L379
DISPOSITION: NODE e-y13
REASON: substantive estimate consumed by s-u56 [y13 grid-distance kernel bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-d-n-grid-distance
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L379-L379
DISPOSITION: NODE d-grid-distance
REASON: reused by y13 and the counting step [d_n grid distance]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-r24-maximal-function-m-q
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L381-L385
DISPOSITION: NODE d-maximal-function
REASON: frozen anchor paper.M_q [r24 maximal function M_q]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-strong-maximal-operator-m-q-s
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L385-L387
DISPOSITION: NODE d-coord-maximal, d-strong-maximal
REASON: frozen anchors paper.M_q_coord and paper.M_q_S, Phase 2, rulings R6 and R7 [strong maximal operator M_q^S]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-u41-fefferman-stein-vector-valued-maximal
KIND: external
SOURCE: Fourier_Haar_Multiplers.tex#S2@L387-L394
DISPOSITION: NODE s-max-theorem, s-positive-kernel-sq, s-stein, s-dyadic-avg-enn, s-tk-vector-bound, s-tensor-vector-bound
REASON: REPLACED: the Fefferman-Stein inequality (u41) and its coordinatewise iteration (tex:394) are neither used nor cited in Phase 3 (no external leaf); the listed nodes (scalar maximal theorem, positive-kernel square functions, weighted vector bounds in ℝ and ℝ^d) replace it in the proof of P1 [u41 Fefferman-Stein vector-valued maximal inequality (and its iterated d-dimensional form)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-y21-haar-littlewood-paley-inequality-and
KIND: external
SOURCE: Fourier_Haar_Multiplers.tex#S2@L396-L400
DISPOSITION: NODE s-haar-lp-upper, s-haar-lp-lower, s-tensor-lp-square, s-haar-lp-bounds, s-dyadic-avg-hilbert, s-two-point, s-haar-square-upper-le2, s-haar-sum-lower-le2, s-haar-lower-le2, s-haar-duality
REASON: REPLACED: (y21) and its d-dimensional analogue are proved from scratch in Phase 3 (the one-dimensional two-sided inequality as s-haar-lp-upper and s-haar-lp-lower, the iteration as s-tensor-lp-square), not cited; no external leaf [y21 Haar Littlewood-Paley inequality (and d-dimensional analogue)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-lemma-2-3-statement-point-incl
KIND: lemma
SOURCE: Fourier_Haar_Multiplers.tex#S2@L405-L414
DISPOSITION: NODE l-pointwise, l-pointwise-op
REASON: the two root anchors for Lemma 2.3 (ruling R11); the premises L406-L407 and the rate L412-L413 belong to both [Lemma 2.3 statement (point) incl. explicit γ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-in-particular-t-h-n-g
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L411-L412
DISPOSITION: NODE l-pointwise-op, s-op-convergence
REASON: second anchor for Lemma 2.3, ruling R11; the convergence of the integrals is a separate step because the source does not address it ["In particular |T_{h,n}g(x)| ≲ γ^{|h|}M_q(g)(x)"]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-proof-setup-annuli-j-k-and
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L416-L421
DISPOSITION: NODE s-annuli
REASON: reused construction feeding all four case steps [proof setup — annuli J_k and split A + B]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y15a-near-field-bound-h-0
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L423-L426
DISPOSITION: NODE s-y15a
REASON: substantive case estimate [y15a near-field bound, h < 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-approximate-identity-maximal-domination-inline-claim
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L427-L428
DISPOSITION: NODE s-approx-id
REASON: asserted without proof; nontrivial standard estimate, plausible independent Lean lemma [approximate-identity maximal domination (inline claim)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y15-far-field-bound-h-0
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L429-L432
DISPOSITION: NODE s-y15
REASON: substantive case estimate [y15 far-field bound, h < 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-h-0-combination-a-b-2
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L433-L433
DISPOSITION: NODE l-pointwise, s-mq-mono
REASON: final-combination algebra folded into the root per the no-atomization rule [h < 0 combination A + B ≲ 2^{-|h|min{δ,1}}Mg ≤ γ^{|h|}M_q g]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-y7-far-field-bound-h-0
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L435-L443
DISPOSITION: NODE s-y7
REASON: substantive case estimate with annular summation [y7 far-field bound, h ≥ 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-h-lder-near-field-application
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L443-L447
DISPOSITION: NODE s-u56
REASON: grouped with u56 (one lemma: Hölder + kernel q'-norm) per the task's framing [Hölder near-field application]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-d-n-counting-display-unlabeled-after
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L448-L452
DISPOSITION: NODE s-dn-count
REASON: nontrivial counting/change-of-variable argument, independent Lean lemma [d_n counting display (unlabeled, after L448)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-u56-near-field-conclusion-h-0
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L453-L456
DISPOSITION: NODE s-u56
REASON: conclusion of the Hölder step [u56 near-field conclusion, h ≥ 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-h-0-combination-and-m-m
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S2@L457-L457
DISPOSITION: NODE l-pointwise, s-mq-mono
REASON: final combination folded into root; the recalled M ≤ M_q is node s-mq-mono [h ≥ 0 combination and M ≤ M_q]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-qchoice-conditions-on-q
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L463-L465
DISPOSITION: NODE e-pointd
REASON: L491 imports these conditions into (pointd): q > 1 and q'δ ≥ 2 are hypotheses of e-pointd, and q < min{2,p,p'} is not used (ruling R9) [qchoice]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-remark-2-4-gammap-qchoice
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L460-L467
DISPOSITION: NODE s-tk-vector-bound
REASON: USED in a changed form: the existence of an admissible q for every δ > 0 and the dependence of the rate on (δ,p) only are part of the proof of s-tk-vector-bound, with 1 < q < (p/2)' (for p > 2) in place of 1 < q < min{2,p,p'}; the display (qchoice) has its own item [Remark 2.4 gammap]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reader-phase3-2026-12-12

ITEM: cov-standing-convention-m-n-h
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S2@L298-L299
DISPOSITION: EXCLUDED
REASON: standing notational convention (fix h,n ∈ ℤ; m = n+h); absorbed into each node's SOURCE_QUANTIFIERS, which universalize the fixed h, n and expand m = n+h; no independent mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-s2-2026-12-12
REVIEWER: reviewer-slice-s2-2026-12-12

ITEM: cov-s3-standing-premise
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L471-L472
DISPOSITION: NODE e-pointd
REASON: standing premise of Section 3.1 (functions on ℝ^d, one-dimensional family satisfying K1)-K4)); it is the first hypothesis of e-pointd and the locator of its edge to d-kernel-conditions [carrier ℝ^d and the family K_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-global-phase2-2026-12-12

ITEM: cov-s3-tensor-kernels-u-bold-n
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L472-L477
DISPOSITION: NODE d-tensor-kernel-operator, s-tensor-operator
REASON: USED: frozen anchor paper.U_n_tensor (Phase 3; deferred by ruling R10 in Phase 2) [tensor kernels K_𝐧 and operators U_𝐧]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-s3-delta-h-bold-n-commute
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L477-L480
DISPOSITION: NODE d-tensor-haar-difference, d-haar-block, s-tensor-calculus, s-haar-block-ops
REASON: USED: ΔH_𝐧 on ℝ^d (frozen anchors paper.DeltaH_n_tensor, paper.DeltaH_n_Lp, ruling R14); the commutation of operators in distinct variables (cites Kar6, Lemma 7) is replaced by the separate-variables identity proved by Fubini in s-tensor-calculus (e) [ΔH_𝐧 and commutation]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-s3-t-bold-h-n-composition
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L480-L483
DISPOSITION: NODE s-kernel-band-ops, s-tensor-calculus
REASON: USED: T_{𝐡,𝐧} = ΔH_𝐧∘𝒰_{𝐧+𝐡} as a product of the one-variable composites is item (c) of s-kernel-band-ops (via tensorL_comp) [T_{𝐡,𝐧} as a composition]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-s3-prodker-kernel-of-t
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L483-L483
DISPOSITION: NODE s-kernel-band-ops, s-haar-kernel-1d
REASON: USED: 'T_{𝐡,𝐧} has the integral kernel prodker' is item (c) of s-kernel-band-ops, resting on the one-dimensional identity of s-haar-kernel-1d (v) [prodker, the kernel claim]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov-s3-prodker-formula
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L483-L486
DISPOSITION: NODE d-tensor-kernel
REASON: frozen anchor paper.K_hn_tensor, ruling R10 [prodker, the product formula]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-s3-pointd
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L487-L490
DISPOSITION: NODE e-pointd, s-enn-transfer, s-tensor-iteration, s-ms-measurable, s-ms-congr
REASON: frozen anchor paper.e_pointd; the one-line proof 'iterating Lemma 2.3 in each variable' is split into its substantive steps [pointd]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov-s3-pointd-choice-of-q
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L491-L491
DISPOSITION: NODE e-pointd
REASON: the hypotheses on q used by the bound are q > 1 and q'δ ≥ 2; the upper bound on q in (qchoice) is not used, ruling R9 [M_q^S and the choice of q]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: reviewer-slice-phase2-2026-12-12

ITEM: cov3-haar-system-tensor-display
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L196-L200
DISPOSITION: NODE d-haar-function
REASON: USED: the d-dimensional Haar functions h_{𝐧,𝐤} (haarFunction, frozen anchor paper.h_nk_tensor) occur in c-haar-block-expansion; Phases 1-3 did not use them, ΔH_𝐧 entering there as the composition of the one-dimensional operators (ruling R14) [Haar system on ℝ^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-delta-h-projection-def
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L201-L202
DISPOSITION: NODE c-haar-block-expansion, d-haar-block, d-tensor-haar-difference, s-haar-mother-kernel
REASON: USED: ΔH_𝐧 on ℝ^d is the composition of tex:477-479 (ruling R14); that it equals the projection onto the Haar block span stated here is the root c-haar-block-expansion, proved in Phase 4 (ruling R27), from the one-dimensional kernel identity s-haar-mother-kernel; orthonormality of the Haar functions is not needed [ΔH_𝐧 as the orthogonal projection of L^2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-sharpblock-and-dn
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L203-L210
DISPOSITION: NODE d-block-multiplier, d-fourier-transform, d-dyadic-rectangle, s-block-multiplier-symbol
REASON: USED: (sharpblock) with its Fourier transform (ruling R23 for the normalization) becomes IsBlockMultiplier on L^1 ∩ L^p (ruling R24), D_𝐧 is dyadicRectangle; the formula is tied to the symbol 1_{D_𝐧} by s-block-multiplier-symbol [sharpblock and Dn]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-haar-blocks-resolution
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L212
DISPOSITION: NODE c-haar-resolution, s-haar-block-ops
REASON: USED: the Haar blocks are mutually orthogonal projections summing to the identity: root c-haar-resolution (R18: unconditional sum in L^p, convergence is a conclusion) and the orthogonality in s-haar-block-ops (R21 for the Haar family) [Haar blocks: orthogonal projections summing to I]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-sharp-blocks-resolution
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L211-L212
DISPOSITION: NODE c-block-multiplier-resolution, s-sharp-orthogonal-dilation, s-sharp-resolution, s-block-multiplier-selfadjoint
REASON: USED: the same statement for the Fourier family {𝒯_𝐧}, now proved: existence, uniqueness, orthogonality, self-adjointness and resolution of the identity in L^p are the root c-block-multiplier-resolution (rulings R24, R28); SOURCE_GAP there [𝒯_𝐧: projections summing to I]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-haar-lp-inequalities-claim
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L212-L213
DISPOSITION: NODE s-haar-lp-bounds, s-tensor-lp-square, s-haar-lp-upper, s-haar-lp-lower
REASON: REPLACED: the Littlewood-Paley inequalities of the Haar family (a product martingale decomposition) are asserted without proof here; Phase 3 proves them from scratch instead of citing them [Haar family satisfies Littlewood-Paley]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-sharp-lp-inequalities-claim
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L212-L213
DISPOSITION: NODE e-sharplp, s-sharp-lp-equiv
REASON: REPLACED: the classical product Littlewood-Paley decomposition of {𝒯_𝐧} is asserted without proof here; Phase 4 proves it as the root e-sharplp (= (sharpLP), tex:699-704) instead of citing it [𝒯_𝐧 satisfies Littlewood-Paley]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-lesssim-convention
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L215-L217
DISPOSITION: NODE p-p1, t-t2-forward, t-t2-reverse, cor-c-smooth, t-t1, e-sharplp
REASON: USED: a ≲ b with a constant depending only on d, p and the kernel parameters is made explicit in the CONSTANT_SCOPE of each root; the proofs show that the constants also depend on ν (P1) and on the constant B of (S2) (rulings R17, R20; source-findings 6); in T1 and (sharpLP) the constant depends on d and p only and ∼ is four implications with one constant (ruling R25, R26) [convention ≲]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-norm-equivalence-remark
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L217-L220
DISPOSITION: NODE t-t1
REASON: USED: the remark that T1 is an equivalence of operator norms for each fixed coefficient array, not a comparison of uniform bounds, is ruling R25: the four implications compare 𝒯*_Λ and ℋ*_Λ for the same Λ [remark before T1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-t1-statement
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S1@L221-L232
DISPOSITION: NODE t-t1
REASON: USED: Theorem T1 is the root t-t1 (frozen anchor paper.t_T1, ruling R25); its proof, tex:677-711, is covered by the cov4 items [Theorem T1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-t1-haar-maximal-operator
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L224-L226
DISPOSITION: NODE d-maximal-sum
REASON: USED: ℋ*_Λ f = sup_k |∑_𝐧 λ_k(𝐧) ΔH_𝐧 f| is maximalSum Λ (ΔH_· f) (ruling R18: unconditional sum in L^p) [the maximal operator ℋ*_Λ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t1-fourier-maximal-operator
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L224-L226
DISPOSITION: NODE t-t1, d-maximal-sum
REASON: USED: the maximal operator 𝒯*_Λ f = sup_k ‖∑_𝐧 λ_k(𝐧) 𝒯_𝐧 f‖ is maximalSum Λ (T_· f) with T the block multipliers (ruling R18: unconditional sum in L^p) [the maximal operator 𝒯*_Λ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-t1-weak-lp-norms
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L228-L231
DISPOSITION: NODE d-weak-lp-norm, t-t1
REASON: USED: the quasi-norm of L^{p,∞} behind ‖·‖_{L^p→L^{p,∞}} (ruling R19); the equivalences (T1-strong), (T1-weak) are the root t-t1 (the items cov4-t1-strong-display and cov4-t1-weak-display) [weak L^p norms]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-heading-subordinate
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S3@L493-L493
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: structural heading of Subsection 3.2 [Subordinate families]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-band-sum
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L494-L497
DISPOSITION: NODE d-band-operator
REASON: USED: frozen anchor paper.U_n_band, the band sum 𝒰^±_𝐧 [band operator 𝒰^±_𝐧]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-def-subord
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L498-L508
DISPOSITION: NODE d-is-subordinate, d-lp-family, d-lp-space
REASON: USED: Definition subord, frozen anchor paper.d_subord (rulings R15 adjoints, R16 (S2) at r ≠ p, R17 the constant B) [Definition subord]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-subord-s1
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L502-L502
DISPOSITION: NODE d-is-subordinate
REASON: USED: (S1) S_𝐧 = 𝒰^±_𝐧S_𝐧 = S_𝐧𝒰^±_𝐧, the fields band_left and band_right of the structure [(S1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-subord-s2
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L503-L508
DISPOSITION: NODE d-is-subordinate, d-square-function
REASON: USED: (S2) the square function bounds for S and for the adjoint family at r ∈ {p,p'}; the proofs use only S at p and the adjoints at p' (source-findings 7) [(S2)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-s2eq
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L504-L506
DISPOSITION: NODE d-square-function, d-is-subordinate
REASON: USED: the display (S2eq), square function with values in [0,∞] (anchor paper.square_function) [S2eq]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-subord-adjoint-family
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L507-L508
DISPOSITION: NODE d-is-subordinate
REASON: USED: the family of adjoints {S*_𝐧}, rendered by ruling R15 as a family S' with ∫(S_𝐧f)g = ∫f(S'_𝐧g) [adjoint family]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-dilation-covariant
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L509-L510
DISPOSITION: NODE d-dilation-covariant
REASON: USED: frozen anchor paper.d_subord_covariant, σ_𝐡^{-1}S_{𝐧+𝐡}σ_𝐡 = S_𝐧 [dilation covariant family]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-haar-family-dilation-covariant
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L512-L513
DISPOSITION: NODE s-dilation-shift
REASON: USED: the Haar family is dilation covariant, item (i) of s-dilation-shift (the source gives the grid argument without detail) [{ΔH_𝐧} dilation covariant]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-sharp-family-dilation-covariant
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L513-L514
DISPOSITION: NODE s-sharp-orthogonal-dilation
REASON: USED: dilation covariance of the Fourier family {𝒯_𝐧}, now needed for the second part of T2 in T1: the symbols 1_{D_𝐧} dilate as 2^𝐡 D_𝐧 = D_{𝐧+𝐡} [{𝒯_𝐧} dilation covariant]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov3-sigma-h-norm
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L514-L515
DISPOSITION: NODE s-dilation-shift
REASON: USED: σ_𝐡 is a bijection of L^r and of L^{r,∞} with ‖σ_𝐡f‖_r = 2^{-(h_1+…+h_d)/r}‖f‖_r; the factor cancels against that of the inverse, which is what s-dilation-shift uses [norm of σ_𝐡]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-finite-arrays-fatou
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L517-L519
DISPOSITION: NODE s-forward-series, s-reverse-series, s-maximal-shift-sum
REASON: REPLACED: the reduction to finite arrays λ_k(𝐧) by Fatou's lemma is not used; every array with |λ| ≤ 1 is treated directly with unconditional sums in L^p (R18), so source-findings 5 (uniform bounds for cutoffs) does not arise [reduction to finite arrays by Fatou]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-dense-subspace-ab
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L519-L521
DISPOSITION: NODE s-p1-forward, s-p1-dual
REASON: REPLACED: A_𝐡, B_𝐡 are defined on all of L^p as unconditional sums, not first on a dense subspace and then extended [A_𝐡, B_𝐡 on a dense subspace]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-statement
KIND: proposition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L523-L525
DISPOSITION: NODE p-p1
REASON: USED: Proposition P1 as the root p-p1 (frozen anchor paper.p_P1) [Proposition P1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-ab-definition
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L526-L528
DISPOSITION: NODE p-p1, d-haar-block
REASON: USED: the operators A_𝐡 and B_𝐡, as the conclusions HasSum of p-p1 (R18) [A_𝐡 and B_𝐡]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-y10
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L530-L532
DISPOSITION: NODE p-p1
REASON: USED: the display (y10), ‖A_𝐡‖+‖B_𝐡‖ ≲ γ^{‖𝐡‖₁}; here ≤ C·B·γ^{‖𝐡‖₁} [y10]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-gamma-constants
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L533-L534
DISPOSITION: NODE p-p1
REASON: USED with a change: γ is some number of (0,1) depending on (δ,p) only (ruling R20), weaker than the constant of Lemma 2.3; the implied constant depends on ν and on B (R17) [γ and the constant of P1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-duality-for-b
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L537-L540
DISPOSITION: NODE s-p1-dual, s-haar-kernel-1d
REASON: REPLACED: B_𝐡^* = A_𝐡 for the family {S*_𝐧} is not used; the bound and the convergence of B_𝐡 are proved by pairing with L^{p'}, finite sums, the converse of Hölder, and the estimates for (K^T,p') (K^T adapted: the content of 'K4)') [duality for B_𝐡]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-orthogonality
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L542-L542
DISPOSITION: NODE s-haar-block-ops, s-forward-series
REASON: USED: ΔH_𝐦ΔH_𝐧 = 0 for 𝐦 ≠ 𝐧, hence ΔH_𝐧A_𝐡f = ΔH_𝐧S_{𝐧+𝐡}f [orthogonality of the Haar blocks]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-lpstart
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L543-L546
DISPOSITION: NODE s-haar-lp-bounds, s-tensor-lp-square
REASON: REPLACED: the two-sided Littlewood-Paley inequality (y21) is not cited; only the upper bound ‖A_𝐡f‖_p ≲ ‖sq(ΔH_𝐧S_{𝐧+𝐡}f)‖_p and the vanishing of the tails are used, both proved [LPstart]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-s1-expansion
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L547-L550
DISPOSITION: NODE s-kernel-band-ops, s-haar-band-decay
REASON: USED: ΔH_𝐧S_{𝐧+𝐡}f = ∑_{‖𝐣‖_∞≤ν}T_{𝐡+𝐣,𝐧}(S_{𝐧+𝐡}f) from (S1), with T_{𝐡,𝐧} having the product transition kernel [S1 expansion]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-counting
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L551-L552
DISPOSITION: NODE s-haar-band-decay
REASON: USED: at most (2ν+1)^d terms and γ^{‖𝐡+𝐣‖₁} ≤ γ^{-dν}γ^{‖𝐡‖₁}, here with 2^{-c‖𝐡+𝐢‖₁} ≤ 2^{cdν}2^{-c‖𝐡‖₁} [counting of terms]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-pointd-application
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L552-L555
DISPOSITION: NODE s-tensor-vector-bound, s-tk-vector-bound, s-tk-row-point, s-tk-col-copoint
REASON: REPLACED: the pointwise bound by γ^{‖𝐡‖₁}M_q^S(S_{𝐧+𝐡}f) via (pointd) is not used (e-pointd is a root of Phase 2 but no node of Phase 3 consumes it); the one-dimensional Lemma 2.3 enters only through s-tk-row-point, and a vector bound replaces the pointwise bound [application of (pointd)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-u41-application
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S3@L556-L557
DISPOSITION: NODE s-tensor-vector-bound, s-positive-kernel-sq, s-max-theorem
REASON: REPLACED: the Fefferman-Stein inequality (u41) for M_q^S is not used, no external leaf; the square function of the positive majorant is bounded by weighted duality (s-positive-kernel-sq) and the scalar maximal theorem [application of (u41)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-y23-chain
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L558-L562
DISPOSITION: NODE s-p1-forward, s-lp-square-calculus
REASON: USED: the chain (y23): (S2) at r = p gives ‖sq(S_{𝐧+𝐡}f)‖_p = ‖sq(S_𝐦f)‖_p ≤ B‖f‖_p by the shift 𝐦 = 𝐧+𝐡 inside the square function [y23]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-p1-remark
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L565-L569
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: remark. Its first sentence (kernel hypotheses used only through (pointd)) does not describe the formal proof, which also uses K1) directly (s-tk-col-copoint) and Lemma 2.3 in the one-dimensional form (s-tk-row-point); its second observation (no relation between S_𝐧 and S_𝐦 for 𝐧 ≠ 𝐦 is needed) holds for the formal proof of P1 as well [Remark after P1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-heading-transference
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S3@L571-L571
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: structural heading of Subsection 3.3 [The transference theorem]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-statement
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S3@L572-L574
DISPOSITION: NODE t-t2-forward, t-t2-reverse
REASON: USED: Theorem T2 is split by the author into the roots t-t2-forward (inequalities (main), (main-weak)) and t-t2-reverse (reverse inequalities), with independent constants [Theorem T2, hypotheses]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-main-displays
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L575-L578
DISPOSITION: NODE t-t2-forward
REASON: USED: (main) and (main-weak), rendered by ruling R19 as implications for every bound A ∈ [0,∞] [main and main-weak]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-sstar
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L579-L579
DISPOSITION: NODE d-maximal-sum
REASON: USED: S*_Λ f = sup_k |∑_𝐧 λ_k(𝐧) S_𝐧 f|, the anchor paper.S_Lambda_star [S*_Λ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-reverse-statement
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L580-L581
DISPOSITION: NODE t-t2-reverse, d-dilation-covariant
REASON: USED: the reverse inequalities for orthogonal projections summing to I and dilation covariant (ruling R21: S_𝐦S_𝐧 = δ_{𝐦𝐧}S_𝐧 and ∑S_𝐧f = f in L^p) [T2, reverse part]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-equivalence-displays
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L582-L585
DISPOSITION: NODE t-t2-forward, t-t2-reverse
REASON: USED: the two ∼ relations are the conjunction of the forward and the reverse inequality [T2, equivalence displays]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-shifted-array
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S3@L588-L590
DISPOSITION: NODE s-dilation-shift
REASON: USED: the shifted array Λ_𝐡 and σ_𝐡^{-1}ΔH_{𝐧+𝐡}σ_𝐡 = ΔH_𝐧 [shifted array Λ_𝐡]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-shiftinv
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L591-L593
DISPOSITION: NODE s-dilation-shift
REASON: USED: (shiftinv), the equality of the norms of ℋ*_{Λ_𝐡} and ℋ*_Λ, strong and weak; here as the implication 'a bound for Λ is a bound for every Λ_𝐡' [shiftinv]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-resolution-expansion
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L595-L599
DISPOSITION: NODE c-haar-resolution, s-forward-series, s-haar-partial-sums
REASON: USED: ∑_𝐦ΔH_𝐦 = I applied to S_𝐧f and the substitution 𝐦 = 𝐧-𝐡, as an unconditional sum (R18) [expansion by ∑ΔH_𝐦 = I]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-y17
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L601-L603
DISPOSITION: NODE s-forward-series, s-maximal-shift-sum
REASON: REPLACED: the inequality S*_Λ(f) ≤ ∑_𝐡 sup_k|…| over finite arrays is replaced by the HasSum identity in L^p (s-forward-series) and its pointwise domination inside s-maximal-shift-sum [y17]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-identify
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L604-L608
DISPOSITION: NODE s-forward-series
REASON: USED: g_𝐡 = A_𝐡f, ΔH_𝐦g_𝐡 = ΔH_𝐦S_{𝐦+𝐡}f and the identification (identify) of the k-th term with ℋ*_{Λ_𝐡}(g_𝐡) [identify]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-y18
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L609-L617
DISPOSITION: NODE s-maximal-shift-sum, t-t2-forward, p-p1
REASON: USED: the strong bound ‖ℋ*_{Λ_𝐡}(A_𝐡f)‖_p ≤ ‖ℋ*_Λ‖·‖A_𝐡f‖_p ≲ γ^{‖𝐡‖₁}‖ℋ*_Λ‖‖f‖_p and the sum over 𝐡 with ∑γ^{‖𝐡‖₁} < ∞ [y18]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-weak-equivalent-norm
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L619-L624
DISPOSITION: NODE s-lp-sums, s-maximal-shift-sum
REASON: REPLACED: the equivalent norm ‖f‖_{(p,∞)} = sup|E|^{-1/p'}∫_E|f| is not used; the weak-type sum over 𝐡 is done by a weighted union bound on the quasi-norm [weak type by an equivalent norm]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-cite-graf-ch1
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S3@L622-L623
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the citation of Grafakos, Ch. 1 for the equivalent norm of L^{p,∞}; no external leaf, the weighted union bound replaces it [Graf Ch. 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-reverse-setup
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L626-L629
DISPOSITION: NODE s-dilation-shift, s-reverse-series
REASON: USED: orthogonal projections summing to I, dilation covariance giving ‖S*_{Λ_𝐡}‖ = ‖S*_Λ‖ (as in shiftinv), and the insertion of I = ∑_𝐦S_𝐦 [setup of the reverse inequalities]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-reverse-expansion
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L630-L638
DISPOSITION: NODE s-reverse-series
REASON: USED: ΔH_𝐧f = ∑_𝐡S_{𝐧+𝐡}ΔH_𝐧f, g_𝐡 = B_𝐡f, S_𝐦g_𝐡 = S_𝐦ΔH_{𝐦-𝐡}f and the identification with S*_{Λ_{-𝐡}}(B_𝐡f) [reverse expansion]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-t2-reverse-p1-sum
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L639-L643
DISPOSITION: NODE t-t2-reverse, s-maximal-shift-sum, p-p1
REASON: USED: the bound ‖S*_{Λ_{-𝐡}}(B_𝐡f)‖_p ≲ γ^{‖𝐡‖₁}‖S*_Λ‖‖f‖_p by P1 for B_𝐡, summation over 𝐡, and 'the weak type case is identical' [reverse bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-c-smooth-intro
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L646-L647
DISPOSITION: NODE cor-c-smooth
REASON: USED: the version of T2 in which the subordinate family is the kernel family itself, as the root cor-c-smooth [introduction of C-smooth]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-k5
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L649-L649
DISPOSITION: NODE cor-c-smooth, s-k5-tensorize
REASON: USED: hypothesis K5) 𝒰_n𝒰_n^± = 𝒰_n^±𝒰_n = 𝒰_n on L^p(ℝ) (ruling R22: asked for the one p of the statement) and its tensorization [K5]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-k6
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L650-L650
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: hypothesis K6) is omitted (ruling R22): it follows from K1)-K4), source-findings 4, so the formal corollary is stronger [K6]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12

ITEM: cov3-c-smooth-statement
KIND: corollary
SOURCE: Fourier_Haar_Multiplers.tex#S3@L652-L657
DISPOSITION: NODE cor-c-smooth, t-t2-forward
REASON: USED: Corollary C-smooth (frozen anchor paper.c_C_smooth): {𝒰_𝐧} is subordinate to itself and 'consequently' the two norm inequalities follow from T2 [Corollary C-smooth]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-c-smooth-s1
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L659-L659
DISPOSITION: NODE s-k5-tensorize
REASON: USED: '(S1) is K5), tensorized' [(S1) for {𝒰_𝐧}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-c-smooth-cz
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S3@L659-L661
DISPOSITION: NODE s-kernel-square-function
REASON: REPLACED: the Calderon-Zygmund operator with values in ℓ^2 (by K1) and (u2) with β = δ/2), the L^2 bound from K6) and vector-valued Calderon-Zygmund theory are not used; (S2) is proved by expanding in Haar blocks and using the transposed vector bound. (u2) with β = δ/2 enters only through Lemma 2.3 (e-y12) [ℓ^2-valued Calderon-Zygmund argument]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12

ITEM: cov3-y27
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S3@L662-L664
DISPOSITION: NODE s-kernel-square-function
REASON: REPLACED: (y27) ‖(∑_n|𝒰_nf|^2)^{1/2}‖_r ≲ ‖f‖_r is proved (in ℝ^d, for 1 < r < ∞, from K1)-K4) only) instead of cited [y27]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-cite-graf5-kln
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S3@L664-L665
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the citations of Grafakos, Ch. 5 and of KLN for (y27); no external leaf [Graf Ch. 5 or KLN]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-global-phase3-2026-12-12

ITEM: cov3-c-smooth-iterate-adjoints
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S3@L665-L666
DISPOSITION: NODE s-kernel-square-function, s-haar-kernel-1d, cor-c-smooth
REASON: REPLACED: iterating (y27) in each variable is not used (s-kernel-square-function is proved directly in ℝ^d); 'K4) gives the same for the adjoints' becomes: K^T is again adapted (s-haar-kernel-1d), and the bounds for (K^T,p) and (K^T,p') are (S2) for the adjoint family at r = p and r = p' [iteration and adjoints]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase3-2026-12-12
REVIEWER: reviewer-slice-phase3-2026-12-12

ITEM: cov4-haar-mother
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L182-L191
DISPOSITION: NODE d-haar-mother
REASON: USED: the Haar function h (haarMother, frozen anchor paper.h) [Haar function h]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-haar-orthonormal
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L192-L192
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: that the Haar system is an orthonormal (wavelet) system is a classical fact that is never used; c-haar-block-expansion states the expansion of ΔH_𝐧 f through the coefficients ∫ h_{𝐧-𝟏,𝐤} f without it (ruling R27) [h_{n,k} orthonormal system]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-haar-1d-system
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L193-L195
DISPOSITION: NODE d-haar-function
REASON: USED: the one-dimensional Haar functions h_{n,k}(x) = 2^{n/2} h(2^n x - k) are the case d = 1 of haarFunction (frozen anchor paper.h_nk_tensor); the d-fold tensor display is cov3-haar-system-tensor-display [h_{n,k}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-t1-strong-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L229-L229
DISPOSITION: NODE t-t1
REASON: USED: (T1-strong) is the pair of implications for eLpNorm in t-t1 (ruling R25) [T1-strong]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-t1-weak-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L230-L230
DISPOSITION: NODE t-t1
REASON: USED: (T1-weak) is the pair of implications for weakLpNorm in t-t1 (rulings R19, R25) [T1-weak]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-s4-intro
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S4@L670-L675
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: heading of Section 4 and motivation (the kernels of the sharp blocks do not satisfy K1) since the Dirichlet kernel decays only like the reciprocal of the distance, so a smooth Littlewood-Paley family is interposed); remarks, not steps of the proof [Section 4 introduction]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-t1-proof
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S4@L677-L711
DISPOSITION: NODE t-t1
REASON: USED: the proof of Theorem T1 is the root t-t1; its steps are the items cov4-phi-even to cov4-t1-conclusion below and the nodes they name [proof of T1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-phi-even
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S4@L678-L678
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the choice of an even function φ ∈ C_c^∞(ℝ): evenness is not used, K4) is proved from the transposed bounds (s-multiplier-kernel (d)) [φ even]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-phi-conditions
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S4@L679-L681
DISPOSITION: NODE s-multiplier-kernel
REASON: USED in part: φ smooth with compact support, φ = 1 on 1 ≤ ‖ξ‖ ≤ 2 and φ(0) = 0 (which the support condition gives) are s-multiplier-kernel (b); 0 ≤ φ ≤ 1 and the support condition are not used [conditions on φ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-psi-phi-kernel
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S4@L682-L685
DISPOSITION: NODE s-multiplier-kernel
REASON: USED: ψ_n(ξ) = φ(2^{-n}ξ) and K_n(x,y) = Φ_n(x-y) with Φ_n(x) = 2^n Φ(2^n x), Φ = φ^∨: the kernel is multiplierKernel φ n x y = ∫ e^{2πi(x-y)ξ} φ(2^{-n}ξ) dξ, and s-multiplier-kernel (d) shows that it is 2^n Φ(2^n(x-y)) with Φ Schwartz [ψ_n and K_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-u-symbol
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L686
DISPOSITION: NODE d-has-symbol, s-kernel-symbol
REASON: USED: "𝒰_n is the Fourier multiplier operator with symbol ψ_n" is HasSymbol (d-has-symbol), proved in d variables on L^p for 𝒰_𝐧 with symbol ∏_j ψ_{n_j} in s-kernel-symbol [𝒰_n has symbol ψ_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-k1-k4-delta1
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L686-L689
DISPOSITION: NODE s-multiplier-kernel
REASON: USED: K1)-K4) with δ = 1 is s-multiplier-kernel (d), for every smooth compactly supported χ with χ(0) = 0: K1) and K2) are the rescaled decay bounds of order 2 for Φ and Φ', K3) holds because ∫ Φ_n = χ(0) = 0; K4) is not derived from the symmetry K_n(x,y) = K_n(y,x) (which needs φ even) but from the same bounds for the transposed kernel [K1)-K4) with δ = 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-psi-one-on-dn
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L691-L692
DISPOSITION: NODE e-reproduce, d-dyadic-rectangle
REASON: USED: ψ_n ≡ 1 on {2^n ≤ ‖ξ‖ ≤ 2^{n+1}} ⊃ D_n and ∏_j ψ_{n_j} ≡ 1 on D_𝐧 is the symbol identity 1_{D_𝐧} ∏_j φ(2^{-n_j}ξ_j) = 1_{D_𝐧} of e-reproduce (a) [ψ_n ≡ 1 on D_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-hat-support
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L692-L693
DISPOSITION: NODE e-reproduce, s-symbol-calculus, s-block-multiplier-symbol
REASON: REPLACED: the argument "the Fourier transform of 𝒯_𝐧 f is supported in D_𝐧" is replaced by symbols: 𝒯_𝐧 has the symbol 1_{D_𝐧} (s-block-multiplier-symbol), a composite has the product symbol and operators with the same symbol are equal (s-symbol-calculus) [support of the Fourier transform]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-reproduce
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S4@L694-L696
DISPOSITION: NODE e-reproduce
REASON: USED: the reproducing identities 𝒯_𝐧 = 𝒰_𝐧 𝒯_𝐧 = 𝒯_𝐧 𝒰_𝐧 are e-reproduce [reproduce]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-s1-nu0
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L697-L697
DISPOSITION: NODE s-sharp-subordinate, s-subordinate-from-symbols, e-reproduce
REASON: USED: (S1) of the definition of subordination with band ν = 0 is the band relation for symbols of e-reproduce, turned into IsSubordinate by s-subordinate-from-symbols and instantiated in s-sharp-subordinate [(S1) with ν = 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-s2-reduction
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L697-L698
DISPOSITION: NODE s-sharp-subordinate, s-sharp-block-exists
REASON: USED in part: (S2) is the upper Littlewood-Paley inequality for the sharp blocks (s-sharp-block-exists), at r = p for the family and r = p' for the adjoint family, consumed in s-sharp-subordinate; the lower inequality of (sharpLP) is not needed for T1 [(S2) is (sharpLP)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-sharplp-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S4@L699-L701
DISPOSITION: NODE e-sharplp, s-sharp-lp-equiv
REASON: USED: (sharpLP) is the root e-sharplp (frozen anchor paper.e_sharpLP, ruling R26), for one p with both inequalities and one constant; proved in s-sharp-lp-equiv (upper bound s-sharp-block-exists, lower bound by duality); T1 does not consume it [sharpLP]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-cite-zyg
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S4@L702-L703
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the citation of Zygmund, Ch. XV, for the one-variable Littlewood-Paley-Marcinkiewicz theorem; no external leaf, (sharpLP) is proved in e-sharplp from s-orthant-projection, s-marcinkiewicz-zygmund and s-sharp-block-exists [Zyg Ch. XV]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-cite-ste1
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S4@L703-L703
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the citation of Stein, Ch. IV, for the same theorem; no external leaf, see cov4-cite-zyg [Ste1 Ch. IV]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-iteration
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S4@L703-L704
DISPOSITION: NODE s-marcinkiewicz-zygmund, s-orthant-projection, s-sharp-block-exists
REASON: REPLACED: "in d variables follows by iteration, using the vector valued form of the one-dimensional inequality" is not used; the ℓ²-valued form is the Marcinkiewicz-Zygmund extension of the orthant projection (rotation invariance), and the orthant projection is bounded by T2 applied to a smooth one-sided partition of unity, with no iteration over coordinates [iteration in d variables]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-adjoints
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L704-L705
DISPOSITION: NODE s-sharp-subordinate, s-symbol-pairing
REASON: REPLACED: "since each 𝒯_𝐧 is self-adjoint, (S2) holds for the adjoints as well" becomes: the adjoint family is a family on L^{p'} with the same even symbol, related to the family on L^p by the pairing without conjugation, and the families agree on L^p ∩ L^{p'} (s-symbol-pairing (b), (c)); the self-adjoint form on L^p ∩ L^2 is s-block-multiplier-selfadjoint, used for c-block-multiplier-resolution [adjoints]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-orthogonal-projections
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L707
DISPOSITION: NODE s-sharp-orthogonal-dilation
REASON: USED: the 𝒯_𝐧 are mutually orthogonal projections: 1_{D_𝐦} 1_{D_𝐧} = δ_{𝐦𝐧} 1_{D_𝐧} and uniqueness of symbols (s-sharp-orthogonal-dilation (a)); hypothesis of the second part of T2 (ruling R21) [𝒯_𝐧 orthogonal projections]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-partition-resolution
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L707-L708
DISPOSITION: NODE s-sharp-resolution, s-sum-of-subordinate, s-symbol-operations
REASON: USED: the sets D_𝐧 partition ℝ^d up to a null set and ∑ 𝒯_𝐧 = I; the symbol identity is s-sharp-resolution, the convergence in L^p (which the partition alone does not give for p ≠ 2) comes from T2 first part in s-sum-of-subordinate, and the symbol of a series is s-symbol-operations (b) (see the SOURCE_GAP note of s-sharp-resolution) [partition and ∑ 𝒯_𝐧 = I]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-dilation-covariance
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L708-L709
DISPOSITION: NODE s-sharp-orthogonal-dilation, s-symbol-operations
REASON: USED: dilation covariance because σ_𝐡 dilates the Fourier transform by 2^𝐡 and 2^𝐡 D_𝐧 = D_{𝐧+𝐡}: s-symbol-operations (c) and s-sharp-orthogonal-dilation (b) [dilation covariance]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov4-t1-conclusion
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S4@L710-L710
DISPOSITION: NODE t-t1, t-t2-forward, t-t2-reverse, c-haar-resolution
REASON: USED: "all hypotheses of the second part of T2 are met, and (T1-strong), (T1-weak) follow": t-t1 applies the second part t-t2-reverse and also the first part t-t2-forward (for the convergence of the sums and the other inequality), and c-haar-resolution for the summability of the Haar multipliers [conclusion of the proof]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase4-2026-12-12
REVIEWER: reviewer-global-phase4-2026-12-12

ITEM: cov5-section-intro
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S5@L717-L719
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: announcement ("the analogue of T1", "only minor modifications"), no mathematical content; the proof formalized here is a different one (t-t3) [heading and introduction of Section 5]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-torus
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L721
DISPOSITION: NODE d-torus-measure, s-torus-cube
REASON: USED: 𝕋 = ℝ/ℤ with its normalized Haar measure (ruling R29) and ℕ_0 = ℕ; s-torus-cube identifies 𝕋^d with [0,1)^d, which the source does silently [𝕋 = ℝ/ℤ, ℕ_0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-pblocks
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L721-L725
DISPOSITION: NODE d-frequency-block
REASON: USED: Δ_0 = {0} and Δ_n = {j : 2^{n-1} ≤ ‖j‖ < 2^n} for n ≥ 1 [(pblocks)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-block-partition
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L726
DISPOSITION: NODE s-cell-index
REASON: USED in part: ℤ is the disjoint union of the Δ_n (each j lies in Δ_n for n = ν(j) only); #Δ_n = 2^n is not used, only that Δ_n is finite and not empty [partition of ℤ and cardinality of Δ_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-torus-projection
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L726-L728
DISPOSITION: NODE d-torus-block, d-frequency-block, d-torus-lp, s-torus-multiplier
REASON: USED: 𝒯_𝐧 is the finite sum of f^(𝐣) e^{2πi 𝐣·𝐱} over Δ_𝐧, taken on L^p(𝕋^d) for every p ≥ 1 (ruling R30); its algebra and the density of trigonometric polynomials are s-torus-multiplier [Δ_𝐧 and the projection 𝒯_𝐧]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haar-one-variable
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L730
DISPOSITION: NODE d-torus-haar-average, d-torus-haar-difference, s-unit-haar-ops
REASON: USED: ΔH_0 f = ∫_𝕋 f, and ΔH_n = H_n - H_{n-1} on [0,1) for n ≥ 1 (ruling R31); s-unit-haar-ops gives the operators on ℝ of which these are the restrictions to [0,1) [ΔH_0 and ΔH_n on [0,1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haar-tensor
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L730-L731
DISPOSITION: NODE d-torus-tensor-haar-difference, d-torus-haar-block, s-torus-haar-line
REASON: USED: the tensor product is the composition in the separate variables, first as a function and then as a class in L^p(𝕋^d); for 1 < p < ∞ the class exists and is a restriction of an operator on ℝ^d (s-torus-haar-line) [ΔH_𝐧 as a tensor product]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haar-projection
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L728-L731
DISPOSITION: NODE c-torus-haar-expansion, d-torus-haar-function, s-torus-haar-kernel
REASON: USED: "the usual Haar block projections": that ΔH_𝐧, defined through averages, is the projection onto the span of the 𝐧-th block of the Haar system of [0,1)^d is the root c-torus-haar-expansion (ruling R31) [ΔH_𝐧 as Haar block projection]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-complete-families
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L731-L732
DISPOSITION: NODE c-torus-block-resolution, c-torus-haar-resolution, s-torus-series
REASON: USED: stated and proved on L^p(𝕋^d), 1 < p < ∞, with unconditional convergence (ruling R32); p = 2 is the statement of the source [complete families of mutually orthogonal projections]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
DISPOSITION: NODE t-t3
REASON: USED: frozen theorem; hypotheses 1 < p < ∞ and ‖λ_k(𝐧)‖ ≤ 1, in the form of T1 (ruling R33) [Theorem T3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-maximal-operators
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L734-L741
DISPOSITION: NODE d-torus-maximal-sum
REASON: USED: 𝒯*_Λ and ℋ*_Λ on 𝕋^d are not defined again in Section 5; they are read as in tex:224-226, with 𝐧 ∈ ℕ^d and sums in L^p(𝕋^d) [𝒯*_Λ and ℋ*_Λ on 𝕋^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-strong
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L737-L738
DISPOSITION: NODE t-t3
REASON: USED: the first two implications of t-t3, with one constant for all bounds A [(T3-strong)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-weak
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L739-L739
DISPOSITION: NODE t-t3, d-torus-weak-lp-norm
REASON: USED: the last two implications of t-t3, with the quasi-norm of L^{p,∞}(𝕋^d) [(T3-weak)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-modifications-intro
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L743-L745
DISPOSITION: NODE t-t3, s-transfer-to-torus, s-transfer-to-line, s-band-split, s-averaging, s-schwartz-tiles, s-step-symbols, s-line-operator, s-torus-le-line-cell, s-line-le-torus-cell
REASON: REPLACED: "the proof follows Sections 2-4 after the four changes" is not how T3 is proved here; T3 is deduced from Theorem T1 by transference between 𝕋^d and ℝ^d in both directions, with symbols that are constant on unit cubes. The four changes (a)-(d) are the next items [plan of the proof of T3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-periodic-kernels
KIND: assumption
SOURCE: Fourier_Haar_Multiplers.tex#S5@L747-L750
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the periodic versions of K1), K2), K4), and K3) for n ≥ 1 only; no kernel on 𝕋 occurs in the formal proof of T3 [(a) conditions on periodic kernels]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-k3-restriction
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L750-L753
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: why the missing K3) for n = 0 does no harm in Lemma 2.3 (the pair n = h = 0 and the trivial bound); the lemma is not rerun on 𝕋 [(a) the pair n = h = 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-index-convention
KIND: assumption
SOURCE: Fourier_Haar_Multiplers.tex#S5@L755-L756
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: 𝒯_𝐧 = ΔH_𝐧 = 𝒰_𝐧 = 0 for 𝐧 ∉ ℕ^d serves the sums over 𝐡 ∈ ℤ^d in the proof of T2, which is not rerun on 𝕋^d; operators are indexed by ℕ^d only. The same convention for the coefficients is the item cov5-shift-definition [(b) operators of index outside ℕ^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-periodic-maximal-functions
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L757-L758
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the periodic maximal functions M_q, M_q^S, the Fefferman-Stein inequality (u41) and the Haar Littlewood-Paley inequality (y21) on 𝕋^d are not used; the estimates are made on ℝ^d only and enter through t-t1 and s-haar-lp-bounds [(b) (u41) and (y21) on 𝕋^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-dilations
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L760-L765
DISPOSITION: NODE t-t3, s-dilation-shift, s-sharp-orthogonal-dilation, s-torus-haar-norms
REASON: REPLACED: "on 𝕋^d the dilation produces downward shifts of the array but not upward ones"; here all shifts of arrays in the proof of T3 are made on ℝ^d, where the dilation is invertible: one shift by 𝟏 and back, for the array extended to ℤ^d [(c) dilations]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-fejer-kernel
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L767-L772
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the Fejér kernel F_M and the kernel W_M = 2F_{2M} - F_M; there is no smooth family on 𝕋 in the formal proof, the functions ψ and η on ℝ^d of s-schwartz-tiles serve other purposes [(d) Fejér kernel, W_M]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-wm-coefficients
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L772-L783
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the Fourier coefficients of W_M and the convention W_{1/2} = 1 [(d) coefficients of W_M]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-vn
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L783-L787
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the de la Vallée Poussin kernels V_n and the family K_n(x,y) = V_n(x-y) [(Vn)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-vn-coefficients
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L787-L791
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: V_n has coefficients in [0,1], equal to 1 on Δ_n, supported in Δ_{n-1} ∪ Δ_n ∪ Δ_{n+1} [coefficients of V_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-vn-estimates
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L791-L796
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the size and smoothness estimates of V_n and the resulting K1)-K4) with δ = 1 [kernel estimates for V_n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-periodic-subordination
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L796-L798
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: 𝒯_n = 𝒰_n𝒯_n = 𝒯_n𝒰_n and subordination of {𝒯_𝐧} with ν = 0; subordination is used on ℝ^d only, inside t-t1 [reproducing identities on 𝕋]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-periodic-littlewood-paley
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S5@L798-L800
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the periodic Littlewood-Paley inequality for the blocks (pblocks), cited from Zygmund, Ch. XV, and its tensor form; no external leaf. The convergence of the series ∑ λ(𝐧) 𝒯_𝐧 f, which would follow from it, is proved from T1 in s-torus-series [citation of Zygmund, Ch. XV]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-p1-t2-unchanged
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L800-L802
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: "the proofs of P1 applies unchanged, and so does the proof of T2": P1 and T2 are used on ℝ^d only, inside t-t1; periodic versions are neither stated nor proved [P1 and T2 on 𝕋^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-shift-definition
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L804-L807
DISPOSITION: NODE d-shift-array
REASON: USED: Λ_𝐡 = {λ_k(𝐧+𝐡)} with λ_k(𝐦) = 0 for 𝐦 ∉ ℕ^d; downward for 𝐡 ≥ 0, upward for -𝐡 [shifted arrays Λ_𝐡]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-shift-use-in-t2
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L807-L810
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the two places where the proof of T2 uses (shiftinv), as a motivation of the three lemmas; T2 is not rerun on 𝕋^d, and T3 does not use the lemmas [what the shift lemmas are for]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-normalization
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L812-L814
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the normalization sup ‖λ_k(𝐧)‖ = 1 by homogeneity; t-t3 has no additive constant and holds for every Λ with ‖Λ‖ ≤ 1. The bound ‖λ_k(n)‖ ≤ 1 itself is a hypothesis of l-haarshift and l-down, where the source omits it (source-findings 9) [normalization of Λ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-geq1
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L813-L818
DISPOSITION: NODE s-array-bound, l-up
REASON: USED in part: the test of 𝒯*_Λ on a character, in the form ‖λ_k(n)‖ ≤ ‖𝒯*_Λ‖ for d = 1 (s-array-bound), serves to remove the bound on Λ from Lemma up; the test of ℋ*_Λ on a Haar function and the conclusion X, Y ≥ 1 are not needed [(geq1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-finite-arrays
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L819-L821
DISPOSITION: NODE s-line-maximal-from-torus, s-weak-norm
REASON: REPLACED: finite arrays occur only in s-line-maximal-from-torus, by truncation to 𝐧 ∈ {0,…,N}^d with a uniform bound and a limit by Fatou's lemma for maximal functions (s-weak-norm (f)); the finiteness X, Y < ∞ is not needed, since no term is absorbed. The source does not mention the uniform bound for truncated arrays (the same point as source-findings 5) [reduction to finite arrays]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-one-coordinate
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L823-L825
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the reduction of a shift in ℤ^d to shifts in one coordinate; the three lemmas are formalized for d = 1, as the source states them (ruling R34) [one coordinate at a time]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haarshift
KIND: lemma
SOURCE: Fourier_Haar_Multiplers.tex#S5@L827-L833
DISPOSITION: NODE l-haarshift
REASON: USED: frozen theorem, for arrays with ‖λ_k(n)‖ ≤ 1; "every array" is false (source-findings 9, ruling R34) [Lemma haarshift]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-sigma-h
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L835-L837
DISPOSITION: NODE s-torus-dilation, e-haardil
REASON: USED: σ_h f(x) = f(2^h x) is an isometry of L^p(𝕋); the pull-back of dyadic intervals is used in e-haardil as 2^h I_m(x) = I_{m-h}(2^h x). As printed, "pulls back to the dyadic intervals of generation m-h" should read m+h [the dilation σ_h]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haardil
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L838-L842
DISPOSITION: NODE e-haardil
REASON: USED: the three relations between ΔH_m and σ_h [(haardil)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haarshift-down-proof
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L842-L851
DISPOSITION: NODE s-torus-dilation, l-haarshift
REASON: USED: the two displays and the conclusion with C_p = 2, in abstract form in s-torus-dilation (c), applied to ΔH_n in l-haarshift; ‖λ_k(0)‖, ‖λ_k(h)‖ ≤ 1 is used [proof of haarshift for h ≥ 0]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-loc
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L853-L861
DISPOSITION: NODE s-torus-haar-norms, s-line-haar-shift-up
REASON: REPLACED: the localization to a dyadic interval of length 2^{-h} and the identity (loc) are not used; 𝕋 is compared with ℝ (s-torus-haar-norms), where the upward shift is a dilation (s-line-haar-shift-up) [(loc)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haarshift-up-integration
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L862-L870
DISPOSITION: NODE s-torus-haar-norms, s-line-haar-shift-up, s-dilation-shift
REASON: REPLACED: no integration over the intervals I; the bound for the shifted array on ℝ is shiftinv for the Haar family, with factor 1 (the inequality of tex:865-868 as printed loses this factor, source-findings 10) [integration over I]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-haarshift-up-last-term
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L870-L872
DISPOSITION: NODE s-line-haar-shift-up, s-haar-lp-bounds
REASON: REPLACED: the remaining term λ_k(0) ΔH_h g and the maximal function bound become the Haar multiplier with coefficients λ_k(0) 1_{n<r}, bounded by s-haar-lp-bounds (iii) [the term m = h]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-fwdper
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L875-L880
DISPOSITION: NODE t-t3, s-torus-maximal-from-line
REASON: REPLACED: the forward inequality is the first and third implication of t-t3, without the summand 1; it comes from T1 on ℝ^d and s-torus-maximal-from-line, not from Lemma haarshift and a rerun of T2 [(fwdper)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-down
KIND: lemma
SOURCE: Fourier_Haar_Multiplers.tex#S5@L881-L884
DISPOSITION: NODE l-down
REASON: USED: frozen theorem, for arrays with ‖λ_k(n)‖ ≤ 1; "every array" is false (source-findings 9, ruling R34) [Lemma down]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-trigdil
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L886-L892
DISPOSITION: NODE e-trigdil
REASON: USED: the three relations between 𝒯_m and σ_h, checked on characters [(trigdil)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-down-conclusion
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L892-L893
DISPOSITION: NODE l-down, s-torus-dilation
REASON: USED: "word for word that of the first half of Lemma haarshift" is the common shift principle s-torus-dilation (c) [conclusion of the proof of down]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-decimation-idea
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L896-L899
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the idea of decimation after separating positive and negative frequencies; Lemma up is proved from t-t3 and l-haarshift [remark before Lemma up]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-up
KIND: lemma
SOURCE: Fourier_Haar_Multiplers.tex#S5@L900-L906
DISPOSITION: NODE l-up
REASON: USED: frozen theorem, for every array and every h ≥ 0, with a constant that does not depend on h (ruling R35, source-findings 11); this gives both inequalities of the source [Lemma up]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-riesz-projections
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L907-L911
DISPOSITION: NODE l-up, s-step-symbols
REASON: REPLACED: the Riesz projections P_± and their boundedness on L^p(𝕋) (stated without reference) are not used; on ℝ^d the orthant projections of s-step-symbols, which come from Phase 4, separate the signs of the frequencies in the proof of t-t3. No external leaf [Riesz projections]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-decimation-operators
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S5@L913-L919
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the decimation operators Ψ_0, Ψ_1 of (psi) and their norm bound [(psi)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-decimation-identity
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L921-L935
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the decimation identity (key) and its verification on Fourier coefficients [(key)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-up-conclusion
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L937-L946
DISPOSITION: NODE l-up, t-t3, l-haarshift
REASON: REPLACED: the estimate of Λ_{-1} through (key) is replaced by the chain 𝒯*_Λ, ℋ*_Λ, ℋ*_{Λ_{-h}}, 𝒯*_{Λ_{-h}} with t-t3 twice and l-haarshift once [proof of up, main estimate]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-up-remaining-terms
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L947-L952
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the entry n = 0 of Λ_{-1}, the negative frequencies (Ψ_1' and M_{-1}) and the addition of the three pieces belong to the decimation argument [proof of up, remaining terms]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-up-iteration
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S5@L952-L953
DISPOSITION: NODE l-up
REASON: REPLACED: the iteration Λ_{-h} = (Λ_{-(h-1)})_{-1} with the constant C_p^h is not used; l-up treats every h at once with one constant [iteration in h]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-remark-sharpconst
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L956-L962
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: a comment on why the decimation argument loses a factor in each step and why the proof is a bootstrap; nothing is proved. The loss belongs to the argument, not to the inequality (source-findings 11) [Remark sharpconst]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-remark-dimd
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L964-L977
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the extension of the three shift lemmas to d > 1; not stated (ruling R34), and T3 for d > 1 does not use the lemmas [Remark dimd]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-forward
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L979-L980
DISPOSITION: NODE t-t3, t-t1, s-torus-haar-norms, s-torus-maximal-from-line
REASON: REPLACED: "the forward inequality is (fwdper)"; here ‖𝒯*_Λ‖ ≤ C‖ℋ*_Λ‖ on 𝕋^d is the chain s-torus-haar-norms, t-t1, a dilation by 2, s-torus-maximal-from-line [proof of T3, forward inequality]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-needt
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L980-L984
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the bound of X by the sum over 𝐡 of γ^{‖𝐡‖₁}‖𝒯*_{Λ_{-𝐡}}‖, recalled from the proof of T2, which is not rerun on 𝕋^d [(needT)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-bda-bdb
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S5@L985-L994
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the two bounds of ‖𝒯*_{Λ_{-𝐡}}‖, by the lemmas down and up and by (fwdper) with haarshift; t-t3 uses no shift lemma [(bda) and (bdb)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-reverse
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L994-L1004
DISPOSITION: NODE t-t3, t-t1, s-line-maximal-from-torus, s-torus-haar-norms
REASON: REPLACED: the bootstrap (splitting at H_0 and absorption of X/2) is replaced by the same chain in the other direction: s-line-maximal-from-torus, a dilation by 2, t-t1, s-torus-haar-norms; no finiteness of X and no normalization is needed [bootstrap, (T3-strong)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-t3-weak-proof
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L1004-L1005
DISPOSITION: NODE t-t3, s-weak-norm, s-averaging
REASON: REPLACED: no equivalent norm ‖·‖_{(p,∞)}: every transference step is proved for the weak quasi-norm directly, with finite sums (s-weak-norm (e)) and the averaging bound (s-averaging); the third and fourth implications of t-t3 and t-t1 [(T3-weak)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov5-final-remark
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S5@L1008-L1012
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: a comment on the asymmetry of the two halves of the source proof; in the formal proof the two directions are symmetric [final remark]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase5-2026-12-12
REVIEWER: reviewer-global-phase5-2026-12-12

ITEM: cov6-intro-indicator-arrays
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L233-L234
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the special case λ_k = 1_{S_k} of t-t1, an array with entries of modulus at most 1; no node states it separately, and that ∑_{𝐧∈S_k} 𝒯_𝐧 is the multiplier operator of G_k is not stated in any node [T1 recovers the formulation of the abstract]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase6b-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-intro-t2-overview
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L236-L240
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: overview; what it announces has its own nodes and items: subordination (d-is-subordinate), T2 (t-t2-forward, t-t2-reverse), T1 as a consequence of T2 (t-t1), the smooth decompositions (cor-c-smooth) and the periodic version (t-t3) [overview of T2 and of the periodic case]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase6b-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-intro-t4-from-t1-t5
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L243-L243
DISPOSITION: NODE t-t4, t-t1, s-multi-smooth, s-multi-maximal
REASON: REPLACED: "combining T1 and T5": T1 is used as announced; in place of T5, which is stated for product systems, the proof uses the same inequality for families that are martingale difference sequences in each index (s-multi-smooth, s-multi-maximal), because (ΔH_𝐧 f) is in general not a product system for d ≥ 2 (source-findings 15) [announcement: T4 from T1 and T5]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-arrays
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S1@L245-L247
DISPOSITION: NODE d-bounded-arrays
REASON: USED in part: 𝕃_N^d for finite N and the index set ℤ^d; the rows are numbered 0, …, N-1 and continued by zero rows, the entries are complex (ruling R39); N = ∞ is not modeled: for d ≥ 1 the right sides of T4 and T8 are then infinite, T8 says nothing and T4 follows from the case of finite N (ruling R39); the arrays over ℕ_0^d belong to the periodic version of T4, which the source mentions (tex:1021) and does not state [the arrays 𝕃_N^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t4
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S1@L248-L255
DISPOSITION: NODE t-t4
REASON: USED: frozen theorem (ruling R40): upper bounds for every Λ and one Λ with entries 0 and 1 for the lower bounds of both operators, one constant C depending on d and p only; N ≥ 2 as in the source, d = 0 allowed [Theorem T4]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t3-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L250-L254
DISPOSITION: NODE t-t4, d-maximal-sum, d-bounded-arrays
REASON: USED: the two-sided relation for the maxima over 𝕃_N^d is the conjunction of the clauses of t-t4; that the maxima are attained is not claimed (source-findings 21) [(t3)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-intro-organization
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S1@L257-L261
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: plan of the paper; the pointwise bound with the constant γ < 1 that it describes is l-pointwise, with its own items; the sharp Weyl multipliers of Section 7 that it announces are cor-c1 and cor-c2, with the items cov7-*, deduced from T3 (t-t3) as it says; "sharp" claims more than Section 7 proves, since C1 and C2 are statements of sufficiency (source-findings 27) [organization of the paper]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov6-heading
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1016-L1016
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: section title, no mathematical content [heading of Section 6]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-reduction-t1
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1017-L1021
DISPOSITION: NODE t-t4, t-t1
REASON: USED: by T1, for the same Λ, the upper bound for 𝒯*_Λ follows from that for ℋ*_Λ; the lower bound for 𝒯*_Λ, which the source leaves implicit, follows from T1 in the same way [reduction to ℋ*_Λ by T1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t4-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1018-L1020
DISPOSITION: NODE s-haar-log-upper
REASON: USED: the upper bound for ℋ*_Λ, for every Λ ∈ 𝕃_N^d and N ≥ 1 [(t4)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-lower-plan
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1021-L1021
DISPOSITION: NODE s-rademacher-lower
REASON: USED: the array Λ with the reverse inequality is constructed in s-rademacher-lower, for every 1 < p < ∞ at once [plan for the lower bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-general-martingales-plan
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1021-L1021
DISPOSITION: NODE s-multi-maximal, t-t8
REASON: USED in part: the upper bound is proved for martingales, but T4 uses the form s-multi-maximal and not T8 (source-findings 15) [plan: (t4) for general martingales]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-unit-interval-version
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1021-L1021
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: "the corresponding version on [0,1] can be treated similarly": the periodic version of T4 is mentioned and not stated in the source; it is not part of the batch (ruling R39) [the version on [0,1]]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-martingale-differences
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1023-L1023
DISPOSITION: NODE d-martingale-difference, s-sigma-finite-support
REASON: USED: at this place the source names neither the filtration nor the sense of the notion for functions on ℝ, and its proof of T5 uses the filtration generated by the sequence (tex:1108); here (g_n) is a martingale difference sequence for any given filtration, defined by integrals over sets of finite measure, without σ-finiteness (ruling R36, source-findings 17) [martingale difference sequences on ℝ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t2-product-system
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1023-L1027
DISPOSITION: NODE d-product-system, s-product-system-md, d-coord-filtration
REASON: USED: the tensor product system is productSystem; that it is a martingale difference sequence in each index, for filtrations of ℝ^d, is s-product-system-md [(t2)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t8
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1028-L1033
DISPOSITION: NODE t-t8
REASON: USED: frozen theorem, for product systems as printed (ruling R41), 1 < p < ∞ and N ≥ 1; the range of p is not given in the source (ruling R38) [Theorem T8]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-display
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1030-L1032
DISPOSITION: NODE t-t8, d-bounded-arrays
REASON: USED: the sum of the g_𝐧 is the limit f in L^p of the sums over cubes, a hypothesis, and the sums in the maximum converge unconditionally, a conclusion (ruling R37); the maximum over N rows is the supremum over all rows, since the rows k ≥ N are 0 [(t5)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-remark-history
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1035-L1036
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history of (t5) for d = 1 (references Kar1, KKN) and the Chang-Wilson-Wolff inequality (reference CWW), which is not used in the source proof either [citations Kar1, KKN, CWW]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-remark-lq-norm
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1036-L1036
DISPOSITION: NODE s-multi-maximal
REASON: USED: ‖λ‖_∞ ≤ ‖λ‖_q ≤ e‖λ‖_∞ for q ≥ log N, with q = 2m even; inside s-multi-maximal (ℓ^p_N in this remark is a misprint for ℓ^q_N, source-findings 20) [maximum replaced by an ℓ^q norm]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-remark-smoothness
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1038-L1043
DISPOSITION: NODE s-multi-maximal, s-multi-smooth, s-even-lq-smooth
REASON: USED in part: the idea, smoothness of ℓ^q with q of size log N and iteration over the d parameters, is that of the formal proof; the variables are not frozen, the iteration is an induction for filtrations on ℝ^d; that Chang-Wilson-Wolff does not extend to d ≥ 2 is a comment [remark on the method]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-dsmooth
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1047-L1050
DISPOSITION: NODE d-smooth-space
REASON: USED: frozen definition, for every real D [(Dsmooth)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-hilbert-smooth
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1051
DISPOSITION: NODE s-smooth-basics
REASON: USED: also the converse, that a 1-smooth real normed space satisfies the parallelogram law [Hilbert spaces are 1-smooth]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-bcl
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1051-L1053
DISPOSITION: NODE s-even-lq-smooth
REASON: REPLACED: the theorem of Ball, Carlen and Lieb on ℓ^q, q ≥ 2 real, is not cited; ℓ^{2m} over a finite set is proved to be √(2m-1)-smooth, which suffices for T8; optimality of q-1 is not needed (ruling R42) [citation BCL]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-bdg
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1053-L1058
DISPOSITION: NODE s-smooth-martingale-small, s-smooth-martingale-large, s-doob
REASON: REPLACED: the inequality with the sum in place of the maximal function M*, linear in D, is proved for 1 ≤ p < ∞ (two cases); that is the form used at tex:1094. Doob's inequality (s-doob) is proved for 1 < p < ∞ and used inside the case p ≥ 2; (bdg) for M* itself and its case r = 1 are not stated [(bdg)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-bdg-citations
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1059-L1059
DISPOSITION: NODE s-weighted-jensen, s-smooth-martingale-small, s-smooth-martingale-large
REASON: REPLACED: Zorin-Kranich and Pisier are not cited; the proof here is self-contained, from a weighted conditional Jensen inequality and the definition of D-smoothness; optimality of the constant is not needed (ruling R42) [citations ZK, Pis]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-ell2smooth
KIND: lemma
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1060-L1062
DISPOSITION: NODE l-ell2smooth, s-finite-l2-smooth
REASON: USED: frozen lemma for ℓ²(ι;X) with any index set ι; the proof of T5 uses the finite form s-finite-l2-smooth [Lemma ell2smooth]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-ell2smooth-proof
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1063-L1070
DISPOSITION: NODE l-ell2smooth, s-finite-l2-smooth, d-smooth-space
REASON: USED: summation of the inequality over the coordinates, as in the source (Z is a misprint for X, source-findings 20) [proof of Lemma ell2smooth]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5
KIND: theorem
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1072-L1077
DISPOSITION: NODE t-t5
REASON: USED: frozen theorem for real and complex Banach spaces, 1 < p < ∞, D ≥ 0, with a constant depending on d and p only (ruling R38); the passage from finite sums to ∑ over ℤ^d, which the source does not discuss, is in t-t5 (ruling R37) [Theorem T5]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-sj
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1078-L1084
DISPOSITION: NODE s-multi-smooth
REASON: REPLACED: the functions S_j are not defined; they are the intermediate quantities of the induction on d in s-multi-smooth, where (G_{(i,𝐧')})_i is treated as one ℓ²-valued function [the functions S_j]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t1-claim
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1085-L1088
DISPOSITION: NODE s-multi-smooth, s-smooth-martingale-small, s-smooth-martingale-large
REASON: REPLACED: the claim ‖S_{j-1}‖_p ≲ D‖S_j‖_p is the inductive step for (A_d) in s-multi-smooth, for finite boxes [(t1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-first-index
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1089-L1094
DISPOSITION: NODE s-multi-smooth, s-smooth-martingale-small, s-smooth-martingale-large
REASON: USED: the smooth martingale inequality in the first index, with the sum and not the maximal function on the left; applied on ℝ^d with the filtration in the variable x_1 and not for fixed x_2, …, x_d [the case j = 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-w-space
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1095-L1102
DISPOSITION: NODE s-finite-l2-smooth, s-multi-smooth
REASON: REPLACED: in place of W = ℓ²(ℤ^{j-1};X) the induction uses ℓ²(I_1;X) for a finite set I_1, one index at a time [the space W]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-g-martingale
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1103-L1112
DISPOSITION: NODE d-multi-martingale-difference, s-md-closure, d-coord-filtration, s-product-system-md
REASON: REPLACED: "for fixed values of the other variables a one-dimensional martingale in x_j" becomes: a martingale difference sequence on ℝ^d in the index n_j for the filtration ℱ_j in x_j times all Borel sets in the other variables; ℱ_j is any filtration for which (g^{(j)}_n) is a martingale difference sequence, the generated one included; σ-finiteness, which can fail for the generated one, is not assumed (source-findings 17) [G as a W-valued martingale]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-induction-step
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1113-L1121
DISPOSITION: NODE s-multi-smooth, s-finite-l2-smooth, s-smooth-martingale-small, s-smooth-martingale-large
REASON: USED: smoothness of the ℓ²-valued space by Lemma ell2smooth, the smooth martingale inequality, and ‖·‖ in ℓ²(ℓ²) = ℓ²; no integration in the remaining variables is needed [proof of (t1) for j ≥ 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-iteration
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1121-L1127
DISPOSITION: NODE s-multi-smooth, t-t5
REASON: USED: the iteration is the induction in s-multi-smooth; the last line of the display lacks D^d and one "=" should be "≤" (source-findings 18) [iteration of (t1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-lambda-bound
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1128-L1128
DISPOSITION: NODE s-multi-smooth
REASON: USED: ‖G_𝐧 c_𝐧‖ ≤ ‖G_𝐧‖ pointwise, where the hypothesis ‖λ_𝐧‖ ≤ 1 enters [S_d and ‖λ_𝐧‖ ≤ 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t5-product-lp
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1128-L1128
DISPOSITION: NODE s-square-function-small, s-square-function-large, s-multi-smooth
REASON: REPLACED: the product Littlewood-Paley inequality for real-valued martingales, used without reference, is proved: the one-parameter square function bound for martingales in a 1-smooth (Hilbert) space, and induction over the indices ((B_d) in s-multi-smooth) [product Littlewood-Paley inequality]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t8-q
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1130-L1132
DISPOSITION: NODE s-multi-maximal, s-even-lq-smooth
REASON: REPLACED: q = 2m with m = max(1, ⌈(log N)/2⌉) in place of q = max(2, log N), so that the smoothness of ℓ^q is needed for even q only [choice of q and X]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t8-lambda-bar
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1133-L1137
DISPOSITION: NODE s-multi-maximal, d-bounded-arrays
REASON: USED: the vectors of the N entries λ_k(𝐧), of norm at most N^{1/q} ≤ e, multiplied by e^{-1}, because T5 requires norm at most 1 (source-findings 18) [the vectors λ̄_𝐧 and G]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t8-pointwise
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1137-L1140
DISPOSITION: NODE s-multi-maximal
REASON: USED: a coordinate of a vector of ℓ^q is at most its norm [pointwise bound by ‖G‖_X]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t8-conclusion
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1141-L1146
DISPOSITION: NODE t-t8, s-multi-maximal, s-multi-smooth, t-t5, s-smooth-basics, s-weak-norm
REASON: USED in part: the inequality comes from s-multi-smooth, the finite form of T5, with D = √(q-1) and q-1 ≤ 1 + log N (equality can occur, source-findings 20); T5 itself gives the convergence of each row (X = ℂ, D = 1), and the bound passes to the limit by s-weak-norm (f) [conclusion of the proof of T8]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-t4-upper
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1147
DISPOSITION: NODE s-haar-log-upper, s-haar-block-md, s-dyadic-filtration, s-multi-maximal, t-t4
REASON: REPLACED: "the upper bound follows from T8" has a gap for d ≥ 2: T8 is stated for product systems and (ΔH_𝐧 f) is in general not one (source-findings 15). Here (ΔH_𝐧 f) is shown to be a martingale difference sequence in each index for every f ∈ L^p(ℝ^d), and the form s-multi-maximal of T8 without product structure is applied [upper bound of T4]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-nikishin-ulyanov
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1147
DISPOSITION: NODE s-rademacher-lower
REASON: REPLACED: the theorem of Nikishin and Ul'yanov (references NiUl, KaSa) is not needed; the extremal example is a sum of Rademacher functions with rows constant on the blocks (source-findings 16) [citations NiUl, KaSa]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-lower-plan-general-p
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1147-L1147
DISPOSITION: NODE s-rademacher-lower
REASON: REPLACED: no interpolation, since the example works for every 1 < p < ∞; the tensorization of the one-dimensional example is kept [plan for general p and for d ≥ 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-small-n
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1148-L1148
DISPOSITION: NODE s-rademacher-lower
REASON: REPLACED: for N < 2^d (and for d = 0) the array with one row ≡ 1 is used, for which ℋ*_Λ f is the modulus of f by ∑ ΔH_𝐧 f = f, in place of a test on a single Haar function [the case N < 2^d]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-n1-choice
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1148-L1148
DISPOSITION: NODE s-rademacher-lower
REASON: REPLACED: N_1 = 2^m with m = ⌊log_2 N / d⌋ in place of N_1 = ⌊N^{1/d}⌋; then N_1^d ≤ N and 1 + log N ≤ (1+2d) m [choice of N_1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-onefactor
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1148-L1152
DISPOSITION: NODE s-rademacher-lower, s-haar-lp-lower, s-dyadic-avg-hilbert
REASON: REPLACED: F = r_1 + ⋯ + r_m and all 2^m rows with entries 0 and 1 on {1,…,m}; the maximum is at least m/2 on [0,1), and ‖F‖_p ≤ C√m (Khintchine's inequality) by the Haar Littlewood-Paley inequality of Phase 3; one-dimensional, inside s-rademacher-lower [(onefactor)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-interpolation
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1153-L1168
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the operator U and the interpolation between L^p and L^r, which deduce (onefactor) for p ≠ 2 from p = 2; s-rademacher-lower treats every 1 < p < ∞ directly (source-findings 16) [interpolation argument]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-marcinkiewicz-citation
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1161-L1161
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the Marcinkiewicz interpolation theorem (reference Zyg), see the item cov6-interpolation [citation Zyg]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-kaka-citation
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1168-L1169
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: comparison with the same interpolation for wavelet type systems (reference KaKa) [citation KaKa]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-tensor-example
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1170-L1177
DISPOSITION: NODE s-rademacher-lower, d-bounded-arrays
REASON: USED: f(𝐱) = F(x_1)⋯F(x_d) and the products of one-dimensional rows; the N_1^d ≤ N rows are numbered and continued by zero rows [the tensor example]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-tensor-transform
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1177-L1181
DISPOSITION: NODE s-rademacher-lower, c-haar-resolution, d-tensor-haar-difference
REASON: USED: ΔH_𝐧 f is the product of the ΔH_{n_j}F(x_j), by the description of ΔH_𝐧 as a composition of one-dimensional operators, and a product row acts as a product; all sums are finite [the transform of a product]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-factorized
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1182-L1186
DISPOSITION: NODE s-rademacher-lower
REASON: USED in part: only the lower bound is needed: at each point of [0,1)^d the row given by the best subset in each variable yields the product of the maxima, each at least m/2 [(factorized)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-lower-conclusion
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1187-L1195
DISPOSITION: NODE s-rademacher-lower, s-haar-lp-lower, t-t4
REASON: USED in part: ‖f‖_p = ‖F‖_p^d by Fubini; the norm of ℋ*_Λ f is bounded below through the cube [0,1)^d; with m ≳ 1 + log N this gives (1 + log N)^{d/2} [conclusion of the lower bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov6-dsharp
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S6@L1198-L1204
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: comparison with the Menshov-Rademacher bound for partial sums, no consequence for T4, T5 or T8; for d = 2 the value is comparable to log N, so the remark holds for d ≥ 3 only (source-findings 19) [remark dsharp]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase6-2026-12-12
REVIEWER: reviewer-global-phase6-2026-12-12

ITEM: cov7-abstract-projections
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#abstract@L131-L134
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the sets G_k, unions of dyadic rectangles, and the projections 𝒯_{G_k}; this is the case λ_k = 1_{S_k} of the arrays of T1, see cov6-intro-indicator-arrays; no node states it separately [abstract: the projections 𝒯_{G_k}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-abstract-indicator-case
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#abstract@L134-L136
DISPOSITION: NODE t-t1
REASON: USED in part: announcement of T1 for the arrays λ_k = 1_{S_k}, a special case of t-t1; that the operator of t-t1 for this array is the projection 𝒯_{G_k} is not stated in any node. In the Haar operator 𝐧 ∈ G_k is to be read as D_𝐧 ⊂ G_k and a_𝐧 h_𝐧 as ΔH_𝐧 f [abstract: equivalence of the two maximal operators]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-abstract-transference
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#abstract@L136-L138
DISPOSITION: NODE t-t1, t-t2-forward, t-t2-reverse
REASON: USED: announcement of T1 for all arrays with entries of modulus at most 1, a condition that the abstract does not mention, and of T2, under the same condition, for families subordinate to kernels [abstract: the transference principle]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-abstract-sharp-bound
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#abstract@L138-L140
DISPOSITION: NODE t-t4
REASON: USED: announcement of T4: for N ≥ 2 the upper bound holds for every array of N rows with entries of modulus at most 1, and the lower bound for one such array, with 1 + log N in place of log N; it is not claimed that every single array attains this order [abstract: the sharp bound (log N)^{d/2}]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-heading
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S1@L142-L146
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: title command and the headings of Section 1 and of Section 1.1, no mathematical content [headings of Sections 1 and 1.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-r22
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S1@L147-L152
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the general question (r22) about the constant c(N) for N operators on L^p; motivation, no statement of the paper is derived from it [(r22)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-trivial-bound
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S1@L153-L153
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the trivial bound c(N) ≤ N^{1/p} and the remark that it is in general best possible; not used in any proof [the trivial bound]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-menshov-rademacher
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S1@L153-L153
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the Menshov-Rademacher inequality as the model case, without reference here; no proof in the graph uses it, also not the passage from (t8) to almost everywhere convergence (s-log-weyl) [the Menshov-Rademacher inequality]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-directional
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S1@L155-L162
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history of directional maximal functions and directional Hilbert transforms (references NSW, Katz, ASV, Bat, KaLa1, Kar4, Dem, Dem1, CWW, PlPa); not used in any proof [history: directional operators]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-cz-families
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S1@L164-L171
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history of the bounds c(N) ≲ log N and √(log N) for Calderón-Zygmund operators and for Fourier multipliers (references KaLa, GHS); not used in any proof [history: families of Calderón-Zygmund operators]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-kaka-kar1
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S1@L171-L176
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history (references KaKa, Kar1, GHS). The maximal bound for martingale transforms attributed here to Kar1 is the kind of result that the proof of C1 needs at tex:1343-1344 (source-findings 24); the graph proves what it needs, s-multi-maximal, and Kar1 was not consulted [history: wavelet type systems and martingale transforms]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-kln
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S1@L176-L178
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history (reference KLN, the predecessor of the paper); not used in any proof [history: KLN]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-intro-main-result-heading
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S1@L181-L181
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: heading of Section 1.2, no mathematical content [heading of Section 1.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-pointwise-comment
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S2@L402-L404
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: heading of Section 2.3 and a comment that announces Lemma 2.3 (l-pointwise), which has its own items; these lines had no item before [introduction to the pointwise estimate]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-heading
KIND: heading
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1207-L1207
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: section title, no mathematical content [heading of Section 7]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-weyl-multiplier
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1208-L1217
DISPOSITION: NODE d-weyl-multiplier
REASON: USED: frozen definition for a sequence in L²(μ), μ any measure, with complex coefficients; orthonormality of Φ, w > 0 and w ↗ ∞ are not part of it (rulings R43, R44); log 1 = 0, see source-findings 28 [a.e. convergence Weyl multiplier]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-t6
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1210-L1212
DISPOSITION: NODE d-weyl-multiplier, d-uc-multiplier
REASON: USED: the series is the sequence of its partial sums ∑_{n<N}, numbered from 0; in d-uc-multiplier the rearranged series [(t6)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-t7
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1214-L1216
DISPOSITION: NODE d-weyl-multiplier, d-uc-multiplier
REASON: USED: with ‖a_n‖² in place of a_n², since the coefficients are complex (ruling R44, source-findings 28) [(t7)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-weyl-citations
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1217-L1217
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: references KaSa, KaSt for the definition [citations KaSa, KaSt]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-menshov-rademacher
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1217-L1219
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the Menshov-Rademacher theorem and Menshov's theorem on its optimality (references Men, Rad); with the blocks 2^{2^k} the passage from (t8) to the weight log n does not need them (s-log-blocks, source-findings 26) [the Menshov-Rademacher theorem]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-rc-multiplier
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1221-L1222
DISPOSITION: NODE d-rc-multiplier
REASON: USED: frozen definition; a subsequence in an arbitrary order is an injective map σ : ℕ → ℕ (ruling R45) [RC-multiplier]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-uc-multiplier
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1222-L1224
DISPOSITION: NODE d-uc-multiplier
REASON: USED: frozen definition; the null set may depend on the rearrangement, and the weights stay with the terms (ruling R45) [UC-multiplier]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-orlicz-tandori
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1224-L1226
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the theorem of Orlicz and Tandori (references Orl, Tan) about all orthonormal systems; not used in any proof [the Orlicz-Tandori theorem]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-history-log-scale
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1228-L1233
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: history of RC-multipliers for the classical systems (references Kol, Uly8, Zag, Uly6, Uly7, Ole, Uly1, Uly4, Uly3); not used in any proof [history: Kolmogorov, Zahorski, Ulyanov, Olevskii]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-ot1
KIND: external
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1234-L1243
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: Theorem OT1 (Ul'yanov, reference Uly3) is about the Haar system; the only proof of the paper that uses it is the sentence tex:1362, and C2 is proved here without it (cor-c2, source-findings 25); it is not stated in the graph (ruling R48) [Theorem OT1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-a4
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1240-L1242
DISPOSITION: NODE cor-c2, s-log-uc, s-a4-blocks
REASON: USED: as a hypothesis, in the form ∑_{n∈ℕ} 1/((n+1) w_n) < ∞ because sequences are numbered from 0 (ruling R43) [(a4)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-poleshchuk
KIND: external
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1244-L1246
DISPOSITION: NODE s-log-uc
REASON: REPLACED: the theorem of Poleshchuk (reference Pol, not consulted) is not cited. The remark is false as printed, because only the sufficiency of (a4) can follow from the first assertion of OT1 (source-findings 22); that a positive nondecreasing w with (a4) is a UC-multiplier is proved from (t8), not from the RC-property [remark on Theorem OT1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-survey-analogues
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1248-L1249
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: analogues of OT1 for other systems (references Gev, Gev1, Gev2, KaKa, KaMe); for "the full analog" see the caution in source-findings 22 [survey: analogues of Theorem OT1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-survey-open-problem
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1250-L1251
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: the open problem for the trigonometric and Walsh systems (references Uly5, Uly4, Uly8, Uly9) [survey: open problem]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-survey-necessity
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1252-L1254
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: results on the necessity of (a4) for the Walsh and trigonometric systems (references Boch2, Boch, NaK3, Kar2, Kar3 and others); C2 does not claim necessity (ruling R47) [survey: necessity of (a4)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-pc-multiplier
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1256-L1262
DISPOSITION: NODE d-pc-multiplier
REASON: USED: frozen definition with the display of the polynomials p_m; infinite systems and complex coefficients, orthonormality of Φ not part of the definition (rulings R44, R45). The reference Kar1 is for the notion [non-overlapping polynomials, PC-multiplier]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-pc-rc
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1262-L1263
DISPOSITION: NODE s-pc-rc-weyl
REASON: USED: singletons, for an orthonormal system [a PC-multiplier is an RC-multiplier]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-pc-optimal
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1263-L1265
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: that log n is the optimal PC-multiplier for the Haar system, systems of martingale differences and wavelet type systems (references Kar1, KaKa, not consulted); this is not true of every single system of martingale differences, for example not of the Rademacher functions (source-findings 27). For the use in the proof of C1 see cov7-c1-kar1 [optimality of log n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7a-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-plan-c1
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1267-L1268
DISPOSITION: NODE cor-c1, s-shell-log-bound, t-t3, s-shell-maximal
REASON: REPLACED: the plan is to combine T3 with the result of Kar1; the reference to T3 at tex:1268 is to a label that is not defined, thm:periodic (source-findings 28). T3 is used as announced, the result of Kar1 is replaced by s-shell-maximal; that the one-dimensional case is in KLN is history [plan of the proof of C1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-rect
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1270-L1275
DISPOSITION: NODE d-rectangle-shell, d-shell-polynomial-system
REASON: USED: the shells are d-rectangle-shell, numbered from 0 with U_0 = R_0 (ruling R43); that r_i is nondecreasing and tends to ∞ is in d-shell-polynomial-system (ruling R46) [(rect)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-shell-partition
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1276-L1278
DISPOSITION: NODE s-shell-maximal, s-shell-index-sets, s-shell-window
REASON: USED in part: that the shells are pairwise disjoint, for which it suffices that the r_i are nondecreasing, is proved inside the three nodes; that they cover ℕ_0^d is not used, and the examples are comments (the first one is misnumbered, source-findings 28) [the shells as a partition; examples]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-conditional-expectation
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1278-L1286
DISPOSITION: NODE d-shell-filtration, s-torus-haar-cells, s-shell-md
REASON: REPLACED: the telescoping identity and the operators 𝔼_m are not modeled (ruling R48); the σ-algebras are d-shell-filtration, and what is used of 𝔼_m, the measurability of ΔH_𝐧 g and its integral 0 on the earlier cells, is proved from the Haar functions [the conditional expectations 𝔼_m]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-down-sets
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1286-L1288
DISPOSITION: EXCLUDED
REASON: NOT NEEDED: a comment, with an example, on why rectangles are needed for d ≥ 2 [down-sets that are not rectangles]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-onmds
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1290-L1294
DISPOSITION: NODE s-shell-md
REASON: REPLACED: the complete orthonormal system 𝓓 is not constructed; its place is taken by the shell sums ∑_{𝐧∈U_l} ΔH_𝐧 g, one function for each σ-algebra (source-findings 23); completeness is not needed [(ONMDS)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-onmds-martingale-differences
KIND: claim
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1295-L1296
DISPOSITION: NODE s-shell-md, s-torus-haar-cells
REASON: REPLACED: 𝔼_m φ = φ and 𝔼_{m-1} φ = 0 become (b) and (c) of s-torus-haar-cells for the Haar functions, and the martingale difference property of the shell sums without the first shell; 𝓓 has it in general not one function at a time (source-findings 23) [𝓓 as a system of martingale differences]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1
KIND: corollary
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1298-L1308
DISPOSITION: NODE cor-c1
REASON: USED: frozen theorem, with the three properties PC, Weyl and RC and the weight log(n+1), n ≥ 0 (rulings R43-R46) [Corollary C1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-system
KIND: definition
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1299-L1305
DISPOSITION: NODE d-shell-polynomial-system
REASON: USED: the hypothesis on the sets G_m and the system (r33) as one frozen definition, with complex coefficients (ruling R46) [the sets G_m and (r33)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-standard-argument
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1309-L1310
DISPOSITION: NODE s-log-weyl, s-log-bound-basics, s-log-blocks
REASON: REPLACED: the "standard argument" of Kar1 and KaKa is not cited but proved, with the blocks 2^{2^k} ≤ n+1 < 2^{2^{k+1}}, from (t8) and orthonormality (source-findings 26) [from (t8) to almost everywhere convergence]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-t8
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1311-L1313
DISPOSITION: NODE d-log-maximal-bound, s-shell-log-bound
REASON: USED: in the form for N ≥ 1 distinct members in any order, with 1 + log N and for the squares; the constant depends on d only (ruling R48) [(t8)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-index-sets
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1315-L1316
DISPOSITION: NODE s-shell-index-sets, s-cell-index
REASON: USED in part: in place of the sets B_k of blocks the proof uses the sets J_k of shells that belong to the first k+1 polynomials; the disjointness of the B_k is used there [the sets B_k]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-norm-of-f
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1316-L1318
DISPOSITION: NODE s-shell-log-bound
REASON: USED: f = ∑ a_i P_{τ(i)} and its norm by orthonormality [the function f]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-array
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1318-L1322
DISPOSITION: NODE s-shell-window, s-shell-index-sets
REASON: USED: the array is 1 on the blocks of the shells in J_k and 0 elsewhere, with zero rows for k ≥ N [the array Λ]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-partial-sums
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1322-L1325
DISPOSITION: NODE s-shell-window, s-torus-multiplier
REASON: USED: (c) of s-shell-window, "clearly we have" in the source [the partial sums as ∑ λ_m(𝐧) 𝒯_𝐧 f]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-t3
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1326-L1331
DISPOSITION: NODE s-shell-log-bound, t-t3, d-torus-maximal-sum
REASON: USED: T3 at p = 2, as an implication between bounds and not with operator norms [application of T3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-haar-index-sets
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1333-L1336
DISPOSITION: NODE s-shell-md, s-shell-index-sets
REASON: REPLACED: no basis 𝓓 and no sets A_k of indices; that each A_k "is a union of shells of 𝓓" by the hypothesis on G_k is carried over to the sets J_k of shells [the sets A_k]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-slice-phase7b-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-q
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1336-L1340
DISPOSITION: NODE s-shell-window, s-shell-maximal
REASON: REPLACED: the q_k are not defined; their partial sums are the sums of ∑_{𝐧∈U_l} ΔH_𝐧 g over l ∈ J_k, (b) of s-shell-window [the polynomials q_k]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-normalization
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1340-L1343
DISPOSITION: NODE s-torus-haar-sum-contraction, s-shell-maximal
REASON: REPLACED: no normalization q~_k; Bessel's inequality becomes: a finite sum of the ΔH_𝐧 is a contraction of L²(𝕋^d) [the normalized q~_k and Bessel's inequality]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-kar1
KIND: citation
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1343-L1344
DISPOSITION: NODE s-shell-maximal, s-multi-maximal
REASON: REPLACED: the theorem that log n is a PC-multiplier for every orthonormal system of martingale differences (reference Kar1, not consulted) is not used; as a qualitative statement it does not give (t8) with a uniform constant (source-findings 24). The proof uses T8 in the form s-multi-maximal, for one index and p = 2, on 𝕋^d [citation Kar1 for (t8)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-haar-bound
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1344-L1350
DISPOSITION: NODE s-shell-maximal, s-shell-log-bound
REASON: USED: the bound for ℋ*_Λ g, with the square integral and 1 + log N; the first shell, which contains the mean of g, is estimated separately by ‖g‖_2 [the bound on the Haar side]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-stability
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1352-L1356
DISPOSITION: NODE s-shell-stability
REASON: USED: for p_i = ∑_{m∈Γ_i} a_m P_m with (p_i) orthonormal; for complex α_m the condition is ∑ ‖α_m‖² = 1 (source-findings 28) [stability under non-overlapping polynomials]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-pc
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1357-L1358
DISPOSITION: NODE cor-c1, s-shell-log-bound, s-log-weyl
REASON: USED: (t8) for (p_i), hence log(n+1) is a Weyl multiplier for (p_i) [the PC-property]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c1-rc-weyl
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1358-L1361
DISPOSITION: NODE cor-c1, s-pc-rc-weyl
REASON: USED: PC ⟹ RC ⟹ Weyl; the Weyl property is obtained from RC with the identity in place of singletons [the RC- and Weyl properties]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-combination
KIND: proof-region
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1362-L1362
DISPOSITION: NODE cor-c2, s-log-uc, s-a4-blocks
REASON: REPLACED: "combining OT1 with the remark following it": OT1 is about the Haar system, and what would be combined is C1 with the remark; C2 is proved directly from (t8), without OT1 and without the theorem of Poleshchuk (source-findings 25) [proof of Corollary C2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13

ITEM: cov7-c2
KIND: corollary
SOURCE: Fourier_Haar_Multiplers.tex#S7@L1363-L1366
DISPOSITION: NODE cor-c2
REASON: USED: frozen theorem, for w positive and nondecreasing (ruling R47); sufficiency only, the converse is false for some of the systems (source-findings 22) [Corollary C2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: writer-phase7-2026-12-13
REVIEWER: reviewer-global-phase7-2026-12-13
