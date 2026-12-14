# Pinned source

- File: `Fourier_Haar_Multiplers.tex` (sic — the filename spells "Multiplers")
- Title: *On maximal Fourier multipliers over dyadic blocks*
- Authors: Anna Kamont, Grigori A. Karagulyan, Michael T. Lacey
- sha256 of the formalized version: `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`
- Lines: 2113. Mathematical content ends at tex:1366; bibliography follows.

All `tex:` pins below and throughout the repository refer to line numbers of
this exact file at this hash. If the source changes, every pin and every
frozen anchor's `source.range` must be re-audited.

## The corrected version of 2026-12-13

On 2026-12-13 errors in the TeX file were corrected at the author's request; SOURCE-FINDINGS.md lists them.
After these corrections the file has sha256 `15ce6c92cd63041f4c1b02e8485828a38a599af3066eb0445abdd29cdeb1313e` (commit `defc7bb`).
The author edited it again on 2026-12-14; the next section gives the current hash.

- The statements in Lean, their audits, the manifest, DEPGRAPH.md and DEPGRAPH_COVERAGE.md refer to the formalized version above,
  which is `git show 88c3d1c:Fourier_Haar_Multiplers.tex`. They were not changed, and where they quote or criticize the
  paper they mean that version.
- Every correction stays inside its line, so each `tex:` pin points to the same place in both versions. One passage, tex:1333-1349 in
  the proof of C1, was rewritten within the same 17 lines: it now uses T8, as the Lean proof does, and no longer the system `𝓓` (`ONMDS`).
- Statements whose text changed: T4 (supremum for maximum), T5 and T8 (the definition of a martingale difference sequence
  before T8, and `1 < p < ∞`), P1 and T2 (what the constants depend on), Lemmas `haarshift`, `down` and `up` (`|λ_k(n)| ≤ 1` as a hypothesis). For `d > 1` Remark `dimd` now gives `haarshift` and `down` with a constant
  factor; in Lean the three lemmas are stated for `d = 1`. The comparison with Lean is in TEX-CORRECTIONS-REVIEW-2026-12-13.md.
- The PDF was compiled from the corrected version. The printed numbers in the next table did not change;
  in Section 7 the equation numbers after (7.4) are smaller by one, because `ONMDS` is no longer cited and has lost its number.

## The author's edits of 2026-12-14

The file in the repository now has sha256 `bc6c0ecd72e2ae294035aadf28326e1b60e3cb43e2749fb4e252df7b44e22a70` and 2120 lines.
The author made two changes to the corrected version (commit `1a31096`, sha256 `2e783a7ab6cd838a9dbdf19ef6a8564689da56495cda74e70d1de89a3dcee010`):

- The proof of Lemma `ell2smooth` (tex:1063-1070) is commented out, so the paper now states this lemma without proof. The lemma itself did not
  change, and it is proved in Lean (`Frozen/SmoothSpaceLpTwo.lean`).
- An unnumbered section, "AI Usage Statement", was added before the bibliography, at lines 1368-1374 of the new file.
  Its wording was then revised at the author's request, so that it also mentions the corrections of 2026-12-13.

At the author's request the abstract was then corrected (lines 133 and 136). It defined the Haar maximal operator by a sum of `a_𝐧 h_𝐧`
over `𝐧 ∈ G_k`, where `G_k` is a subset of `ℝ^d` and `a_𝐧` was not defined. It is now the sum of `ΔH_𝐧 f` over the `𝐧` with `D_𝐧 ⊂ G_k`,
which is `ℋ*_Λ` of T1 for `λ_k = 1_{S_k}` and `S_k = {𝐧 : D_𝐧 ⊂ G_k}` (tex:233-234).

No statement and no printed number changed. Lines 1-1367 keep their numbers, so every `tex:` pin still points to the same place; only the
bibliography moved, by seven lines. The PDF was compiled from this version.

## Numbers printed in the PDF

The repository names statements by their labels in the source. The PDF prints these numbers:

| Label | Printed | Label | Printed |
|---|---|---|---|
| `T1` | Theorem 1.1 | `T3` | Theorem 5.1 |
| `T4` | Theorem 1.2 | `haarshift`, `down`, `up` | Lemmas 5.2, 5.3, 5.4 |
| `pointwise` | Lemma 2.1 | `T8` | Theorem 6.1 |
| `subord` | Definition 3.1 | `ell2smooth` | Lemma 6.3 |
| `P1` | Proposition 3.2 | `T5` | Theorem 6.4 |
| `T2` | Theorem 3.4 | `C1` | Corollary 7.2 |
| `C-smooth` | Corollary 3.5 | `C2` | Corollary 7.3 |

"Lemma 2.3", used for `pointwise` throughout the repository since Phase 1, is not the printed number: the lemma is in
Section 2.3 and is printed as Lemma 2.1. The wrong number also occurs in two frozen files (`Frozen/PointwiseLemma.lean`,
`Frozen/TransitionOperatorBound.lean`), so correcting it everywhere needs the author's approval. The `tex:` pins are right.

## Statement inventory (tex pins)

### Section 1 — Introduction, main results
- Haar system on ℝ, `h_{n,k}` : tex:182-195
- d-dimensional Haar system (tensor) : tex:196-200
- Haar block projection `ΔH_n` (d-dim, note index shift `n − 1`) : tex:201-202
- Sharp dyadic block multiplier `𝒯_n` (`sharpblock`) : tex:204-206
- Dyadic rectangle `D_n` (`Dn`) : tex:207-210
- **Theorem T1** (main transference, ℝ^d) : tex:221-232
- Array class `𝓛_N^d` : tex:245-247
- **Theorem T4** (sharp `(1+log N)^{d/2}`) : tex:248-255

### Section 2 — Transition operators in one dimension (S2)
- Kernel conditions K1)–K4), constants μ, δ : tex:265-276
- Kernel operators `𝒰_n` (`y26`) : tex:277-280
- Haar averaging / difference `H_n`, `ΔH_n`, `I_n(x)` (`r15`) : tex:285-290
- Transition operators `T_{h,n}`, `T_h` (`Thn`,`y1`) : tex:291-295
- Kernel representation `K_{h,n}` (`repn`,`y19`) : tex:301-309
- Oscillation bound (`osc`) : tex:310-315
- Reduced smoothness (`u2`) : tex:317-323
- Near field `J_0 = 9 I_{n-1}(x)` (`J0`) : tex:325-336
- Far-field bounds (`y12`,`y14`) : tex:338-351
- Trivial bound (`trivbd`) : tex:352-358
- Interval integral bound (`y22`) : tex:360-373
- Grid-distance bound (`y13`), `d_n(t)` : tex:374-379
- Maximal operators `M_q`, strong `M_q^S` (`r24`) : tex:381-387
- Fefferman–Stein (`u41`) : tex:387-394
- Haar Littlewood–Paley (`y21`) : tex:396-400
- **Lemma 2.3 `pointwise`** (key lemma; γ = 2^{-c}, c = min{δ/2, 1, 1/q′}) : tex:405-414; proof tex:415-458
- Remark `gammap`, admissible `q` (`qchoice`) : tex:460-467

### Section 3 — Several variables, transference (S3)
- Tensor kernels `K_𝐧`, `𝒰_𝐧`, product `T_{𝐡,𝐧}` (`prodker`) : tex:471-486
- d-dim pointwise bound (`pointd`) : tex:487-491
- Band sums `𝒰^±_𝐧` : tex:493-497
- **Definition `subord`** (subordinate family, (S1),(S2); dilation covariant) : tex:498-511
- Finiteness reduction convention : tex:517-521
- **Proposition P1** (`A_𝐡`,`B_𝐡`, bound `γ^{‖𝐡‖₁}`) : tex:523-535; proof tex:536-563
- **Theorem T2** (transference) : tex:571-586; proof tex:587-644
- K5), K6) : tex:646-651
- Corollary `C-smooth` : tex:652-667

### Section 4 — Proof of T1 (S4)
- Smooth LP family φ, ψ_n, Φ, K_n : tex:677-689
- Reproducing identities (`reproduce`) : tex:691-696
- Sharp LP inequality (`sharpLP`) : tex:699-704
- Partition/dilation covariance, conclusion : tex:707-711

### Section 5 — Periodic case (S5)
- Dyadic blocks `Δ_n` of ℤ (`pblocks`), `𝒯_𝐧`, `ΔH_𝐧` on 𝕋^d : tex:721-732
- **Theorem T3** : tex:734-741
- Modifications (a)–(d), de la Vallée Poussin `V_n` (`Vn`) : tex:743-802
- Shifted arrays `Λ_𝐡` on ℕ₀^d : tex:804-825
- Lemma `haarshift` : tex:827-833; proof tex:834-873
- Forward periodic inequality (`fwdper`) : tex:875-879
- Lemma `down` : tex:881-884; proof tex:885-894
- Lemma `up` (decimation) : tex:900-906; proof tex:907-954
- Remarks `sharpconst`, `dimd` : tex:956-977
- Proof of T3 (bootstrap) : tex:979-1006

### Section 6 — Proof of T4 (S6)
- Product martingale difference system (`t2`) : tex:1023-1027
- **Theorem T8** (`(1+log N)^{d/2}` for product martingales) : tex:1028-1033
- D-smooth Banach space (`Dsmooth`) : tex:1047-1050
- BCL: ℓ^q is √(q−1)-smooth : tex:1051-1053
- Vector BDG/Pisier inequality (`bdg`, cites Zorin-Kranich) : tex:1054-1059
- Lemma `ell2smooth` : tex:1060-1070
- **Theorem T5** (D^d bound for X-valued product martingale transforms) : tex:1072-1077; proof tex:1078-1129
- Proof of T8 : tex:1130-1146
- Proof of T4 (lower bound; Nikishin–Ul'yanov input, interpolation,
  tensorization) : tex:1147-1195

### Section 7 — Weyl multipliers (S7)
- Weyl/RC/UC/PC multiplier definitions : tex:1207-1265
- Ul'yanov Theorem OT1 : tex:1234-1243
- Shells `U_m`, filtration `𝓔_m`, system `𝓓` (`rect`,`ONMDS`) : tex:1270-1296
- **Corollary C1** : tex:1298-1308; proof tex:1309-1361
- **Corollary C2** : tex:1363-1366

## Section-to-module map (as built)

| Source | Module(s) |
|---|---|
| S2 kernels, `K_{h,n}` estimates | `FourierHaarMultipliers/Kernel*.lean` |
| S2 dyadic/Haar operators | `FourierHaarMultipliers/Dyadic*.lean`, `Haar*.lean` |
| S2 maximal operators | `FourierHaarMultipliers/MaximalFunction.lean` |
| Lemma `pointwise`, kernel bound | `Frozen/PointwiseLemma.lean` + `Internal/PointwiseLemma.lean` |
| (repn) | `KernelRepresentation.lean` |
| Lemma `pointwise`, "In particular" | `Frozen/TransitionOperatorBound.lean` + `Internal/TransitionOperatorBound.lean` |
| `M_q`, `M_q^S` of `ℝ≥0∞`-valued functions | `MaximalFunctionENNReal.lean`, `StrongMaximalFunctionAPI.lean` |
| (pointd) | `TensorIteration.lean`, `Frozen/TensorPointwiseLemma.lean` + `Internal/TensorPointwiseLemma.lean` |
| S3, `d = 1`: maximal theorem for `M_q` (tex:381-386; not stated in the source), kernels with a weighted bound | `MaximalTheorem.lean`, `PositiveKernel.lean` |
| S3, `d = 1`: `ℓ²`-valued bounds for `T_{h,n}` and its transpose, `d = 1` (replaces (u41) in tex:549-563) | `TransitionVectorBound.lean` |
| (y21), `d = 1`, Hilbert-space valued (tex:396-400) | `DyadicAverage.lean`, `TwoPointInequality.lean`, `HaarSquareFunction.lean`, `HaarLittlewoodPaley.lean` |
| S3 `𝒰_𝐧`, `𝒰_𝐧^±`, `ΔH_𝐧` on `L^p(ℝ^d)` (tex:470-483, 493-497): kernel calculus | `TensorOperator.lean`, `TensorHaarKernel.lean` |
| S3 `ℓ²`-valued bounds for the transition kernels on `ℝ^d` (replaces (pointd) + (u41) in tex:549-563) | `TensorVectorBound.lean` |
| (y21) on `ℝ^d` (tex:396-400) | `TensorLittlewoodPaley.lean`, `HaarBlockEstimates.lean` |
| S3 square functions and sums in `L^p`, weak `L^p`; dilations (tex:509-515, 591-593, 617-624) | `LpSquareFunction.lean`, `LpSums.lean`, `LpDilation.lean` |
| `∑ ΔH_𝐧 = I` (tex:211-214) | `HaarPartialSums.lean`, `Frozen/HaarResolution.lean` + `Internal/HaarResolution.lean` |
| Proposition P1 (tex:523-535) | `Frozen/HaarBlockDecay.lean` + `Internal/HaarBlockDecay.lean` |
| Theorem T2 (tex:571-586) | `TransferenceSeries.lean`, `Frozen/TransferenceForward.lean`, `Frozen/TransferenceReverse.lean` + providers |
| Corollary C-smooth (tex:646-657) | `KernelSquareFunction.lean`, `Frozen/KernelSubordination.lean` + `Internal/KernelSubordination.lean` |
| S4 operators and their Fourier symbols | `FourierSymbol.lean`, `SymbolPairing.lean`, `SymbolOperations.lean` |
| S4 smooth kernels (tex:677-690) | `SmoothMultiplierKernel.lean` |
| S4 orthant projection, `ℓ²`-extension (replace citations at tex:699-704) | `OrthantProjection.lean`, `MarcinkiewiczZygmund.lean` |
| S4 sharp blocks `𝒯_𝐧`, (sharpLP), T1 in terms of symbols | `SharpBlocks.lean`, `SharpTransference.lean` |
| Haar functions, `ΔH_𝐧` as the projection onto the Haar block (tex:182-202) | `Frozen/HaarMother.lean`, `Frozen/HaarFunction.lean`, `Frozen/HaarBlockExpansion.lean` + `Internal/HaarBlockExpansion.lean` |
| `D_𝐧`, the Fourier transform, `𝒯_𝐧` (tex:204-214) | `Frozen/DyadicRectangle.lean`, `Frozen/FourierTransform.lean`, `Frozen/IsBlockMultiplier.lean`, `BlockMultiplier.lean`, `Frozen/BlockMultiplierExistence.lean` + `Internal/BlockMultiplierExistence.lean` |
| (sharpLP) (tex:699-704) | `Frozen/SharpLittlewoodPaley.lean` + `Internal/SharpLittlewoodPaley.lean` |
| Theorem T1 (tex:221-232) | `Frozen/MaximalEquivalence.lean` + `Internal/MaximalEquivalence.lean` |
| S5 `𝕋^d`, blocks, `𝒯_𝐧`, `ΔH_𝐧` (tex:721-732) | `TorusCube.lean`, `DyadicIndex.lean`, `TorusFourier.lean`, `TorusHaarKernel.lean`, `TorusHaar.lean`, `TorusHaarFunction.lean`, `TorusSeries.lean`, `Frozen/Torus*Resolution.lean`, `Frozen/TorusHaarBlockExpansion.lean` + providers |
| S5 transference between `𝕋^d` and `ℝ^d` (replaces tex:743-1006) | `WeakNorm.lean`, `SchwartzTiles.lean`, `AveragingOperator.lean`, `StepSymbols.lean`, `BandDecomposition.lean`, `TransferenceToTorus.lean`, `TransferenceToLine.lean` |
| Theorem T3 (tex:734-741) | `TorusMaximal.lean`, `Frozen/TorusMaximalEquivalence.lean` + `Internal/TorusMaximalEquivalence.lean` |
| Lemmas `haarshift`, `down`, `up` (tex:827-906) | `TorusShifts.lean`, `TorusShiftsHaar.lean`, `Frozen/TorusHaarShift.lean`, `Frozen/TorusShiftDown.lean`, `Frozen/TorusShiftUp.lean` + providers |
| S6 martingale differences: weighted Jensen, Doob (used in place of tex:1054-1059) | `Frozen/IsMartingaleDifference.lean`, `MartingaleDifference.lean`, `MartingaleMaximal.lean` |
| S6 `D`-smooth spaces, Lemma `ell2smooth` (tex:1047-1070) | `Frozen/IsSmoothSpace.lean`, `SmoothSpace.lean`, `Frozen/SmoothSpaceLpTwo.lean` + `Internal/SmoothSpaceLpTwo.lean` |
| S6 inequalities that replace (bdg) and the product Littlewood–Paley inequality (tex:1054-1059, 1127-1128) | `SmoothMartingale.lean`, `SmoothMartingaleLarge.lean`, `MartingaleSquareFunction.lean` |
| Theorems T5 and T8 (tex:1072-1129, 1028-1033, 1130-1146) | `MultiMartingale.lean`, `ProductFiltration.lean`, `ProductMartingale.lean`, `Frozen/ProductSystem.lean`, `Frozen/ProductSystemSmooth.lean`, `Frozen/ProductSystemMaximal.lean` + providers |
| Theorem T4 (tex:245-255, 1017-1021, 1147-1195) | `Frozen/BoundedArrays.lean`, `HaarMartingale.lean`, `LogUpperBound.lean`, `RademacherExample.lean`, `LogBound.lean`, `Frozen/LogarithmicBound.lean` + `Internal/LogarithmicBound.lean` |
| S7 Weyl, RC-, UC-, PC-multipliers (tex:1208-1224, 1256-1262) | `Frozen/IsWeylMultiplier.lean`, `Frozen/IsRCMultiplier.lean`, `Frozen/IsUCMultiplier.lean`, `Frozen/IsPCMultiplier.lean` |
| S7 from the maximal inequality (t8) to a.e. convergence (replaces tex:1310 "standard argument", tex:1244-1246 and 1362) | `LogMaximalBound.lean`, `WeylMultiplier.lean`, `UCMultiplier.lean` |
| S7 shells `U_m`, their filtration and martingale differences (tex:1270-1296) | `Frozen/RectangleShell.lean`, `ShellFiltration.lean`, `ShellMaximal.lean` |
| S7 systems (r33) and the inequality (t8) (tex:1298-1350) | `Frozen/IsShellPolynomialSystem.lean`, `ShellPolynomials.lean` |
| Corollaries C1 and C2 (tex:1298-1366) | `WeylCorollaries.lean`, `Frozen/LogPCMultiplier.lean`, `Frozen/ShellUCMultiplier.lean` + providers |

## External classical inputs the source cites (not proved in the paper)

Each of these, if consumed, must be stated as its own frozen anchor and
remains `DRAFT_SORRY` (quarantined) until proved here; nothing resting on an
unproved one may be claimed proved.

- Fefferman–Stein vector-valued maximal inequality (`u41`, tex:387-394; cites Stein). Not needed in Section 3: replaced, 2026-12-12.
- Haar Littlewood–Paley inequality (`y21`, tex:396-400). **Proved** here, on `ℝ` and on `ℝ^d`, 2026-12-12.
- Sharp dyadic Littlewood–Paley (Marcinkiewicz) inequality (`sharpLP`, tex:699-704; cites Zygmund, Stein). **Proved** here, on `ℝ^d`, 2026-12-12.
- Periodic block Littlewood–Paley (tex:798-800; cites Zygmund). Not needed: T3 is deduced from T1 by transference, 2026-12-12.
- Vector-valued Calderón–Zygmund bound (`y27`, tex:658-667; cites Grafakos, KLN) — only for Corollary `C-smooth`. Not needed: the square function bound is proved
  directly, 2026-12-12.
- Riesz projections bounded on L^p(𝕋) (tex:908-909) — only for S5. Not needed, 2026-12-12.
- Ball–Carlen–Lieb: ℓ^q is √(q−1)-smooth (tex:1051-1053). Not needed: proved here for finite-dimensional `ℓ^q`, `q` an even integer, which is enough, 2026-12-12.
- Zorin-Kranich / BDG for D-smooth-valued martingales (`bdg`, tex:1054-1059). Not needed: an inequality linear in `D` for finite sums of martingale differences is **proved** here, 2026-12-12.
- Product Littlewood–Paley inequality for real-valued martingales (tex:1126-1128; used without proof or reference). **Proved** here for finite sums of martingale differences (`MartingaleSquareFunction.lean`, `MultiMartingale.lean`), 2026-12-12.
- Nikishin–Ul'yanov lower bound (p = 2, one dimension; tex:1147-1152). Not needed: replaced by sums of Rademacher functions, for every `1 < p < ∞`, 2026-12-12.
- Marcinkiewicz interpolation (tex:1158-1165). Not needed, 2026-12-12.
- Karagulyan PC-multiplier theorem for martingale differences (tex:1343-1344) — only for S7. Not needed: the maximal inequality (t8) comes from T3 and
  `exists_multiMartingale_maximal_le`, 2026-12-13.
- The passage from the maximal inequality (t8) to the Weyl multiplier property, "the standard argument" (tex:1310; cites Kar1, KaKa) — only for S7. **Proved** here
  (`WeylMultiplier.lean`), 2026-12-13.
- Poleshchuk's theorem (tex:1244-1246) and Ul'yanov's Theorem OT1 (tex:1234-1243) — only for C2. Not needed: C2 is proved from (t8) directly, 2026-12-13.
