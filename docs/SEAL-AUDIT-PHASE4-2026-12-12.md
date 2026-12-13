PASS WITH FINDINGS

# Seal audit, Phase 4 (2026-12-12): `haarBlock_ae_eq_tsum_haarFunction`, `exists_unique_blockMultiplier`, `blockMultiplier_squareFunction_equiv`, `maximalSum_blockMultiplier_equiv_haar` and the five definitions `dyadicRectangle`, `fourierTransform`, `IsBlockMultiplier`, `haarMother`, `haarFunction`

Auditor id: `auditor-seal-phase4-2026-12-12`. Independent, refute-first. I wrote none of the object and edited no
repository file but this one. No finding is blocking. The findings are docstring pins and one false sentence about the
source in library files, wording in two docs, and records. I found no gap between the frozen statements and the approved
text, no cheating, and no defect in the statements as statements of the paper (given R13-R28).

`LK` = `<scratch>/bin/lk`;
`W` = `<scratch>/workers/SEAL4`. Commands were run from the repository root.
Scratch Lean files were elaborated with `$LK env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false <file>`.
Nothing was committed or deleted; the object is the working tree.

sha256 of the files read (the 98 `.lean` files, the docs and scripts were hashed before and after in `$W/hash_start.txt`,
`$W/hash_end.txt`; the only differences are `DEPGRAPH.md` and `DEPGRAPH_COVERAGE.md`, which others are updating and which
are out of scope):

```text
d376363722845318700cf05c004c6d3cf16a3081d4285bbdf928ef4bc1718a44  docs/PROPOSAL-PHASE4-2026-12-12.md
65cc858736b6725e9eb4f796ab3aa536e27add97fbd0421021507f2e6fecda95  docs/AUDIT-PHASE4-2026-12-12.md
18a4743532960f3047b4b0c057f88767253e9e9d934bb99e2c6ca9f1415a0bd0  docs/BLUEPRINT-PHASE4-2026-12-12.md
19462791ef95ea6ccf1096bcd52c4f0ee910e2b960d5e84b86dec8e55513a090  docs/frozen-anchors.json
13c303505e97cb86f08f357af2f6880fa1ebd488dc56f4d5302e96e8530869aa  docs/seal-unconsumed.json
9099ef21be1592af7c520caf06c9c1972b10a69b8b46754eab64dbc0fb961d99  docs/frozen-structures.json
abecec09df0c5cfb7815e428bcd407477e1ebe9ad149ec60c0f75d76deb81771  AGENTS.md
050abb05ac7ee6bfc6193279ca639f9ec3b3b73f41ae7b4f7108c306e8f987b3  docs/ARCHITECTURE.md
e615651d06b800ddf1cf2b48d09541a116afa01b50c2aa1430e7e886431c2d32  docs/SOURCE.md
b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2  Fourier_Haar_Multiplers.tex
3af262ba03919b3c960980708d07efb02bd950c73470827e5b68b6b6d80aa89b  FourierHaarMultipliers.lean
503077cc931a40b0ff2ca1388834a40639eeee77b994df919a77e43fe57187fd  scripts/frozen_seal_integrity.py
a123c15c8e1b845cc9e47cfb090cf1c946f8723d5295dd1b4992095725964433  scripts/frozen_abi.py
7eaec610021c3318e035c9772cd09e2f1b7d3a57e46c6538d9248a0c1ce279ba  FourierHaarMultipliers/Frozen/DyadicRectangle.lean
d85ae4a20acced19c5f827177e5603754fc9922cef4b34495bdec9adb3439cf1  FourierHaarMultipliers/Frozen/FourierTransform.lean
5e9db35adb51bcef7ed763a908b31dd6d811190b3873c2ca3790076ac6008559  FourierHaarMultipliers/Frozen/IsBlockMultiplier.lean
8834b41554a9816de6f0ab03eff4d28fdcd1e36b0f5b74054311689b6b32b6c9  FourierHaarMultipliers/Frozen/HaarMother.lean
9c4f0cfadd6568a43c789654de350b5a87d3b3f56d07148960a64f44a9bebc27  FourierHaarMultipliers/Frozen/HaarFunction.lean
d043cebad8ea8967af7982ee93eb6fdea74e3e0c8c5f18add39ee02c8d7ee32e  FourierHaarMultipliers/Frozen/HaarBlockExpansion.lean
78f69c0759ebb7a6b8cbafef7d38625f33784f32986967afb73c1db3b8d19c1e  FourierHaarMultipliers/Frozen/BlockMultiplierExistence.lean
66bd21a56c5ed219643b8a7e1affaae2c46e8e1a2cfe163348e576f68fb0d12b  FourierHaarMultipliers/Frozen/SharpLittlewoodPaley.lean
03a2abb245cfff10caba20066a8bf14fbeb46dc4b4c737f4483514032ee833e9  FourierHaarMultipliers/Frozen/MaximalEquivalence.lean
3cb9abf1811c1fbc67e2d63bae9e658676a374d5ee0d8d28f94dec1fc94f506f  FourierHaarMultipliers/Internal/HaarBlockExpansion.lean
de62babfbfd0d66853297a859bbc00c6c94e27fb99f7205a3d39f2acff040e88  FourierHaarMultipliers/Internal/BlockMultiplierExistence.lean
1603cf633a6db4cd13f32b36f3901bee4efbd06b104806a52e1b1d57d445c5df  FourierHaarMultipliers/Internal/SharpLittlewoodPaley.lean
ebcb50e4b510628c747004c350b436d90cfe09fb87bae6f27a1d368219d90e71  FourierHaarMultipliers/Internal/MaximalEquivalence.lean
2991ba2e951d32002ccc8c8620579e6d095534712789870d3a1b9681aa04c6a9  FourierHaarMultipliers/BlockMultiplier.lean
a573b65e313c87aaac704618b188625276107ece6893dfa654810780d1335d28  FourierHaarMultipliers/SharpTransference.lean
ed063fc2524e2eeb53d15ba527bd6470eb6bb329cf9fb737b78f6f0065675971  FourierHaarMultipliers/SharpBlocks.lean
209485e946ab7c087f3bd426b0f25d1914dcd9189cadab58b6c3aa74b982c32a  FourierHaarMultipliers/OrthantProjection.lean
a114a3af25cf7764d42631595b09c989d3f6a4c2dc156701ff321d2e251028c5  FourierHaarMultipliers/SymbolOperations.lean
44ea734b3a41150fd01b67b1e7f9151b2f89fbfeb91b3c6b07baf6e9f2c27b11  FourierHaarMultipliers/SymbolPairing.lean
3129f36da2632dabb61ad6533544a7adc452d876b31a33a61bb6917fe02efdd8  FourierHaarMultipliers/FourierSymbol.lean
084f21600ef55598ab467159f92b5ebaff35335d2315a9d0fcbf309933856535  FourierHaarMultipliers/SmoothMultiplierKernel.lean
a27540527d085945fa489c4c5919ed4fa0d7cefc24494e1468e81d231776a0b6  FourierHaarMultipliers/MarcinkiewiczZygmund.lean
```

## 1. Frozen statements equal the approved text: PASS

- **The approved text is the text the author approved.** The status paragraph of the proposal says that putting back
  "Status: DRAFT, awaiting author approval. Nothing below is frozen. Audited by an independent" in place of everything from
  "Status: APPROVED" up to the word "independent" reproduces
  `86963e5327dfba364c7469e1db222866a8ab59192c6c937170e859e404bd5273`. I ran exactly that replacement on the current file
  (Python, `str.index` on both ends): the result hashes to that value. So nothing else in the proposal has changed since
  approval. (The current file hashes to `d3763637...` as listed above.)
- **Textual comparison.** `$W/textcmp.py` extracts the one Lean block (9 declarations) and finds each declaration,
  docstring included, exactly once and byte for byte in its frozen file (theorems up to the `:=`). The proof bodies are
  `by exact FourierHaarMultipliers.Internal.<name>` for all four theorems; nothing else sits between the PROOF markers.
- **In Lean.** `$W/Stmt1.lean` restates the whole block in the namespace `Approved` (theorem bodies
  `by exact @FourierHaarMultipliers.<name>`); it compiles, also with `-DautoImplicit=false`. In the same file the five
  definitions are equal to the frozen ones by `rfl` (`dyadicRectangle`, `fourierTransform`, `IsBlockMultiplier`,
  `haarMother`, `haarFunction`), and the four approved theorem types are accepted for the frozen theorems.
- **Structural equality.** `$W/Own_<name>.lean`: each approved declaration elaborated in a `module` file with exactly the
  `public import`s and `open`s of its frozen file, then compared with the frozen constant: `Expr` `==` on the types holds for
  all 9. (With all of Mathlib imported in a non-module file the three theorem types agree only up to instance paths on `ℂ`,
  `CStarAlgebra` against `NormedField`; they are defeq. I checked this with a recursive diff, `$W/Stmt2.lean`,
  `$W/Own_exists_unique_blockMultiplier.lean` at its end. This repeats the remark in the Phase 3 seal audit.)
- **Closure of constants.** `$W/Names.lean` collects every constant in the types of the nine declarations: the project
  constants are exactly `IsBlockMultiplier`, `LpFamily`, `LpSpace`, `dyadicRectangle`, `fourierTransform`, `haarBlock`,
  `haarFunction`, `haarMother`, `maximalSum`, `squareFunction`, `weakLpNorm` (and their `_proof_n`), all frozen. No project
  name coincides with a name in `MeasureTheory`, `Real`, `Complex`, `ENNReal`, `NNReal`, `Finset`, `Set`, `Function` or the
  root. The other 203 constants are Mathlib or core, and the `tsum`/`HasSum` are the unconditional ones
  (`SummationFilter.unconditional`).
- **Manifest, recomputed with my own script (`$W/hashes.py`), not the guard.** For the 5 new definition anchors
  `full_file_sha256` equals the sha256 of the file; for the 4 new theorem anchors `prefix_sha256` (file start to the end of the
  `PROOF_BEGIN` line) and `suffix_sha256` (`PROOF_END` to end of file) match; for all 39 anchors every
  `definition_closure` hash matches its file, and the closure equals the transitive set of `Frozen/` modules imported by the
  anchor's file (nothing missing, nothing extra). Source ranges: 207-210, 204-206, 204-206, 182-191, 193-200, 201-202,
  204-214, 699-704, 221-232; all agree with the numbered tex (section 7 below). ABI hashes: guard only (39 of 39).
- **The 30 older entries.** 26 Frozen files appear with a hash in the Phase 1, 2 and 3 seal audits (`PointwiseLemma`; the 9 of Phase 2; the 16 of Phase 3); all unchanged. The other 4 old definition files (`DyadicLeft`, `DyadicInterval`, `MaximalFunction`,
  `TransitionKernel`) have no hash recorded in any audit; they agree with the manifest, and their mtimes (00:11 and 00:12)
  precede every audit, but that is weaker evidence. Files changed since the Phase 3 seal audit: only `Internal/HaarBlockDecay`,
  `PositiveKernel`, `HaarSquareFunction`, `HaarLittlewoodPaley`, `TransitionVectorBound`, `TensorVectorBound`, `LpSums`, the root,
  the docs, and the new Phase 4 files. The Phase 3 note says the library changes were docstrings only (not re-verified
  here by diff, since no copy exists; the build and guards are green).

## 2. No cheating in the proofs: PASS

- `bash $W/scan.sh` (the Phase 3 scan, `$W/scan.out`) over all 98 project `.lean` files: no `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`, `syntax`, `notation`, `instance`,
  `attribute`, `local`, `_root_`, `import all`, or `#` command. The hits of the keyword pattern are prose ("first
  variable", "partial sums"), the two `decide`s at `SmoothMultiplierKernel.lean:160-161` (finite `Finset.Icc (-1) 1`), and the
  known comment at `Frozen/PointwiseLemma.lean:8`. Attributes: only `@[expose]` and one `@[no_expose]` (`tensorL`). `open ... in`:
  `open scoped Classical in` in `Frozen/HaarBlock.lean` (approved text) and `TensorOperator.lean:631`, `open Classical in`
  before a private lemma at `SharpBlocks.lean:88`. `open FourierTransform` (scoped `𝓕`) is inside `section Schwartz` of
  `FourierSymbol.lean` and does not reach any frozen file. `lakefile.toml` has no option that changes elaboration
  (`relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, linters).
- No project definition redefines or shadows a Mathlib name used in a frozen statement (section 1, closure of constants).
- **The four providers** (`Internal/HaarBlockExpansion`, `BlockMultiplierExistence`, `SharpLittlewoodPaley`,
  `MaximalEquivalence`) read in full. They add no hypothesis. `HaarBlockExpansion` rests on the one-dimensional identity
  `haarKernel n x y = h_{n-1,k}(x) h_{n-1,k}(y)` with `k = ⌊2^{n-1} x⌋` (`haarKernel_eq_mother`) and
  `haarBlock_eq_haarL`, so the index shift is correct and the sum has one non-zero term (`tsum_eq_single`).
  `BlockMultiplierExistence` takes `T` from `exists_sharpBlock`, gets `IsBlockMultiplier` from
  `isBlockMultiplier_iff_hasSymbol`, uniqueness from `HasSymbol.ext`, orthogonality from `sharpBlock_apply_apply`, the
  resolution from `hasSum_sharpBlock`, self-adjointness from `integral_mul_conj_blockSymbol` (partners on `q` and on `L^2`).
  `SharpLittlewoodPaley` is `squareFunction_sharpBlock_equiv` through the equivalence. `MaximalEquivalence` is
  `maximalSum_sharpBlock_equiv` through the equivalence, plus `hasSum_haarBlock` for the Haar-side summability.
- **The chain below** read statement by statement, proofs by sampling (the kernel checks them). `FourierSymbol` defines
  `HasSymbol T m` as: `m` measurable and bounded, and `T f =ᵐ invFourier (m·g)` whenever `f =ᵐ invFourier g` with `g`
  integrable. It is satisfiable (identity has symbol 1, `hasSymbol_id`; `exists_sharpBlock` produces operators with symbol
  `blockSymbol n`), closed under composition, sums, scalars, modulation, a.e. changes (`HasSymbol.comp`, `.sum`,
  `.const_smul`, `.modulate_comp`, `.congr`), and is strong enough for uniqueness (`HasSymbol.ext`: Schwartz functions are
  dense and Fourier inversion holds for them, `schwartz_eq_invFourier`). It is exactly strong enough for its use:
  `isBlockMultiplier_iff_hasSymbol` (`BlockMultiplier.lean`) proves both directions for `1 < p < ∞`, so no frozen
  statement depends on a weaker or stronger reading. `blockSymbol n` is by definition the indicator of the set that defines
  `dyadicRectangle n`; `blockSymbol_eq_indicator` is `rfl`, and `setIntegral_dyadicRectangle` turns the `IsBlockMultiplier` integral into
  `invFourier (blockSymbol n · invFourier f (-·))`. `fourierTransform_eq_invFourier`: `f^ ξ = invFourier f (-ξ)`, and
  `invFourier_neg_eq` (private, `FourierSymbol.lean`) shows this is Mathlib's `𝓕` on `EuclideanSpace`, so R23 is
  literally true.
  `SymbolPairing`: Fubini pairing, `∫ (T f) g = ∫ f (T' g)` for partners with reflected symbols, uniqueness from values on
  integrable `f`; hypotheses are the partners and `1 < p < ∞`, all met at the uses. `SymbolOperations`: modulation,
  `HasSymbol.of_hasSum` (bounded partial sums of symbols and a.e. convergence), dilation covariance from the symbol relation
  `m (n+h) (2^h ξ) = m n ξ`; all instantiated for `blockSymbol`. `OrthantProjection`: `exists_orthantProjection` has no hypothesis
  but `1 < p < ∞`; `isSubordinate_of_hasSymbol` and `exists_hasSymbol_of_isSubordinate` have hypotheses that are
  instantiated in `SharpTransference` (so satisfiable); the first needs the four square-function bounds, which come from
  `exists_sharpBlock` at `p` and `p'`. `SmoothMultiplierKernel`: `exists_halfLineBump`, `exists_blockBump` are existence
  statements of explicit smooth functions; `isAdaptedKernelFamily_multiplierKernel` gives an adapted family with `δ = 1`.
  `MarcinkiewiczZygmund`: `eLpNorm_squareFunction_apply_le` is the vector-valued extension with constant `‖T‖`, true for
  complex-linear `T`, `p < ∞`. `SharpBlocks`: the block symbol is a signed sum of `4^d` shifted orthant indicators
  (`sum_block`, off a null set), so `sharpOp` has the right symbol, and `𝒯_𝐧 = 𝒯_𝐧 𝒰_𝐧` by `blockSymbol_mul_prod`. No hypothesis
  of any of these lemmas is unsatisfiable, since each one is applied to objects that the same files construct.
- **Quantifier order in the chain.** `exists_isSubordinate_sharpBlock`: `K, μ, B` before `T, T'`; `maximalSum_sharpBlock_equiv`
  and `squareFunction_sharpBlock_equiv`: `C` after `d, p` and before `T, Λ, A, f`. The constant `max C1 C2 * B` is built from
  `exists_sharpBlock` and the frozen T2, whose own order was audited in Phase 3.

## 3. Axioms: PASS

`$W/Ax.lean`: `#print axioms` for the four theorems, in both namespaces (`Approved.` in `$W/Stmt1.lean`, and the frozen
ones): `propext`, `Classical.choice`, `Quot.sound` only. Scan of every constant of all 98 modules (1468 constants):
only those three axioms occur; no `axiom` declaration, no unsafe or partial constant, no instance declared. Three constants
whose names are outside the project namespace exist in project modules: `Fin.insertNthEquiv.eq_1`,
`MeasurableEquiv.piFinSuccAbove.eq_1`, `ContinuousLinearMap.lpPairing.congr_simp`. They are equation and congruence lemmas that
`simp`/`unfold` generated for Mathlib definitions; harmless (finding F7).

## 4. Non-vacuity: PASS

`$W/NonVac.lean` compiles without `sorry`, with the three standard axioms (deprecation warnings only).

| Check | Result |
|---|---|
| `exists_ne_zero_Lp`: `L^p(ℝ^d)` has a non-zero element, any `d`, `p < ⊤` | indicator of `[0,1]^d` |
| `blockMultiplier_nonzero`: for every `d` and `1 < p < ⊤` there is a `T` with `∀ n, IsBlockMultiplier n (T n)` **and** some `T n ≠ 0` | from `exists_unique_blockMultiplier`: if all `T n = 0` then `HasSum 0 f` forces `f = 0` |
| `t1_instance_haar_side`: `Λ k n = 1`, `A = 1` satisfies the Haar-side hypothesis | `∑ ΔH_𝐧 f = f`, so `maximalSum = ‖f‖ₑ` |
| T1 applied at `d = 1`, `p = 2` to that `T`, `Λ ≡ 1`, `A = 1` | the first implication fires and gives `eLpNorm (maximalSum 1 (T · f)) ≤ C * 1 * eLpNorm f` for a nonzero `T n` (`example : True` at the end of the file) |

- The hypothesis `∀ n, IsBlockMultiplier n (T n)` is therefore satisfiable and not by the zero family; by
  `exists_unique_blockMultiplier` it is satisfied by exactly one family.
- **Quantifier order.** In the frozen T1 and (sharpLP): `∃ C` comes after `d, p` and before `T`, `Λ`, `A`, `f`. In T1 the
  conclusions that do not mention `A` (the two `Summable` clauses) come before `∀ A`, as stated.
- **`A = ⊤`.** The conclusion reads `≤ C * ⊤ * ‖f‖`, which is `⊤` unless `C = 0` or `f = 0` (then the left side is `0`). If only
  `A = ⊤` is admissible, T1 says nothing for that `Λ`, like the paper's `≲ ∞`. `C = 0` cannot be what the theorem provides,
  because the `A = 1` instance above would then force a nonzero maximal sum to be `0`; and `∃ C` only asks for a constant,
  so no defect. **`A = 0`:** the hypothesis forces the Haar maximal sum to vanish a.e. for every `f`, the conclusion then
  says `T*_Λ f = 0` a.e.; for `Λ ≡ 0` both sides are `0`; since the `ΔH_𝐧` have orthogonal ranges this forces
  `Λ k n = 0` for all `k, n`, so there is no tension (not proved in Lean; the theorem itself implies it). **`d = 0`:** `Fin 0 → ℤ`
  has one point, `D_𝐧 = ℝ^0`, `ΔH_𝐧 = I` (empty composition), `𝒯_𝐧 = I` by uniqueness, and T1 is the statement about
  one operator `sup_k |Λ k|`: no content, no defect.
- **Measurability.** `eLpNorm` is `⊤` for non-measurable functions in this Mathlib; `maximalSum` of `L^p` families is a countable
  supremum of enorms of `L^p` representatives, hence measurable, as in Phase 3.

## 5. Faithfulness to tex:182-232 and 699-704: PASS, given R13-R28

- **`D_𝐧` (tex:207-210).** `2^{n_j} < |ξ_j| ≤ 2^{n_j+1}` for all `j`: the same half-open ranges, same index set `1 ≤ j ≤ d`.
- **`h` and `h_{𝐧,𝐤}` (tex:182-200).** `h = 1` on `[0,1/2)`, `-1` on `[1/2,1)`, `0` elsewhere. `h_{𝐧,𝐤}(𝐱) = ∏_j 2^{n_j/2} h(2^{n_j} x_j - k_j)`:
  real power `(n_j:ℝ)/2`, integer power `2^{n_j}`, correct.
- **Index shift (tex:201-202).** `ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤}`, with `𝐧 - 𝟏` the constant vector one subtracted
  coordinatewise. The proof's identity `2^n 1[⌊2^n y⌋=⌊2^n x⌋] - 2^{n-1} 1[⌊2^{n-1} y⌋=⌊2^{n-1} x⌋] = h_{n-1,k}(x) h_{n-1,k}(y)` confirms
  that the shift is forced by `haarBlock`. What "orthogonal projection of `L^2`" adds (the `h_{𝐧-𝟏,𝐤}` are orthonormal) is not
  formalized; it is evident (disjoint dyadic supports, norm one) and is stated as outside the batch in R27. For `f ∈ L^p`, `p ≠ 2`,
  the theorem is a formula, not a projection onto a closed subspace of `L^2`; that is the paper's usage too.
- **Fourier transform (R23).** `∫ e^{-2πi x·ξ} f(x) dx`. The paper does not fix it. I re-derived R23: the convention
  `e^{-i x·ξ}` would give `𝒯_𝐧^{alt} = σ^{-1} 𝒯_𝐧 σ` for the dilation `σ` by `2π`; `σ` multiplies every `L^p` and `L^{p,∞}` norm by
  the same constant and commutes with `Λ`-sums, while `ΔH_𝐧` does not depend on the convention; so both operator norms in T1 are
  unchanged. The remark holds for the bounds as stated.
- **`𝒯_𝐧` on `L^p` (R24).** `IsBlockMultiplier` asks for the inverse Fourier integral of `1_{D_𝐧} f^` for `f ∈ L^1 ∩ L^p`; `D_𝐧`
  is bounded and `f^` is bounded, so the integral is ordinary. `exists_unique_blockMultiplier` shows there is exactly one such
  operator; (sharpblock) of the paper is the same formula on the Fourier side.
- **"Orthogonal projections", R28.** In `L^p` this is: `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, self-adjointness for the pairing `∫ f \bar g` on
  `L^p ∩ L^2`, and `∑ 𝒯_𝐧 f = f` unconditionally in `L^p`. This is all that tex:211-213 can mean for `p ≠ 2`. For `{ΔH_𝐧}`: the
  resolution of the identity is the frozen `hasSum_haarBlock`; `ΔH_𝐦 ΔH_𝐧 = δ ΔH_𝐧` is the library theorem `haarL_haarL`; "both satisfy the
  Littlewood-Paley inequalities" is item 7 for `𝒯` and the library (y21) for the Haar family (not frozen). Said in R28.
- **T1 as an equivalence of operator norms (tex:215-220, 221-232).** The theorem states four implications for the same `Λ`, one
  constant `C(d,p)`, for every `A ∈ [0,∞]`: strong and weak, both directions. This is equivalent to `‖𝒯*_Λ‖ ≤ C ‖ℋ*_Λ‖` and the converse in
  `[0,∞]`, by taking `A` the least admissible constant (and `A` arbitrarily close to it); the Phase 3 audit proved the same for
  T2 in Lean (`t2_opNorm`); I did not repeat that for T1, the argument is the same. The paper's "each fixed coefficient array"
  is the `∀ Λ` after `∃ C`. The index `k` runs over `ℕ` where the paper has `k ≥ 1`: a relabelling both ways (R25).
- **Summability.** The paper's sums over `ℤ^d` are in `L^p`; the two `Summable` clauses make the unconditional sums honest (a
  non-summable family would have `tsum = 0` by convention). They are conclusions, not hypotheses.
- **(sharpLP) (tex:699-704).** Two-sided `‖(∑ |𝒯_𝐧 f|²)^{1/2}‖_p ~ ‖f‖_p` for one `p`, `1 < p < ∞`, constant `C(d,p)` before `T` and `f`; the
  paper has `1 < r < ∞` and cites it; here it is proved (no external input, as the manifest says).
- **A gap that is not one.** The paper's proof of T1 (tex:707-711) takes (S2) for the adjoints "since each `𝒯_𝐧` is self-adjoint";
  here the adjoint family on `L^{p'}` is a separate operator family with the same symbol, and the bounds `h2`, `h3`, `h4` of
  `isSubordinate_of_hasSymbol` are obtained by the identification `square_ae_eq`. Different route, same statement.

## 6. Guards, waivers: PASS

`bash <scratch>/bin/guards.sh` (after the `export` in the brief; output `$W/guards1.txt`):

| Guard | Result |
|---|---|
| frozen anchors | rc 0, OK |
| seal integrity | rc 0: 12 sealed theorem anchors root-reachable, no draft beneath, 5 consumed, 7 waived; 27 definition anchors root-reachable |
| ABI | rc 0: 39 frozen exports match |
| structures | rc 0: 2 match |
| docstring xref | rc 0: 142 backticked names resolve |

- **The four new waivers** (`docs/seal-unconsumed.json`) are honest. I searched for every name with `grep -rlw` over the project: each
  of the four theorems occurs only in its own `Frozen/` file and its `Internal/` provider (and `exists_unique_blockMultiplier` once in a
  docstring of `Frozen/IsBlockMultiplier.lean`), so none is consumed. Their claims: (1) `haarBlock_ae_eq_tsum_haarFunction`, "the proof of
  T1 works with `haarBlock` directly": true, the T1 provider uses `hasSum_haarBlock` and no expansion. (2) `exists_unique_blockMultiplier`, "both
  are stated for every family with the property, so their proofs do not use it": true, T1 and (sharpLP) go through
  `isBlockMultiplier_iff_hasSymbol` and `exists_sharpBlock`. (3) `blockMultiplier_squareFunction_equiv`: "the proof of T1 needs only the upper
  bound, at `p` and at the conjugate exponent, and takes it for symbols from `exists_sharpBlock`": true. `maximalSum_sharpBlock_equiv`
  obtains `K, μ, B` from `exists_isSubordinate_sharpBlock`, whose constant is `max C0 C0'` from the upper bounds of `exists_sharpBlock` at `p` and `q`;
  the two-sided `squareFunction_sharpBlock_equiv` is used only by the (sharpLP) provider. The lower bound is not used for T1 (the reverse T2 gets
  the resolution of the identity from `hasSum_sharpBlock`, itself from the upper bounds). (4) T1 as the main theorem: true.
- T2 forward and reverse and `hasSum_haarBlock` are now consumed by the T1 chain under their frozen names
  (`FourierHaarMultipliers.maximalSum_le_haar`, `haar_le_maximalSum` at `SharpTransference.lean`, `FourierHaarMultipliers.hasSum_haarBlock` in the
  provider), and no waiver for them is left: the file has the 3 older plus the 4 new entries.

## 7. Docstrings, pins, documents: PASS with F1-F5

Checked about 40 `tex:` pin sites (frozen files, providers, 9 library modules) against the numbered source (`cat -n` of the tex). Right: the nine frozen files (207-210, 204-206 twice, 182-191, 193-200, 201-202, 204-214, 699-704, 221-232), the
four providers, `BlockMultiplier.lean:17,43,83,125` (204-214, 207-210, 204-206, 204-210) and the generic `670-711` of
`BlockMultiplier`, `SymbolPairing`, `FourierSymbol`, `OrthantProjection:28,273`, `SymbolOperations:23-24` (509-511; 693-696 for the
reproducing identity), `:99` (693-696), `:439` (509-511), `SharpBlocks:18,37,219` (207-210, 693-704, 699-704),
`SharpTransference:28,265,308` (221-232, 670-711, 699-704), `SmoothMultiplierKernel:18,292,408,436` (683-690, 683-686, 683-690, 684-690),
`OrthantProjection:114,138` (683-690, 498-508), `MarcinkiewiczZygmund:221` (503-506). Wrong or imprecise: F1-F4 below. Statements in
docstrings about what is proved agree with the Lean statements in every case I read, except F2. AGENTS.md (Phase 4 table and the totals "12
theorem anchors and 27 definition anchors", agreeing with the seal guard), docs/ARCHITECTURE.md (Phase 4 paragraph) and docs/SOURCE.md
(statement inventory, module map lines 115-122, external-inputs list line 135): true, apart from F2 (ARCHITECTURE wording) and F5.

## Findings

**F1 (should fix, docstrings of a library module, not frozen bytes). Wrong pins in `SharpTransference.lean`.** The mutual orthogonality,
the sum `∑ 𝒯_𝐧 = I` and the dilation covariance are stated at tex:707-709 ("Finally, the `𝒯_𝐧` are mutually orthogonal projections, ... partition ...
`2^𝐡 D_𝐧 = D_{𝐧+𝐡}`"), not at 693-696 (reproducing identity) nor at 670-680 (the introduction and the choice of `φ`).
- line 89: "(tex:693-696)" -> "(tex:707-708)".
- line 135 ("subordinate to one fixed adapted kernel family with band `0` ...", "(tex:693-696)") -> "(tex:693-705)": (S1) is at 693-697, (S2) at 697-705.
- line 206: "(tex:509-511, 670-680)" -> "(tex:509-511, 708-709)".
- line 251: "(tex:670-680)" -> "(tex:707-709)".
- lines 32-34 of the module docstring: "the duality argument of tex:699-704 gives the Littlewood-Paley inequalities" -> "the duality argument
  (not in the paper, which cites the classical theorem at tex:699-704) gives the Littlewood-Paley inequalities".

**F2 (should fix). A sentence about the source that is false.** `OrthantProjection.lean:29` says "The source replaces the orthant projection by
the Hilbert transform". The source does neither: it cites the classical Littlewood-Paley/Marcinkiewicz theorem (tex:702-704) and does not construct
an orthant or half-line projection. Replace by: "The source does not construct this projection (it cites the classical Littlewood-Paley theorem,
tex:699-704); here it is built from the smooth Littlewood-Paley family." The matching sentence in `docs/ARCHITECTURE.md` (Phase 4 paragraph: "The half-line
projections come from T2 applied to a smooth one-sided partition of unity (`OrthantProjection.lean`), not from the Hilbert transform") reads as if the
paper used the Hilbert transform; replace "not from the Hilbert transform" by "where the paper cites the classical theorem".

**F3 (should fix, docstrings). `SmoothMultiplierKernel.lean` pins.** Lines 177 and 206: "(tex:683-690, blueprint section 1)" for the half-line bump `θ` and the block bump `φ`.
The paper's `φ` is at tex:678-681; `θ` (the one-sided partition `∑ θ(2^{-n}ξ) = 1_{ξ>0}`) is not in the paper at all; tex:683-690 is `K_n = Φ_n(x-y)` and K1)-K4).
Proposed: line 206 "(tex:678-681, blueprint section 1)"; line 177 "(not in the source; blueprint section 1)". Same for `OrthantProjection.lean:114`
("tex:683-690") -> "tex:683-689".

**F4 (note). `MarcinkiewiczZygmund.lean:14-15`** "the use of the Marcinkiewicz-Zygmund theorem in the proof of Theorem T1 (tex:693-704)": the paper does not use that
theorem; it says "using the vector valued form of the one-dimensional inequality" (tex:702-704). Suggested: "the vector valued form of the one-dimensional inequality, tex:702-704, which the source cites".

**F5 (note). Ranges for (sharpLP) are given two ways.** `docs/SOURCE.md` lines 58 and 135 say tex:697-705; the manifest, the frozen file, AGENTS.md, ARCHITECTURE.md and the
module map in SOURCE.md say 699-704. Both cover the equation (699-701) and the text (702-705). Pick one; the manifest and the approved docstring say 699-704.
Also `docs/SOURCE.md:19` pins `𝒯_n` at 203-206, the manifest at 204-206 (203 is "counterpart of ΔH_n is the multiplier operator", so both are defensible).

**F6 (note, record). The block hash of the approved text is not recorded in the statement audit.** The second look of docs/AUDIT-PHASE4-2026-12-12.md records the block hash `6d52b746...`
and asks for S1 (a docstring) and S2. The approved block has hash `1d86c9a0e73da31678b58f3553c6114d8d5ac3642fd51a401add3d3eb6e60091` (the same as
`scratchpad/phase4/block.lean`), and its docstring of item 6 is exactly the wording proposed in S1. I have no copy of the `6d52...` block, so the claim "the only change after
the second look is S1" is the orchestrator's; what matters is that I compared the final block myself with the frozen files, and with the statement of the paper. Suggest adding
the final block hash to the status paragraph of the proposal, or to the next handoff.

**F7 (note). Three equation lemmas of Mathlib constants live in project modules** (section 3), so the Phase 3 remark "no constant outside the project namespace" is no longer literally true.
They come from `simp`/`unfold` on Mathlib definitions; no action.

## Not checked

- No rebuild from scratch and no `leanchecker` replay (left to the director). I relied on the existing build products and elaborated scratch files against them.
- Proofs in the 9 library modules and the four providers were not read line by line; I read every statement and definition, the four providers in full, `SharpBlocks`,
  `SharpTransference`, `BlockMultiplier` and `FourierSymbol` in full, and rely on the kernel for the rest.
- ABI hashes were checked through the guard only.
- Whether the `DEPGRAPH*.md`, `docs/HANDOFF-PHASE5-2026-12-12.md` and the blueprint are accurate (out of scope).
- That the author gave the approval is the record's word; I verified only that the text approved is the text frozen.
- The operator-norm form of T1 (least admissible `A`) was not derived in Lean; the Phase 3 derivation for T2 applies word for word.
- The `d = 0` and `A = 0` remarks in section 4 are hand arguments, not Lean checks. That `ΔH_𝐧` is the orthogonal projection of `L^2` (orthonormality of the `h_{𝐧-𝟏,𝐤}`) is not
  formalized, as R27 says.
- The old frozen files `DyadicLeft`, `DyadicInterval`, `MaximalFunction`, `TransitionKernel` have no earlier audit hash to compare with (section 1).
- Docstring and pin claims in Phase 1-3 modules, and the library changes made after the Phase 3 seal audit, were not re-read.

## Scratch files (all under `$W`)

`textcmp.py` (text comparison), `Stmt1.lean`, `Stmt2.lean`, `Own_*.lean` (restatements and structural equality), `hashes.py` (anchor hashes and closures), `Names.lean` (constants of
the nine statements), `Ax.lean` (axioms and constants), `NonVac.lean` (non-vacuity), `scan.sh`/`scan.out`, `guards1.txt`, `hash_start.txt`/`hash_end.txt`.

## Orchestrator's note (2026-12-12, after the audit)

F1-F4 applied (comments only, in four library modules; `docs/ARCHITECTURE.md` for F2). Two pins differ
slightly from the proposal above: the resolution of the identity is tex:707-708, and the symbol of `𝒰_𝐧`
(`OrthantProjection.lean`) is tex:682-686. F5 applied: `docs/SOURCE.md` now says 699-704 and 204-206. F6: the hash
of the approved Lean block is recorded in `docs/HANDOFF-PHASE5-2026-12-12.md`. F7: no action. The from-scratch
rebuild and the `leanchecker` replay, not covered by this audit, were run by the orchestrator; results in the
same handoff.
