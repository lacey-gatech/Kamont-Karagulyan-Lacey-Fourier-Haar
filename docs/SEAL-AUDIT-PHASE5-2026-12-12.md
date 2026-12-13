PASS WITH FINDINGS

# Seal audit, Phase 5 (2026-12-12): Theorem T3, Lemmas `haarshift`, `down`, `up`, the two resolutions of the identity on `𝕋^d`, the Haar block expansion, and twelve definitions

Auditor id: `auditor-seal-phase5-2026-12-12`. Independent, refute-first. I wrote none of the object and edited no repository file but this one.
No finding is blocking: no statement, proof, frozen byte or manifest hash has to change. The findings are one failing guard (a label in two
docstrings), stale records, docstring pins, and one inexact waiver reason. I found no gap between the frozen statements and the approved text, no
hidden hypothesis, no circularity, and no defect in the statements as statements of the paper under R29-R35.

`LK` = `<scratch>/bin/lk`; `W` = `<scratch>/workers/SEAL5`.
Commands were run from the repository root, scratch Lean files with `$LK env lean`. No `lake build`, no git, no network. The object is the working tree.
195 files were hashed at 18:07 and at 18:23 (`$W/hash_start.txt`, `$W/hash_end.txt`): no difference. sha256 of the files this report is about:

```text
57d255e72d2de420d62a3093f39b951b3fcc9061f7394e8cd33223721b66d083  docs/PROPOSAL-PHASE5-2026-12-12.md
25afbaed3822645838bd1602b1aeb0d3f572e6b447624ae996f18908a2d6fdea  docs/AUDIT-PHASE5-2026-12-12.md
591fc25e537306dac558625d9f18b94ff9efc272b1a3db494344c54e00680741  docs/BLUEPRINT-PHASE5-2026-12-12.md
b39c94f55a3cbbf34d3d1a5160ac4f13d22f5d2971f9777fb9889574da8734bb  docs/HANDOFF-PHASE5-2026-12-12.md
d5e8b7fb5191f956250bf0f683980014ab9af1853ca4228bd4379b4609f91f2d  docs/SOURCE-FINDINGS.md
be431dd17c5ee5944d5a1738b80a36f49149cf1687ba9cd3bce0393c100a6c6f  docs/frozen-anchors.json
77c8069174ffb86cd916228dc2aeec073b8c342c1d85cf924be52f0987964065  docs/seal-unconsumed.json
9099ef21be1592af7c520caf06c9c1972b10a69b8b46754eab64dbc0fb961d99  docs/frozen-structures.json
abecec09df0c5cfb7815e428bcd407477e1ebe9ad149ec60c0f75d76deb81771  AGENTS.md
4d88c162727ab13086f2fa6487349f746d9287c31f14fa51d38b292ee852643c  docs/ARCHITECTURE.md
a0fe6e99d9bef5a4e8186867aa5f6c677f451fb9bc9f8b8f130e10be9b8434e3  docs/SOURCE.md
b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2  Fourier_Haar_Multiplers.tex
e2ad8d76903e9fbdb588811c3c3874bf60edd56abadec90964599c198f1539a2  FourierHaarMultipliers.lean
1a96b013fb9b72a0f8cdb76f99c80de512244b1e4980478755f28f9da566b193  FourierHaarMultipliers/Frozen/TorusMeasure.lean
e45332e11c1ad05a3a9109cc58356b0ce5f307d3b6120768147846c6a9f1f516  FourierHaarMultipliers/Frozen/TorusLp.lean
19b5a1c8c33590ee616f428a0e65fcd554387633ac4a6f93650023a5bdc00a74  FourierHaarMultipliers/Frozen/FrequencyBlock.lean
1a1856b02e40d1e7997d8dd2ad9c8c8d80f3c8d0e4c7941693fecd9a093ae5eb  FourierHaarMultipliers/Frozen/TorusBlock.lean
6779999fd1277b1ad274ddad31229b6e537ec6de17365c16255b9e3c61cfa2ca  FourierHaarMultipliers/Frozen/TorusHaarAverage.lean
092a2c38427b41f8a0e603edb9a06b81a1c845b3af53c9a65523bdc089725c97  FourierHaarMultipliers/Frozen/TorusHaarDifference.lean
7c18a5af397f898bdcb367812c865a27e44346018d780fb925035680a8e9b9c5  FourierHaarMultipliers/Frozen/TorusTensorHaarDifference.lean
1dc86f91e7287c27bb5ac5e44108e86ee3801b077f4caaea898d8a1461753f40  FourierHaarMultipliers/Frozen/TorusHaarBlock.lean
9a936bc228ab8a61c002d6917da2b3c568c1d4455459367f35291371cbb24d36  FourierHaarMultipliers/Frozen/TorusHaarFunction.lean
2e2d77357ae0bcb153e59ef311033a0c8d00240195107ce6b1ac105df3f7827f  FourierHaarMultipliers/Frozen/TorusMaximalSum.lean
18d4a975ae42df3c633ffb7e7a00b9e8f88bb264341cd5398d7c575e6d802e68  FourierHaarMultipliers/Frozen/TorusWeakLpNorm.lean
4ed059d2dc64ed06ef82e524a341ddde50f5e530b9ad5bf46e736f4bd78dd4b9  FourierHaarMultipliers/Frozen/ShiftArray.lean
fd92067cb371fbf5a6d6746d63c21f64d6a015c383e025afb81a3c6055189637  FourierHaarMultipliers/Frozen/TorusBlockResolution.lean
5a89f9eadf1ebc59cd4ce461ba090ce0b03a3e34bddf9f8f61a81e51076907c0  FourierHaarMultipliers/Frozen/TorusHaarBlockResolution.lean
d0ce6c5a2930cd1aa491e027f42b5cf0560acba5679b8ff8947f0eae3578f2ad  FourierHaarMultipliers/Frozen/TorusHaarBlockExpansion.lean
8e8a99a3eadd8091b6249b5defb149a0190071aeb2fcc6ad3b3c8ebdba651da2  FourierHaarMultipliers/Frozen/TorusMaximalEquivalence.lean
3283d2f6d0723a31b6fa5c4428412b6338b6a0c4fd6d338915c1bdd148bfd4fc  FourierHaarMultipliers/Frozen/TorusHaarShift.lean
176006dbaeeee60685bda02a733a114180ecf910ab3d0ba18e5857b0f12693dd  FourierHaarMultipliers/Frozen/TorusShiftDown.lean
4030383076dc0c3c1f726cfe4223bb561213fda1601f5756a9b5d1bfc8609f56  FourierHaarMultipliers/Frozen/TorusShiftUp.lean
0552af7e4c7f3e4b6cab749d2a6da0514ca2a671ddd423c27feb089b688f0992  FourierHaarMultipliers/Internal/TorusBlockResolution.lean
29abb3933bf872e5d4a98b1005abfa18537c4416c384f5d777d15bc40b15324e  FourierHaarMultipliers/Internal/TorusHaarBlockResolution.lean
89cd0e627130b6bc35189644ca919a6f8a53cd819fbe227350ab6ab0ae6d4dbb  FourierHaarMultipliers/Internal/TorusHaarBlockExpansion.lean
3e1e7b3efc4f223a469c2d61be646492de4ba932255511aaebdae3e8343005b2  FourierHaarMultipliers/Internal/TorusMaximalEquivalence.lean
1afc7498e254919b6c553c78bad9b633f8aaa85b093afd2d2cdd7f39adc7f2c8  FourierHaarMultipliers/Internal/TorusHaarShift.lean
8a9f03cf7408b4409a966ee9d061657543d7bda95c9a693dd7413c45c6ab70e0  FourierHaarMultipliers/Internal/TorusShiftDown.lean
8ee77bb0e5149b058e83d222f7f1394219ac58752c285d69e88fc6c70eafa6f8  FourierHaarMultipliers/Internal/TorusShiftUp.lean
c19b52525b24bc337e14784f1891a025f6ad2ce813fc118e5fc86e8a552d0494  FourierHaarMultipliers/WeakNorm.lean
a77e6ed6e2d14c271843cd26427f6f247a432457ba88631b57199399b6d98372  FourierHaarMultipliers/TorusCube.lean
a2d616087dd3044c858fad14be31974a830c36daf6f2657aa29ce663c4dac766  FourierHaarMultipliers/DyadicIndex.lean
95d429a09671ed6efd6af72977de648a1aa0514fd52f54b8bfbf539929fcce65  FourierHaarMultipliers/SchwartzTiles.lean
f0826fa7fb63cf82ce917191e89dc00caaea2abedac73730745874a6cb2bec94  FourierHaarMultipliers/AveragingOperator.lean
182a273457086581af82787adb29056c63c49f7cac89276830d9ee9c5a9c3dc5  FourierHaarMultipliers/StepSymbols.lean
e59e5fd25ca0e08edcef62c152b13e651295c0be7f31ae85305d4611fad21d79  FourierHaarMultipliers/BandDecomposition.lean
b2f0edf052cac53a0643eac7c5b3f47150d002cbfbe61f3d52ec8819d05f94f3  FourierHaarMultipliers/TorusFourier.lean
9dc1540be31089c213169fbe562741935c0c3d62d1c81a874eebdb24d006ce64  FourierHaarMultipliers/TorusHaarKernel.lean
433eabe0a45e6e8deb071bfa2cf12863da698c71d835996427d626b62ff10d04  FourierHaarMultipliers/TorusHaar.lean
f76daa3aa955798da0954bd27978cae73c853f73c6ca898a8ad3ce53138587ac  FourierHaarMultipliers/TorusHaarFunction.lean
558a127515b22d6758dc58a2bea522a0f21fd29dd1695a15b0d0e1ccd9172db5  FourierHaarMultipliers/TransferenceToTorus.lean
58bd2e37d02e76409f826e3e5723273037ad5f647632e2c7b190328b5e8b0137  FourierHaarMultipliers/TransferenceToLine.lean
33336e91d57d78673e70026b9181c51cf1cb167b24019a79a8764f7602cc50fe  FourierHaarMultipliers/TorusSeries.lean
231a456a7265f0aadc8cb803cb961e8f1ebe330fa98ddc6d74cbaf694136534e  FourierHaarMultipliers/TorusMaximal.lean
46e01526873205305e4728a6d7390e4ffcadd68bebba1db5045afdb6ec6d8b54  FourierHaarMultipliers/TorusShifts.lean
62820d912fdbe3bd7a052a584778e122a30a6c2064081012a9a94f69f731bebd  FourierHaarMultipliers/TorusShiftsHaar.lean
```

## 1. Bytes: PASS

- **Approved text.** The proposal now hashes to `57d255e7...`. Putting back the DRAFT line as its status passage says gives
  `f88523551edc601d0a8e3336845bbdd423354d75d9d70e552c638a783f28ae78`, and the result is byte-identical to the proposal in the backup folder
  (`scratchpad/backup-p5`). So only the status passage has changed since approval. (The end of the passage is described ambiguously, F7.)
- **The Lean block** is the only one in the proposal, has 19 declarations, and hashes to
  `25f6ec3d558311b47e29cf45a0f340ce8ef66e20b3efd717709d5633241c6808`, the value recorded in AUDIT-PHASE5 and in my brief.
- **Frozen files** (`$W/textcmp.py`). Each of the 19 declarations, docstring included, occurs exactly once and byte for byte in its file; each file has
  one declaration; each theorem body is `by exact FourierHaarMultipliers.Internal.<same name>` and nothing else.
- **Manifest, recomputed with my own scripts, not the guards** (`$W/hashes.py`, `$W/abi_probe.lean`): for all 58 anchors `full_file_sha256`,
  `prefix_sha256`, `suffix_sha256`, the closure hashes and `abi_sha256` are right (0 bad). Each `definition_closure` is exactly the set of
  `Frozen/` modules in the transitive imports of the file: nothing missing, nothing extra. State `SEALED` for every theorem anchor; the source revision is
  the sha256 of the tex. No file in `Frozen/` is missing from the manifest. The ABI hash was recomputed from `#check @<export>` with
  `pp.fullNames`, as in `scripts/frozen_abi.py` but without its `lake build`.
- **The 39 older anchors** equal those of the backup manifest, in order, and their files are identical to the backup; the other manifest keys are unchanged.
- **The library files** differ from the backup only in imports and in the removal of `shiftArray` and `torusHaarFunction`, which moved to `Frozen/`;
  `TorusDefs.lean` is gone. The root imports every module except the `Internal/` ones, which it reaches through `Frozen/`, as in Phases 1-4.
- **Compiled files match the sources.** My Lean checks read `.olean` files, and I could not build. So I compared Lake's recorded input hash with the hash of the
  present source, and the hash of the present `.olean` with the recorded one, for the root and all 140 modules (`$W/TraceChk.lean`): 141 equal, 0
  different. The build logs in the traces hold no warning except the two known ones in `FarFieldBounds.lean`.

## 2. Elaborated meaning and faithfulness: PASS

**Lean.** `$W/Stmt1.lean` restates the whole approved block in the namespace `FourierHaarMultipliers.Approved` with all of the project imported, theorem bodies
`by exact @_root_.FourierHaarMultipliers.<name>`; it compiles. `$W/Stmt2.lean` compares with the frozen constants. Types: `Expr ==` for the 12
definitions and the block expansion. Values: `==` for 7 definitions. All remaining differences are 25 pairs of generated names `_proof_n` and of instance paths
on `ℂ` (as in Phases 3 and 4); all 19, values included, are equal up to `instances` transparency, with equal binder infos and universe levels. The
project constants in the 19 statements are all frozen, and `tsum`, `HasSum`, `Summable` are the unconditional ones.

**Against the paper**, read at the numbered tex:

| Frozen declaration | Source | What I checked |
|---|---|---|
| `torusMeasure`, `TorusLp` | tex:721, 728, 738; R29 | product of the Haar probability measures of `ℝ/ℤ`; total mass 1 (Lean) |
| `frequencyBlock` | tex:721-726 | `j ∈ Δ_{n+1} ↔ 2^n ≤ abs j < 2^{n+1}` (Lean), `Δ_0,...,Δ_3` by `decide` |
| `torusBlock` | tex:726-728; R30 | finite sum `∑_{𝐣∈Δ_𝐧} f^(𝐣) e^{2πi𝐣·𝐱}`, so total on `L^p`, `p ≥ 1` |
| `torusHaarAverage`, `torusHaarDifference`, `torusTensorHaarDifference`, `torusHaarBlock` | tex:285-289, 728-731; R31 | `ΔH_0 = ∫`, `ΔH_n = H_n - H_{n-1}`, composition in separate variables; the junk value `0` is excluded by the first clause of `torusHaarBlock_resolution` |
| `torusHaarFunction` | tex:182-200, 728-731; R31 | `1` if `n_j = 0`, `2^{(n_j-1)/2} h(2^{n_j-1}x_j - k_j)` if `n_j ≥ 1` |
| `torusMaximalSum`, `torusWeakLpNorm` | tex:224-226, 228-231, 734-741 | `sup_k` of the enorm of the unconditional `L^p` sum; `sup_t t μ{F > t}^{1/p}` |
| `shiftArray` | tex:805-807 | `λ_k(𝐧+𝐡)`, `0` off `ℕ^d`; both directions checked in Lean for `d = 1` |
| `torusBlock_resolution`, `torusHaarBlock_resolution` | tex:726-732; R32 | `S_𝐦S_𝐧 = δS_𝐧`, symmetry for `∫ f ḡ` on all of `L^p`, `∑ S_𝐧 f = f`; `p = 2` is the paper's sentence |
| `torusHaarBlock_ae_eq_sum_torusHaarFunction` | tex:728-731; R31 | index set `0 ≤ k_j < 2^{n_j-1}`, and `k_j = 0` for `n_j = 0` (natural subtraction gives `2^0`) |
| `torusMaximalSum_torusBlock_equiv_haar` (T3) | tex:734-741; R25, R33 | `∃ C` after `d, p` and before `Λ, A, f`; same `Λ` on both sides; `abs λ ≤ 1` is the paper's hypothesis; summability is a conclusion |
| `torusMaximalSum_haar_shiftArray_le` | tex:827-833; R34 | every `h ∈ ℤ`, `C` before `h, Λ`; the hypothesis `abs λ ≤ 1` is the correction of SOURCE-FINDINGS 9 |
| `torusMaximalSum_shiftArray_le_add_two` | tex:881-884; R34 | `h ≥ 0`, constant `2` as printed |
| `torusMaximalSum_shiftArray_neg_le` | tex:900-906; R34, R35 | every array, one `C` for all `h`; stronger than printed |

**Consequences proved in Lean** (`$W/NonVac.lean`, no `sorry`, three standard axioms):
- `T3_opNorm`: with `‖·‖` the least constant (`sInf`), T3 gives `‖𝒯*_Λ‖ ≤ C‖ℋ*_Λ‖` and `‖ℋ*_Λ‖ ≤ C‖𝒯*_Λ‖`, strong and weak, `C = C(d,p)`. This is T3 as printed.
- `up_printed`: Lemma `up` with the printed factor `C^h`, `h ≥ 1`, follows from the frozen one.
- For `Λ ≡ 1` both maximal functions are `abs f` (a direct consequence of the two frozen resolutions), so the hypotheses of T3 hold with `A = 1`; and for every
  `d` and `1 < p < ∞` some `𝒯_𝐧` and some `ΔH_𝐧` is not `0`. The theorem is not vacuous.

## 3. Proofs: PASS

**Escape hatches.** Over all project modules under the root (`$W/Names.lean`, 2236 constants in 139 modules; `Basic` has none): the only axioms are `propext`, `Classical.choice`, `Quot.sound`; no
`axiom`, `sorryAx`, unsafe, partial, opaque, `implemented_by` or `extern` constant. In the text of the new modules: no `sorry`, `native_decide`, `set_option`, macro, notation,
`attribute` or `local` instance; the tactic `decide` does not occur (`StepSymbols.lean:61` uses the function). The two instances (`BandDecomposition.lean:296`, `TransferenceToLine.lean:105`)
are private, `Prop`-valued (`IsFiniteMeasure` of Lebesgue measure on the cube) and cannot change a statement. `_root_.sum_apply` and `_root_.smul_apply`
(`TorusSeries`, `TorusMaximal`) are Mathlib lemmas (Lean); no project name shadows a Mathlib name. `@[no_expose]` on `torusMultiplier` only hides its body.

**Read line by line:** the 7 providers, `TorusMaximal`, `TorusSeries`, `TorusShiftsHaar`, and also `TorusHaarFunction`. The other 13 modules: every definition, statement
and hypothesis; of their proofs only parts of `BandDecomposition`.

**No circularity** (`$W/Deps.lean`, transitive closure over types and proof terms of project constants, so a fact about the terms and not about the imports):

| Theorem | Project constants | Rests on |
|---|---|---|
| T1 `maximalSum_blockMultiplier_equiv_haar` | 1235 | no constant of any Phase 5 module |
| T3 | 1783 | the frozen T1 (used directly in `torusMaximalSum_equiv`), the frozen `exists_unique_blockMultiplier`, `exists_torus_le_line`, `exists_line_le_torus`, `torusHaar_le_iff`; nothing from `TorusShifts`, `TorusShiftsHaar`, `TorusHaarFunction`, and no other frozen Phase 5 theorem |
| `haarshift` | 882 | `torusHaar_le_iff`; neither T1 nor T3 |
| `down` | 1523 | `TorusShifts`, `TorusSeries`; not T3 |
| `up` | 1873 | `torusMaximalSum_equiv` (T3) and `torusHaar_shift` (`haarshift`) |

The library below `up` uses T3 and `haarshift` under their library names; the frozen Phase 5 theorems are roots. No module of Phases 1-4 imports a Phase 5 module.
`TorusSeries` (and so the resolution for `𝒯_𝐧`, and `down`) uses T1 in its symbol form `maximalSum_sharpBlock_equiv` through `exists_hasSymbol_of_blocks`; that is not circular either.

**Where the hypotheses of the intermediate theorems go.** The seven frozen theorems are closed terms with no hypothesis but `1 < p < ∞` and those in the table above,
and the providers add none. Inside the proof of T3:
- `∀ n, IsBlockMultiplier n (T n)` in T1, and `HasSymbol (T n) (blockSymbol n)`: `T` comes from `exists_sharpBlockFamily`, that is, the frozen existence theorem.
- `NormPair`, `NormPairL` (structures with monotonicity, quasi-triangle, density, limit and transference clauses): proved for the strong and the weak norm,
  `normPair_strong`, `normPair_weak`, `normPairL_strong`, `normPairL_weak`. The transference clauses are the theorems `exists_torus_le_line` and `exists_line_le_torus`.
- The sign projections `P σ`: `exists_signProjection`, from the orthant projection of Phase 4. The line operators `W k`, `R k`: `exists_hasSymbol_stepSymbol`
  (finite support) and `exists_lineOp`.
- Finite support in `exists_line_le_torus_cell`: by truncation to boxes `E N`, uniformly in `N` by `exists_summable_torusBlock`, then `N → ∞` by the clause `tendL`.
- Shifting the line array by `±𝟏`: `isDilationCovariant_sharpBlock` and the Phase 3 dilation lemmas. Haar side: `torusHaar_le_iff`, an equivalence with no constant.
- `lintegral_bandSplit_le_fixed` (`BandDecomposition`) takes an operator with symbol `1_{[0,1)^d}`, a Schwartz function and bounds: all supplied in `exists_lintegral_bandSplit_le`
  by `exists_unitCubeProjection`, `exists_schwartz_reproducing`, `exists_tsum_enorm_schwartz_le`.
- The normalization `abs λ ≤ 1` in `up`: removed in `torusBlock_shift_up_of_all` by `enorm_array_le` (testing on characters gives `abs λ_k(n) ≤ A`) and scaling; `A = ⊤` apart.

**No external input:** true. The project contains no draft anchor, no axiom and no theorem whose hypothesis stands for a cited result. What the paper cites in Section 5
(periodic Littlewood-Paley, boundedness of the Riesz projections, Fefferman-Stein on `𝕋^d`) is not used; the proof takes another route, as R33-R35 and the proposal say.

## 4. Replay: PASS

`$LK env leanchecker FourierHaarMultipliers.<Module>`, one by one (`$W/replay.py`, `$W/replay.out`): 43 of 43 with exit code 0 and no output: the 19 frozen modules, the 7
providers, the 17 library modules. Times were 4-17 s each, so short that I tested the tool:
- Its source reads all parts of the module (`.olean`, `.olean.server`, `.olean.private`) and replays the constants of the last one, where the proofs are. `TorusHaar` has
  67 constants there, 62 of them theorems with their proofs, `TorusMaximal` 28 and 21, `TorusShiftsHaar` 33 and 31 (`$W/Parts.lean`).
- Negative control (`$W/neg/NegBad.lean`): a scratch `module` file with a theorem `negBad : False` added without the kernel check is refused, "(kernel) declaration type
  mismatch", exit code 1; the same file without it passes. A module name that does not exist gives exit code 1.

## 5. Guards, waivers, records

| Guard | Result |
|---|---|
| `check_frozen_anchors.py` | OK |
| `docstring_xref.py` | **exit code 1**: `S5shift` resolves to nothing (F1) |
| `frozen_abi.py` | not run (it builds); recomputed in section 1, 58 of 58 |
| `frozen_seal_integrity.py` | not run (it builds); its three checks repeated: every anchor is root-reachable, no draft anchor exists, and the unconsumed sealed theorems are exactly the 12 waived ones |
| `frozen_structures.py` | not run (it builds); `frozen-structures.json` and the two structure files are unchanged, and no new structure is frozen |

- **Removed waivers.** Both are consumed under their frozen names: `exists_unique_blockMultiplier` by `exists_sharpBlockFamily` (`TorusSeries.lean`),
  `maximalSum_blockMultiplier_equiv_haar` by `torusMaximalSum_equiv` (`TorusMaximal.lean`).
- **The seven new reasons** are true, one of them inexactly worded (F6). That the paper's proof of T3 uses the three shift lemmas: tex:985 (`down`, `up`) and 990 (`haarshift`).
- **SOURCE-FINDINGS rows 9-12** are correct against the tex. Row 9: `‖𝒯*_{Λ_1}‖ = 1.3785` is right by hand (`(1 + 2√2/π)^{1/2}`), and a numerical ascent of my own (`$W/num.py`) reaches
  only `1.3597` for `‖𝒯*_Λ‖`, consistent with the bound `1.3713` and below `1.3785`; that bound is not a proof, as the row says.
- **Stale words.** `TorusDefs`, "stub", "worker", "draft", `phase5-prepared` occur in no Phase 5 Lean file. In the records: F2.

## Findings

None is blocking. F1-F4 should be fixed before the phase is closed, F5-F10 are notes. The edits of F1, F3, F4, F5 are to docstrings of library modules; they touch no frozen file and no
manifest hash, but need a rebuild.

**F1 (should fix: a guard fails). `S5shift` in two module docstrings.** `scripts/docstring_xref.py` returns 1, because `S5shift`, a label of the tex, stands in
backticks and is no Lean name. The section number is wrong too: tex:743 starts 5.1 "Modifications to the proof", tex:804 starts 5.2.
- `TorusShifts.lean:27` and `TorusShiftsHaar.lean:20`: "Source: tex:805-906 (Section 5.1, `S5shift`)." -> "Source: tex:804-906 (Section 5.2)."

**F2 (should fix: stale records).** These were presumably waiting for this audit. Replacement texts:
- `AGENTS.md:14-16`: "Phases 1-4 (Sections 2-4 of the paper: Lemma 2.3, (pointd), Proposition P1, Theorem T2, Corollary C-smooth, Theorem T1) were sealed on 2026-12-12." ->
  "Phases 1-5 (Sections 2-5 of the paper: Lemma 2.3, (pointd), Proposition P1, Theorem T2, Corollary C-smooth, Theorem T1, Theorem T3 and Lemmas `haarshift`, `down`, `up`) were
  sealed on 2026-12-12." If a new handoff is written, change the link below it as well.
- `AGENTS.md:124`: "12 theorem anchors and 27 definition anchors" -> "19 theorem anchors and 39 definition anchors". Before that paragraph insert:

```text
Phase 5, sealed 2026-12-12, audited in docs/SEAL-AUDIT-PHASE5-2026-12-12.md, with
providers as in Phase 3. The proof of T3 is not the one of the paper: it goes from T1
by transference between `𝕋^d` and `ℝ^d`.

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `torusBlock_resolution` (the `𝒯_𝐧` on `𝕋^d`) | tex:726-732 | `TorusBlockResolution.lean` |
| `torusHaarBlock_resolution` (the `ΔH_𝐧` on `𝕋^d`) | tex:728-732 | `TorusHaarBlockResolution.lean` |
| `torusHaarBlock_ae_eq_sum_torusHaarFunction` | tex:728-731 | `TorusHaarBlockExpansion.lean` |
| `torusMaximalSum_torusBlock_equiv_haar` (Theorem T3) | tex:734-741 | `TorusMaximalEquivalence.lean` |
| `torusMaximalSum_haar_shiftArray_le` (Lemma `haarshift`) | tex:827-833 | `TorusHaarShift.lean` |
| `torusMaximalSum_shiftArray_le_add_two` (Lemma `down`) | tex:881-884 | `TorusShiftDown.lean` |
| `torusMaximalSum_shiftArray_neg_le` (Lemma `up`) | tex:900-906 | `TorusShiftUp.lean` |
```

- `docs/HANDOFF-PHASE5-2026-12-12.md` (or its successor): title -> "Phases 1-5 sealed"; heading "## Phase 5 (...): proved, not frozen" -> "## Phase 5 (...): sealed"; "**Waiting for the author's
  approval; nothing of Phase 5 is frozen or sealed.**" -> "Approved by the author and sealed on 2026-12-12 (sha256 of the Lean block `25f6ec3d558311b47e29cf45a0f340ce8ef66e20b3efd717709d5633241c6808`);
  seal audit: SEAL-AUDIT-PHASE5-2026-12-12.md."; delete "The modules, what remains for the freeze, and the prepared proofs are in phase5-prepared/README.md." (the folder is gone); "After approval: freeze and seal,
  seal audit, extension of DEPGRAPH.md ..." -> "Remaining: extension of DEPGRAPH.md ..."; last block: "SEALED: 12 theorems, 27 definitions" -> "SEALED: 19 theorems, 39 definitions".
- `docs/ARCHITECTURE.md`, paragraph "Phase 5", which still plans the paper's route with two external drafts -> "Phase 5 — periodic case (S5). Sealed 2026-12-12: T3 (tex:734-741), both families of projections on `𝕋^d` as
  complete orthogonal families (tex:726-732), `ΔH_𝐧` as the projection onto the Haar block (tex:728-731), Lemmas `haarshift`, `down`, `up` (tex:827-833, 881-884, 900-906), with twelve definitions (statements and
  rulings R29-R35: PROPOSAL-PHASE5-2026-12-12.md). No external input. The proof is not the paper's: T3 follows from T1 by transference between `𝕋^d` and `ℝ^d`; the de la Vallée Poussin family, the periodic
  Littlewood–Paley inequality, the Riesz projections and the bootstrap are not used. Plan: BLUEPRINT-PHASE5-2026-12-12.md." And below it "Phases 0–4 are unconditional" -> "Phases 0–5 are unconditional".
- `docs/SOURCE.md:123`, row "| S5 periodic | `FourierHaarMultipliers/Periodic*.lean` |" (no such file exists) -> four rows:

```text
| S5 `𝕋^d`, blocks, `𝒯_𝐧`, `ΔH_𝐧` (tex:721-732) | `TorusCube.lean`, `DyadicIndex.lean`, `TorusFourier.lean`, `TorusHaarKernel.lean`, `TorusHaar.lean`, `TorusHaarFunction.lean`, `TorusSeries.lean`, `Frozen/Torus*Resolution.lean`, `Frozen/TorusHaarBlockExpansion.lean` + providers |
| S5 transference between `𝕋^d` and `ℝ^d` (replaces tex:743-1006) | `WeakNorm.lean`, `SchwartzTiles.lean`, `AveragingOperator.lean`, `StepSymbols.lean`, `BandDecomposition.lean`, `TransferenceToTorus.lean`, `TransferenceToLine.lean` |
| Theorem T3 (tex:734-741) | `TorusMaximal.lean`, `Frozen/TorusMaximalEquivalence.lean` + `Internal/TorusMaximalEquivalence.lean` |
| Lemmas `haarshift`, `down`, `up` (tex:827-906) | `TorusShifts.lean`, `TorusShiftsHaar.lean`, `Frozen/TorusHaarShift.lean`, `Frozen/TorusShiftDown.lean`, `Frozen/TorusShiftUp.lean` + providers |
```

- `docs/SOURCE.md`, external inputs: "- Periodic block Littlewood–Paley (tex:798-800; cites Zygmund)." -> add "Not needed: T3 is deduced from T1 by transference, 2026-12-12." "- Riesz projections bounded on L^p(𝕋) (tex:908-909) —
  only for S5." -> add "Not needed, 2026-12-12."

**F3 (should fix: docstrings that point to a proof or a theorem that is not the one used).**
- `TorusMaximal.lean:20-23`: "Source: tex:734-741, proof tex:743-1006 (blueprint Sections 1, 3, 5, 6)." -> "Source: tex:734-741. The proof is not the one of the source (tex:743-1006); see blueprint Sections 1, 3, 5, 6."
  "Theorem T1 on `ℝ^d` (`maximalSum_sharpBlock_equiv`)" -> "Theorem T1 on `ℝ^d` (`maximalSum_blockMultiplier_equiv_haar`)". The proof uses the frozen theorem, line 340.
- `TorusMaximal.lean:316`: "(tex:734-741, proof tex:743-1006; blueprint Sections 1-6)" -> "(tex:734-741; proof: blueprint Sections 1-6)".
- `TorusSeries.lean:19`: "Source: tex:734-741, proof tex:743-1006 (blueprint Sections 3, 4, 6)." -> "Source: tex:726-741. Proofs: blueprint Sections 3, 4, 6."
- `TransferenceToLine.lean:22-23`: "Source: tex:743-1006 (the step from the torus to the line in the proof of Theorem T3), blueprint section 5 (c)-(e)." -> "Support for Theorem T3 (tex:734-741): the step from the torus to the line,
  blueprint section 5 (c)-(e). The source has no such step." Line 662: "(tex:743-1006, the step from the torus to the line; blueprint section 5 (c)-(e))" -> "(not in the source; blueprint section 5 (c)-(e))".
- `TransferenceToTorus.lean:15`: "Source: Section 5 (tex:743-1006), blueprint Section 4" -> "Support for Theorem T3 (tex:734-741), not in the source; blueprint Section 4". Line 256: "(tex:743-1006, Step 1; blueprint Section 4)" -> "(not in the source; blueprint Section 4)".

**F4 (should fix: wrong or imprecise pins in library docstrings).**
- `TorusShiftsHaar.lean:371`: "(tex:805-807)" -> "(tex:812-818)", where the paper tests on characters. Line 458: "(tex:805-807, 900-906)" -> "(tex:812-814, 900-906)".
- `TorusShifts.lean`, where tex:881-884 is the statement of Lemma `down` and the cited facts are in its proof: line 29 "(tex:881-884)" -> "(tex:886-892)"; line 82 -> "(tex:886)"; lines 185 and 205 "(tex:881-884, display `trigdil`)" ->
  "(tex:889-891, display `trigdil`)"; line 223 -> "(tex:892)"; line 537 "(tex:835-851, 881-884)" -> "(tex:835-851, 885-894)".
- `TorusHaar.lean:461`: "(tex:732-733)" -> "(tex:731-732)".
- `TorusFourier.lean:173`: "(tex:726-728)" -> "(tex:726-732)". `TorusSeries.lean:384`: "(tex:726-728, 734-741; blueprint" -> "(tex:726-732, 734-741; blueprint". Orthogonality and completeness are stated at 731-732.

**F5 (note: two docstrings).**
- `DyadicIndex.lean:23-24` leaves out `j ≤ -2`: "`0` for `j = 0` and `j = -1`." -> "`0` for `j = 0` and `j = -1`, and `2^{n-1} ≤ -j-1 < 2^n` for `j ≤ -2`."
- `TorusHaarFunction.lean:21-22`: "`ΔH_𝐧` is the orthogonal projection onto the span of these functions with `0 ≤ k_j < 2^{n_j-1}` (`torusHaarBlock_eq_sum_torusHaarFunction`), and hence it is self-adjoint" -> "`ΔH_𝐧 f` is the sum
  `∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤}` over `0 ≤ k_j < 2^{n_j-1}` (`torusHaarBlock_eq_sum_torusHaarFunction`), and hence it is self-adjoint". The orthonormality of the `h_{𝐧,𝐤}` is not formalized (R31 says so).

**F6 (note: one waiver reason).** `docs/seal-unconsumed.json`, `torusHaarBlock_resolution`: "The proof of T3 uses the library theorems of TorusHaar.lean from which it is assembled." T3 uses one of them, and the self-adjointness is proved in another file.
-> "The proof of T3 uses only its summability part, the library theorem hasSum_torusHaarBlock of TorusHaar.lean; the self-adjointness part is integral_torusHaarBlock_mul_conj_of_lp of TorusHaarFunction.lean."

**F7 (note: status passage of the proposal).** "(one line, up to the word "independent")": the phrase occurs twice in the file, the first time inside this passage itself, and cutting there gives the wrong hash `5da29764...`.
-> "(one line; it replaces everything from "**Status: APPROVED" to the last occurrence of "Audited by an independent")".

**F8 (note: two more remarks for SOURCE-FINDINGS.md; neither affects a result).**
- New, tex:836-837: "A dyadic interval of generation `m` pulls back under `σ_h` to the dyadic intervals of generation `m-h`." The preimage of an interval of length `2^{-m}` under `x ↦ 2^h x` is a union of `2^h` intervals of length
  `2^{-m-h}`, generation `m+h`. What is meant is that the map carries an interval of generation `m > h` onto one of generation `m-h`. The identities (haardil) are right. By hand.
- AUDIT-PHASE5 F7, third item, has not been carried over: for `h ≥ 0` Lemma `haarshift` holds without the additive constant and for every array. I checked `h = 1` by hand: with `F(x) = f(2x)` on `[0,1/2)` and `F(x) = -f(2x-1)` on `[1/2,1)`,
  `ℋ*_Λ F(x) = (ℋ*_{Λ_1} f)(2x)` and `‖F‖_p = ‖f‖_p`; the general case follows by iteration.

**F9 (note: two manifest ranges are narrower than the pins in the frozen docstrings).** `torus_maximal_sum_v1` has 734-741, its docstring 224-226 and 734-741; `torus_haar_average_v1` has 728-730, its docstring 285-289. Both are defensible. No action
needed; if the manifest is changed for another reason, add the ranges.

**F10 (note).** (a) Build products of the deleted `TorusDefs.lean` remain in `.lake/build`. Nothing imports them. (b) Two generated constants in project modules have names outside the namespace, `MeasurableEquiv.piFinSuccAbove.eq_1` and
`ContinuousLinearMap.lpPairing.congr_simp`, as in Phase 4, F7. No action.

## Not checked

- No build. `frozen_abi.py`, `frozen_seal_integrity.py` and `frozen_structures.py` were not run as such, because they build; section 5 says what replaces them. No rebuild from scratch.
- The proofs in the other 13 library modules (section 3) were not read, except parts of `BandDecomposition`; for them I rely on the kernel (build and replay) and on the reading of the statements.
- The modules of Phases 1-4 were not replayed or reread. They are unchanged except for imports and the two definitions that moved. Mathlib is trusted.
- `leanchecker` uses the same kernel as Lean; no independent checker was run.
- That the author gave the approval is the record's word. I verified that the frozen text is the text with the approved hashes.
- The correspondence between the paper's norms and the frozen ones was proved in Lean for T3 and, for the form of the constant, for `up`; for `haarshift` and `down` it was read, not derived.
- By hand or numerically only: orthonormality of the `h_{𝐧,𝐤}`, the remarks in SOURCE-FINDINGS rows 9-11, the two remarks in F8, the case `d = 0`.
- `DEPGRAPH.md` and `DEPGRAPH_COVERAGE.md` (another agent's), and the correctness of the blueprint beyond its use as a map.

## Scratch files (all under `$W`)

`textcmp.py`, `block.lean` (bytes), `hashes.py`, `abi_probe.lean`, `abi.out` (manifest), `TraceChk.lean`, `trace_src.txt` (sources against compiled files), `Stmt1.lean`, `Stmt2.lean` (meaning), `Names.lean`, `names.out` (axioms, constants),
`Deps.lean`, `deps.out` (dependencies), `NonVac.lean`, `Sanity.lean` (consequences, small cases), `replay.py`, `replay.out`, `Parts.lean`, `neg/` (replay and its control), `num.py` (numerics), `hash_start.txt`, `hash_end.txt`.
