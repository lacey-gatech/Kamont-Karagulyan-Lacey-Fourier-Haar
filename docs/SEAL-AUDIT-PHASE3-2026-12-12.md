PASS WITH FINDINGS

# Seal audit, Phase 3 (2026-12-12): `hasSum_haarBlock`, `exists_haarBlock_sum_decay`, `maximalSum_le_haar`, `haar_le_maximalSum`, `exists_isSubordinate_tensorKernelOperator`

Auditor id: `auditor-seal-phase3-2026-12-12`. Independent, refute-first. I wrote none of the object and edited no
repository file but this one. No finding is blocking: the findings concern records, docstrings and one example I could
check only by hand. sha256 of the files read:

```text
f09de2eeef63b53bc73d80e9d00a22ef0d44c1b6771e61692c272d8f8cb3ff7d  FourierHaarMultipliers/Frozen/LpSpace.lean
af7a5893db277ea2a55f62f208ac2db5a67a1d5a0d688472bc0c49e9f35d249c  FourierHaarMultipliers/Frozen/LpFamily.lean
1c5f394ef0b5b96c5d69ce7b2ace90aa7ffb789f40f53e74198cf59283fd9b0b  FourierHaarMultipliers/Frozen/TensorHaarDifference.lean
f7e466a700b0f8e82e7160d5025a3b77f2b2f22df968a848f2300aeaf3a416e3  FourierHaarMultipliers/Frozen/HaarBlock.lean
7844d263584dbb7e9265dbc4db4b129dbbb48790732af0ca6db66ca7fbbcbe03  FourierHaarMultipliers/Frozen/TensorKernelOperator.lean
dd90ba1ae9183cea094c57475c6ea971cb445798fd07c79f445a07ad3b1c0c30  FourierHaarMultipliers/Frozen/BandOperator.lean
8d00f7e75b0e9a95b5d49a91339b30e6e4ab0ede76cf1552cac3c4437cb29fe6  FourierHaarMultipliers/Frozen/SquareFunction.lean
cb68b79c992113365b109d82e8b1eb896ef9f962c8b3ef829923472ab1fdb185  FourierHaarMultipliers/Frozen/IsSubordinate.lean
4dcab2b5bee473664fc7a318e26b62778b6f0fc04147722027e0ed1e473ee7bc  FourierHaarMultipliers/Frozen/IsDilationCovariant.lean
412040e82198d2cf82de6037276e2d64284367db7ed996db7549040ee7173dfb  FourierHaarMultipliers/Frozen/MaximalSum.lean
9066e3f8ccb646fca08108662ef644a723055b9272cc8c7e27ad564fb2a56b2f  FourierHaarMultipliers/Frozen/WeakLpNorm.lean
22e894e4ea2be16abe528e2d3b5eb41ae7c6cb2a5d15e2bbf6afd577b7487cbf  FourierHaarMultipliers/Frozen/HaarResolution.lean
3cc916ff743c78344b8537c14a6ba811f3f5296d602318c3b99e43cda967187e  FourierHaarMultipliers/Frozen/HaarBlockDecay.lean
1a5c58dab3d0d32f8ed8b5c4ed4e541fc2d01950a80559db675809e29af62797  FourierHaarMultipliers/Frozen/TransferenceForward.lean
9fdfa298f0a92a42188c467eabfd8c61516acd15d3a00139c5a0c41dee7a1bdb  FourierHaarMultipliers/Frozen/TransferenceReverse.lean
8df783d1f9728ac00883b9ea681e7112ba02e724ecb1f1ad83d7bf8bcc1fc358  FourierHaarMultipliers/Frozen/KernelSubordination.lean
3505ac0841901e70bcb99b5dcc548590f76c00b11b4445dc42f44bcd9ac4cd07  FourierHaarMultipliers/Internal/HaarResolution.lean
38f75e4aea578b4e2d9a6afbf94ecd992e33beeb99382f9206c5d27988f780c0  FourierHaarMultipliers/Internal/HaarBlockDecay.lean
533bbc5640adb3c931b99d6b651096d7105df019d94c9d9db88d4703a0f08124  FourierHaarMultipliers/Internal/TransferenceForward.lean
621b77c833342dad3e592e317cd095fc986ed9eee0ec9296bd82a373fc89fdd9  FourierHaarMultipliers/Internal/TransferenceReverse.lean
eab8c0548b9aeda6b09556c0facc737b5dfad2bef2160ebfe3f1e9fe21d33cee  FourierHaarMultipliers/Internal/KernelSubordination.lean
c57e90c36a7cb2461d1acf0f9ab9133839085ececba56e5e2f4329c1c11b3a9b  FourierHaarMultipliers/TwoPointInequality.lean
49c9afd1bb73b6acdaeaecf2c6f7510248831e6a1c2995738a7abb30edbabcfb  FourierHaarMultipliers/PositiveKernel.lean
81f730f091e43bf0f0fbefcbc0300e5debf3408ab49c1520ee252d3e82b3da6d  FourierHaarMultipliers/MaximalTheorem.lean
a2333eb4de28877085785471e4e0e4b885ee0012ba9bfaae3e5cb22eb8c87d5d  FourierHaarMultipliers/DyadicAverage.lean
f0100b9a85070230b9c0cf4406674270a8dec49703d719d81a69a24b1ccc8663  FourierHaarMultipliers/HaarSquareFunction.lean
5bb2044153678eccbaa2048e9d5ffdd7b1dcd37ef80d310ef906d06ee28e622c  FourierHaarMultipliers/HaarLittlewoodPaley.lean
7b3305ef761a135141d5635c01f3521651d3d88d149d1076359ef44b94a2c6f0  FourierHaarMultipliers/TransitionVectorBound.lean
1174d261aa87d4540bb0f7c6391c98176b4e0352efd23f0a034b5c9fefaca0fc  FourierHaarMultipliers/TensorVectorBound.lean
35bb2c0718ce453d3ffa1c3de3988b5d76d0913f564bc62b980a39c72f9fe998  FourierHaarMultipliers/TensorOperator.lean
6fee6c2eac105a63e7a2fdcb018713d698ccd2997457c9e5cc35aec92d0719cb  FourierHaarMultipliers/TensorHaarKernel.lean
7dd5bbf928f2a09464acfa0e91d8bf5a5febd81e19607a19354ed254475aa7b5  FourierHaarMultipliers/TensorLittlewoodPaley.lean
c4c8d05de58cffc9163e5f1e1a647f7dc61b03f79fde512d9a4591742724d6c6  FourierHaarMultipliers/LpSquareFunction.lean
2481eb9339e8d2b7ba8ff002978b58ab3a4fb6ea52a694f5512610e8637bae32  FourierHaarMultipliers/LpSums.lean
7b350f949e392fe45b65a90e75c0f172e9ecabc1727d6577ee18432c4e2ec20b  FourierHaarMultipliers/LpDilation.lean
f7705e6ec4084425f129c96d9da70998a245ef9e335e186792ad03b5995b1dbb  FourierHaarMultipliers/HaarBlockEstimates.lean
803c495d9adb3528b8d38084cb259ecaca7e8d65e0f605fe003cf22c172a603a  FourierHaarMultipliers/HaarPartialSums.lean
033caf4559d1810853fc9de055cb3d3d03763f47e4207e54e24a0f500f9a8c04  FourierHaarMultipliers/TransferenceSeries.lean
d92291728032ecb8834e24e21666953db4a817f4137ed50e5ec8605bb0ff70ec  FourierHaarMultipliers/KernelSquareFunction.lean
214ffb37f611ffe50ba942649e1945946b7a0b47b6ded9bfbbc224ab40a500f5  FourierHaarMultipliers/KernelFamily.lean
641e503078734416b78d7dd1891346ab19e2d12ef13bc917ef43bf25bfecaad2  FourierHaarMultipliers.lean
68fcff4891d2ba32ed53ccc168c0bcc3371dfd3d7576e5231f9c0c710487969f  docs/frozen-anchors.json
437cac2d07419ab63dd4ff5de32947e5dfd52537249b0ed0925aa21fbeafbc62  docs/frozen-structures.json
44c450dd7b3a497c7a5a0c89b5d439ca203f78e6d961bd3e62606ec0995023c8  docs/seal-unconsumed.json
83eac45a62424892a851cb8d6489cf04905403283d9a3d4b14c980d339ceea6a  docs/PROPOSAL-PHASE3-2026-12-12.md
8d99baa637eb748f8a81fe6c5f5c4e4b77ad17e12b941a5d80a343e2e1239652  docs/AUDIT-PHASE3-2026-12-12.md
5f67624cf70c41211f7fc0957bffde696f1ef573e795af4525aae57e2105800b  docs/SOURCE.md
654746766a578545e038e319d80248dd98b69c51069c485900ff4bbc94dcf7f2  docs/ARCHITECTURE.md
fa67bf2e99279cb87c4bc4eddddb76996b5b146eee7b2dd4406e813d1a7589aa  AGENTS.md
503077cc931a40b0ff2ca1388834a40639eeee77b994df919a77e43fe57187fd  scripts/frozen_seal_integrity.py
a123c15c8e1b845cc9e47cfb090cf1c946f8723d5295dd1b4992095725964433  scripts/frozen_abi.py
05ed4a3c2abee9dc2ee8e8611467995de89827be625c7addce7a61162d7675a9  scripts/frozen_structures.py
b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2  Fourier_Haar_Multiplers.tex
```

`hash_start.txt` lists 113 repository files (every `.lean` file, the source, `docs/`, `scripts/`, build files); its own
sha256 is `b819a3f8c3ea49d2924eda9775dc284cb7a455f66cde5f82954515810532ba7d`. **At the end (13:02) 112 of them
were unchanged**, all `.lean` files included; only `docs/SOURCE-FINDINGS.md`, which I used for context, was edited by
someone else meanwhile (now `ee24e512f539058188b253d3a79e8469ba01a795284b9153e65f3e3a784f184c`). Nothing is committed; the object
is the working tree.

`LK` = `<scratch>/bin/lk`;
`W` = `<scratch>/workers/SEAL3`. Commands run from the repository root. Scratch
Lean files were elaborated with `$LK env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false <file>`.

## 1. Frozen statements equal the approved text: PASS

- `python3 $W/textcmp.py`: the proposal has one Lean block with 16 declarations. Each one, docstring included, occurs
  once and byte for byte in its frozen file; none is missing or extra. The block hashes to
  `a2157d8d2d7b71fe74b5c7a945fcb74eaac20fe1f65f71e0866903bb17f715a8`, the value the statement audit recorded (its
  line 200) before the freeze, so the code did not move when the status paragraph was edited.
- `$W/Stmt1.lean`: the block elaborated again in a separate namespace. The ten plain definitions equal the frozen ones
  by `rfl`; `IsSubordinate`, a structure, is equivalent field by field; the five approved theorem types, over the
  approved definitions, are proved by the frozen theorems.
- `$W/Stmt2.lean`: the five approved types over the repository definitions are accepted with
  `:= @FourierHaarMultipliers.<name>`. Each provider type equals the frozen type as an `Expr`.
- `$W/Own_*.lean`: with each frozen file's own header and imports, the five approved types are structurally equal
  (`Expr` `==`) to the frozen ones. (With all of Mathlib imported they agree only up to instance paths on `ℂ`.)
- Hashes recomputed with my own script, not the guard: `full_file_sha256` of all 22 definition anchors, and
  `prefix_sha256` (file start to the end of the PROOF_BEGIN line) and `suffix_sha256` (PROOF_END to end of file) of all
  8 theorem anchors. All match. ABI hashes were checked through the guard only (30 of 30).

## 2. No cheating in the proofs: PASS

- `bash $W/scan.sh`, all 76 project `.lean` files: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `extern`, `opaque`, `set_option`, `macro`, `syntax`, `notation`, `instance`, `attribute`, `_root_`,
  `import all` or `#` command. The one textual hit is the known comment at `Frozen/PointwiseLemma.lean:8`.
  `open scoped Classical in` occurs twice: in `haarBlock` (approved text) and before `tensorL`. Attributes: `@[expose]`
  on three definitions, `@[no_expose]` on `tensorL`. No namespace other than the project's is opened for declarations.
- The nine dependency packages are at the manifest revisions and clean under git.
- The five providers read in full. They add no hypothesis and use only library lemmas and earlier frozen theorems.
  P1: the bound for `A` from the Haar square function and the decay estimate at `p`; the bound for `A'` by duality at
  `p'`, with the transposed kernels and `S'`. T2: `forward_core` / `reverse_core` plus the weak and strong triangle
  inequalities. C-smooth: square function bounds at `p` and `p'`, then the frozen T2.
- Statements of the 18 new library modules read. Every existence statement for a constant has `C ≠ ⊤` or a real or
  `ℝ≥0` constant, chosen before kernel, finite set, Hilbert space and functions. No hypothesis is unsatisfiable.
- `tensorL` (0 unless `1 < p < ⊤` and every kernel is of Schur class): `$W/Range.lean` lists the 32 theorems whose
  statement mentions `tensorL`, `haarL`, `kernelL` or `bandL`. All carry `1 < p` and `p < ⊤` except `reverse_core`
  (`TransferenceSeries.lean:257`), which takes what it needs as hypotheses, is true without the range, and is used only
  where the range holds; and the equation lemma of `tensorL`. The Schur condition is supplied at each use from
  `IsAdaptedKernelFamily.isSchurKernel` or `isSchurKernel_haarKernel`. None of these names occurs in a frozen
  statement, so a misuse could not weaken one.

## 3. Axioms: PASS

`$W/Ax.lean`: each of the five theorems depends on `propext`, `Classical.choice`, `Quot.sound` only. Scan of all 1129
constants of the 76 modules: no other axiom, no axiom declaration, no unsafe or partial constant, no instance.

## 4. Non-vacuity: PASS, one case by hand

`$W/NonVac.lean` (compiles without errors, no `sorry`, three standard axioms). The kernel is
`K_0(x,y) = v(x) v(y) / ∫ v²`, `K_n = 0` for `n ≠ 0`, `v` a difference of two tents; its adaptedness (`δ = 1`) and K5)
proofs are taken from the statement auditor's probe `AUD3/R.txt` and re-checked here; the rest is mine.

| Check | Result |
|---|---|
| C-smooth hypotheses, every `d`, `1 < p < ⊤`, `ν` | hold for this nonzero kernel (`nonzero_family`) |
| A nonzero subordinate family | the frozen C-smooth gives one: `U 0 g = g` for an explicit `g ≠ 0` |
| P1 on it (`p1_nontrivial`) | applies for every `d`; `A_𝐡 = ΔH_{-𝐡} ∘ U 0` |
| T2 forward with a finite `A` (`t2_at_one`) | `Λ ≡ 1`: `A = 1` is admissible, and T2 gives `‖∑ S_𝐧 f‖ ≤ C B ‖f‖` |
| T2 reverse, the three added hypotheses | hold together for the Haar family, every `d` (`$W/Haar3.lean`) |
| T2 reverse, all hypotheses, `d ≥ 1` | by hand only, below (F4) |

T2 reverse by hand: let `ψ` be Meyer's wavelet, `K_n(x,y) = 2^n ∑_k ψ(2^n x - k) ψ(2^n y - k)`, `S_𝐧 = 𝒰_𝐧`, `ν = 0`,
`δ = 1`. K1)-K4) hold because `ψ` is a Schwartz function of mean zero; the `𝒰_𝐧` are orthogonal projections summing to
`I`, covariant, and have (S2). The paper's own example is `𝒯_𝐧` (tex:670-711).

- Quantifiers. P1: `γ` after `(δ,p,p')` only; `C` after `(d,μ,ν)`; both before `K, B, S, S', 𝐡`. T2 and C-smooth: `C`
  after `(d,μ,δ,p,p',ν)` and before `K, B, S, S', Λ, A, f`. So `C` is uniform in `Λ`, as the paper stresses.
- `A = ⊤`: the conclusion is `≤ ⊤` unless `C B = 0` or `f = 0`, when the left side is 0. If only `A = ⊤` is admissible,
  T2 says nothing, like the paper's `≲ ∞`. No defect.
- `B = 0`: all `S_𝐧 = 0`, so the left side of the forward bound is 0. `d = 0`: one index, no content. `δ > 1`: K1), K2) force `K_n = 0` off the
  diagonal, as in the source (SOURCE-FINDINGS 3).
- `eLpNorm` is `⊤` on non-measurable functions in this Mathlib. `maximalSum` and `squareFunction` of `L^p` families are
  measurable (`aemeasurable_maximalSum`, `aemeasurable_squareFunction`), so no bound is about that value.

## 5. Faithfulness (tex:211-214, 493-667): PASS, given R13-R22

- **Operator norms.** `$W/NonVac.lean`, `t2_opNorm` and `t2_equiv`, derive from the sealed theorems the paper's form:
  with `‖T‖` the least admissible constant in `[0,∞]`, `‖S*_Λ‖ ≤ C B ‖ℋ*_Λ‖` and, under the added hypotheses,
  `‖ℋ*_Λ‖ ≤ C B ‖S*_Λ‖`, strong and weak. The "every `A`" form loses nothing.
- **`∑ ΔH_𝐧 = I`.** Unconditional convergence is proved. Mutual orthogonality, also stated at tex:211-212, is not part
  of the frozen theorem; it is the library theorem `haarL_haarL`. That `ΔH_𝐧` is the projection of tex:201-202 is not
  claimed (R14). The `𝒯_𝐧` half of tex:211-214 belongs to Phase 4.
- **P1.** Convergence for every `f`, stronger than the dense subspace of tex:519-521. `γ` is some constant in `(0,1)`,
  not the `γ` of Lemma 2.3 as the source says: weaker, and ruled (R20).
- **T2.** Infinite arrays are allowed, where the source reduces to finite ones; convergence is a conclusion. The bounds
  carry the (S2) constant `B`, which the source leaves implicit.
- **Reverse half.** `S_𝐦 S_𝐧 = δ_{𝐦𝐧} S_𝐧` and `∑ S_𝐧 f = f` are assumed, self-adjointness is not. This is weaker than
  "mutually orthogonal projections", so the theorem is stronger than the source.
- **C-smooth.** K6) is omitted and K5) is asked on `L^p` functions a.e. (R22): stronger than the source.

## 6. Guards, waivers and wiring: PASS

`bash <scratch>/bin/guards.sh`, run twice, the second time after all other
checks; same result.

| Guard | Result |
|---|---|
| frozen anchors | rc 0, OK |
| seal integrity | rc 0: 8 sealed theorems reachable, no draft beneath, 4 consumed, 4 waived, 22 definitions reachable |
| ABI | rc 0: 30 exports match |
| structures | rc 0: 2 match |
| docstring xref | rc 0: 119 names resolve |

- The four waivers are honest. Their claims agree with a search for uses, and their tex ranges are right. The second
  says openly that the paper's proof of P1 uses (pointd) and the formal proof does not.
- Consumption is by frozen name, never by the `Internal` one: `hasSum_haarBlock` at `KernelSquareFunction.lean:411`;
  `exists_haarBlock_sum_decay` in both T2 providers (line 57); `maximalSum_le_haar` at
  `Internal/KernelSubordination.lean:97`; `transitionKernel_lintegral_le` at `TransitionVectorBound.lean:333`.
- `find` gives 76 `.lean` files, the number of project modules loaded through the root: none is orphaned.

## 7. Docstrings: PASS with F2, F3

62 pin sites in the new library modules and providers were compared with the numbered source: 57 are right, 5 are wrong or
point at the wrong step (F2). The pins of the 16 frozen files are right. Claims in docstrings about what is proved agree
with the statements in the sites read.

## Findings

**F1 (should fix).** `AGENTS.md` is behind the seal. Lines 14-17 say Phases 1 and 2 are sealed and send the reader to
the Phase 3 handoff as the next step; lines 86-107 list three sealed theorems, eleven definition anchors and one pinned
structure (now 8, 22 and 2). Its first guard command uses `~/.claude/skills/...`, which does not exist on this account;
the next line does give the fallback.

**F2 (should fix).** Pins in library docstrings (not frozen bytes):
- `PositiveKernel.lean:19` and `HaarSquareFunction.lean:19` say the vector bounds are used "around tex:415-458". That is
  the proof of Lemma 2.3, which uses none. They replace the Fefferman-Stein step: tex:387-394 and 556-557.
- `LpSums.lean:85` pins the pointwise bound for a series to tex:579, the definition of `S*_Λ`; it is (y17), tex:600-603.
- `TransitionVectorBound.lean:25` calls tex:571-670 the "proof of T2". The proof is tex:587-644, and the bounds serve
  P1 (tex:536-563) and C-smooth (tex:658-667).
- `TensorVectorBound.lean:232` pins the transposed bound to tex:658-667, the proof of C-smooth, which states no such
  bound; say "used for".

**F3 (should fix).** Wording left from the work process: `Internal/HaarBlockDecay.lean:284` "the square function
estimates of `Y`" (nothing is called `Y`; it is `eLpNorm_squareFunction_haarL_band_le`);
`HaarLittlewoodPaley.lean:269` "worker P's second theorem" (`lintegral_haar_sum_le_square_of_le_two`);
`HaarLittlewoodPaley.lean:31-33`, a sentence that does not parse; `LpSums.lean:84` does not say what dominates the sum.

**F4 (note).** That all hypotheses of `haar_le_maximalSum` hold together for some family with `d ≥ 1` is argued by hand
here, not in Lean. T1 (Phase 4) will settle it, since it applies the theorem to `𝒯_𝐧`.

**F5 (note).** The sha256 `d592bba6...c1d5` that the proposal's status paragraph gives for the approved text cannot be
reproduced: no saved copy with that hash was found. The block hash in section 1 stands in for it. That the author gave
the approval is the record's word.

**F6 (note).** The comment in `docs/frozen-structures.json` says pinned structures fall outside
`docs/frozen-anchors.json`. `IsSubordinate` is in both.

**F7 (note).** Two manifest ranges are narrower than the docstrings: `maximal_sum_v1` has tex:579, the file cites
tex:221-226 and 579; `haar_block_v1` has tex:477-479, the file cites also tex:201-202.

## Not checked

- No rebuild from scratch and no `leanchecker`: left to the director. I relied on the existing build products.
- Proofs of the 18 library modules were not read line by line; I read statements and docstrings and rely on the kernel.
- ABI hashes were not recomputed by a method of my own.
- Not every pin: those of Phase 1 and 2 modules were not repeated.
- The classical facts in the Meyer wavelet example, and the paper's external references, were not verified.
- `DEPGRAPH.md`, `DEPGRAPH_COVERAGE.md` and the blueprints were not audited.

## Orchestrator's note (2026-12-12, not part of the audit)

F1, F2, F3 and F6 are applied. F5: the hash is reproduced by undoing the one recorded
edit of the proposal's status paragraph; the paragraph now says how. F7: the manifest ranges
name the main source line only, and are left as they are. F4 is
settled in Lean since the proof of Theorem T1: the family `{𝒯_𝐧}` satisfies all hypotheses of the
reverse inequalities at once, for every `d` (`exists_isSubordinate_sharpBlock`,
`sharpBlock_apply_apply`, `hasSum_sharpBlock`, `isDilationCovariant_sharpBlock` in
`SharpTransference.lean`).
The changes to `.lean` files are in docstrings and module comments only. After them: full
build, the five guards, and the axiom scan were run again.
