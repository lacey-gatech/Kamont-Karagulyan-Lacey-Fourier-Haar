PASS WITH FINDINGS

# Seal audit, Phase 2 (2026-12-12): `eNorm_transitionOperator_le`, `tensorTransitionKernel_lintegral_le`

Independent, refute-first. I wrote none of the object and edited no repository file but this one. The findings
concern records, not mathematics. sha256 of the audited files:

```text
413f8ecc67b0d0739d12a70b386f019e5fef34db079c4c4f1f54e9039e73a09b  FourierHaarMultipliers/Frozen/TransitionOperatorBound.lean
88efaace0ef10450017f9aa10fab5ad3ec0080120ea274b735332b99effdc2f9  FourierHaarMultipliers/Frozen/TensorPointwiseLemma.lean
c2da3c75e71ef4562e5865d5bc4bb6e9c015b3602eb676c38b6fb7d8763e2f69  FourierHaarMultipliers/Frozen/KernelOperator.lean
d983a2b755924413fd80b6b9cc0976e6b485871a9c106ead9b5e0dd3fc6b6fa8  FourierHaarMultipliers/Frozen/HaarAverage.lean
7b679dc7c5b1f9525f6c1863c166242b5701b8bb5a7959fa35faad452067feb1  FourierHaarMultipliers/Frozen/HaarDifference.lean
e3e839bfcd0f71da7eac62fcac0eb401c0be7cb11a9ecbda8ccd0076883e92fe  FourierHaarMultipliers/Frozen/TransitionOperator.lean
b9a72e0e1e6c5afa0b5301fd136a3930d0424769b67bd58070e2f329e00c1cde  FourierHaarMultipliers/Frozen/CoordMaximalFunction.lean
50361ccdf963efe2b656b7234a403bcd5c2deb32a48b5fb11a55c6f7be17c046  FourierHaarMultipliers/Frozen/StrongMaximalFunction.lean
914b78c430fb75439822b2ef73de0f34c9c802094d45cf7360f92ca9b6768a3e  FourierHaarMultipliers/Frozen/TensorTransitionKernel.lean
993bd49cf4c75d146cf1995b7a71debc6a059181229cf46ddf2a75e9645f3987  FourierHaarMultipliers/Internal/TransitionOperatorBound.lean
bb1aa62112f8f0fa8bbb9204fd1a30a3c3a0122e30b2662d0fdff78d32cbbaac  FourierHaarMultipliers/Internal/TensorPointwiseLemma.lean
b409259cc69697f15c81525310919160533bb29a5d7fe24132d22e2814d88de9  FourierHaarMultipliers/KernelRepresentation.lean
26899c90d94fcd6b60a798018b299b5067c08ff79b5337ec4f49ca9e2dd3c9ac  FourierHaarMultipliers/MaximalFunctionENNReal.lean
40a6624e6cbe134b47a3cdf1009a31ae41029dd25fa66f85826adf7ddb3707bf  FourierHaarMultipliers/StrongMaximalFunctionAPI.lean
15ac54591ee3308022ddee480156c43d95e92934abbda430d7d6d928f023e289  FourierHaarMultipliers/TensorIteration.lean
73478be331db3b5969fa5ffddf5117f7030e255688f44ca3f2188c91d92d556e  FourierHaarMultipliers.lean
05a87bbc412dae831f215e0cfefa97591169e3c282e7070804fe3e960a374d9b  docs/frozen-anchors.json
4a42d48a9d8f6589bf4372650c2c32c93c45c4da284c54f226df36ad91b55070  docs/seal-unconsumed.json
d1381c474315deceb2fff646e9fa3e810449c3f789f506fc5ff13d85c274a730  docs/PROPOSAL-PHASE2-2026-12-12.md
b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2  Fourier_Haar_Multiplers.tex
```

The other 21 project modules (Phase 1) were hashed too; the sha256 of their `shasum` listing is
`d9b86edf6670b1d41e57397d8f8a86675a6ca71401f15c98941f31f47cd20bdf`. **At the end (10:59) all 50 hashed files were
unchanged** (`diff hash_start.txt hash_end.txt`, empty). Nothing is committed; the object is the working tree.

`LK` = `<scratch>/bin/lk`;
`W` = `<scratch>/workers/AUD2/seal`. Commands run from the repository root.

## 1. Frozen bytes: PASS

- `python3 -I $W/bytes.py`: all nine declarations, docstrings included, are byte-identical to the one Lean block of
  the proposal; no proposed declaration is missing or extra. Only `@[expose] public section`, the namespace and
  `open scoped ENNReal` stand before them.
- `$LK env lean $W/Approved2.lean` (exit 0): the proposal block, elaborated again in a separate namespace, gives the
  same `Expr` for all nine types and all seven definition bodies, with the same binder names and binder kinds. Both
  provider types equal the frozen types.
- `prefix_sha256`, `suffix_sha256`, all file hashes and all closure hashes match the manifest. The bodies are exactly
  `  by exact FourierHaarMultipliers.Internal.<same name>` (71 and 79 bytes).
- Against the Phase 1 manifest (sha256 `7d6c6eb6...d3fc`, the one the Phase 1 seal audit recorded), the only change to
  an old entry is the `split_policy` of `pointwise_lemma_v1`, as R11 says.

**Not corroborated.** (a) There is no committed or saved pre-seal copy of the Phase 2 files or manifest, so I cannot
show that nothing moved between freeze and seal. The comparison with the proposal stands in for it. (b) The proposal
now hashes to `d1381c47...`; the last hash recorded by its audit is `c9bd8dcb...`, so its text changed after that audit.
Its Lean block did not: it equals the probe whose hash `2a0309cd...` that audit recorded. (c) Approval: see F1.

## 2. Statement against the source: PASS

Read from the raw LaTeX: tex:205-568, 742-760. All nine manifest ranges are right.

| Binder | Item 8 | Item 9 | Class |
|---|---|---|---|
| `d : ℕ` | - | tex:471 | typing; includes `d = 0` (R9) |
| `μ δ q : ℝ` | tex:265, 406 | tex:265, 464 | typing |
| `0 < μ`, `0 < δ` | tex:265 | tex:265 | source |
| `1 < q` | tex:406 | tex:464 | source; `q < min{2,p,p'}` dropped, stronger (R9) |
| `2 * (q - 1) ≤ δ * q` | tex:406 | tex:464 | source, `q'δ ≥ 2`; equivalence for `q > 1` compiled (`hyp`, `hyp'`) |
| `K` | tex:266 | tex:471, one family for all `j` | typing (R2) |
| `IsAdaptedKernelFamily μ δ K` | tex:266-275 | tex:471-472 | source (R3) |
| `g` | tex:411 | tex:489 | typing (R2) |
| `AEMeasurable g` | source: the measurability in `L^q_loc`, tex:411 (R4) | **neither**: implicit in the integral | see below |
| `n h`, `x` | tex:409 | tex:477, 489 | source |

- **Order and constants.** `C` comes after `(d, μ, δ, q)` and before `K, g, n, h, x`, with `C ≠ 0`, `C ≠ ⊤`. This is
  tex:215-217 with the dependence on `q` that tex:407 and 460-462 allow.
- **Exponent.** `c = min(δ/2, min(1, (q-1)/q))` is tex:413; the sign and `‖𝐡‖₁ = Σ|h_j|` are right; `0 < γ < 1` compiled.
- **Divergent integrals (R8).** If `M_q g(x) < ⊤`, every integral in `T_{h,n} g(x)` converges (`converge`, compiled). So
  Lean's value `0` hides no false case, and the docstring's claim is true.
- **`d = 0` (R9).** Both sides are `‖g x‖ₑ` up to the constant (`zero` case of `lintegral_prod_eNorm_mul_le`).
- **Iteration order (R6).** `strong_two`: for `d = 2` it is `M_q` in `x_1` (outer) of `M_q` in `x_2` (inner), written out
  as suprema over intervals. `strong_one`: for `d = 1` it is the sealed `M_q`.

Tested, not only read: `$LK env lean $W/SourceForm2.lean` (exit 0, no `sorry`, three standard axioms) derives from the
frozen exports, in the source's own terms:
- `in_particular`: for `g ∈ L^q_loc`, `M_q g(x) < ∞`, and **any** dyadic intervals `I, I' ∋ x` of lengths `2^{-n}`,
  `2^{-n+1}`, the difference of the means of `𝒰_{n+h} g` is at most `C γ^{|h|} M_q g(x)`, with a real `C > 0`.
- `pointd`: where `M_q^S g(x) < ∞`, the function `|∏_j K_{h_j,n_j}(x_j,t_j)| |g(t)|` is integrable on `ℝ^d` and its
  Bochner integral is at most `C γ^{‖𝐡‖₁} M_q^S g(x)`, for every `d`.

**Departures no ruling R1-R12 covers.** None weakens a statement.
1. `ℝ^d` is `Fin d → ℝ` with product Lebesgue measure. ARCHITECTURE.md lists this as a "carrier proposal (author rulings
   requested at each freeze)", but the proposal asked for no such ruling (F4).
2. `AEMeasurable g` in item 9; the source names no class for `g` at tex:489. R4 covers only the one-dimensional lemma (F4).
3. `coordMaximalFunction` is defined for every real `q`; R5 says this only of `maximalFunction`. Neither theorem uses
   `q ≤ 1` (F4).

## 3. Non-vacuity: PASS, checked in Lean

`$LK env lean $W/NonVac2.lean` (exit 0, no `sorry`, three standard axioms). The kernel `Kex` (a scaled odd pair of tents)
and its proof `Kex_adapted : IsAdaptedKernelFamily 50 1 Kex` are copied from the Phase 1 auditor and compiled again; the
rest is mine.

| Check | Result |
|---|---|
| Hypotheses jointly satisfiable | `μ = 50`, `δ = 1`, `q = 2`, `K = Kex` |
| `T_value`: `T_{-1,1} 1_{[0,1]}(0)` | `-1/4`, so the operator is not zero |
| `item8_nontrivial` | left side `1/4`, right side finite |
| `item9_nontrivial`, every `d` | `g = 1_{[0,1]^d}`: left side at least `4^{-d}`, right side finite |
| `strong_le` | `M_q^S g ≤ sup‖g‖`: right side finite for every bounded `g` |
| `haar_test`: `ΔH_1(ct)(0)` | `-c/4`; `n+1` in place of `n-1` would give `+c/8` |
| `index_test`: `K_m(u,y) = m u 1_{[0,1]}(y)` | `T_{h,1}1(0) = -(1+h)/4`: kernel index `n+h`, Haar index `n`, `y` integrated |
| `coord_same`, `coord_other` | `M_q` in `x_j` acts on `x_j` only and is the identity on functions of another variable |

## 4. Proof honesty: PASS

- `$LK env lean $W/Env.lean` (exit 0) loads all 37 project modules, which are all the `.lean` files: 202 theorems,
  23 definitions, one structure. No axiom, opaque, unsafe or partial constant, no `implemented_by`, `extern` or
  instance, and no use of `sorryAx`.
- Axioms of both frozen theorems, both providers and **every** theorem of the four supporting modules (private and
  generated ones included): contained in `[propext, Classical.choice, Quot.sound]`, both by Lean's `collectAxioms` and
  by my own walk through types and proof terms (43109 and 43423 constants). `#print axioms` on the two exports prints
  exactly these three. A planted `sorry` is detected.
- Text search of all project files for `sorry`, `axiom`, `native_decide`, `set_option`, `opaque`, `unsafe`,
  `implemented_by`, `notation`, `macro`, `instance`, `attribute`, `local`: one hit, the comment
  `Frozen/PointwiseLemma.lean:8` (F3).
- I read both providers and the four modules in full. No added hypothesis, no conditional lemma posing as a result.
  Item 8 is (repn) plus the sealed kernel bound with the same `C`; item 9 is Tonelli and induction, constant `C^d`.
- Both seals rest on Phase 1. Two of its files changed after the Phase 1 audit, `Internal/PointwiseFar.lean` and
  `Internal/PointwiseNeg.lean`. Undoing the source-pin corrections that audit asked for reproduces its recorded hashes
  exactly, so nothing else changed.

## 5. Wiring: PASS
From the compiled import tables (`Env.lean`): the root imports all nine frozen modules directly. Neither provider's import
closure (26 and 27 modules) contains either new frozen theorem. No project constant uses either export, so both waivers are
needed. The second waiver is accurate (tex:552 uses (pointd)). The first names a doubtful consumer (F2).

## 6. Guards: all exit 0, run at 10:48 and again at 10:59

| Guard | Output | Exit |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest docs/frozen-anchors.json` | `FROZEN-ANCHOR GUARD OK` | 0 |
| `scripts/frozen_seal_integrity.py` | 3 sealed theorems reachable, 1 consumed, 2 waived; 11 definitions reachable | 0 |
| `scripts/frozen_abi.py --verify docs/frozen-anchors.json` | 14 exports match | 0 |
| `scripts/frozen_structures.py` | 1 structure matches | 0 |
| `scripts/docstring_xref.py` | 61 names resolve | 0 |

In a scratch copy, changing `min 1` to `min 2` in item 8, or `n - 1` to `n + 1` in `haarDifference`, makes the
anchor checker fail with exit 1.

## 7. Build: PASS
`$LK build FourierHaarMultipliers`: exit 0, 5816 jobs, two warnings, both in a Phase 1 file: unused variable `hh` at
`FarFieldBounds.lean:80:41` and `:166:41`. `$LK lean <file>` on the 15 new files, elaborated afresh: exit 0, no warning of
their own.

## Findings

None invalidates a seal.
- **F1, moderate (approval record).** `docs/frozen-anchors.json` and nine frozen headers say "author-approved
  2026-12-12" and cite the proposal. Its lines 3-4 say "DRAFT, awaiting author approval. Nothing below is frozen". I
  found no other record of the approval in the repository. Fix: record the approval, with the approved hash, in the
  proposal. The frozen bytes need not change.
- **F2, low (`docs/seal-unconsumed.json:2`).** The waiver for item 8 expects "Phase-3 statements about the
  one-dimensional operators". I found none in the source: Section 3 uses the `d`-dimensional bound (tex:549-555), and
  the only other one-dimensional use is the periodic remark tex:753. Say that item 8 is a conclusion of the paper with
  no known consumer, or name one.
- **F3, low (known, pinned bytes).** `Frozen/PointwiseLemma.lean:7-14, 22, 57-58` still says the lemma is unproved and
  that no module may import it. Both new providers now import it (`Internal/TransitionOperatorBound.lean:6`,
  `Internal/TensorPointwiseLemma.lean:5`). This was F1 of the Phase 1 audit and needs the author. The Phase 2 files
  avoid the problem.
- **F4, low (rulings).** Record the three uncovered departures of section 2 in one ruling.
- **F5, low (`AGENTS.md:69`).** The documented guard path `~/.claude/skills/...` does not exist on this account. I ran the
  scratchpad copy named in my brief.

## Not checked

- The act of approval, and the state of the files between freeze and seal.
- A clean rebuild, `leanchecker`, `DEPGRAPH.md`, `DEPGRAPH_COVERAGE.md` and the other documents (out of scope).
- Phase 1 proofs: not read again. I rely on its seal audit, the hash comparison and the axiom walk.
- Mathlib, the toolchain and the existing `.olean` files are trusted; the PDF was not compared with the `.tex`.
- Independence: I read the pre-freeze audit before finishing. My Lean checks are new files, except `Kex`.
