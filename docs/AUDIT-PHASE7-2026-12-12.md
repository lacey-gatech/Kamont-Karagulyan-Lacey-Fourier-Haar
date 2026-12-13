PASS WITH FINDINGS

# Independent statement audit, Phase 7 proposal (2026-12-12)

- Object: `docs/PROPOSAL-PHASE7-2026-12-12.md`, sha256 `81fb7013753cf2f8a795a33e5122fd5b6cbe11658476575065819849c10fed25`; its one Lean block has sha256
  `547230f43ba4a3b243855485ef226fadecc555a75d034a5c395b9ab70f92e907`, the value stated in the proposal. `verify/Block7.lean` is this block, and the six
  definitions in `FourierHaarMultipliers/WeylDefs.lean` have the same bytes (script) and are equal by `rfl`.
- Source: `Fourier_Haar_Multiplers.tex`, sha256 `b09c996f…a0b1f2`, matches the pin. Read: tex:128-262, 715-745, 1008-1022, 1196-1366 and the entries [KaKa],
  [Kar1], [KLN], [Pol] of the bibliography. Every `tex:` pin of the proposal and of the blueprint was compared with the numbered source.
- Also read: AGENTS.md, the Phase 6 audit, SOURCE.md, SOURCE-FINDINGS.md, the frozen files on `𝕋^d`, and the blueprint, sha256
  `5d1290abb1fe60f9f1a5919a22f629c79f0fc6f5815c606090339d006227dc45`.
- "Lean" below means: proved in scratch files `Chk1`-`Chk9` in `…/scratchpad/workers/AUD7/`, without `sorry`, axioms `propext, Classical.choice, Quot.sound`
  only. These files are evidence for this audit, not repository results. `Chk1`: the block, `rfl`; `Chk2`: the multipliers; `Chk3`: shells, blocks,
  examples; `Chk4`: exponentials, stability; `Chk5`, `Chk6`, `Chk9`: C1 and C2; `Chk7`: the Rademacher example; `Chk8`: (t8). "Hand" means an argument.

**Result.** The block is right and needs no change. No type or body is false, vacuous or ill-typed, and no theorem has a hypothesis that is neither in the
paper nor in a ruling. While the audit ran the proofs were finished: C1 and C2, with the statements cut from the proposal by script, are proved by the
library theorems `shellPolynomials_log_multiplier` and `shellPolynomials_unconditional_multiplier` (`WeylCorollaries.lean`), with the three standard axioms
(Lean, `Chk9`). Nothing is blocking. The findings concern the text of five rulings, one docstring, and the remarks for the author; the most useful ones for
the author are in the section on the paper: remark `h` (the remark after `OT1` is false as printed) and remark `c` (a step in the proof of C1 that needs one
more sentence).

## Items

**1. `IsWeylMultiplier`: PASS; F2.** It is tex:1208-1217, with `N` terms `a_0φ_0,…,a_{N-1}φ_{N-1}` in the `N`-th partial sum.
- *Numbering.* Lean: for `φ_n`, `w(n)`, `n ≥ 1`, the Lean property of the shifted sequences is the one of the paper, with `∑_{n≥1}` and partial sums over `1
  ≤ n ≤ N`.
- *`Summable`.* Lean: for `w ≥ 0` the hypothesis says `∑ |a_n|² w_n < ∞` in `[0,∞]`. It is absolute convergence, so a weight with negative members counts as
  `|w|`. In C1 and C2 `w ≥ 0`. The general definition is harmless, but R44 should say this.
- *Zero weights.* Where `w_n = 0` the coefficient is free. Lean: changing finitely many weights changes none of the properties Weyl, UC, PC. So `log 1 = 0`
  is harmless, and C1 is the same statement with any positive number in place of `log 1`.
- *Representatives.* `φ n x` is the value of a chosen representative. Lean: for any other representatives the a.e. convergence is the same.
- *Not trivial.* Lean: for exponentials on `𝕋^d`, any `d` and any order, no summable weight (for example `w = 0`) is a Weyl multiplier. For the zero measure
  everything is true, as it should be.

**2. `IsRCMultiplier`: PASS; F3.** A subsequence in an arbitrary order is an injective `σ`, and `w_k` goes with the `k`-th member of the new sequence, as in
"a Weyl multiplier for the system `{φ_{n_k}}`". Finite subsequences have nothing to prove. Lean: RC implies Weyl.

**3. `IsUCMultiplier`: PASS; F3.** Here `w_n` goes with `a_n φ_n`, whatever its place after the rearrangement; this is "under condition (t7) … every
rearrangement of its terms". The null set may depend on `σ`, and this is the only possible reading (hand): if at a point `x` all rearrangements converge,
the series converges absolutely at `x`; for `d = 1`, `P_m = e^{2πi 2^m x}`, `a_n = 1/(n+1)`, `w_n = log²(n+2)` all hypotheses of C2 hold and `∑ |a_n P_n(x)|
= ∞` everywhere. Lean: UC implies Weyl.

**4. `IsPCMultiplier`: PASS; F2, F4.** It is tex:1256-1262: one sequence `a_j`, finite pairwise disjoint `G_m`, the `p_m` orthonormal.
- Lean: for orthonormal `φ`, PC implies RC (tex:1262-1263). Without orthonormality this fails: if all `φ_n = 1` on a probability space, every `w` is a
  PC-multiplier, because there is no infinite orthonormal system of polynomials, and not every `w` is a Weyl multiplier. R44 names the missing hypothesis
  but not this consequence.
- Empty `G_m` are excluded by `‖p_m‖ = 1`. For a finite system `p_1,…,p_M` there is nothing to prove, as R45 says.

**5. `rectangleShell`: PASS.** Lean: with `r(k) = 𝐫(k+1)`, the Lean shell number `m-1` is `U_m = R_m ∖ R_{m-1}`, `R_0 = ∅`, for every `m ≥ 1` and every `𝐫`.
If the `r_i` are non-decreasing the shells are pairwise disjoint; if `r_i → ∞` they cover `ℕ^d`. For `r_i(m) = m`, numbered from 0, they are `{‖𝐧‖_∞ = m}`;
in the numbering of the paper this is not so, see remark `j`.

**6. `IsShellPolynomialSystem`: PASS; F5.**
- *Blocks.* Lean: `frequencyBlock 0 = {0}`, and for `n ≥ 1`, `j ∈ frequencyBlock n ⟺ 2^{n-1} ≤ |j| < 2^n`, (pblocks) at tex:721-726. The set `{j | ∀ i, j i
  ∈ frequencyBlock (n i)}` is `Δ_{n_1} × ⋯ × Δ_{n_d}`.
- *Exponentials.* Lean: `mFourier j` at the class of `t ∈ ℝ^d` is `exp(2πi ∑ j_i t_i)`, and `P_m(x) = ∑_{𝐣∈G_m} c_𝐣 e^{2πi 𝐣·𝐱}` for a.e. `x`.
  `torusMeasure` is the Haar probability measure.
- *One `c` or one for each `m`.* Lean: the two predicates are equivalent, because the `G_m` are disjoint.
- *"Union of some of the sets".* `L` depends on `m`, as it should. `L = ∅` is excluded by orthonormality; empty shells may be in `L` and do nothing.
- *Not vacuous.* Lean: for every `d ≥ 1` the system `r_i(m) = m`, `P_m = e^{2πi 𝐣(m)·𝐱}` with all coordinates of `𝐣(m)` equal to `2^{m-1}` (`0` for `m = 0`)
  satisfies the predicate. For `d = 0` nothing does (Lean), so C1 and C2 say nothing; the paper has `d ≥ 1`.
- *Stability.* Lean: tex:1352-1357 is right for complex coefficients: an orthonormal system of non-overlapping polynomials in the `P_m` satisfies the
  predicate again, with the same `r`.

**7. C1: PASS.** It is the printed corollary: PC and, as separate clauses, Weyl and RC. The last two follow from the first (Lean, items 2 and 4), as
tex:1262-1263 and 1358-1360 say; stating them is faithful. No hypothesis is missing or extra; `r_i → ∞` is printed and unused. The weight is `Real.log
(n+1)`, `n` the number of the member of the system in question.

**8. C2: PASS; F1.** Binders: monotone `w`, (a4) as `∑ 1/((n+1) w_n)`, and positivity by R47. R47 is right:
- Positivity is the standing assumption of tex:1208-1209. In Lean it cannot be dropped: `1/0 = 0`, so `w = 0` satisfies the rest, and the conclusion is
  false for it (Lean).
- Lean: the three hypotheses imply `w(n) → ∞`. They can be satisfied, for example `w_n = n+1`.
- If `w` is non-decreasing and only eventually positive, the finitely many other weights do not matter (Lean, item 1), so nothing of interest is lost.

Binders of items 7 and 8: typing (`d`, implicit; `r`, `P`, `w`), source (`IsShellPolynomialSystem r P`, `Monotone w`, (a4)), ruled (`0 < w n`: R47). In
excess: none. All hypotheses are to the right of the colon, as AGENTS.md asks.

## The questions about other readings

- *Real coefficients.* For `w ≥ 0` the properties with real `a_n` and with complex `a_n` are equivalent for Weyl and UC (Lean), and for RC, which is Weyl
  for subsequences. For PC the version with real `a_j` in the polynomials and real coefficients in the series is equivalent to the complex one if `φ` is
  orthonormal (Lean). So the complex form is neither stronger nor weaker than the real one.
- *`c` or `c_m`; "union of some of the sets"; the null set; the numbering:* item 6, item 3, item 1. No reading of the source is more faithful than the one
  chosen.

## Coverage

The numbered statements of Section 7 that the paper proves are C1 and C2, and the batch has both. `OT1` and the remark after it quote the literature. The
list of all environments of the source (grep) confirms the sentence in the head of the proposal: every theorem, proposition, lemma and corollary that the
paper states and proves is covered. Proved in the running text and not in the batch: PC implies RC for every orthonormal `Φ` (tex:1262-1263; it is
`IsPCMultiplier.isRCMultiplier` in the library), the remarks at tex:1276-1296, and (t8). See F6.

## Rulings

| Ruling | Judgement |
|---|---|
| R43 | Correct; checked in Lean for the Weyl property and the shells. |
| R44 | Correct; three consequences are not named: F2. |
| R45 | Correct; to whom the weight belongs is not said: F3. Its pin "(tex:1256)" should be tex:1256-1260. |
| R46 | Correct; F5. |
| R47 | Correct, but the sentence on the converse understates: F1. |
| R48 | Correct, and the constant of `exists_hasLogMaximalBound_shellPolynomials` does depend on `d` only. F6. |

## Findings

**F1 (should change; R47).** "The converse … is not claimed in the paper" is true, but the author should know that it is false for some systems of C1 (hand,
remark `h`). Replace the last sentence of R47 by: "Positivity is needed in Lean, where `1/0 = 0`. The converse, that (a4) is necessary, is not claimed in C2
and is not part of the batch. It is false for some of these systems: for `d = 1` and `P_m = e^{2πi 2^m x}` every `w` with `w(n) ≥ c > 0` is a UC-multiplier
(AUDIT-PHASE7-2026-12-12.md, remark h)."

**F2 (should change; R44).** Replace "this contains the case of real coefficients." by: "this is the same as with real coefficients: for `w ≥ 0` the real
and the complex form of each definition are equivalent, for PC-multipliers if `φ` is orthonormal." After "would be false as printed." add: "`Summable` is
absolute convergence, so a weight with negative members would count as `|w|`; in C1 and C2 `w ≥ 0`." Replace "They do not ask that `φ` be orthonormal
either; in C1 and C2 it is a hypothesis." by: "They do not ask that `φ` be orthonormal either; in C1 and C2 it is a hypothesis. It matters for the
PC-property: if `φ` has no infinite orthonormal system of polynomials, every `w` is a PC-multiplier, so 'PC implies RC' (tex:1262-1263) needs `φ`
orthonormal."

**F3 (should change; R45).** After the second sentence add: "For an RC-multiplier the weight `w_k` belongs to the `k`-th member of the new sequence, for a
UC-multiplier `w_n` stays with the term `a_n φ_n` (tex:1221-1224)." Replace "the null set may depend on `σ`." by: "the null set may depend on `σ`; with one
null set for all `σ` the series would converge absolutely a.e., and C2 would be false." Replace "(tex:1256)" by "(tex:1256-1260)".

**F4 (recommended; docstring of item 4, frozen bytes).** A reader who sees only the definition is not told that it is meant for orthonormal `φ`. Replace the
docstring, here and in `WeylDefs.lean`, by:
```lean
/-- `w` is a PC-multiplier for `φ` (tex:1256-1262): it is a Weyl multiplier for every orthonormal
system of non-overlapping polynomials `p_m = ∑_{j ∈ G_m} a_j φ_j`, where the `G_m` are pairwise
disjoint finite sets of indices. In the source `φ` is orthonormal; here this is not part of the
definition, and without it there may be no such system. -/
```

**F5 (recommended; R46).** Add at the end: "The predicate can be satisfied for every `d ≥ 1`, for example by `r_i(m) = m` and one exponential in each shell;
for `d = 0` it cannot, and C1 and C2 say nothing. One function `c` for all `m` is no restriction, because the `G_m` are disjoint."

**F6 (author's decision; R48).** Two additions.
- Add to the second paragraph of R48: "Also not stated: that a PC-multiplier is an RC-multiplier for every orthonormal `Φ` (tex:1262-1263), which is the
  library theorem `IsPCMultiplier.isRCMultiplier`; for the systems of C1 it is part of C1."
- (t8) is what most of the printed proof proves, and it is quantitative, which C1 is not. If the author wants it, I propose the printed form below rather
  than `HasLogMaximalBound`, which would need one more frozen definition (`ℝ≥0` needs the scope `NNReal`). Nothing is lost: a rearranged subsequence of a
  system of C1 is again a system of C1, by the stability in item 6. Lean: proved from the library (`Chk8`).
```lean
/-- The inequality (t8) in the proof of Corollary C1 (tex:1310-1313), squared:
`‖max_{1≤m≤n} |∑_{k≤m} a_k P_k|‖_2 ≲ (log n)^{1/2} (∑_{k≤n} |a_k|²)^{1/2}`, `n ≥ 2`, for every
system `{P_m}` as in Corollary C1. The constant `C` depends on `d` only. The `P_m` are numbered from
`0`. -/
theorem shellPolynomial_maximal_le :
    ∀ d : ℕ, ∃ C : ℝ≥0, ∀ (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      ∀ (N : ℕ) (a : ℕ → ℂ), 2 ≤ N →
        ∫⁻ x, (⨆ M ∈ Set.Icc 1 N, ‖∑ k ∈ Finset.range M, a k * P k x‖ₑ) ^ 2 ∂torusMeasure d ≤
          C * ENNReal.ofReal (Real.log N) * ∑ k ∈ Finset.range N, ‖a k‖ₑ ^ 2
```

**F7 (should change; status line after the table).** It is out of date. Replace by: "Both theorems are proved in the library without `sorry`, with the
axioms `propext`, `Classical.choice` and `Quot.sound` only, as `shellPolynomials_log_multiplier` (item 7) and `shellPolynomials_unconditional_multiplier`
(item 8) in `WeylCorollaries.lean`; the statements there have the wording below."

## The draft remarks about the paper

| | Judgement |
|---|---|
| a | **Correct it.** Ordinary dyadic blocks do suffice, with one more citation. |
| b | Right; two additions (uniform constant, first shell and `𝕋^d`). |
| c | Right, and it can say more: read literally, this step of the proof is not justified. One sentence repairs it. |
| d | Right; but see `h`. |
| e, f, g | Right; small additions. |
| h-k | New. |

Proposed texts (each can go to SOURCE-FINDINGS.md; all by hand unless marked):

**a. tex:1310 (not an error, a suggestion).** "The 'standard argument' deserves two lines, because the weight is `log n` and not `log² n`. On a block `2^k ≤
n < 2^{k+1}`, (t8) bounds the maximal partial sum `M_k` by `‖M_k‖² ≲ ∑_{block} a_n² log n`, so `M_k → 0` a.e. The block sums `D_k` satisfy only `∑ k‖D_k‖² <
∞`, which does not give `∑ ‖D_k‖ < ∞` (`‖D_k‖ = 1/(k log k)`), as it does in the Menshov-Rademacher proof; but `∑ log²(k+1) ‖D_k‖² < ∞`, so `∑ D_k`
converges a.e. by the Menshov-Rademacher theorem. Alternatively take the blocks `2^{2^k} ≤ n < 2^{2^{k+1}}`: then `M_k → 0` as before, and the block sums
satisfy `∑ 2^k ‖E_k‖² < ∞`, so `∑ ‖E_k‖ < ∞`; this uses nothing but (t8) and orthogonality, and it is the proof checked in Lean." (The draft says that
ordinary blocks do not suffice. That would tell the author that a correct argument is wrong.)

**b. tex:1343-1344.** "The PC-property is a qualitative statement about a.e. convergence; (t8) is an inequality with a constant that must not depend on `g`,
on `n`, or on the system `{q̃_k}`, which changes with `g`. So (t8) does not follow from the PC-property as stated. What is needed is the maximal inequality
for martingale transforms, which the introduction attributes to [Kar1] (tex:173-174); cite that. Or use T8 with `d = 1`, `p = 2`: apply it to the
differences `∑_{𝐧∈U_l} ΔH_𝐧 g`, `l ≥ 2`, with rows `λ_k = 1` on the shells contained in `B_1 ∪ … ∪ B_k`, after transport from `𝕋^d` to `[0,1)` (or note that
its proof works on every measure space), and estimate the first shell, which contains the mean of `g`, by `‖g‖_2`. Then [Kar1] is not needed." In the draft
`l ≥ 1` is the Lean numbering.

**c. tex:1290-1296, 1333-1344 (a step to repair).** "`𝓓` contains several functions for each shell. It is a system of martingale differences in the sense of
tex:1295-1296, but in general not one function at a time: for an arbitrary orthonormal basis of the range of `ΔH_𝐧` the functions in one shell need not be
martingale differences, in any order, for the `σ`-algebras that they generate one after the other. If 'system of martingale differences' has the first
sense, the sentence 'log n is a PC-multiplier for every orthonormal system of martingale differences' cannot be meant: for `d = 1` the Walsh functions
`w_j`, `2^{n-1} ≤ j < 2^n`, are an orthonormal basis of the range of `ΔH_n`, so `𝓓` can be the Walsh system, and `log n` would be an RC-multiplier for it,
which tex:1250-1251 calls open. The proof survives, because only whole shells are used. Repair: replace `𝓓` by the normalized nonzero functions `δ_l =
∑_{𝐧∈U_l} ΔH_𝐧 g / ‖·‖_2`, one for each `σ`-algebra; the `q̃_k` are non-overlapping polynomials in the `δ_l`, because each `B_k` is a union of shells."
(Example for 'not one at a time': `φ = r_1 r_2` is in the shell of `r_2` and is measurable with respect to `1, r_1, r_2`.)

**d. tex:1362.** "'Combining OT1 with the remark following it': what is combined is C1, the first assertion of OT1 for `{P_m}`, with the remark. C2 also
follows directly from (t8), with the blocks of `a` and without Poleshchuk's theorem; proved in Lean." The sufficiency only, see `h`.

**e. tex:1208-1209.** "`w` is required to be positive and `log 1 = 0`. Harmless: read `log(n+1)`, or `n ≥ 2`. The same holds for `log² n` (tex:1218) and for
the first term of the series at tex:1226, which is infinite."

**f. tex:1272.** "`r_i(m) → ∞` is not used in the proofs of C1 and C2. It is used for the statements that the shells partition `ℕ_0^d` (tex:1276) and that
`𝓓` is complete (tex:1291). Some shells may be empty." (Lean: the proof of (t8) discards the hypothesis.)

**g. tex:1215, 1312, 1317, 1354.** "`a_n²` should be `|a_n|²` if the coefficients are complex, which is natural since the `P_m` are complex-valued. With
real coefficients the text is right, and the two versions of C1 and C2 are equivalent (Lean)." The draft omits tex:1317.

**h (new). tex:1244-1246, with 1238-1242: false as printed.** "The second assertion of OT1 is 'if and only if'. The Rademacher functions satisfy the first
assertion, and the weight `w ≡ 1`, for which (a4) fails, is a UC-multiplier for them: `∑ a_n r_n` converges a.e. in every order if `∑ a_n² < ∞`
(Kolmogorov). (For a weight that tends to `∞` take `log(n+1)`.) So only the sufficiency of (a4) can follow from the first assertion. The remark should say:
'then every non-decreasing `w` with (a4) is a UC-multiplier for it'. The same caution applies to 'the full analog of OT1' at tex:1249, if it is meant for
each single system, since the Rademacher functions are non-overlapping Haar polynomials." Lean (`Chk7`): an orthonormal system of independent signs for
which `log(n+1)` is an RC-multiplier, `w ≡ 1` is a UC-multiplier, and (a4) fails for `w ≡ 1`.
*C2 is not affected: it states the sufficiency only. Its converse fails too.* Let `d = 1`, `P_m = e^{2πi 2^m x}`, a system of C1. Sums `2^a + 2^b` determine
`{a,b}`, so `‖∑_I c_i P_{m_i}‖_4^4 ≤ 2(∑_I |c_i|²)²`. Let `K` be the best constant in `‖max_j |∑_{i≤j} c_i P_{m_i}|‖_4 ≤ K (∑|c_i|²)^{1/2}` for `n` terms in
any order. Cut where half of the mass `∑|c_i|²` is passed: `K ≤ 2^{-1/4} K + 2^{1/4}`. So `K` is bounded independently of `n`, and every rearrangement of `∑
c_n P_n` converges a.e. if `∑ |c_n|² < ∞`.

**i (new). tex:1263-1265.** "'The optimal PC-multiplier … for any system of martingale differences is `log n`' is true for the Haar system and for the
class, but not for each system: non-overlapping polynomials in the Rademacher functions are independent, so `w ≡ 1` is a PC-multiplier for them. Say: `log
n` is a PC-multiplier for every system of martingale differences, and for the Haar system it is optimal." In the same way 'sharp Weyl multipliers' in the
introduction (tex:261) claims more than Section 7 proves: C1 and C2 are sufficiency statements, and for the systems in `h` they are not sharp.

**j (new). tex:1277 (misprint).** "With `m ≥ 1` and `R_0 = ∅` the choice `r_i(m) = m` gives `U_1 = {‖𝐧‖_∞ ≤ 1}`, not `{‖𝐧‖_∞ = 1}`. Write `r_i(m) = m-1`,
`U_m = {‖𝐧‖_∞ = m-1}`." (Lean.)

**k (new, trivial). tex:1282-1286.** "`𝔼_m` is an operator; what increases is the sequence of `σ`-algebras."

The rest of Section 7 is right: the telescoping identity, the example `R = {(0,0),(1,0),(0,1)}`, the completeness of `𝓓`, the reduction to the Haar side,
and the last paragraph of the proof.

## Referee report on the blueprint

Every step is right, and the plan has been carried out in Lean. Checked by hand:
- *Section 1.* (M) is applied to the increasing enumeration of `{n : σ(n) ∈ B_k}`, which is finite because `σ` is a bijection. The Cauchy-Schwarz step and
  the Cauchy criterion are right, for every measure `μ`.
- *(1a).* Right. Index slip: the bound `‖E_k‖² ≤ 2^{-k}(log 2)^{-1} ∑_{B_k}` holds for `E_{k+1}` and `B_{k+1}`; for `B_k`, `k ≥ 1`, the factor is
  `2^{1-k}(log 2)^{-1}`. Only the constant changes.
- *(1b).* `2^{2^k}-1` is the first index of `B_{k+1}`; `1 + 2^{k+1} log 2 ≤ 4·2^k`; the integral comparison gives `log(2^{2^k}/2^{2^{k-1}}) = 2^{k-1} log
  2`. Right. The blocks `B_0`, `B_1` need only `w > 0`.
- *Section 2.* Right: `𝐧 ∉ R_{j-1}` gives `n_i > r_i(j-1) ≥ 0`, so the factor `i` is a Haar function and not the constant. The separate treatment of `j = 0`
  is necessary. The notation wavers between `h_{n_i,k_i}` and `h_{n_i-1,k_i}`; tex:201-202 has the shift. Measurability is up to a null set, which the
  definition allows.
- *Haar bound.* `exists_multiMartingale_maximal_le` has the factor `(1+log N)^{dp/2}`, which is `1 + log N` for `d = 1`, `p = 2`, for the integral of the
  `p`-th power. Right.
- *Section 3.* Right. The `B_k` are finite, so only finitely many nonempty shells occur; the empty ones must be left out of `J_m`, as is done. T3 is used
  for an array with entries 0 and 1 and the finite bound `A`.
- *Section 4.* Right. For RC, `(P_{σ(i)})` is orthonormal because `(P_k)` is and `σ` is injective.
- *Section 5.* The table of modules is out of date: Section 2 is in `ShellFiltration` and `ShellMaximal`, (M) in `LogMaximalBound`, (1b) in `UCMultiplier`.

## Not checked

The results of the literature quoted in Section 7 were not compared with their sources; in particular I do not know the exact statements in [Kar1], [Pol]
and [KaKa], so remarks `b`, `c`, `h`, `i` are about what the paper prints. By hand only: the maximal inequality for `e^{2πi 2^m x}` in `h`, the argument in
`c`, the Rademacher polynomials in `i`, the single null set in item 3. The eight library modules of Phase 7 were not read line by line; that they prove the
statements rests on Lean's kernel. They contain none of `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by` (grep) and were up to date with their
sources (`lake build --no-build`); `leanchecker` was not run. State of the files (sha256): `WeylDefs` `6b46ff60…`, `LogMaximalBound` `b777a43b…`,
`WeylMultiplier` `b47ddf0d…`, `UCMultiplier` `6b9b60b9…`, `ShellFiltration` `56915790…`, `ShellMaximal` `1911d1c3…`, `ShellPolynomials` `f70988c9…`,
`WeylCorollaries` `89b06399…`. A later change is not covered.

## Recheck

**Verdict: PASS WITH FINDINGS.** The Lean block and the blueprint are right and need no change. The findings G1-G6 are about words: one misprint correction
that is incomplete (G1), two rows that leave out a step (G2, G3), and three small ones.

### Objects

| Object | sha256 |
|---|---|
| `docs/PROPOSAL-PHASE7-2026-12-12.md` | `0d2d68275d879172af0b9a4cc112cdeaeea015e0356abd5e26e441c7f8525ba4` |
| its Lean block | `397ceaa62fda39f87cfe638a806d6b9e3093b9deeb3b1fc330ad6306e96d008f`, as stated there |
| `docs/SOURCE-FINDINGS.md` | `a0581d0cda3a6e26207af8d34c09007336e5249f53a94bb7a176c47251d91495` |
| `docs/BLUEPRINT-PHASE7-2026-12-12.md` | `d860e31c7742aa02d3018d2cb6c5e28438da75dae33c789d0bb506e8767a7d92` |
| `FourierHaarMultipliers/WeylDefs.lean` | `96f7f4d8e69c417f90eab22fda69e04c6829ce950bf75e345d21bff3c15db1b8` |

The source and the seven other library modules have the hashes given above.

### What was compared

- *Lean block* (script): the audited block, rebuilt from my own copy and checked by its hash, with the docstring of F4 for `IsPCMultiplier`, and no other
  difference. The six definitions have the same bytes in `WeylDefs.lean`.
- *Proofs* (Lean, `Chk10`, generated by script from the revised proposal): the definitions equal those of the library by `rfl`; C1 and C2, as stated in the
  proposal, are proved by the two library theorems named there; these and `IsPCMultiplier.isRCMultiplier` have only the axioms `propext`,
  `Classical.choice`, `Quot.sound`. Apart from the names, the docstrings and statements in `WeylCorollaries.lean` are those of the proposal (script). The
  compiled files are up to date.
- *Head, status paragraph, R43-R48* (read against the audited text): F1-F3, F5, F7 and the first part of F6 are there; R43 is as audited. Every sentence is
  true, up to G4 and G5. The head describes the audit fairly: the verdict is quoted, and the one open question, (t8), is put to the author.
- *Blueprint* (`diff` with the version audited): two changes. In (1a), `‖E_k‖² ≤ 2^{1-k}(log 2)^{-1} ∑_{B_k} |a_n|² log(n+1)` for `k ≥ 1` is right, since
  `n+1 ≥ 2^{2^{k-1}}` on `B_k`. The module table is right.
- *`SOURCE-FINDINGS.md`, rows 22-28* (read against the source and remarks `a`-`k`): 22, 23 and 25 are correct and fair; for 24, 26, 27, 28 see below.

### Findings

**G1 (should change; row 28).** The correction at tex:1277 is incomplete: with `r_i(m) = m-1` alone, the formula `U_m = {‖𝐧‖_∞ = m}` in the paper would
still be wrong. Replace "write `r_i(m) = m-1`." by: "write `r_i(m) = m-1` and `U_m = {‖𝐧‖_∞ = m-1}`."

**G2 (should change; row 24).** T8 is stated on `ℝ^d`, and the shell sums live on `𝕋^d`; the shortened text drops this step. Replace "Or use T8 with `d =
1`, `p = 2` for the shell sums" by: "Or use T8 with `d = 1`, `p = 2` (its proof works on every measure space; or carry `𝕋^d` over to `[0,1)`) for the shell
sums". Replace "This is the proof formalized here (`ShellMaximal.lean`)." by: "This is the proof formalized here (`ShellMaximal.lean`), with the form of T8
for general measure spaces. [Kar1] was not consulted."

**G3 (should change; row 26).** "One needs the Menshov-Rademacher theorem for `∑ D_k`" does not say that the theorem applies, so the suggestion can be read
as a gap. Replace "one needs the Menshov-Rademacher theorem for `∑ D_k`." by: "since `k ≥ c log²(k+1)`, the Menshov-Rademacher theorem gives the convergence
of `∑ D_k`."

**G4 (should change; R48).** "With a proof (…, F6)": F6 gives the statement only; the proof was in a scratch file. It is now printed below. Replace
"(AUDIT-PHASE7-2026-12-12.md, F6)" by "(AUDIT-PHASE7-2026-12-12.md, F6; the proof is in the section Recheck)".

**G5 (wording; R44).** After the sentence on `Summable`, "They" has lost its noun. Replace "They do not ask that `φ` be orthonormal either;" by: "The
definitions do not ask that `φ` be orthonormal either;".

**G6 (wording; rows 23 and 27).** Row 22 says that the cited paper was not consulted; these rows should say it too, because they are about how [Kar1] is
quoted. Add to row 23, after "By hand.", and to row 27, after "By hand.": "[Kar1] was not consulted."

### The proof of (t8) in the printed form

The statement is that of F6. Opened: `MeasureTheory`, `ENNReal`, `NNReal`. It needs `ShellPolynomials.lean`, and has the three standard axioms (`Chk8`).
```lean
  intro d
  obtain ⟨C, hC⟩ := exists_hasLogMaximalBound_shellPolynomials d
  refine ⟨C * 3, fun r P hP N a hN => ?_⟩
  have h := hC r P hP N id a (by omega) (Set.injOn_id _)
  refine (lintegral_mono fun x => ?_).trans (h.trans ?_)
  · refine pow_le_pow_left₀ zero_le ?_ 2
    exact iSup₂_le fun M hM => le_iSup₂ (α := ℝ≥0∞)
      (f := fun M (_ : M ∈ Set.Iic N) => ‖∑ i ∈ Finset.range M, a i * P (id i) x‖ₑ) M hM.2
  · refine mul_le_mul_left ?_ _
    have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h3 : 1 + Real.log N ≤ 3 * Real.log N := by linarith
    calc (C : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log N)
        ≤ C * ENNReal.ofReal (3 * Real.log N) := by gcongr
      _ = (C * 3 : ℝ≥0) * ENNReal.ofReal (Real.log N) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; push_cast
          rw [ENNReal.ofReal_ofNat]; ring
```

### Not checked in the recheck

As in the audit: the cited literature, and the proofs of the library modules line by line. That `leanchecker` accepts the eight modules was reported by the
director and not repeated by me. Rows 1-21 of `SOURCE-FINDINGS.md` were not read again.
