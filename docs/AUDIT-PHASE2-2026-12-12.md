# Independent statement audit — Phase 2 proposed declarations (pre-freeze)

- Date: 2026-12-12
- Auditor: independent statement auditor (lean-statement-audit procedure); did not write the proposal or the probe.
- Audit target: `docs/PROPOSAL-PHASE2-2026-12-12.md`,
  sha256 `5c5af4aef7b0bb564f42708842d732991e1caa6d183927433ab7ccd3ac3b73f8`
  (nine proposed declarations, namespace `FourierHaarMultipliers`).
- Probe: `<scratch>/phase2/Probe.lean`,
  sha256 `615840c94d271d43ef63603c887a0b1068a8f6d374386fdc8b76b7760878f076`.
  The document's Lean block equals the probe from `namespace FourierHaarMultipliers` to the end of the
  file, **byte for byte**. The probe elaborates with two diagnostics only, the `sorry` warnings at 58:8 and 70:8.
- Mathematical source: `Fourier_Haar_Multiplers.tex`, sha256 recomputed:
  `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` — **matches pin**.
- Manifest pinning: N/A (pre-freeze; no manifest entry exists for any of the nine).
  `PROOF_STATUS` of both theorems is `FROZEN_UNPROVED` once frozen.
- All pins below were re-derived from the raw LaTeX (tex:178-232, 257-491, 493-700 read), not taken from the proposal.
  Every pin in the proposal's table is correct.

## Result in brief

All nine Lean bodies and types are faithful, and both theorems are true as stated. Truth was tested by proof, not
only by argument: scratch files derive items 8 and 9, in the exact wording of the proposal, from the exact frozen
statement of Lemma 2.3, with axioms `[propext, Classical.choice, Quot.sound]`. These files are audit evidence only;
they are outside the repository and confer no proof status.

No finding changes a Lean body, type, binder or hypothesis. The findings concern the surrounding claims, missing
rulings, docstrings and one name. They should be settled before the freeze, because docstring and name are frozen
with the declaration.

---

## 1. `def kernelOperator` (`𝒰_n`)

**Re-derived pin: tex:277-280**, display (y26) at tex:279:

> `\ZU_nf(x)=\int_\ZR K_n(x,y)f(y)\,dy`

**Lean body.** `∫ y, K n x y * f y`.

**Checks.**
- Integration is in the **second** kernel variable, with `x` fixed in the first. This is the opposite variable from
  `transitionKernel`, which integrates `u` in the first slot, as tex:307-308 requires. Correct.
- `*` is complex multiplication, kernel on the left, as in the source.
- Off the domain where `y ↦ K n x y * f y` is integrable the Bochner integral is `0`. The source uses `𝒰_n` on
  `L^p`, `1 ≤ p ≤ ∞` (tex:281), where K1) makes the integral converge for every `x`. The value `0` is Mathlib's
  total-function convention, not a branch written into the definition, but for a general `f` it can occur. See F4.

```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
**Verdict: APPROVE WITH NOTES** (F4).

## 2. `def haarAverage` (`H_n`)

**Re-derived pin: tex:285-289**, display (r15) at tex:287, and tex:289:

> `H_nf(x)=\frac{1}{|I_n(x)|}\int_{I_n(x)} f(t)\,dt`, "where $I_n(x)$ is the unique dyadic interval of length $2^{-n}$ containing $x$"

**Lean body.** `(2 : ℝ) ^ n • ∫ t in dyadicInterval n x, f t`.

**Checks.**
- `|I_n(x)| = 2^{-n}`, so the factor is `2^n`, a real `zpow`, valid for negative `n`.
- Compiled: `haarAverage n f x = ⨍ t in dyadicInterval n x, f t` for **every** `f` (Mathlib's set average), and
  `haarAverage n (fun _ => c) x = c`. The normalization is right, and the docstring's "mean value" agrees with
  Mathlib's mean value even for non-integrable `f`.
- Value `0` when `f` is not integrable on `I_n(x)`; the source's domain is locally integrable `f`. See F4.

Verdict lines as in section 1: all `OK` / `N/A_LITERAL`, `DEFINITION_VERDICT: PASS`.
**Verdict: APPROVE WITH NOTES** (F4).

## 3. `def haarDifference` (`ΔH_n`)

**Re-derived pin: tex:285-289**, display (r15) at tex:287:

> `\Delta H_nf(x)=H_nf(x)-H_{n-1}f(x)`

**Lean body.** `haarAverage n f x - haarAverage (n - 1) f x`. Exact, including the shift `n - 1` and the sign.

**Cross-check with the introduction.** tex:201-202 defines `ΔH_𝐧` as the projection onto the span of
`h_{𝐧-𝟏,𝐤}`. By tex:194, `h_{n-1,k}` is supported on a dyadic interval of length `2^{-(n-1)}` and is constant on its
halves of length `2^{-n}`; the projection onto these functions is `H_n - H_{n-1}`. The two source conventions
agree, and the Lean definition agrees with both.

`DEFINITION_VERDICT: PASS` (all lines `OK` / `N/A_LITERAL`). **Verdict: APPROVE WITH NOTES** (F4).

## 4. `def transitionOperator` (`T_{h,n}`)

**Re-derived pin: tex:291-293**, display (Thn) at tex:293:

> `T_{h,n}f(x)=\Delta H_{n}\big(\ZU_{n+h}f\big)(x),\quad n,h\in \ZZ`

**Lean body.** `haarDifference n (kernelOperator K (n + h) f) x`.

**Checks.**
- Kernel index `n + h`, Haar index `n`. Correct. Argument order `K h n` matches the subscript order `T_{h,n}` and
  the sealed `transitionKernel K h n`.
- Compiled by `rfl`: it unfolds to
  `2^n • ∫ u in I_n(x), ∫ t, K (n+h) u t * f t - 2^(n-1) • ∫ u in I_{n-1}(x), ∫ t, K (n+h) u t * f t`.
- Compiled, axiom-clean: the representation (repn), tex:302-304,
  `transitionOperator K h n g x = ∫ t, transitionKernel K h n x t * g t`, for adapted `K`, `1 < q`, `AEMeasurable g`
  and `maximalFunction q g x ≠ ⊤`. This confirms that items 1-4 and the sealed `transitionKernel` fit together.

`DEFINITION_VERDICT: PASS` (all lines `OK` / `N/A_LITERAL`). **Verdict: APPROVE WITH NOTES** (F4).

## 5. `def coordMaximalFunction` (`M_q` in the variable `x_j`)

**Re-derived pin: tex:381-387**, display (r24) at tex:383 and tex:385-387:

> `\MM_q (f)(x)=\sup_{I\ni x}\left(\frac{1}{|I|}\int_I|f|^q\right)^{1/q}`, "iterating the one-dimensional operators $\MM_q$ in each coordinate"

**Checks.**
- `Function.update x j t` replaces the `j`-th coordinate of `x` by `t` and keeps the others. Compiled by `rfl`:
  `coordMaximalFunction q j (fun t => ‖g t‖ₑ) x = maximalFunction q (fun s => g (Function.update x j s)) (x j)`.
  So this is the **sealed** one-dimensional `M_q` applied to the slice of `g` through `x` in direction `j`,
  evaluated at `x j`. Index set, normalization and exponents are inherited from the audited definition.
- The carrier `ℝ≥0∞` is needed because inner maximal functions may be `⊤` (R7). `⊤ ^ q = ⊤` for `q > 0`, so a slice
  that is `⊤` on a set of positive measure gives the value `⊤`, as it should.
- Over-broad `q`: same situation as Phase 1 ruling R5, with no branch.
- `φ` carries no measurability hypothesis. For non-measurable `φ`, `∫⁻` is a lower integral. Every function met by
  item 9 is a.e.-measurable (section 9), so this does not arise there.

`DEFINITION_VERDICT: PASS` (all lines `OK` / `N/A_LITERAL`). **Verdict: APPROVE WITH NOTES** (R5 extends to this
definition; R7).

## 6. `def strongMaximalFunction` (`M_q^S`)

**Re-derived pin: tex:385-387** (quoted above); used at tex:491.

**Lean body.** `(List.finRange d).foldr (coordMaximalFunction q) (fun t => ‖g t‖ₑ)`.

**Checks (all compiled).**
- `d = 2`, by `rfl`: `coordMaximalFunction q 0 (coordMaximalFunction q 1 (fun t => ‖g t‖ₑ))`. `d = 3`, by `rfl`: the
  same pattern, and a symbolic evaluation of the fold prints `M0(M1(M2(|g|)))`. Coordinate `0` **is** outermost and
  coordinate `d - 1` is applied first, as the docstring and R6 say.
- `d = 1`: `strongMaximalFunction q g x = maximalFunction q (fun s => g (fun _ => s)) (x 0)`, and for `g : ℝ → ℂ`,
  `strongMaximalFunction (d := 1) q (fun t => g (t 0)) (fun _ => x) = maximalFunction q g x`. Agreement **proved**.
- `d = 0`, by `rfl`: the value is `‖g x‖ₑ`. No fallback branch; this is the empty iteration.
- It depends only on the a.e. class of `g`, at **every** point `x` (compiled). This is not obvious, because slices are
  null sets, and it is what lets item 9 hold for every `x`.
- The source *defines* `M_q^S` by iteration. It is not the supremum over axis-parallel rectangles, which many
  readers would expect from the name and which is pointwise smaller. The Lean follows the source.

`DEFINITION_VERDICT: PASS` (all lines `OK` / `N/A_LITERAL`). **Verdict: APPROVE WITH NOTES** (R6).

## 7. `def tensorTransitionKernel` (`K_{𝐡,𝐧}`)

**Re-derived pin: tex:483-486**, display (prodker) at tex:485:

> `K_{\h,\n}(\x,\t)=\prod_{j=1}^dK_{h_j,n_j}(x_j,t_j)`

**Checks.**
- Body exact; the same one-dimensional family `K` is used in every coordinate, as at tex:471 ("a sequence $\{K_n\}$").
  Compiled for `d = 2`. For `d = 0` the empty product is `1`.
- The source introduces this formula with "Consequently $T_{\h,\n}$ has the integral kernel" (tex:483). The formula is
  the definition; the "consequently" is a theorem about `d`-dimensional operators that the batch does not define. R10
  says so in the proposal, but the docstring that will be frozen does not. See F2 and F6.

`DEFINITION_VERDICT: PASS` (all lines `OK` / `N/A_LITERAL`). **Verdict: APPROVE WITH NOTES** (F2, F6).

---

## 8. `theorem transitionOperator_enorm_le`

**Re-derived pin: tex:411-413**; hypotheses from tex:265 and tex:406; constants from tex:215-217:

> "for every $g\in L^q_{\rm loc}(\ZR)$ for which the right hand side is finite. In particular $|T_{h,n}g(x)|\lesssim\gamma^{|h|}\MM_q(g)(x)$. One may take $\gamma=2^{-c}$ with $c=\min\{\delta/2,\,1,\,1/q'\}$."

### Five-bin binder table

| # | Binder (expanded) | Bin | Citation |
|---|---|---|---|
| 1-3 | `{μ δ q : ℝ}` | TYPING (3) | tex:265, tex:406 |
| 4-5 | `0 < μ`, `0 < δ` | SOURCE (2) | tex:265 |
| 6 | `1 < q` | SOURCE | tex:406 |
| 7 | `2 * (q - 1) ≤ δ * q` | SOURCE | tex:406 `q'δ ≥ 2`; equivalence for `q > 1` compiled |
| 8 | `K : ℤ → ℝ → ℝ → ℂ` | TYPING | tex:266-268; R2 |
| 9a-f | `IsAdaptedKernelFamily μ δ K` (six fields) | SOURCE (6) | tex:266-275; R3; audited in Phase 1 |
| 10 | `g : ℝ → ℂ` | TYPING | tex:411 |
| 11 | `AEMeasurable g` | SOURCE | measurability part of `g ∈ L^q_loc`, tex:411 |
| 12 | `n h : ℤ`, `x : ℝ` | SOURCE | tex:409 |

**Counts: SOURCE 12, STANDING 0, TYPING 5, RULED 0, EXCESS 0.** Every hypothesis is a source premise or weaker.

**Quantifier order.** `∃ C` comes after `(μ, δ, q)` and before `K, g, n, h, x`, so `C = C(μ, δ, q)`, as tex:215-217 and
tex:405-414 require. `C ≠ ⊤` excludes the vacuous constant. The exponent is `(-c)·|h|` with `c = min(δ/2, 1, (q-1)/q)`
and `(q-1)/q = 1/q'`, identical to the sealed Lemma 2.3.

### Is it true, including the degenerate cases?

Yes.

1. **`M_q g(x) = ⊤`.** `C ≠ 0` and the power of `2` is positive, so the right side is `⊤`. Nothing is claimed,
   whatever value Lean gives to divergent integrals on the left.
2. **`M_q g(x) < ⊤`.** Then every integral on the left converges, and the source's computation is literal:
   - `M_1 g(x) ≤ M_q g(x) < ⊤`, so `∫ 2^m (1+2^m|x-y|)^{-1-δ} |g(y)| dy ≤ C_δ M_1 g(x) < ⊤`, with `m = n + h`.
   - For `|x-u| ≤ r`, `1 + 2^m|x-y| ≤ (1+2^m r)(1+2^m|u-y|)`. With K1) this bounds `∫ |K_m(u,y)||g(y)| dy` by one finite
     number for all `u ∈ I_{n-1}(x)`, hence also for `u ∈ I_n(x) ⊂ I_{n-1}(x)`. So `𝒰_m g` converges at every such `u`
     and is bounded and integrable on `I_{n-1}(x)`.
   - `(u,y) ↦ K_m(u,y) g(y)` is therefore integrable on `I_k(x) × ℝ` for `k = n, n-1`. Fubini gives (repn).
   - `|T_{h,n} g(x)| ≤ ∫ |K_{h,n}(x,t)||g(t)| dt`, and the kernel half of Lemma 2.3 finishes with the **same** `C`.
3. **`M_q g(x) = 0`.** Then `g = 0` a.e. and both sides are `0`. This is covered by case 2.

Cases 1-3 are compiled: `item8_of_lem23 : Lem23 → Item8`, where `Lem23` was extracted by script from
`Frozen/PointwiseLemma.lean` and `Item8` by script from the proposal. The claim in R8 about item 8 is therefore correct
as written.

```
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS   (one `by sorry`; definitions 1-7 are sorry-free)
PROOF_STATUS: FROZEN_UNPROVED
```
**Verdict: APPROVE WITH NOTES** (F1, F5, F6, F7).

## 9. `theorem tensorTransitionKernel_lintegral_le` (`pointd`)

**Re-derived pin: tex:487-491**, display (pointd) at tex:489:

> `\int_{\ZR^d}\big|K_{\h,\n}(\x,\t)\big|\,|g(\t)|\,d\t\ \lesssim\ \gamma^{\|\h\|_1}\,\MM^S_q(g)(\x)`, "and $q$ is as in \e{qchoice}"

### Five-bin binder table

| # | Binder (expanded) | Bin | Citation |
|---|---|---|---|
| 1 | `(d : ℕ)` | TYPING | tex:471; includes `d = 0` (R9) |
| 2-4 | `{μ δ q : ℝ}` | TYPING (3) | as in item 8 |
| 5-6 | `0 < μ`, `0 < δ` | SOURCE (2) | tex:265 |
| 7 | `1 < q` | SOURCE | tex:464 |
| 8 | `2 * (q - 1) ≤ δ * q` | SOURCE | tex:464 `q'δ ≥ 2` |
| 9 | `K` | TYPING | tex:471 |
| 10a-f | `IsAdaptedKernelFamily μ δ K` (six fields) | SOURCE (6) | tex:471-472 |
| 11 | `g : (Fin d → ℝ) → ℂ` | TYPING | tex:489 |
| 12 | `AEMeasurable g` | SOURCE | implicit in tex:489; carried over from tex:411 |
| 13 | `n h : Fin d → ℤ`, `x : Fin d → ℝ` | SOURCE | tex:477, tex:489 |

**Counts: SOURCE 12, STANDING 0, TYPING 6, RULED 0, EXCESS 0.**

The upper bound `q < min{2,p,p'}` of (qchoice) is **dropped**. That makes the Lean statement stronger than the source's,
and no `p` occurs in (pointd), but no ruling records it (F3).

**Constant and rate.** `C` may depend on `(d, μ, δ, q)`, as tex:215-217 allows. The exponent is `(-c) · Σ_j |h_j|`, that
is `γ^{‖𝐡‖₁}` with the correct sign. Compiled: `2^(-c Σ|h_j|) = ∏_j 2^(-c|h_j|)`.

### Is it true for every `x`, with `g` only `AEMeasurable`?

Yes. Write `x = (x_0, x')`. With coordinate `0` outermost,
`M^S_d g(x) = M_q[ s ↦ M^S_{d-1}(g(s,·))(x') ](x_0)` (compiled as `SM_succ`). Induct on `d`:

1. **Tonelli** in the matching order, `t_0` outermost:
   `∫ |K(x,t)||g(t)| dt = ∫ |K_0(x_0,s)| ( ∫ |K'(x',t')| |g(s,t')| dt' ) ds`.
2. **Induction hypothesis** for a.e. `s`: the inner integral is at most `C₁^{d-1} γ^{…} ψ(s)`, where
   `ψ(s) = M^S_{d-1}(g(s,·))(x')` and `x'` is fixed.
3. **Lemma 2.3 in the variable `s`, applied to `ψ`.** For `d ≥ 2`, `ψ` is itself a maximal function. The result is
   `C₁^d γ^{‖𝐡‖₁} M_q ψ(x_0) = C₁^d γ^{‖𝐡‖₁} M^S_d g(x)`.

Step 3 needs three facts that the sealed Lemma 2.3 does not supply:

- **An `ℝ≥0∞`-valued version of Lemma 2.3**, because `ψ` may be `⊤` and the sealed lemma takes `g : ℝ → ℂ`. It follows
  from the sealed one. If `ψ = ⊤` on a set of positive measure, then `M_q ψ(x_0) = ⊤`. Otherwise `ψ < ⊤` a.e., and the
  lemma applies to `ψ.toReal`.
- **A measurability lemma.** `s` is a *parameter* of the inner maximal function, not its maximal variable, so lower
  semicontinuity does not help. One needs joint measurability of `(s, x') ↦ M^S_{d-1}(Φ(s,·))(x')` for Borel `Φ`. The
  supremum over real endpoints equals the one over rational endpoints, and Tonelli gives each average.
- **Independence of the representative at every point.** Replacing `g` by a Borel function equal to it a.e. leaves
  `M^S_d g(x)` unchanged for all `x`, by Fubini and induction. This is why "every `x`" survives `AEMeasurable`.

**`d = 0`.** `ℝ^0` is a point of measure one, and both sides reduce to `‖g x‖ₑ` with `C = 1` (compiled).

All of this is compiled for every `d`, including `0`: `item9_of_lem23 : Lem23 → Item9`, with constant `C₁^d`.

```
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS
PROOF_STATUS: FROZEN_UNPROVED
```
**Verdict: APPROVE WITH NOTES** (F2, F3, F6).

---

## Rulings R6-R10

- **R6: sound.** "Different orders can give different functions" is true. For `q = 1` and `f` the indicator of
  `[0,1]×[0,1] ∪ [2,3]×[1,2]`, at the point `(3/2, 3)`, coordinate `0` outermost gives `1/3` and coordinate `1`
  outermost gives `4/9` (by hand, and by an exact rational computation on a grid). No later use in tex:493-700 depends
  on the order: (pointd) and the iterated Fefferman–Stein inequality hold for each order.
- **R7: sound.**
- **R8: correct for item 8, incomplete for the definitions** (F4).
- **R9: correct, incomplete** about the range of `q` (F3).
- **R10: honest but not sufficient.** It covers (prodker) as the kernel of `T_{𝐡,𝐧}`. It does not say that the
  *operator* bound in dimension `d` is absent, and the proposal's opening sentence can be read as claiming it (F2).

## Findings

**F1 (medium; needs an author ruling before the freeze). Splitting Lemma 2.3 is not ruled on.**
The manifest entry `pointwise_lemma_v1` has `source_group: paper.l_pointwise`, `mode: NOT_SPLIT` and range
tex:405-414, which contains the "In particular" sentence. Item 8 is a second anchor for the same lemma.
`check_frozen_anchors.py` (the copy read for this audit) rejects two `NOT_SPLIT` entries in one group; choosing another
group name would pass the check but leave `NOT_SPLIT` untrue. Add:

> **R11 — two anchors for Lemma 2.3.** Lemma 2.3 is frozen as two anchors: the kernel bound (point), tex:405-411 with
> the rate of tex:412-413, sealed in Phase 1, and the operator bound, item 8. Both manifest entries use
> `source_group` `paper.l_pointwise`, mode `INDEPENDENT_BY_AUTHOR`, and cite this ruling.

**F2 (medium; text). The scope sentence can be read as more than the batch delivers.**
The opening says "the operator half of Lemma 2.3 and its `d`-dimensional form". The `d`-dimensional form of the
*operator* half, `|T_{𝐡,𝐧} g(𝐱)| ≲ γ^{‖𝐡‖₁} M_q^S g(𝐱)`, is not here, although Proposition P1 uses exactly that form
(tex:549-555). ARCHITECTURE.md also lists "commuting coordinate-wise operators" under Phase 2, and the batch does not
mention that they are missing. Replace the sentence by:

> Phase 2 of ARCHITECTURE.md, in part: the operator half of Lemma 2.3 in one dimension, and the `d`-dimensional form of
> its **kernel** half.

and append to R10:

> Also deferred to Phase 3, and not claimed: the operators `𝒰_𝐧`, `ΔH_𝐧`, `T_{𝐡,𝐧}` on `ℝ^d` and their commutation
> (tex:473-482), and the operator form `|T_{𝐡,𝐧} g| ≲ γ^{‖𝐡‖₁} M_q^S g` used at tex:549-555.

**F3 (low; needs a ruling). The range of `q` in item 9 is wider than the source's.** Append to R9:

> The source takes `q` as in (qchoice), `1 < q < min{2,p,p'}` and `q'δ ≥ 2` (tex:463-466, 491). Item 9 assumes only
> `1 < q` and `q'δ ≥ 2`; no `p` occurs in (pointd), and the statement is stronger than the source's.

**F4 (low; needs a ruling). Off-domain values of items 1-4 are not recorded.** R8 speaks only of item 8. The four
definitions accept every `f : ℝ → ℂ`. Where an integral diverges its value is `0`, and the operators are then not
additive in `f`. Append to R8:

> Items 1-4 are defined for every `f`; a divergent integral has the value `0`. The source uses them only where the
> integrals converge. Every later theorem about these operators other than item 8 must carry a hypothesis that gives
> convergence, such as `f ∈ L^p`.

**F5 (low; text). "Phase 1 plus item 8 is the whole of Lemma 2.3"** is right at the level of statements. It omits two
things: item 8 will be unproved when frozen, and global-review finding 2 asks for a graph node for (repn) as well
before such a claim. Replace by:

> Phase 1 plus item 8 **states** the whole of Lemma 2.3; it may be called formalized only when item 8 is sealed and
> (repn), tex:301-309, has its own graph node (global-review finding 2).

**F6 (low; docstrings, frozen with the declarations).**
- Item 7, add: "That this is the integral kernel of `ΔH_𝐧 ∘ 𝒰_{𝐧+𝐡}` (tex:479-486) is not proved here."
- Item 8, add: "with `γ = 2^{-min{δ/2, 1, 1/q'}}`. The hypothesis `2(q-1) ≤ δq` is `q'δ ≥ 2`, and `(q-1)/q` is `1/q'`.
  When `M_q(g)(x) = ⊤` nothing is claimed; otherwise all the integrals defining `T_{h,n} g(x)` converge."
- Item 9, replace by: "The `d`-dimensional pointwise bound (pointd), tex:487-491:
  `∫ |K_{𝐡,𝐧}(𝐱,𝐭)| |g(𝐭)| d𝐭 ≲ γ^{‖𝐡‖₁} M_q^S(g)(𝐱)` with `γ = 2^{-min{δ/2, 1, 1/q'}}`. This is a bound for the
  product kernel; no `d`-dimensional operator is involved. The source's extra restriction `q < min{2,p,p'}` is not
  needed."

**F7 (low; name, part of the frozen interface).** AGENTS.md asks for Mathlib naming. In the pinned Mathlib the
extended-norm lemmas are spelled `eNorm` with the norm first (`eNorm_convolution_le`,
`eNorm_integral_le_lintegral_eNorm`), and the `enorm` spellings used in the scratch proofs produced deprecation
warnings. Suggested: `transitionOperator_enorm_le` → `eNorm_transitionOperator_le`. The name of item 9 departs from the
same pattern but matches the sealed `transitionKernel_lintegral_le`; keeping the pair parallel is reasonable.

## Question for the author

- Should (repn), tex:302-304, be its own declaration? The source asserts it without proof. The docstring of the sealed
  `transitionKernel` calls that function "the kernel of `ΔH_n ∘ 𝒰_{n+h}`", and nothing in the repository proves this.
  Items 1-4 make it statable for the first time, and item 8's proof goes through it.

## Consumption in Phase 3 (tex:523-563)

Nothing found that blocks it. Compiled checks:

- From item 9, `‖∫ t, K_{𝐡,𝐧}(x,t) f(t)‖ₑ ≤ C γ^{‖𝐡‖₁} M_q^S f(x)` for every `x` and every `f : Lp ℂ p volume` on
  `Fin d → ℝ`. The `AEMeasurable` hypothesis is met by `L^p` classes without choosing a representative.
- The adjoint family `conj K_n(y,x)` satisfies `IsAdaptedKernelFamily` with the same `(μ, δ)`, so the same `C` serves
  `B_𝐡` (tex:537-540).

To plan for: iterating Fefferman–Stein (u41) for `M_q^S` (tex:394) applies it to functions with values in `[0,∞]`, while
the sealed `maximalFunction` takes `ℂ`-valued input. The (u41) draft should either be stated for `ℝ≥0∞`-valued functions
or come with the a.e.-finite reduction used in section 9.

## Source remark (no effect on this batch)

tex:315 says `K_{h,n}(·,t)` is constant on every dyadic interval of length `2^{-n+1}`. It is constant on those of length
`2^{-n}`. On the two halves of `I_{n-1}(x)` it takes the values `(a-b)/2` and `(b-a)/2`, where `a`, `b` are the means of
`K_{n+h}(·,t)` over the halves. The sentence is not used in the proof of Lemma 2.3. The Phase 1 audit (R1) cites it
without this correction.

## Summary of verdicts

| # | Declaration | Verdict |
|---|---|---|
| 1 | `kernelOperator` | APPROVE WITH NOTES (F4) |
| 2 | `haarAverage` | APPROVE WITH NOTES (F4) |
| 3 | `haarDifference` | APPROVE WITH NOTES (F4) |
| 4 | `transitionOperator` | APPROVE WITH NOTES (F4) |
| 5 | `coordMaximalFunction` | APPROVE WITH NOTES (R5, R7) |
| 6 | `strongMaximalFunction` | APPROVE WITH NOTES (R6) |
| 7 | `tensorTransitionKernel` | APPROVE WITH NOTES (F2, F6) |
| 8 | `transitionOperator_enorm_le` | APPROVE WITH NOTES (F1, F5, F6, F7); unproved in the repository |
| 9 | `tensorTransitionKernel_lintegral_le` | APPROVE WITH NOTES (F2, F3, F6); unproved in the repository |

Overall: **PASS**.

## Not checked

- The proof and the seal of Lemma 2.3. Its manifest state changed from `DRAFT_SORRY` to `SEALED` while this audit was
  running. Items 8 and 9 were therefore derived twice: from the frozen *statement* as a hypothesis, which does not
  depend on the seal, and from the compiled export, whose axioms print as `[propext, Classical.choice, Quot.sound]`.
- `IsAdaptedKernelFamily` and the Phase 1 definitions were taken as audited in Phase 1.
- No manifest or guard script was run. The checker read for F1 is the copy in the scratchpad, not the installed one
  that AGENTS.md names.
- The scratch proofs were not reviewed for repository style. The full Mathlib naming guide was not consulted for F7.
- The proposal says no proof work has started. A search of `FourierHaarMultipliers/`, `docs/`, the graph files and the
  scratchpad's `workers/`, `verify/`, `stub/` and `phase2/` found the new names only in the proposal, the probe and this
  audit's own files. The audit's scratch proofs now exist.

## Evidence log

Commands were run from the repository root, with
`LK=<scratch>/bin/lk` and
`W=<scratch>/workers/AUD2`.

- `shasum -a 256 *.tex`; `shasum -a 256 docs/PROPOSAL-PHASE2-2026-12-12.md .../phase2/Probe.lean` → hashes above.
- Python comparison of the fenced Lean block with the probe text from `namespace` on → equal, byte for byte.
- `$LK env lean <scratch>/phase2/Probe.lean` → two `sorry` warnings.
- `$LK env lean $W/Check1.lean` → no errors: fold order for `d = 0, 2, 3`, `d = 1` agreement, slice identity,
  `haarAverage = ⨍`, unfolding of `transitionOperator`, `d = 2` product, exponent identity.
- `$LK env lean $W/Check2.lean` → no errors; `item9_of_lem23` axioms `[propext, Classical.choice, Quot.sound]`.
- `$LK env lean $W/Check3.lean` → no errors; `item8_of_lem23`, same axioms (the file also proves `repn`).
- `$LK env lean $W/Check4.lean` → Lemma 2.3 taken from the compiled export; `item8`, `item9`, `repn`: same axioms.
- `$LK env lean $W/Check5.lean` → no errors: the Phase 3 composition checks, `d = 0`, and the `q'δ ≥ 2` equivalence.
- `$LK env lean $W/Check6.lean` → the proposal's two theorem commands verbatim, with `sorry` replaced by the scratch
  proofs; same axioms.
- Exact rational grid computation in Python for the R6 example → `1/3` and `4/9`.
- Intermediate failing versions of Check1-Check3 were edited until they compiled; no statement was changed in doing so.
- One command also contained a `grep` under `<other account's home>`, which the audit brief puts off limits except through
  `lk`. The permission system refused the whole command, so nothing was read; it was rerun without that part.
- Files written: this report and scratch files in `$W`. No Git changes, no network access, no subagents.

---

## Delta audit (2026-12-12, revised proposal)

- Revised `docs/PROPOSAL-PHASE2-2026-12-12.md`,
  sha256 `c9bd8dcbab770fd13459d02e39289aaf0afeac7bedc77ba32421ae9e6869484b`.
- Revised probe `scratchpad/phase2/Probe.lean`,
  sha256 `2a0309cd94c334847d0aa34862fbec452ab1c9963467c4dc3fc00cb5ae0e6af8`. Source hash unchanged.

**(a) Document and probe.** The Lean block equals the probe from `namespace` to the end of the file, byte for byte. The
probe elaborates with exactly two `sorry` warnings (62:8, 78:8).

**(b) Nothing else changed.** A line diff against the audited text shows only the docstrings of items 7, 8 and 9 and the
rename `transitionOperator_enorm_le` → `eNorm_transitionOperator_le`. With docstrings removed and that name
substituted, old and new code are identical. All verdicts on bodies, types and binders above carry over.

**(c) Findings.** F1 → R11; F2 → opening paragraph and R10; F3 → R9; F4 → R8; F5 → text after the table; F6 → the three
docstrings; F7 → the rename. **All seven are resolved as asked.**

**(d) R11: accurate.** `pointwise_lemma_v1` is `SEALED` and its `split_policy` is the only field that has to change. Two
consequences for the freeze, both checked with the scratchpad copy of `check_frozen_anchors.py`:
- The Phase 1 entry must be edited in the **same** manifest change that adds item 8. Edited alone, the checker fails
  with "INDEPENDENT_BY_AUTHOR requires at least two entries". With both entries the split check passes.
- The manifest hash pinned in the `FROZEN_MANIFEST` line of DEPGRAPH.md has to be refreshed.

**(d) R12: the hypothesis is enough.** The proof in the first audit assumed `M_q g(x) < ∞`, but used it only to get
`M_1 g(x) < ∞`. Redone and compiled: for `0 < μ`, `0 < δ`, `K` adapted, `f` `AEMeasurable` and
`maximalFunction 1 f x ≠ ⊤`,
`transitionOperator K h n f x = ∫ t, transitionKernel K h n x t * f t` for all `n, h`. No `q` is needed. This is the form
item 8 uses.

**F8 (low; text of R12, not blocking).** The proposed hypothesis is narrower than the source. tex:301-304 states (repn)
with no condition on `x`, for operators acting on `L^p` (tex:281). For `f ∈ L^p`, `M_1 f(x)` can be infinite at some points:
`f(t) = |t|^{-1/(2p)}` on `[-1,1]` has `M_1 f(0) = ∞`. (repn) still holds there. Since the theorem is not frozen this can be
fixed when it is stated. Either of these compiled forms covers every `x`:
- `M_1 f(x₀) < ∞` at **one** point `x₀`;
- `∫ |f(t)| (1+|t|)^{-1-δ} dt < ∞`, which follows from `f ∈ L^p` for `1 ≤ p < ∞` (compiled) and for `p = ∞` (by hand, not
  compiled).

Suggested replacement for the last sentence of R12:

> Proposed: prove it as an ordinary theorem with its own graph node, and do not freeze it. Hypotheses: `f` a.e.-measurable
> and `∫ |f(t)| (1+|t|)^{-1-δ} dt < ∞`, which covers every `f ∈ L^p` at every `x`; the case `M_1 f(x) < ∞`, used for
> item 8, is proved alongside it.

If R12 keeps its present form, the graph node should record that it covers only points with `M_1 f(x) < ∞`.

**Evidence** (same `LK` and `W` as above). `$LK env lean .../phase2/Probe.lean`; `$LK env lean $W/Check7.lean` → no errors,
with `repn_M1`, `repn_M1_one_point`, `repn_weight` and `weight_of_Lp` depending on
`[propext, Classical.choice, Quot.sound]`; Python text diff; the checker run on the current manifest (OK) and on a scratch
copy with the R11 edit (the failure quoted above). The installed checker path that AGENTS.md names does not exist on this
machine. Only this section was added; the text above it is unchanged.

Delta verdict: **PASS**, with F8 as a note.
