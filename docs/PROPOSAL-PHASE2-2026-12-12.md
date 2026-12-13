# PROPOSAL — Phase 2 freeze batch (2026-12-12)

**Status: APPROVED by the author on 2026-12-12, frozen and sealed the same day.**
The statements were shown to the author in the Claude Code session of that date,
with the question whether to freeze the two theorems and seven definitions with
rulings R6-R12. The answer was: "approved, freeze them and continue with Phase 2".
The approved version of this file had sha256
`d1381c474315deceb2fff646e9fa3e810449c3f789f506fc5ff13d85c274a730`;
only this status paragraph has changed since. The "Initial state" column below is
the state at approval. Seal audit: SEAL-AUDIT-PHASE2-2026-12-12.md. Phase 2 of [docs/ARCHITECTURE.md](ARCHITECTURE.md),
in part: the operator half of Lemma 2.3 in one dimension, and the
`d`-dimensional form of its **kernel** half.

Independent statement audit: [docs/AUDIT-PHASE2-2026-12-12.md](AUDIT-PHASE2-2026-12-12.md),
verdict PASS. This version applies its findings F1-F7 (rulings, prose,
docstrings, and the name of item 8; no type or body changed). The auditor
derived items 8 and 9 from Lemma 2.3 in scratch files, so both are known to be
true as stated.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.

| # | Declaration | Kind | Source pin | Initial state |
|---|---|---|---|---|
| 1 | `kernelOperator` (`𝒰_n`) | def | tex:277-280 | frozen definition |
| 2 | `haarAverage` (`H_n`) | def | tex:285-289 | frozen definition |
| 3 | `haarDifference` (`ΔH_n`) | def | tex:285-289 | frozen definition |
| 4 | `transitionOperator` (`T_{h,n}`) | def | tex:291-293 | frozen definition |
| 5 | `coordMaximalFunction` (`M_q` in `x_j`) | def | tex:381-387 | frozen definition |
| 6 | `strongMaximalFunction` (`M_q^S`) | def | tex:385-387 | frozen definition |
| 7 | `tensorTransitionKernel` (`K_{𝐡,𝐧}`) | def | tex:483-486 | frozen definition |
| 8 | `eNorm_transitionOperator_le` | theorem | tex:411-413 | `DRAFT_SORRY`, quarantined |
| 9 | `tensorTransitionKernel_lintegral_le` (`pointd`) | theorem | tex:487-491 | `DRAFT_SORRY`, quarantined |

Item 8 is the "In particular" sentence of Lemma 2.3, left out of Phase 1 on
purpose (PROPOSAL-PHASE1, global-review finding 2). Phase 1 plus item 8
**states** the whole of Lemma 2.3; it may be called formalized only when item 8
is sealed and (repn), tex:301-309, has its own graph node. Neither theorem needs
any external input.

## Rulings requested

R1–R5 of Phase 1 carry over. New:

- **R6 — order of iteration in `M_q^S`.** The source says "iterating the
  one-dimensional operators `M_q` in each coordinate" (tex:385-387) without an
  order, and different orders can give different functions. Proposed:
  coordinate `0` outermost, coordinate `d-1` applied first.
- **R7 — `ℝ≥0∞`-valued iteration.** The inner operators produce values in
  `[0,∞]`, so `coordMaximalFunction` acts on `ℝ≥0∞`-valued functions and
  `strongMaximalFunction` starts from `‖g‖ₑ`.
- **R8 — divergent integrals.** Lean assigns `0` to a divergent Bochner
  integral. This cannot hide a false case of item 8: if `M_q g(x) < ∞` then all
  the integrals defining `T_{h,n} g(x)` converge, and otherwise the right side
  is `⊤`. Items 1-4 are defined for every `f`. The source uses them only where
  the integrals converge, so every later theorem about these operators other
  than item 8 must carry a hypothesis that gives convergence, such as `f ∈ L^p`.
- **R9 — constants.** In item 9, `C` is chosen after `(d, μ, δ, q)` and before
  `K, g, n, h, x` (tex:215-217). The rate is the explicit `γ` of Lemma 2.3, and
  `d = 0` is allowed (a trivial true case). The source takes `q` as in
  (qchoice), `1 < q < min{2,p,p'}` and `q'δ ≥ 2` (tex:463-466, 491). Item 9
  assumes only `1 < q` and `q'δ ≥ 2`; no `p` occurs in (pointd), and the
  statement is stronger than the source's.
- **R10 — `K_{𝐡,𝐧}` is defined by the product formula (prodker).** That it is
  the kernel of `ΔH_𝐧 ∘ 𝒰_{𝐧+𝐡}` on `ℝ^d` (tex:479-486) is a statement about the
  `d`-dimensional operators, whose `L^p` carrier is a Phase 3 decision; it is
  **not** claimed here. Also deferred to Phase 3, and not claimed: the operators
  `𝒰_𝐧`, `ΔH_𝐧`, `T_{𝐡,𝐧}` on `ℝ^d` and their commutation (tex:473-482), and the
  operator form `|T_{𝐡,𝐧} g| ≲ γ^{‖𝐡‖₁} M_q^S g` used at tex:549-555.
- **R11 — two anchors for Lemma 2.3.** Lemma 2.3 is frozen as two anchors: the
  kernel bound (point), tex:405-411 with the rate of tex:412-413, sealed in
  Phase 1, and the operator bound, item 8. Both manifest entries use
  `source_group` `paper.l_pointwise`, mode `INDEPENDENT_BY_AUTHOR`, and cite
  this ruling. (This edits the `split_policy` field of the sealed Phase 1 entry;
  its statement and bytes do not change.)
- **R12 — (repn), tex:302-304.** The source asserts `T_{h,n} f = ∫ K_{h,n} f`
  without proof. Proposed: prove it as an ordinary theorem with its own graph
  node, and do not freeze it. Hypotheses: `f` a.e.-measurable and
  `∫ |f(t)| (1+|t|)^{-1-δ} dt < ∞`, which covers every `f ∈ L^p` at every `x`;
  the case `M_1 f(x) < ∞`, used for item 8, is proved alongside it.

## Exact commands

Copied by script from the elaborated probe; the only diagnostics are the two
intended `sorry` warnings. At the freeze each declaration gets its own file.

```lean
namespace FourierHaarMultipliers

open scoped ENNReal

/-- The kernel operators `𝒰_n` of display (y26), tex:277-280:
`𝒰_n f(x) = ∫ K_n(x,y) f(y) dy`. -/
noncomputable def kernelOperator (K : ℤ → ℝ → ℝ → ℂ) (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, K n x y * f y

/-- The Haar averaging operators `H_n` of display (r15), tex:285-289: the mean
value of `f` over the dyadic interval `I_n(x)`, whose length is `2^{-n}`. -/
noncomputable def haarAverage (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 : ℝ) ^ n • ∫ t in dyadicInterval n x, f t

/-- The Haar difference operators `ΔH_n = H_n - H_{n-1}` of display (r15),
tex:285-289. -/
noncomputable def haarDifference (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  haarAverage n f x - haarAverage (n - 1) f x

/-- The transition operators `T_{h,n} = ΔH_n ∘ 𝒰_{n+h}` of display (Thn),
tex:291-293. -/
noncomputable def transitionOperator (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  haarDifference n (kernelOperator K (n + h) f) x

/-- The one-dimensional operator `M_q` of (r24) acting in the variable `x_j` of
a function on `ℝ^d`, with values in `ℝ≥0∞` so that it can be iterated
(tex:381-387). -/
noncomputable def coordMaximalFunction {d : ℕ} (q : ℝ) (j : Fin d)
    (φ : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x j) (_ : x j < b),
    ((ENNReal.ofReal (b - a))⁻¹ *
      ∫⁻ t in Set.Ioo a b, φ (Function.update x j t) ^ q) ^ (1 / q)

/-- The strong maximal operator `M_q^S` (tex:385-387): the one-dimensional
operators `M_q` iterated in each coordinate, coordinate `0` outermost. -/
noncomputable def strongMaximalFunction {d : ℕ} (q : ℝ) (g : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℝ≥0∞ :=
  (List.finRange d).foldr (coordMaximalFunction q) (fun t => ‖g t‖ₑ)

/-- The product kernel `K_{𝐡,𝐧}(𝐱,𝐭) = ∏_j K_{h_j,n_j}(x_j,t_j)` of display
(prodker), tex:483-486. That this is the integral kernel of `ΔH_𝐧 ∘ 𝒰_{𝐧+𝐡}`
(tex:479-486) is not proved here. -/
noncomputable def tensorTransitionKernel {d : ℕ} (K : ℤ → ℝ → ℝ → ℂ) (h n : Fin d → ℤ)
    (x t : Fin d → ℝ) : ℂ :=
  ∏ j, transitionKernel K (h j) (n j) (x j) (t j)

/-- Second conclusion of Lemma 2.3 (tex:411-413, the sentence "In particular"):
`|T_{h,n} g(x)| ≲ γ^{|h|} M_q(g)(x)` with `γ = 2^{-min{δ/2, 1, 1/q'}}`. The
hypothesis `2(q-1) ≤ δq` is `q'δ ≥ 2`, and `(q-1)/q` is `1/q'`. When
`M_q(g)(x) = ⊤` nothing is claimed; otherwise all the integrals defining
`T_{h,n} g(x)` converge. -/
theorem eNorm_transitionOperator_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            ‖transitionOperator K h n g x‖ₑ ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x := by
  sorry

/-- The `d`-dimensional pointwise bound (pointd), tex:487-491:
`∫ |K_{𝐡,𝐧}(𝐱,𝐭)| |g(𝐭)| d𝐭 ≲ γ^{‖𝐡‖₁} M_q^S(g)(𝐱)` with
`γ = 2^{-min{δ/2, 1, 1/q'}}`. This is a bound for the product kernel; no
`d`-dimensional operator is involved. The source's extra restriction
`q < min{2,p,p'}` is not needed. -/
theorem tensorTransitionKernel_lintegral_le :
    ∀ (d : ℕ) {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : (Fin d → ℝ) → ℂ), AEMeasurable g →
          ∀ (n h : Fin d → ℤ) (x : Fin d → ℝ),
            (∫⁻ t, ‖tensorTransitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^
                  (-(min (δ / 2) (min 1 ((q - 1) / q))) * ∑ j, |((h j : ℤ) : ℝ)|) *
                strongMaximalFunction q g x := by
  sorry

end FourierHaarMultipliers
```
