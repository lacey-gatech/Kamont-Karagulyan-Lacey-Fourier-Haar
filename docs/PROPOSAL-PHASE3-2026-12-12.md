# PROPOSAL — Phase 3 freeze batch (2026-12-12)

**Status: APPROVED by the author on 2026-12-12 ("Approve and prove"), as the text with
sha256 `d592bba609e94a96244e2a7a5e6eebd79a1d3aaf3262fb73383aaeea82e1c1d5`, and frozen the
same day.** Only this paragraph has changed since: putting back its first
sentences, "Status: DRAFT, awaiting author approval. Nothing below is frozen, and no proof / of it
is in the library." (line break at the slash, bold as here), reproduces that hash. Audited by an independent reader
([AUDIT-PHASE3-2026-12-12.md](AUDIT-PHASE3-2026-12-12.md), PASS WITH FINDINGS); all six
findings are applied below. Scope: Section 3 of the paper, tex:470-667:
Proposition P1, Theorem T2, Corollary C-smooth.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.
Proof plan: [BLUEPRINT-PHASE3-2026-12-12.md](BLUEPRINT-PHASE3-2026-12-12.md), refereed in
[BLUEPRINT-REVIEW-PHASE3-2026-12-12.md](BLUEPRINT-REVIEW-PHASE3-2026-12-12.md). The plan
uses no external input: neither Fefferman-Stein (u41), nor (y21), nor (y27) is
assumed. Sections 1-4 of the plan (dimension one) are proved in the library:
`MaximalTheorem`, `PositiveKernel`, `TransitionVectorBound`, `DyadicAverage`,
`TwoPointInequality`, `HaarSquareFunction`, `HaarLittlewoodPaley`.

| # | Declaration | Kind | Source pin |
|---|---|---|---|
| 1 | `LpSpace`, `LpFamily` | abbreviations | tex:498-499 |
| 2 | `tensorHaarDifference` (`ΔH_𝐧`) | def | tex:477-479 |
| 3 | `haarBlock` (`ΔH_𝐧` on `L^p`) | def | tex:201-202, 477-479 |
| 4 | `tensorKernelOperator` (`𝒰_𝐧`) | def | tex:472-477 |
| 5 | `bandOperator` (`𝒰^±_𝐧`) | def | tex:493-497 |
| 6 | `squareFunction` | def | tex:503-506 |
| 7 | `IsSubordinate` (Definition `subord`) | structure (Prop) | tex:498-508 |
| 8 | `IsDilationCovariant` | def (Prop) | tex:509-511 |
| 9 | `maximalSum` (`S*_Λ`, `ℋ*_Λ`) | def | tex:221-226, 579 |
| 10 | `weakLpNorm` (`L^{p,∞}`) | def | tex:228-231 |
| 11 | `hasSum_haarBlock` | theorem | tex:211-214 |
| 12 | `exists_haarBlock_sum_decay` (P1) | theorem | tex:523-535 |
| 13 | `maximalSum_le_haar` (T2, forward) | theorem | tex:571-579 |
| 14 | `haar_le_maximalSum` (T2, reverse) | theorem | tex:580-585 |
| 15 | `exists_isSubordinate_tensorKernelOperator` (C-smooth) | theorem | tex:646-657 |

On approval, items 1-10 become frozen definitions (the structure pinned by its
signature) and items 11-15 quarantined `DRAFT_SORRY` anchors, until proved.

## Rulings requested

R1-R12 carry over. New:

- **R13 — carrier.** `ℝ^d` is `Fin d → ℝ` with Lebesgue measure, as in Phase 2,
  and an operator on `L^p(ℝ^d)` is a continuous linear map of Mathlib's
  `Lp ℂ p volume`. `d = 0` is allowed and harmless.
- **R14 — `ΔH_𝐧`** is the composition of the one-dimensional operators in the
  separate variables (tex:477-479), not the projection onto a Haar block
  (tex:201-202). That the two agree is not claimed.
- **R15 — adjoints.** `S*_𝐧` enters as a family `S'` on `L^{p'}` with
  `∫ (S_𝐧 f) g = ∫ f (S'_𝐧 g)`, without complex conjugation. It determines `S'`
  uniquely; the conjugated adjoint has the same norms. For `1 < p < ∞` every bounded
  family `S` has such an `S'` (Riesz representation), so asking for it restricts
  nothing; whoever applies the theorems must supply it.
- **R16 — (S2) at the exponent `r ≠ p`.** `S_𝐧` is given on `L^p` only, so (S2) at
  `r = p'` is asked for `f ∈ L^p ∩ L^{p'}`, and likewise for the adjoints.
  (The proofs need only `S` at `p` and `S*` at `p'`.)
- **R17 — the constant of (S2)** is an explicit parameter `B`. P1 and T2 hold with
  `C · B`, `C` depending on `d, p, μ, δ, ν` only. Without `B` the statements
  would be false: `{c S_𝐧}` still satisfies (S1).
- **R18 — infinite sums** are unconditional sums in `L^p`, and their convergence is
  a conclusion (items 11, 12, 13), not a hypothesis. The paper reduces to finite
  arrays (tex:517-521); items 13 and 14 are stated for every array with `|λ| ≤ 1`.
  Item 11 does not state `ΔH_𝐦ΔH_𝐧 = δ_{𝐦𝐧}ΔH_𝐧` or (y21); both belong to the proof.
- **R19 — operator norms.** "`‖S*_Λ‖ ≲ ‖ℋ*_Λ‖`" is: every `A ∈ [0,∞]` that bounds
  `ℋ*_Λ` gives the bound `C·B·A` for `S*_Λ`.
- **R20 — `γ` in P1** is some constant in `(0,1)` depending on `(δ,p)` only. This is
  weaker than the source, which takes the constant of Lemma 2.3, i.e. `2^{-1/q'}`
  for the chosen admissible `q`. Every later use needs only `γ < 1`; the size of
  `γ` is mentioned once more, in Remark `sharpconst` (tex:959-960). The planned
  proof gives `2^{-1/q'}` for admissible `q` with `q'δ ≥ 4`; a version of P1 with
  that explicit rate is in AUDIT-PHASE3-2026-12-12.md, F2.
- **R21 — orthogonal projections.** "Mutually orthogonal projections with `∑ S_𝐧 = I`"
  is `S_𝐦 S_𝐧 = δ_{𝐦𝐧} S_𝐧` and `∑ S_𝐧 f = f` in `L^p`.
- **R22 — C-smooth without K6).** Hypothesis K6) (tex:650) follows from K1)-K3), so it
  is omitted and the statement is stronger. K5) is asked on `L^p(ℝ)` for the one
  `p` in the statement. The source names no space for K5). `𝒰_n𝒰_n^± - 𝒰_n` is
  an integral operator bounded on every `L^r`, so K5) on one `L^r`, `1 ≤ r < ∞`, gives
  it on all (not proved here). The two norm inequalities of the corollary
  (tex:654-656) are part of item 15; they follow from item 13 applied to the family `U`.

## Lean block

```lean
namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The complex space `L^p(ℝ^d)`. -/
abbrev LpSpace (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (volume : Measure (Fin d → ℝ))

/-- A family `{S_𝐧}`, `𝐧 ∈ ℤ^d`, of bounded operators on `L^p(ℝ^d)`. -/
abbrev LpFamily (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type :=
  (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p

/-- `ΔH_𝐧` on `ℝ^d`: the composition of the one-dimensional `ΔH_{n_j}` acting in the
variables `x_j` (tex:477-479), the first variable outermost. -/
noncomputable def tensorHaarDifference (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  (List.finRange d).foldr
    (fun j g x => haarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f

/-- `ΔH_𝐧 f` as an element of `L^p(ℝ^d)`. The value `0` in the second case
is not used for `1 < p < ∞`; this is the first claim of `hasSum_haarBlock`. -/
noncomputable def haarBlock {p : ℝ≥0∞} (n : Fin d → ℤ) (f : LpSpace d p) : LpSpace d p :=
  open scoped Classical in
  if hf : MemLp (tensorHaarDifference n f) p volume then hf.toLp _ else 0

/-- `𝒰_𝐧 f(𝐱) = ∫ K_𝐧(𝐱,𝐲) f(𝐲) d𝐲` with `K_𝐧(𝐱,𝐲) = ∏ K_{n_j}(x_j,y_j)` (tex:472-477). -/
noncomputable def tensorKernelOperator (K : ℤ → ℝ → ℝ → ℂ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y, (∏ j, K (n j) (x j) (y j)) * f y

/-- The band sum `𝒰^±_𝐧 = ∑_{‖𝐣‖_∞ ≤ ν} 𝒰_{𝐧+𝐣}` (tex:494-497). -/
noncomputable def bandOperator (K : ℤ → ℝ → ℝ → ℂ) (ν : ℕ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν,
    tensorKernelOperator K (n + i) f x

/-- The square function `(∑_𝐧 |F_𝐧|²)^{1/2}`, with values in `[0,∞]` (tex:503-506). -/
noncomputable def squareFunction (F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ℝ≥0∞ :=
  (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Definition `subord` (tex:498-508). The family `S` on `L^p` is subordinate to the kernel
family `K` with band `ν`; `S'` is its family of adjoints on `L^{p'}` for the pairing `∫ f g`,
and `B` is the constant of (S2). That `p`, `p'` are conjugate and that `K` satisfies K1)-K4)
is not part of the structure; the theorems assume it. -/
structure IsSubordinate (K : ℤ → ℝ → ℝ → ℂ) (ν : ℕ) (B : ℝ≥0) {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] (S : LpFamily d p) (S' : LpFamily d p') : Prop where
  integral_mul_eq : ∀ n (f : LpSpace d p) (g : LpSpace d p'),
    ∫ x, S n f x * g x = ∫ x, f x * S' n g x
  band_left : ∀ n (f : LpSpace d p), S n f =ᵐ[volume] bandOperator K ν n (S n f)
  band_right : ∀ n (f g : LpSpace d p), g =ᵐ[volume] bandOperator K ν n f → S n g = S n f
  square_le : ∀ f : LpSpace d p,
    eLpNorm (squareFunction fun n => S n f) p volume ≤ B * eLpNorm f p volume
  square_le_conj : ∀ f : LpSpace d p, MemLp f p' volume →
    eLpNorm (squareFunction fun n => S n f) p' volume ≤ B * eLpNorm f p' volume
  adjoint_square_le : ∀ g : LpSpace d p', MemLp g p volume →
    eLpNorm (squareFunction fun n => S' n g) p volume ≤ B * eLpNorm g p volume
  adjoint_square_le_conj : ∀ g : LpSpace d p',
    eLpNorm (squareFunction fun n => S' n g) p' volume ≤ B * eLpNorm g p' volume

/-- Dilation covariance `S_{𝐧+𝐡} σ_𝐡 = σ_𝐡 S_𝐧`, `σ_𝐡 f(𝐱) = f(2^{h_1}x_1,…,2^{h_d}x_d)`
(tex:509-510). -/
def IsDilationCovariant {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : LpFamily d p) : Prop :=
  ∀ (n h : Fin d → ℤ) (f g : LpSpace d p),
    g =ᵐ[volume] (fun x => f fun j => (2 : ℝ) ^ h j * x j) →
      S (n + h) g =ᵐ[volume] fun x => S n f fun j => (2 : ℝ) ^ h j * x j

/-- The maximal function `sup_k |∑_𝐧 λ_k(𝐧) u_𝐧|` of a sequence `u` in `L^p` (tex:221-226,
579); the inner sum is the unconditional sum in `L^p`. With `u_𝐧 = S_𝐧 f` it is `S*_Λ f`, with
`u_𝐧 = ΔH_𝐧 f` it is `ℋ*_Λ f`. -/
noncomputable def maximalSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (Λ : ℕ → (Fin d → ℤ) → ℂ)
    (u : (Fin d → ℤ) → LpSpace d p) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k, ‖(∑' n, Λ k n • u n : LpSpace d p) x‖ₑ

/-- The quasi-norm of weak `L^p`: `sup_t t |{F > t}|^{1/p}`. -/
noncomputable def weakLpNorm (F : (Fin d → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal)

/-- Unconditional convergence of Haar multiplier series in `L^p`, `1 < p < ∞`, and
`∑_𝐧 ΔH_𝐧 = I` (tex:211-214). -/
theorem hasSum_haarBlock :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ f : LpSpace d p,
      (∀ n, (haarBlock n f : LpSpace d p) =ᵐ[volume] tensorHaarDifference n f) ∧
      HasSum (fun n => haarBlock n f) f ∧
      ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → Summable fun n => lam n • haarBlock n f := by
  sorry

/-- Proposition P1 (tex:523-535). -/
theorem exists_haarBlock_sum_decay :
    ∀ {δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p'],
      0 < δ → 1 < p → p < ⊤ →
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ,
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A A' : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
            (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A' f)) ∧
            ‖A‖ + ‖A'‖ ≤ C * B * γ ^ ∑ j, |h j| := by
  sorry

/-- Theorem T2, (main) and (main-weak) (tex:571-579). -/
theorem maximalSum_le_haar :
    ∀ (d : ℕ) {μ δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
      [ENNReal.HolderConjugate p p'] (ν : ℕ), 0 < μ → 0 < δ → 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
        ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
          (∀ k f, Summable fun n => Λ k n • S n f) ∧
          ∀ A : ℝ≥0∞,
            ((∀ f : LpSpace d p,
                eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
              ∀ f : LpSpace d p,
                eLpNorm (maximalSum Λ fun n => S n f) p volume ≤
                  C * B * A * eLpNorm f p volume) ∧
            ((∀ f : LpSpace d p,
                weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
              ∀ f : LpSpace d p,
                weakLpNorm (maximalSum Λ fun n => S n f) p ≤ C * B * A * eLpNorm f p volume) := by
  sorry

/-- Theorem T2, the reverse inequalities for a dilation covariant resolution of the identity
(tex:580-585). -/
theorem haar_le_maximalSum :
    ∀ (d : ℕ) {μ δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
      [ENNReal.HolderConjugate p p'] (ν : ℕ), 0 < μ → 0 < δ → 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
        (∀ m n f, S m (S n f) = if m = n then S n f else 0) →
        (∀ f, HasSum (fun n => S n f) f) → IsDilationCovariant S →
        ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => S n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
                C * B * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => S n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤
                C * B * A * eLpNorm f p volume) := by
  sorry

/-- Corollary `C-smooth` (tex:646-657), without hypothesis K6): `{𝒰_𝐧}` is subordinate to
itself, and `𝒰*_Λ` is bounded by `ℋ*_Λ` in the strong and in the weak norm. -/
theorem exists_isSubordinate_tensorKernelOperator :
    ∀ (d : ℕ) {μ δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
      [ENNReal.HolderConjugate p p'] (ν : ℕ), 0 < μ → 0 < δ → 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      (∀ n (f : ℝ → ℂ), MemLp f p volume →
        kernelOperator K n (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) f x)
            =ᵐ[volume] kernelOperator K n f ∧
        (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) (kernelOperator K n f) x)
            =ᵐ[volume] kernelOperator K n f) →
      ∃ (U : LpFamily d p) (U' : LpFamily d p'),
        (∀ n f, U n f =ᵐ[volume] tensorKernelOperator K n f) ∧ IsSubordinate K ν C U U' ∧
        ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => U n f) p volume ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => U n f) p ≤ C * A * eLpNorm f p volume) := by
  sorry

end FourierHaarMultipliers
```
