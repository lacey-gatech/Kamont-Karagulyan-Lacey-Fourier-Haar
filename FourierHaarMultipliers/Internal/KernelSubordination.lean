-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.Frozen.KernelOperator
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import FourierHaarMultipliers.KernelSquareFunction
import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.TensorOperator
import FourierHaarMultipliers.Frozen.TransferenceForward

/-!
# Provider for Corollary `C-smooth`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/KernelSubordination.lean`
(tex:646-657) is proved here (blueprint section 7). The operators `𝒰_𝐧` on `L^p` and their
adjoints `𝒰^T_𝐧` on `L^{p'}` are `kernelL`; the four square function bounds of `IsSubordinate`
come from `eLpNorm_squareFunction_tensorKernelOperator_le` for `(K, p)`, `(K, p')`, `(K^T, p)`,
`(K^T, p')`, the band relations from `bandL_kernelL_of_forall`, and the two norm inequalities
from Theorem T2 (`maximalSum_le_haar`) with the constant `C * B`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The square function of `𝒰_𝐧 F` for `F ∈ L^q`, measured in `L^r`, from the bound for
`tensorKernelOperator`. -/
private lemma eLpNorm_squareFunction_kernelL_le {q r : ℝ≥0∞} [Fact (1 ≤ q)] {μ δ : ℝ}
    {K : ℤ → ℝ → ℝ → ℂ} (hq : 1 < q) (hq' : q < ⊤) (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) {C : ℝ≥0}
    (hC : ∀ g : (Fin d → ℝ) → ℂ, MemLp g r volume →
      eLpNorm (squareFunction fun n => tensorKernelOperator K n g) r volume ≤
        C * eLpNorm g r volume)
    (F : LpSpace d q) (hF : MemLp F r volume) :
    eLpNorm (squareFunction fun n => kernelL q K n F) r volume ≤ C * eLpNorm F r volume :=
  le_trans (eLpNorm_squareFunction_mono r (fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable)
    (fun n => by
      filter_upwards [coeFn_kernelL hq hq' hδ hK n F] with x hx
      rw [hx])) (hC F hF)

/-- A larger constant keeps `IsSubordinate`. -/
private lemma isSubordinate_mono {K : ℤ → ℝ → ℝ → ℂ} {ν : ℕ} {B C : ℝ≥0} {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] {S : LpFamily d p} {S' : LpFamily d p'}
    (h : IsSubordinate K ν B S S') (hBC : B ≤ C) : IsSubordinate K ν C S S' :=
  have hc : (B : ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.2 hBC
  { integral_mul_eq := h.integral_mul_eq
    band_left := h.band_left
    band_right := h.band_right
    square_le := fun f => (h.square_le f).trans (mul_le_mul_left hc _)
    square_le_conj := fun f hf => (h.square_le_conj f hf).trans (mul_le_mul_left hc _)
    adjoint_square_le := fun g hg => (h.adjoint_square_le g hg).trans (mul_le_mul_left hc _)
    adjoint_square_le_conj := fun g => (h.adjoint_square_le_conj g).trans (mul_le_mul_left hc _) }

/-- Corollary `C-smooth` (tex:646-657): the family `𝒰_𝐧` on `L^p`, with the adjoint family
`𝒰^T_𝐧` on `L^{p'}`, is subordinate to `K`, and the maximal bounds transfer from `ℋ*_Λ`. -/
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
              weakLpNorm (maximalSum Λ fun n => U n f) p ≤ C * A * eLpNorm f p volume) :=
  by
  intro d μ δ p p' _ _ _ ν hμ hδ hp hp'
  have hp1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hp2 : p' < ⊤ :=
    lt_top_iff_ne_top.2 ((ENNReal.HolderConjugate.ne_top_iff_ne_one p' p).2 hp.ne')
  obtain ⟨Cp, hCp⟩ := eLpNorm_squareFunction_tensorKernelOperator_le d hμ hδ hp hp'
  obtain ⟨Cq, hCq⟩ := eLpNorm_squareFunction_tensorKernelOperator_le d hμ hδ hp1 hp2
  obtain ⟨C2, hC2⟩ := FourierHaarMultipliers.maximalSum_le_haar d (p' := p') ν hμ hδ hp hp'
  refine ⟨max (max Cp Cq) (C2 * max Cp Cq), fun K hK hband => ?_⟩
  have hKT := hK.transpose
  have hSch : ∀ n : Fin d → ℤ, ∀ j, IsSchurKernel (K (n j)) := fun n j =>
    hK.isSchurKernel hδ (n j)
  have hBp : Cp ≤ max Cp Cq := le_max_left _ _
  have hBq : Cq ≤ max Cp Cq := le_max_right _ _
  have hbl : ∀ (n : Fin d → ℤ) (f : LpSpace d p), (kernelL p K n f : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      bandOperator K ν n (kernelL p K n f) := fun n f => by
    have := coeFn_bandL hp hp' hδ hK ν n (kernelL p K n f)
    rwa [(bandL_kernelL_of_forall hδ hp hp' hK ν hband n f).1] at this
  have hbr : ∀ (n : Fin d → ℤ) (f g : LpSpace d p),
      (g : (Fin d → ℝ) → ℂ) =ᵐ[volume] bandOperator K ν n f →
        kernelL p K n g = kernelL p K n f := fun n f g hg => by
    have hg' : g = bandL p K ν n f :=
      Lp.ext (hg.trans (coeFn_bandL hp hp' hδ hK ν n f).symm)
    rw [hg', (bandL_kernelL_of_forall hδ hp hp' hK ν hband n f).2]
  have hint : ∀ (n : Fin d → ℤ) (f : LpSpace d p) (g : LpSpace d p'),
      ∫ x, kernelL p K n f x * g x = ∫ x, f x * kernelL p' (fun n x y => K n y x) n g x :=
    fun n f g => integral_tensorL_mul hp hp' (hSch n) f g
  have hSubB : IsSubordinate K ν (max Cp Cq) (fun n => kernelL p K n)
      (fun n => kernelL p' (fun n x y => K n y x) n) :=
    { integral_mul_eq := hint
      band_left := hbl
      band_right := hbr
      square_le := fun f =>
        (eLpNorm_squareFunction_kernelL_le hp hp' hδ hK (fun g hg => hCp K hK g hg) f
          (Lp.memLp f)).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hBp) _)
      square_le_conj := fun f hf =>
        (eLpNorm_squareFunction_kernelL_le hp hp' hδ hK (fun g hg => hCq K hK g hg) f
          hf).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hBq) _)
      adjoint_square_le := fun g hg =>
        (eLpNorm_squareFunction_kernelL_le hp1 hp2 hδ hKT (fun g hg => hCp _ hKT g hg) g
          hg).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hBp) _)
      adjoint_square_le_conj := fun g =>
        (eLpNorm_squareFunction_kernelL_le hp1 hp2 hδ hKT (fun g hg => hCq _ hKT g hg) g
          (Lp.memLp g)).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hBq) _) }
  have hCB : ((C2 : ℝ≥0∞) * (max Cp Cq : ℝ≥0)) ≤
      (max (max Cp Cq) (C2 * max Cp Cq) : ℝ≥0) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  refine ⟨fun n => kernelL p K n, fun n => kernelL p' (fun n x y => K n y x) n,
    fun n f => coeFn_kernelL hp hp' hδ hK n f, isSubordinate_mono hSubB (le_max_left _ _),
    fun Λ hΛ A => ?_⟩
  obtain ⟨-, hA⟩ := hC2 K hK _ _ _ hSubB Λ hΛ
  obtain ⟨h1, h2⟩ := hA A
  exact ⟨fun hH f => (h1 hH f).trans (mul_le_mul_left (mul_le_mul_left hCB _) _),
    fun hH f => (h2 hH f).trans (mul_le_mul_left (mul_le_mul_left hCB _) _)⟩

end FourierHaarMultipliers.Internal
