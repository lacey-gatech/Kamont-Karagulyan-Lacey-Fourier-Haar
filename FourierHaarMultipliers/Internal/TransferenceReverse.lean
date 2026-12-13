-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsDilationCovariant
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import FourierHaarMultipliers.Frozen.HaarBlockDecay
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.LpDilation
import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.TransferenceSeries

/-!
# Provider for Theorem T2, reverse inequalities

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TransferenceReverse.lean`
(tex:580-585, blueprint section 6), by `reverse_core` of `TransferenceSeries`; the uniform
multiplier bound of `S` is the forward estimate `forward_core`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal

/-- **Theorem T2, the reverse inequalities** (tex:580-585), provider of the frozen
`FourierHaarMultipliers.haar_le_maximalSum`. Same argument with `A'_𝐡`, the resolution
`∑ S_𝐧 = I`, the uniform multiplier bound of `S` (a by-product of the forward argument) and the
shifts `Λ_{-𝐡}` (`reverse_core`). -/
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
  intro d μ δ p p' _ _ _ ν hμ hδ hp hp'
  obtain ⟨γ, hγ0, hγ1, hP⟩ := FourierHaarMultipliers.exists_haarBlock_sum_decay (p' := p') hδ hp hp'
  obtain ⟨C1, hC1⟩ := hP d ν hμ
  obtain ⟨Cm, hCm0, hCm⟩ := norm_tsum_smul_haarL_le d hp hp'
  obtain ⟨c, hc, hcg⟩ := exists_two_rpow_eq_zpow (d := d) hγ0 hγ1
  obtain ⟨CZ, hZ⟩ := maximal_le_of_hasSum_shift d hp' hc
  have hsum := summable_zpow_sum_abs (d := d) hγ0 hγ1
  refine ⟨CZ * C1.toNNReal, fun K hK B S S' hS hSS hres hdil Λ hΛ A0 => ?_⟩
  obtain ⟨A, A', hA, hA', hn⟩ :=
    exists_haarL_decay_operators hp hp' C1.toNNReal (Real.le_coe_toNNReal C1) hγ0 S
      (hC1 K hK B S S' hS)
  have hw : Summable fun h : Fin d → ℤ => (C1.toNNReal * B : ℝ) * γ ^ ∑ j, |h j| :=
    hsum.mul_left _
  have hCS := fun lam hlam f => forward_core hp hp' hCm0 hCm S A hA hw
    (fun h => by simpa only [mul_assoc, NNReal.coe_mul] using (hn h).1) lam hlam f
  have hCS0 : 0 ≤ Cm * ∑' h : Fin d → ℤ, (C1.toNNReal * B : ℝ) * γ ^ ∑ j, |h j| :=
    mul_nonneg hCm0 (tsum_nonneg fun h => by positivity)
  have hrev := fun lam hlam f => reverse_core hCS0 S
    (fun lam' hlam' f' => ⟨(hCS lam' hlam' f').1, (hCS lam' hlam' f').2.2⟩) hSS hres A' hA' hw
    (fun h => by simpa only [mul_assoc, NNReal.coe_mul] using (hn h).2) lam hlam f
  constructor
  all_goals
    intro hA0 f
    have hgn : ∀ h, ‖A' h f‖ₑ ≤ ((C1.toNNReal * B : ℝ≥0) * ‖f‖ₑ : ℝ≥0∞) *
        (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) := by
      intro h
      calc ‖A' h f‖ₑ ≤ ‖A' h‖ₑ * ‖f‖ₑ := (A' h).le_opENorm f
        _ ≤ ENNReal.ofReal (C1.toNNReal * B * γ ^ ∑ j, |h j|) * ‖f‖ₑ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hn h).2
        _ = _ := by
          rw [hcg]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
          simp only [ENNReal.ofReal_coe_nnreal]
          rw [ENNReal.coe_mul]
          ring
    have hv : ∀ k, HasSum
        (fun h => ∑' n, Λ k (n + (Equiv.neg (Fin d → ℤ)) h) • S n (A' h f))
        (∑' n, Λ k n • haarL p n f) := fun k => (hrev (Λ k) (hΛ k) f).2
    simp only [haarBlock_eq_haarL hp hp']
  · have hA1 : ∀ h (f' : LpSpace d p), eLpNorm
        (maximalSum (fun k n => Λ k (n + h)) fun n => S n f') p volume ≤
        A0 * eLpNorm f' p volume := fun h f' =>
      IsDilationCovariant.eLpNorm_maximalSum_shift hp' hdil Λ (A := A0) hA0 h f'
    refine ((hZ S Λ (Equiv.neg _) (fun h => A' h f) _ A0 _ hgn hv).1 hA1).trans ?_
    rw [← Lp.eNorm_def]
    refine le_of_eq ?_
    push_cast
    ring
  · have hA1 : ∀ h (f' : LpSpace d p), weakLpNorm
        (maximalSum (fun k n => Λ k (n + h)) fun n => S n f') p ≤
        A0 * eLpNorm f' p volume := fun h f' =>
      IsDilationCovariant.weakLpNorm_maximalSum_shift hp' hdil Λ (A := A0) hA0 h f'
    refine ((hZ S Λ (Equiv.neg _) (fun h => A' h f) _ A0 _ hgn hv).2 hA1).trans ?_
    rw [← Lp.eNorm_def]
    refine le_of_eq ?_
    push_cast
    ring

end FourierHaarMultipliers.Internal
