-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import FourierHaarMultipliers.MaximalFunctionAPI
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Approximate-identity bound by the maximal function

Source: tex:427-432. A kernel with `L¹`-normalized power decay at scale
`2 ^ (-m)`, namely `t ↦ 2 ^ m / (1 + 2 ^ m * |x - t|) ^ (1 + δ)` with
`δ > 0`, is an integrable approximate identity: its `lintegral` against
`‖g‖ₑ` is at most a constant (depending only on `δ`) times the
Hardy–Littlewood maximal function `maximalFunction 1 g x` (tex:381-385).

The proof is the standard annular decomposition: on the ball
`|x - t| < 2 ^ (-m)` the kernel is at most `2 ^ m`, on the annulus
`2 ^ (j - 1 - m) ≤ |x - t| < 2 ^ (j - m)` it is at most
`2 ^ m * 2 ^ (-(j - 1) * (1 + δ))`, each ball integral of `‖g‖ₑ` is
controlled by its length times `maximalFunction 1 g x`, and the resulting
geometric series `∑ 2 ^ (-j * δ)` converges because `δ > 0`.

The constant produced is explicit:
`C = ENNReal.ofReal (2 ^ (2 + δ)) * (1 - ENNReal.ofReal (2 ^ (-δ)))⁻¹`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

/-- The radius `2 ^ (j - m)` of the `j`-th ball at scale `2 ^ (-m)`. -/
private noncomputable def rad (m : ℤ) (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) - (m : ℝ))

/-- The open ball of radius `rad m j` about `x`. -/
private noncomputable def ball (m : ℤ) (x : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ioo (x - rad m j) (x + rad m j)

/-- The annular decomposition of `ℝ` subordinate to the balls `ball m x j`:
the innermost ball, then the successive differences. -/
private noncomputable def annulus (m : ℤ) (x : ℝ) : ℕ → Set ℝ
  | 0 => ball m x 0
  | j + 1 => ball m x (j + 1) \ ball m x j

private theorem rad_pos (m : ℤ) (j : ℕ) : 0 < rad m j :=
  Real.rpow_pos_of_pos two_pos _

private theorem measurableSet_annulus (m : ℤ) (x : ℝ) (j : ℕ) :
    MeasurableSet (annulus m x j) := by
  cases j with
  | zero => exact measurableSet_Ioo
  | succ k => exact measurableSet_Ioo.diff measurableSet_Ioo

private theorem annulus_subset_Ioo (m : ℤ) (x : ℝ) (j : ℕ) :
    annulus m x j ⊆ Set.Ioo (x - rad m j) (x + rad m j) := by
  cases j with
  | zero => exact subset_rfl
  | succ k => exact Set.sdiff_subset

private theorem ball_subset_iUnion_annulus (m : ℤ) (x : ℝ) (j : ℕ) :
    ball m x j ⊆ ⋃ i, annulus m x i := by
  induction j with
  | zero => exact fun t ht => Set.mem_iUnion.mpr ⟨0, ht⟩
  | succ k ih =>
    intro t ht
    by_cases hk : t ∈ ball m x k
    · exact ih hk
    · exact Set.mem_iUnion.mpr ⟨k + 1, ht, hk⟩

private theorem iUnion_annulus (m : ℤ) (x : ℝ) :
    (⋃ j, annulus m x j) = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (|x - t| * (2 : ℝ) ^ (m : ℝ))
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast n.lt_two_pow_self.le
  have hlt : |x - t| < rad m n := by
    simp only [rad]
    rw [Real.rpow_sub two_pos, lt_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    exact hn.trans_le hn2
  have h1 : x - t ≤ |x - t| := le_abs_self _
  have h2 : t - x ≤ |x - t| := by rw [abs_sub_comm]; exact le_abs_self _
  refine ball_subset_iUnion_annulus m x n ?_
  simp only [ball, Set.mem_Ioo]
  constructor <;> linarith

/-- Decay estimate for the kernel: whenever `2 ^ e` is below the shifted
distance `1 + 2 ^ μ * d`, the kernel value at distance `d` is at most
`2 ^ (μ - e * (1 + δ))`. -/
private theorem kernel_le {δ : ℝ} (hδ : 0 < δ) {μ d e : ℝ}
    (he : (2 : ℝ) ^ e ≤ 1 + (2 : ℝ) ^ μ * d) :
    (2 : ℝ) ^ μ / (1 + (2 : ℝ) ^ μ * d) ^ (1 + δ) ≤ (2 : ℝ) ^ (μ - e * (1 + δ)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hexp : (0 : ℝ) ≤ 1 + δ := by linarith
  have hpow : (2 : ℝ) ^ (e * (1 + δ)) ≤ (1 + (2 : ℝ) ^ μ * d) ^ (1 + δ) := by
    rw [Real.rpow_mul h2.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h2.le e) he hexp
  calc (2 : ℝ) ^ μ / (1 + (2 : ℝ) ^ μ * d) ^ (1 + δ)
      ≤ (2 : ℝ) ^ μ / (2 : ℝ) ^ (e * (1 + δ)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg h2.le μ)
          (Real.rpow_pos_of_pos h2 _) hpow
    _ = (2 : ℝ) ^ (μ - e * (1 + δ)) := (Real.rpow_sub h2 _ _).symm

/-- On the `j`-th annulus the kernel is at most
`2 ^ (m - (j - 1) * (1 + δ))`. -/
private theorem kernel_le_on_annulus {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (x : ℝ)
    {j : ℕ} {t : ℝ} (ht : t ∈ annulus m x j) :
    (2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ) ≤
      (2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have habs : (0 : ℝ) ≤ |x - t| := abs_nonneg _
  cases j with
  | zero =>
    have h0 : (2 : ℝ) ^ (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (m : ℝ) * |x - t| := by
      rw [Real.rpow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg h2.le _) habs)
    refine (kernel_le hδ h0).trans ?_
    rw [Real.rpow_le_rpow_left_iff one_lt_two]
    push_cast
    linarith
  | succ k =>
    have ht' : t ∈ ball m x (k + 1) \ ball m x k := ht
    have hrk : rad m k ≤ |x - t| := by
      by_contra hcon
      rw [not_le] at hcon
      have h1 : x - t ≤ |x - t| := le_abs_self _
      have h2' : t - x ≤ |x - t| := by rw [abs_sub_comm]; exact le_abs_self _
      refine ht'.2 ?_
      simp only [ball, Set.mem_Ioo]
      constructor <;> linarith
    have hk : (2 : ℝ) ^ (k : ℝ) ≤ 1 + (2 : ℝ) ^ (m : ℝ) * |x - t| := by
      have hid : (2 : ℝ) ^ (m : ℝ) * rad m k = (2 : ℝ) ^ (k : ℝ) := by
        simp only [rad]
        rw [← Real.rpow_add h2]
        congr 1
        ring
      calc (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ (m : ℝ) * rad m k := hid.symm
        _ ≤ (2 : ℝ) ^ (m : ℝ) * |x - t| :=
            mul_le_mul_of_nonneg_left hrk (Real.rpow_nonneg h2.le _)
        _ ≤ 1 + (2 : ℝ) ^ (m : ℝ) * |x - t| := le_add_of_nonneg_left zero_le_one
    refine (kernel_le hδ hk).trans_eq ?_
    congr 1
    push_cast
    ring

/-- The per-annulus constant times the ball length collapses to one term of
a geometric series with ratio `2 ^ (-δ)`. -/
private theorem const_calc (δ : ℝ) (m : ℤ) (j : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ)) * (2 * rad m j) =
      (2 : ℝ) ^ ((2 : ℝ) + δ) * ((2 : ℝ) ^ (-δ)) ^ j := by
  have h2 : (0 : ℝ) < 2 := two_pos
  simp only [rad]
  rw [show (2 : ℝ) * (2 : ℝ) ^ ((j : ℝ) - (m : ℝ)) =
      (2 : ℝ) ^ (1 + ((j : ℝ) - (m : ℝ))) by rw [Real.rpow_add h2, Real.rpow_one],
    ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul h2.le,
    ← Real.rpow_add h2, ← Real.rpow_add h2]
  congr 1
  ring

/-- **Approximate-identity estimate** (tex:427-432): the `L¹`-normalized
kernel `t ↦ 2 ^ m / (1 + 2 ^ m * |x - t|) ^ (1 + δ)` with power decay
`δ > 0` at scale `2 ^ (-m)` integrates `‖g‖ₑ` to at most a constant,
depending only on `δ`, times the Hardy–Littlewood maximal function
`maximalFunction 1 g x` (tex:381-385). The constant is
`ENNReal.ofReal (2 ^ (2 + δ)) * (1 - ENNReal.ofReal (2 ^ (-δ)))⁻¹`. -/
theorem lintegral_enorm_mul_decay_le_maximalFunction {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ (m : ℤ) (x : ℝ) (g : ℝ → ℂ),
      (∫⁻ t, ENNReal.ofReal ((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |x - t|) ^ (1 + δ)) *
        ‖g t‖ₑ) ≤ C * maximalFunction 1 g x := by
  have hρ1 : ENNReal.ofReal ((2 : ℝ) ^ (-δ)) < 1 :=
    ENNReal.ofReal_lt_one.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ≠ 0 := fun h =>
    not_le.mpr hρ1 (tsub_eq_zero_iff_le.mp h)
  refine ⟨ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-δ)))⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
      (ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hsub)
  intro m x g
  simp only [← Real.rpow_intCast 2 m]
  have key : ∀ j : ℕ,
      (∫⁻ t in annulus m x j,
        ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ)) *
          ‖g t‖ₑ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) * ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ j *
        maximalFunction 1 g x := by
    intro j
    have hrpos : 0 < rad m j := rad_pos m j
    calc (∫⁻ t in annulus m x j,
          ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ)) *
            ‖g t‖ₑ)
        ≤ ∫⁻ t in annulus m x j,
            ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ))) * ‖g t‖ₑ :=
          setLIntegral_mono' (measurableSet_annulus m x j) fun t ht =>
            mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (kernel_le_on_annulus hδ m x ht)) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ))) *
            ∫⁻ t in annulus m x j, ‖g t‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ))) *
            (ENNReal.ofReal (2 * rad m j) * maximalFunction 1 g x) := by
          refine mul_le_mul_right ?_ _
          have h := setLIntegral_le_maximalFunction_of_subset g
            (annulus_subset_Ioo m x j) (sub_lt_self x hrpos) (lt_add_of_pos_right x hrpos)
          rwa [show x + rad m j - (x - rad m j) = 2 * rad m j by ring] at h
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - ((j : ℝ) - 1) * (1 + δ)) * (2 * rad m j)) *
            maximalFunction 1 g x := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_assoc]
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) * ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ j *
            maximalFunction 1 g x := by
          rw [const_calc δ m j, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
            ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  calc (∫⁻ t,
        ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ)) *
          ‖g t‖ₑ)
      = ∫⁻ t in ⋃ j, annulus m x j,
          ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ)) *
            ‖g t‖ₑ := by
        rw [iUnion_annulus m x, setLIntegral_univ]
    _ ≤ ∑' j, ∫⁻ t in annulus m x j,
          ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ) / (1 + (2 : ℝ) ^ (m : ℝ) * |x - t|) ^ (1 + δ)) *
            ‖g t‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ j * maximalFunction 1 g x :=
        tsum_le_tsum key
    _ = (∑' j, ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ j) * maximalFunction 1 g x :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + δ)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-δ)))⁻¹ * maximalFunction 1 g x := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end FourierHaarMultipliers
