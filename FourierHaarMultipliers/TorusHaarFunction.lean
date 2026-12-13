-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusHaarFunction
public import FourierHaarMultipliers.TorusHaar
public import FourierHaarMultipliers.Frozen.HaarMother

import FourierHaarMultipliers.DyadicIntervalAPI
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Haar system of `[0,1)^d` as functions on `𝕋^d`

Source: tex:728-731. `torusHaarFunction n k` is the product over `j` of `1` if `n_j = 0` and of
the `L^2`-normalized Haar function `h_{n_j-1,k_j}` evaluated at the representative of `x_j` in
`[0,1)` if `n_j ≥ 1`. `ΔH_𝐧 f` is the sum `∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤}` over
`0 ≤ k_j < 2^{n_j-1}` (`torusHaarBlock_eq_sum_torusHaarFunction`), and hence it is self-adjoint
for the pairing `∫ f ḡ` on all of `L^p`, `1 < p < ∞` (`integral_torusHaarBlock_mul_conj_of_lp`).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ}

/-- The one-variable factor of `torusHaarFunction`, as a function of the representative. -/
private noncomputable def lineFun (m k : ℕ) (s : ℝ) : ℝ :=
  if m = 0 then 1 else (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * haarMother ((2 : ℝ) ^ (m - 1) * s - k)

private theorem torusHaarFunction_eq (n k : Fin d → ℕ) (t : UnitAddTorus (Fin d)) :
    torusHaarFunction n k t = ∏ j, lineFun (n j) (k j) (torusRep t j) := rfl

private theorem floor_two_mul' (u : ℝ) :
    (u - ⌊u⌋ < 1 / 2 ∧ ⌊2 * u⌋ = 2 * ⌊u⌋) ∨ (1 / 2 ≤ u - ⌊u⌋ ∧ ⌊2 * u⌋ = 2 * ⌊u⌋ + 1) := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  rcases lt_or_ge (u - ⌊u⌋) (1 / 2) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  · refine Or.inr ⟨h, ?_⟩
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

private theorem haarMother_of_floor_ne {v : ℝ} {k : ℤ} (h : ⌊v⌋ ≠ k) :
    haarMother (v - k) = 0 := by
  have : ¬ (0 ≤ v - k ∧ v - k < 1) := by
    rintro ⟨a, b⟩; exact h (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩)
  unfold haarMother
  have h1 : ¬ (0 ≤ v - k ∧ v - k < 1 / 2) := fun ⟨a, b⟩ => this ⟨a, by linarith⟩
  have h2 : ¬ (1 / 2 ≤ v - k ∧ v - k < 1) := fun ⟨a, b⟩ => this ⟨by linarith, b⟩
  simp only [h1, h2, ↓reduceIte]

private theorem haarMother_floor_lt {v : ℝ} (h : v - ⌊v⌋ < 1 / 2) :
    haarMother (v - ⌊v⌋) = 1 := by
  unfold haarMother
  have h1 : 0 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 / 2 := ⟨by linarith [Int.floor_le v], h⟩
  simp only [h1, and_self, ↓reduceIte]

private theorem haarMother_floor_ge {v : ℝ} (h : 1 / 2 ≤ v - ⌊v⌋) :
    haarMother (v - ⌊v⌋) = -1 := by
  unfold haarMother
  have h1 : ¬ (0 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 / 2) := fun a => absurd a.2 (not_lt.2 h)
  have h2 : 1 / 2 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 := ⟨h, by linarith [Int.lt_floor_add_one v]⟩
  simp only [h1, h2, and_self, ↓reduceIte]

private theorem mother_identity' (u v : ℝ) :
    (if ⌊2 * v⌋ = ⌊2 * u⌋ then (2:ℝ) else 0) - (if ⌊v⌋ = ⌊u⌋ then 1 else 0) =
    haarMother (u - ⌊u⌋) * haarMother (v - ⌊u⌋) := by
  by_cases h : ⌊v⌋ = ⌊u⌋
  · rw [← h]
    rcases floor_two_mul' u with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases floor_two_mul' v with ⟨b, b'⟩ | ⟨b, b'⟩
    · rw [h, haarMother_floor_lt a, ← h, haarMother_floor_lt b, a', b', h]; norm_num
    · rw [h, haarMother_floor_lt a, ← h, haarMother_floor_ge b, a', b', h]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [h, haarMother_floor_ge a, ← h, haarMother_floor_lt b, a', b', h]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [h, haarMother_floor_ge a, ← h, haarMother_floor_ge b, a', b', h]; norm_num
  · have hne : ¬ (⌊2 * v⌋ = ⌊2 * u⌋) := by
      intro h2
      rcases floor_two_mul' u with ⟨-, a'⟩ | ⟨-, a'⟩ <;>
        rcases floor_two_mul' v with ⟨-, b'⟩ | ⟨-, b'⟩ <;> omega
    rw [haarMother_of_floor_ne h, mul_zero]
    simp only [h, hne, ↓reduceIte, sub_zero]

private theorem haarKernel_eq_mother' (n : ℤ) (x y : ℝ) : haarKernel n x y =
    ((((2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) *
        haarMother ((2:ℝ) ^ (n-1) * x - ⌊(2:ℝ) ^ (n-1) * x⌋)) *
     ((2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) *
        haarMother ((2:ℝ) ^ (n-1) * y - ⌊(2:ℝ) ^ (n-1) * x⌋)) : ℝ) : ℂ) := by
  have e2 : (2:ℝ) ^ n = 2 * 2 ^ (n-1) := by
    rw [← zpow_one_add₀ (two_ne_zero' ℝ)]; congr 1; ring
  have e1 : (2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) * (2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) = 2 ^ (n-1) := by
    rw [← Real.rpow_add two_pos, add_halves, Real.rpow_intCast]
  have h := mother_identity' ((2:ℝ) ^ (n-1) * x) ((2:ℝ) ^ (n-1) * y)
  have : haarKernel n x y = (((2:ℝ) ^ (n-1) *
      ((if ⌊2 * ((2:ℝ) ^ (n-1) * y)⌋ = ⌊2 * ((2:ℝ) ^ (n-1) * x)⌋ then (2:ℝ) else 0)
      - (if ⌊(2:ℝ) ^ (n-1) * y⌋ = ⌊(2:ℝ) ^ (n-1) * x⌋ then 1 else 0)) : ℝ) : ℂ) := by
    classical
    unfold haarKernel
    simp only [Set.indicator_apply, mem_dyadicInterval_iff_floor_eq]
    rw [e2, mul_assoc, mul_assoc]
    split_ifs <;> push_cast <;> ring
  rw [this, h, ← e1]
  congr 1; ring

/-- On `[0,1)`, the kernel of `U_m` is the sum of the products of the Haar factors. -/
private theorem torusLineKernel_eq_sum (m : ℕ) {s y : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    torusLineKernel m s y =
      ∑ k ∈ Finset.range (2 ^ (m - 1)), (lineFun m k s : ℂ) * lineFun m k y := by
  cases m with
  | zero =>
    rw [torusLineKernel_zero]
    unfold unitKernel
    rw [dyadicInterval_zero_of_mem hs, Set.indicator_of_mem hy]
    simp [lineFun]
  | succ m =>
    have h2 : (0:ℝ) < 2 ^ m := by positivity
    have f0 : 0 ≤ ⌊(2:ℝ) ^ m * s⌋ := Int.floor_nonneg.2 (mul_nonneg h2.le hs.1)
    have f1 : ⌊(2:ℝ) ^ m * s⌋ < 2 ^ m := by
      rw [Int.floor_lt]; push_cast; nlinarith [hs.2]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le f0
    have hk' : k < 2 ^ m := by rw [hk] at f1; exact_mod_cast f1
    rw [torusLineKernel_of_ne_zero (Nat.succ_ne_zero m)]
    rw [Finset.sum_eq_single k]
    · rw [haarKernel_eq_mother']
      simp only [lineFun, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have e : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [e, zpow_natCast, hk]
      push_cast
      simp only [add_sub_cancel_right]
    · intro b _ hb
      have : lineFun (m+1) b s = 0 := by
        simp only [lineFun, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have := haarMother_of_floor_ne (v := (2:ℝ)^m * s) (k := (b:ℤ))
          (by rw [hk]; exact_mod_cast hb.symm)
        push_cast at this
        rw [this, mul_zero]
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_range.2 (by simpa using hk')) h

private theorem measurable_haarMother : Measurable haarMother := by
  unfold haarMother
  refine Measurable.ite (measurableSet_Ico (a := (0:ℝ)) (b := 1/2)) measurable_const ?_
  exact Measurable.ite (measurableSet_Ico (a := (1/2:ℝ)) (b := 1)) measurable_const
    measurable_const

private theorem abs_haarMother_le (x : ℝ) : |haarMother x| ≤ 1 := by
  unfold haarMother; split_ifs <;> simp

private theorem measurable_lineFun (m k : ℕ) : Measurable (lineFun m k) := by
  unfold lineFun
  split_ifs
  · exact measurable_const
  · exact measurable_const.mul
      (measurable_haarMother.comp ((measurable_const.mul measurable_id).sub_const _))

private theorem exists_abs_lineFun_le (m k : ℕ) : ∃ C : ℝ, ∀ s, |lineFun m k s| ≤ C := by
  refine ⟨max 1 ((2 : ℝ) ^ (((m : ℝ) - 1) / 2)), fun s => ?_⟩
  unfold lineFun
  split_ifs
  · simp
  · rw [abs_mul, abs_of_pos (by positivity)]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_of_le_one_right (by positivity) (abs_haarMother_le _)

private theorem measurable_torusHaarFunction (n k : Fin d → ℕ) :
    Measurable (torusHaarFunction n k) := by
  have : torusHaarFunction n k = fun t => ∏ j, lineFun (n j) (k j) (torusRep t j) := rfl
  rw [this]
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_lineFun _ _).comp ((measurable_pi_apply j).comp measurable_torusRep)

private theorem exists_norm_torusHaarFunction_le (n k : Fin d → ℕ) :
    ∃ C : ℝ, ∀ t, ‖(torusHaarFunction n k t : ℂ)‖ ≤ C := by
  choose C hC using fun j => exists_abs_lineFun_le (n j) (k j)
  refine ⟨∏ j, C j, fun t => ?_⟩
  rw [Complex.norm_real, torusHaarFunction_eq, Real.norm_eq_abs, Finset.abs_prod]
  gcongr with j _
  exact hC j _

private theorem integrable_torusHaarFunction_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (n k : Fin d → ℕ)
    (f : TorusLp d p) :
    Integrable (fun y => (torusHaarFunction n k y : ℂ) * f y) (torusMeasure d) := by
  obtain ⟨C, hC⟩ := exists_norm_torusHaarFunction_le n k
  exact ((Lp.memLp f).integrable Fact.out).bdd_mul
    (Complex.measurable_ofReal.comp (measurable_torusHaarFunction n k)).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-- The pointwise form of the Haar expansion of the kernel integral at a point `x` of the cube. -/
private theorem tensorIntegral_torusLineKernel_eq_sum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (n : Fin d → ℕ) (f : TorusLp d p) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    tensorIntegral (fun j => torusLineKernel (n j))
      ((unitCube d).indicator fun x => f (torusMk x)) x =
    ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
      (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
        torusHaarFunction n k (torusMk x) := by
  have hint : ∀ k : Fin d → ℕ,
      Integrable (fun y => (torusHaarFunction n k y : ℂ) * f y) (torusMeasure d) :=
    fun k => integrable_torusHaarFunction_mul n k f
  have hrep : ∀ k, torusHaarFunction n k (torusMk x) = ∏ j, lineFun (n j) (k j) (x j) := by
    intro k
    rw [torusHaarFunction_eq, torusRep_torusMk_of_mem hx]
  unfold tensorIntegral
  have e1 : ∀ y, (∏ j, torusLineKernel (n j) (x j) (y j)) *
      (unitCube d).indicator (fun x => f (torusMk x)) y = (unitCube d).indicator (fun y =>
        (fun t => ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (torusHaarFunction n k (torusMk x) : ℂ) * ((torusHaarFunction n k t : ℂ) * f t))
          (torusMk y)) y := by
    intro y
    by_cases hy : y ∈ unitCube d
    · simp only [Set.indicator_of_mem hy]
      rw [Finset.prod_congr rfl fun j _ => torusLineKernel_eq_sum (n j) (hx j) (hy j),
        Finset.prod_univ_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrep, torusHaarFunction_eq, torusRep_torusMk_of_mem hy, Finset.prod_mul_distrib]
      push_cast; ring
    · simp only [Set.indicator_of_notMem hy, mul_zero]
  simp only [e1]
  rw [integral_indicator (measurableSet_unitCube d)]
  have hG : Integrable (fun t => ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
      (torusHaarFunction n k (torusMk x) : ℂ) * ((torusHaarFunction n k t : ℂ) * f t))
      (torusMeasure d) := integrable_finsetSum _ fun k _ => (hint k).const_mul _
  have e2 := integral_map (μ := volume.restrict (unitCube d))
    (measurePreserving_torusMk d).measurable.aemeasurable
    (f := fun t => ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
      (torusHaarFunction n k (torusMk x) : ℂ) * ((torusHaarFunction n k t : ℂ) * f t))
    (by rw [(measurePreserving_torusMk d).map_eq]; exact hG.aestronglyMeasurable)
  rw [← e2, (measurePreserving_torusMk d).map_eq,
    integral_finsetSum _ fun k _ => (hint k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, mul_comm]

/-- `ΔH_𝐧` is the projection onto the span of the `𝐧`-th Haar block of `[0,1)^d`
(tex:728-731): `0 ≤ k_j < 2^{n_j-1}` if `n_j ≥ 1`, and `k_j = 0` if `n_j = 0`. -/
theorem torusHaarBlock_eq_sum_torusHaarFunction {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) (n : Fin d → ℕ) (f : TorusLp d p) :
    torusHaarBlock n f =ᵐ[torusMeasure d] fun x =>
      ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
        (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) * torusHaarFunction n k x := by
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) :=
    fun j => isSchurKernel_torusLineKernel _
  have h1 : haarPlusL p n (torusExt f) =ᵐ[volume] tensorIntegral (fun j => torusLineKernel (n j))
      ((unitCube d).indicator fun x => f (torusMk x)) :=
    (coeFn_tensorL hp hp' hk _).trans
      (Filter.EventuallyEq.of_eq (tensorIntegral_congr_ae _ (coeFn_torusExt f)))
  have h2 := (measurePreserving_torusRep d).quasiMeasurePreserving.ae (ae_restrict_of_ae h1)
  filter_upwards [torusHaarBlock_ae_eq hp hp' n f, h2] with t ht1 ht2
  rw [ht1]
  refine ht2.trans ?_
  rw [tensorIntegral_torusLineKernel_eq_sum n f (torusRep_mem t), torusMk_torusRep]

/-- `ΔH_𝐧` is self-adjoint for the pairing `∫ f ḡ` on `L^p(𝕋^d)`, `1 < p < ∞`
(tex:728-731); no `L^2` hypothesis is needed because the Haar functions are bounded and the sum
over `𝐤` is finite. -/
theorem integral_torusHaarBlock_mul_conj_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) (n : Fin d → ℕ) (f g : TorusLp d p) :
    ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
      ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d := by
  have hfg : ∀ k : Fin d → ℕ, Integrable (fun t => (torusHaarFunction n k t : ℂ) * conj (g t))
      (torusMeasure d) := by
    intro k
    obtain ⟨C, hC⟩ := exists_norm_torusHaarFunction_le n k
    have hgc : Integrable (fun t => conj (g t)) (torusMeasure d) :=
      (Lp.memLp g).star.integrable Fact.out
    exact hgc.bdd_mul
      (Complex.measurable_ofReal.comp (measurable_torusHaarFunction n k)).aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hff : ∀ k : Fin d → ℕ, Integrable (fun t => f t * (torusHaarFunction n k t : ℂ))
      (torusMeasure d) := fun k => by
    simpa only [mul_comm] using integrable_torusHaarFunction_mul n k f
  have e1 : ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
      ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
        (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
          ∫ t, (torusHaarFunction n k t : ℂ) * conj (g t) ∂torusMeasure d := by
    have : ∀ᵐ t ∂torusMeasure d, torusHaarBlock n f t * conj (g t) =
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
            ((torusHaarFunction n k t : ℂ) * conj (g t)) := by
      filter_upwards [torusHaarBlock_eq_sum_torusHaarFunction hp hp' n f] with t ht
      rw [ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae this, integral_finsetSum _ fun k _ => (hfg k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have e2 : ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d =
      ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
        conj (∫ y, (torusHaarFunction n k y : ℂ) * g y ∂torusMeasure d) *
          ∫ t, f t * (torusHaarFunction n k t : ℂ) ∂torusMeasure d := by
    have : ∀ᵐ t ∂torusMeasure d, f t * conj (torusHaarBlock n g t) =
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          conj (∫ y, (torusHaarFunction n k y : ℂ) * g y ∂torusMeasure d) *
            (f t * (torusHaarFunction n k t : ℂ)) := by
      filter_upwards [torusHaarBlock_eq_sum_torusHaarFunction hp hp' n g] with t ht
      rw [ht, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
    rw [integral_congr_ae this, integral_finsetSum _ fun k _ => (hff k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [e1, e2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have c1 : ∫ t, (torusHaarFunction n k t : ℂ) * conj (g t) ∂torusMeasure d =
      conj (∫ y, (torusHaarFunction n k y : ℂ) * g y ∂torusMeasure d) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [map_mul, Complex.conj_ofReal]
  rw [c1, mul_comm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact mul_comm _ _

end FourierHaarMultipliers
