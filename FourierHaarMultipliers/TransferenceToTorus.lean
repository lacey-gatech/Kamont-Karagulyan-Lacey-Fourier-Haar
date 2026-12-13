-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusMeasure
public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.StepSymbols
public import FourierHaarMultipliers.WeakNorm
import FourierHaarMultipliers.TorusCube
import FourierHaarMultipliers.SchwartzTiles

/-!
# Transference from `ℝ^d` to `𝕋^d`

Support for Theorem T3 (tex:734-741), not in the source; blueprint Section 4
(`docs/BLUEPRINT-PHASE5-2026-12-12.md`).
For a trigonometric polynomial `g` the function `f(x) = g(x) e^{2πi x·h} η(x)`, `h = (1/2,…,1/2)`,
with `η` a band-limited Schwartz function, has Fourier transform supported in the interiors of the
cubes `𝐣 + [0,1)^d`, so a multiplier with a step symbol acts on it coefficientwise. The `L^p`
norms (strong and weak) of the maximal functions on `𝕋^d` are then controlled by those on `ℝ^d`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal SchwartzMap

variable {d : ℕ} {p : ℝ≥0∞}

/-- `x ↦ 1/2` coordinatewise. -/
private noncomputable def halfVec (d : ℕ) : Fin d → ℝ := fun _ => 1 / 2

private theorem invFourier_shift {B : (Fin d → ℝ) → ℂ} (v x : Fin d → ℝ) :
    invFourier (fun ξ => B (ξ - v)) x = planeWave x v * invFourier B x := by
  unfold invFourier
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self (fun ξ => planeWave x ξ * B (ξ - v)) v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [add_sub_cancel_right, planeWave_add_right]
  ring

private theorem tsum_rpow_le {ι : Type*} {q : ℝ} (hq : 1 ≤ q) (a : ι → ℝ≥0∞) {K : ℝ≥0∞}
    (h : ∑' i, a i ≤ K) : ∑' i, a i ^ q ≤ K ^ q := by
  have h1 : ∀ i, a i ^ q ≤ K ^ (q - 1) * a i := fun i => by
    have : a i ^ q = a i ^ (q - 1) * a i := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    rw [this]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow ((le_tsum _ i).trans h) (by linarith)) _
  calc ∑' i, a i ^ q ≤ ∑' i, K ^ (q - 1) * a i := tsum_le_tsum h1
    _ = K ^ (q - 1) * ∑' i, a i := ENNReal.tsum_mul_left
    _ ≤ K ^ (q - 1) * K := mul_le_mul_right h _
    _ = K ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]


private theorem eLpNorm_eq_pow {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [ContinuousENorm E] {μ : Measure α} {F : α → E} (hF : AEStronglyMeasurable F μ)
    (hp0 : p ≠ 0) (hp' : p < ⊤) :
    eLpNorm F p μ = (∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp'.ne hF, eLpNorm'_eq_lintegral_eNorm]

private theorem eLpNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hp0 : p ≠ 0) (hp' : p < ⊤) {c : ℝ≥0∞} {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) :
    eLpNorm (fun x => c * F x) p μ = c * eLpNorm F p μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  rw [eLpNorm_eq_pow (hF.const_mul c).aestronglyMeasurable hp0 hp',
    eLpNorm_eq_pow hF.aestronglyMeasurable hp0 hp']
  simp only [eNorm_eq_self]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul'' _ (hF.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

private theorem eLpNorm_periodic_mul_le (hp1 : 1 ≤ p) (hp' : p < ⊤) (g : UnitAddTorus (Fin d) → ℂ)
    (hg : Continuous g) (w η : (Fin d → ℝ) → ℂ) (hw : ∀ x, ‖w x‖ = 1) (hη : Continuous η)
    (hw' : Measurable w) (K : ℝ≥0∞)
    (hK : ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖η fun i => x i + l i‖ₑ ≤ K) :
    eLpNorm (fun x => g (torusMk x) * w x * η x) p volume ≤
      K * eLpNorm g p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp'.ne hp1
    simpa using this
  have hq0 : 0 < p.toReal := by linarith
  have hgc : Continuous fun x : Fin d → ℝ => g (torusMk x) := hg.comp continuous_torusMk
  have hfm : AEStronglyMeasurable (fun x => g (torusMk x) * w x * η x) volume :=
    ((hgc.aestronglyMeasurable.mul hw'.aestronglyMeasurable).mul hη.aestronglyMeasurable)
  rw [eLpNorm_eq_pow hfm hp0 hp', eLpNorm_eq_pow hg.aestronglyMeasurable hp0 hp']
  set q := p.toReal with hqdef
  have hgm : Measurable fun x : Fin d → ℝ => ‖g (torusMk x)‖ₑ ^ q :=
    (hgc.measurable.eNorm).pow_const q
  have hηm : ∀ l : Fin d → ℤ, Measurable fun x : Fin d → ℝ =>
      ‖η fun i => x i + l i‖ₑ ^ q := fun l =>
    ((hη.comp (continuous_pi fun i => (continuous_apply i).add
      continuous_const)).measurable.eNorm).pow_const q
  have hgt : Measurable fun t : UnitAddTorus (Fin d) => ‖g t‖ₑ ^ q :=
    hg.measurable.eNorm.pow_const q
  have h1 : ∫⁻ x, ‖g (torusMk x) * w x * η x‖ₑ ^ q ≤
      (K ^ q) * ∫⁻ t, ‖g t‖ₑ ^ q ∂torusMeasure d := by
    rw [lintegral_eq_tsum_unitCube]
    have h2 : ∀ l : Fin d → ℤ, ∫⁻ x in unitCube d,
        ‖g (torusMk fun i => x i + l i) * w (fun i => x i + l i) * η fun i => x i + l i‖ₑ ^ q =
        ∫⁻ x in unitCube d, ‖g (torusMk x)‖ₑ ^ q * ‖η fun i => x i + l i‖ₑ ^ q := fun l => by
      refine lintegral_congr fun x => ?_
      have hwe : ‖w fun i => x i + l i‖ₑ = 1 := by
        rw [← ofReal_norm, hw]; simp
      rw [torusMk_add_intCast, eNorm_mul, eNorm_mul, hwe, mul_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    simp only [h2]
    rw [← lintegral_tsum (f := fun l x => ‖g (torusMk x)‖ₑ ^ q * ‖η fun i => x i + l i‖ₑ ^ q)
      fun l => (hgm.mul (hηm l)).aemeasurable.restrict]
    rw [← (measurePreserving_torusMk d).lintegral_comp hgt,
      ← lintegral_const_mul'' _ hgm.aemeasurable.restrict]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_left, mul_comm]
    exact mul_le_mul_left (tsum_rpow_le hq _ (hK x)) _
  calc (∫⁻ x, ‖g (torusMk x) * w x * η x‖ₑ ^ q) ^ (1 / q)
      ≤ ((K ^ q) * ∫⁻ t, ‖g t‖ₑ ^ q ∂torusMeasure d) ^ (1 / q) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = K * (∫⁻ t, ‖g t‖ₑ ^ q ∂torusMeasure d) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]


/-- The extension of a trigonometric polynomial by a band-limited Schwartz function. -/
private theorem invFourier_combo {η : 𝓢(Fin d → ℝ, ℂ)} {B : (Fin d → ℝ) → ℂ}
    (hBi : Integrable B volume) (hηB : ∀ x, η x = invFourier B x)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    invFourier (fun ξ => ∑ j ∈ s, c j * B (ξ - (fun i => (j i : ℝ) + 1 / 2))) x =
      (∑ j ∈ s, c j * UnitAddTorus.mFourier j (torusMk x)) * planeWave x (halfVec d) * η x := by
  rw [invFourier_sum s (fun j _ => (hBi.comp_sub_right _).const_mul (c j))]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [invFourier_smul, invFourier_shift, ← hηB, mFourier_torusMk]
  have : (fun i => (j i : ℝ) + 1 / 2) = (fun i => (j i : ℝ)) + halfVec d := by
    funext i; simp [halfVec]
  rw [this, planeWave_add_right]
  ring

private theorem stepSymbol_mul_shift {B : (Fin d → ℝ) → ℂ} (hBs : ∀ ξ, B ξ ≠ 0 → ∀ i, |ξ i| < 1 / 2)
    (a : (Fin d → ℤ) → ℂ) (j : Fin d → ℤ) (ξ : Fin d → ℝ) :
    stepSymbol a ξ * B (ξ - fun i => (j i : ℝ) + 1 / 2) =
      a j * B (ξ - fun i => (j i : ℝ) + 1 / 2) := by
  by_cases hB : B (ξ - fun i => (j i : ℝ) + 1 / 2) = 0
  · rw [hB]; simp
  · have hfl : floorVec ξ = j := by
      funext i
      have h := abs_lt.mp (hBs _ hB i)
      simp only [Pi.sub_apply] at h
      unfold floorVec
      rw [Int.floor_eq_iff]
      constructor <;> linarith [h.1, h.2]
    unfold stepSymbol
    rw [hfl]


private theorem exists_extension [Fact (1 ≤ p)] {η : 𝓢(Fin d → ℝ, ℂ)} {B : (Fin d → ℝ) → ℂ}
    (hBi : Integrable B volume) (hBs : ∀ ξ, B ξ ≠ 0 → ∀ i, |ξ i| < 1 / 2)
    (hηB : ∀ x, η x = invFourier B x) (a : ℕ → (Fin d → ℤ) → ℂ)
    (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p) (hR : ∀ k, HasSymbol (R k) (stepSymbol (a k)))
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∃ F : LpSpace d p,
      (F : (Fin d → ℝ) → ℂ) =ᵐ[volume]
        (fun x => (∑ j ∈ s, c j * UnitAddTorus.mFourier j (torusMk x)) *
        planeWave x (halfVec d) * η x) ∧
      ∀ k, ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), R k F x =
        (∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j (torusMk x)) * planeWave x (halfVec d) *
          η x := by
  set f : (Fin d → ℝ) → ℂ := fun x => (∑ j ∈ s, c j * UnitAddTorus.mFourier j (torusMk x)) *
    planeWave x (halfVec d) * η x with hf
  have hcont : Continuous f := by
    refine (((continuous_finsetSum _ fun j _ => continuous_const.mul
      ((UnitAddTorus.mFourier j).continuous.comp continuous_torusMk))).mul
      (continuous_planeWave_left _)).mul η.continuous
  have hmem : MemLp f p volume := by
    refine MemLp.of_le_mul (c := ∑ j ∈ s, ‖c j‖) (η.memLp p volume) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hf]
    simp only [norm_mul, norm_planeWave, mul_one]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, mFourier_torusMk, norm_planeWave, mul_one]
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, fun k => ?_⟩
  have hGi : Integrable (fun ξ => ∑ j ∈ s, c j * B (ξ - fun i => (j i : ℝ) + 1 / 2)) volume :=
    integrable_finsetSum _ fun j _ => (hBi.comp_sub_right _).const_mul (c j)
  have hF : ((hmem.toLp f : LpSpace d p) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      invFourier fun ξ => ∑ j ∈ s, c j * B (ξ - fun i => (j i : ℝ) + 1 / 2) := by
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, invFourier_combo hBi hηB]
  filter_upwards [(hR k).ae_eq _ _ hGi hF] with x hx
  rw [hx]
  have : (fun ξ => stepSymbol (a k) ξ * ∑ j ∈ s, c j * B (ξ - fun i => (j i : ℝ) + 1 / 2)) =
      fun ξ => ∑ j ∈ s, (a k j * c j) * B (ξ - fun i => (j i : ℝ) + 1 / 2) := by
    funext ξ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (stepSymbol (a k) ξ) (c j), mul_assoc,
      stepSymbol_mul_shift hBs]
    ring
  rw [this, invFourier_combo hBi hηB]


/-- The common pointwise statement behind both parts of `exists_torus_le_line`. -/
private theorem exists_comparison [Fact (1 ≤ p)] (hp' : p < ⊤) {η : 𝓢(Fin d → ℝ, ℂ)}
    {B : (Fin d → ℝ) → ℂ} (hBi : Integrable B volume)
    (hBs : ∀ ξ, B ξ ≠ 0 → ∀ i, |ξ i| < 1 / 2) (hηB : ∀ x, η x = invFourier B x) {c₀ : ℝ≥0}
    (hcube : ∀ x ∈ unitCube d, (c₀ : ℝ≥0∞) ≤ ‖η x‖ₑ) {K : ℝ≥0}
    (hK : ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖η fun i => x i + l i‖ₑ ≤ K)
    (a : ℕ → (Fin d → ℤ) → ℂ) (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p)
    (hR : ∀ k, HasSymbol (R k) (stepSymbol (a k))) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    ∃ F : LpSpace d p,
      eLpNorm F p volume ≤ K * eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p
        (torusMeasure d) ∧
      ∀ᵐ x ∂(volume.restrict (unitCube d)),
        (c₀ : ℝ≥0∞) * (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j t‖ₑ)
            (torusMk x) ≤ ⨆ k, ‖R k F x‖ₑ := by
  obtain ⟨F, hF, hRF⟩ := exists_extension hBi hBs hηB a R hR s c
  have hp1 : 1 ≤ p := Fact.out
  refine ⟨F, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hF]
    refine eLpNorm_periodic_mul_le hp1 hp'
      (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) ?_ (fun x => planeWave x (halfVec d)) η
      (fun x => norm_planeWave _ _) η.continuous (measurable_planeWave_left _) K hK
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (UnitAddTorus.mFourier j).continuous
  · have hall : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ k, R k F x =
        (∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j (torusMk x)) *
          planeWave x (halfVec d) * η x := ae_all_iff.mpr hRF
    rw [ae_restrict_iff' (measurableSet_unitCube d)]
    filter_upwards [hall] with x hx hxc
    have h2 : (⨆ k, ‖R k F x‖ₑ) = (⨆ k, ‖∑ j ∈ s, a k j * c j *
        UnitAddTorus.mFourier j (torusMk x)‖ₑ) * ‖η x‖ₑ := by
      rw [ENNReal.iSup_mul]
      refine iSup_congr fun k => ?_
      rw [hx k, eNorm_mul, eNorm_mul]
      have : ‖planeWave x (halfVec d)‖ₑ = 1 := by
        rw [← ofReal_norm, norm_planeWave]; simp
      rw [this, mul_one]
    rw [h2]
    exact (mul_le_mul_left (hcube x hxc) _).trans_eq (mul_comm _ _)


private theorem le_of_mul_le (c₀ K : ℝ≥0) (hc₀ : 0 < c₀) (A E X : ℝ≥0∞)
    (h : (c₀ : ℝ≥0∞) * E ≤ A * (K * X)) : E ≤ ((K / c₀ : ℝ≥0) : ℝ≥0∞) * A * X := by
  rw [ENNReal.mul_le_iff_le_inv (by simpa using hc₀.ne') ENNReal.coe_ne_top] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.coe_div hc₀.ne', div_eq_mul_inv]
  ring

/-- Transference from `ℝ^d` to `𝕋^d` for maximal multiplier operators, on trigonometric
polynomials (not in the source; blueprint Section 4). -/
theorem exists_torus_le_line (d : ℕ) [Fact (1 ≤ p)] (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → (Fin d → ℤ) → ℂ) (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p),
      (∀ k, HasSymbol (R k) (stepSymbol (a k))) → ∀ A : ℝ≥0∞,
        ((∀ f : LpSpace d p,
            eLpNorm (fun x => ⨆ k, ‖R k f x‖ₑ) p volume ≤ A * eLpNorm f p volume) →
          ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
            eLpNorm (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j t‖ₑ) p
                (torusMeasure d) ≤
              C * A * eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p
                (torusMeasure d)) ∧
        ((∀ f : LpSpace d p,
            weakNorm (fun x => ⨆ k, ‖R k f x‖ₑ) p volume ≤ A * eLpNorm f p volume) →
          ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
            weakNorm (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j t‖ₑ) p
                (torusMeasure d) ≤
              C * A * eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p
                (torusMeasure d)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨η, B, hBi, hBs, hηB, c₀, hc₀, hcube⟩ := exists_schwartz_bandlimited d
  obtain ⟨K, hK⟩ := exists_tsum_enorm_schwartz_le η
  refine ⟨K / c₀, fun a R hR A => ⟨fun hA s c => ?_, fun hA s c => ?_⟩⟩
  all_goals
    obtain ⟨F, hF1, hF2⟩ := exists_comparison hp' hBi hBs hηB hcube hK a R hR s c
    have hMm : Measurable fun t : UnitAddTorus (Fin d) =>
        ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j t‖ₑ :=
      Measurable.iSup fun k => (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (UnitAddTorus.mFourier j).continuous).measurable.eNorm
    have hMk : Measurable fun x : Fin d → ℝ =>
        (c₀ : ℝ≥0∞) * ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j (torusMk x)‖ₑ :=
      (hMm.comp continuous_torusMk.measurable).const_mul _
  · have h1 := hA F
    refine le_of_mul_le c₀ K hc₀ A _ _ ((?_ : _ ≤ _).trans ((h1.trans (mul_le_mul_right hF1 _))))
    calc (c₀ : ℝ≥0∞) * eLpNorm (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j *
          UnitAddTorus.mFourier j t‖ₑ) p (torusMeasure d)
        = eLpNorm (fun x => (c₀ : ℝ≥0∞) * ⨆ k, ‖∑ j ∈ s, a k j * c j *
          UnitAddTorus.mFourier j (torusMk x)‖ₑ) p (volume.restrict (unitCube d)) := by
          rw [← eLpNorm_comp_measurePreserving (p := p) hMm.aestronglyMeasurable
            (measurePreserving_torusMk d)]
          exact (eLpNorm_const_mul_ennreal (μ := volume.restrict (unitCube d)) hp0 hp'
            (c := (c₀ : ℝ≥0∞)) (hMm.comp continuous_torusMk.measurable).aemeasurable).symm
      _ ≤ eLpNorm (fun x => ⨆ k, ‖R k F x‖ₑ) p (volume.restrict (unitCube d)) :=
          eLpNorm_mono_eNorm_ae hMk.aestronglyMeasurable (by
            filter_upwards [hF2] with x hx
            simpa only [eNorm_eq_self] using hx)
      _ ≤ eLpNorm (fun x => ⨆ k, ‖R k F x‖ₑ) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  · have h1 := hA F
    refine le_of_mul_le c₀ K hc₀ A _ _ ((?_ : _ ≤ _).trans ((h1.trans (mul_le_mul_right hF1 _))))
    calc (c₀ : ℝ≥0∞) * weakNorm (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j *
          UnitAddTorus.mFourier j t‖ₑ) p (torusMeasure d)
        = weakNorm (fun x => (c₀ : ℝ≥0∞) * ⨆ k, ‖∑ j ∈ s, a k j * c j *
          UnitAddTorus.mFourier j (torusMk x)‖ₑ) p (volume.restrict (unitCube d)) := by
          rw [← weakNorm_comp_measurePreserving (measurePreserving_torusMk d) hMm.aemeasurable p]
          exact (weakNorm_const_mul hp1 hp' ENNReal.coe_ne_top _).symm
      _ ≤ weakNorm (fun x => ⨆ k, ‖R k F x‖ₑ) p (volume.restrict (unitCube d)) :=
          weakNorm_mono_ae p hF2
      _ ≤ weakNorm (fun x => ⨆ k, ‖R k F x‖ₑ) p volume :=
          weakNorm_mono_measure _ p Measure.restrict_le_self

end FourierHaarMultipliers
