-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.Frozen.IsDilationCovariant
public import FourierHaarMultipliers.Frozen.LpFamily

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Operations on operators with a symbol

Source: Blueprint section 0 (`docs/BLUEPRINT-PHASE4-2026-12-12.md`), items "Modulation",
"Series" and "Dilation", used in the proof of Theorem T1 (tex:670-711); dilation covariance is
tex:509-511 and the reproducing identity of the sharp blocks is tex:693-696. Also the
product formula for sums over `ℤ^d` of products of nonnegative sequences.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

section Operations

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem planeWave_add (x a b : Fin d → ℝ) :
    planeWave x (a + b) = planeWave x a * planeWave x b := by
  unfold planeWave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

omit [Fact (1 ≤ p)] in
private theorem memLp_modulate (a : Fin d → ℝ) (f : LpSpace d p) :
    MemLp (fun x => planeWave x a * f x) p volume :=
  (Lp.memLp f).of_le_mul (c := 1)
    ((continuous_planeWave_left a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by rw [norm_mul, norm_planeWave, one_mul])

private noncomputable def modulateLp (a : Fin d → ℝ) (f : LpSpace d p) : LpSpace d p :=
  (memLp_modulate a f).toLp _

omit [Fact (1 ≤ p)] in
private theorem coeFn_modulateLp (a : Fin d → ℝ) (f : LpSpace d p) :
    modulateLp a f =ᵐ[volume] fun x => planeWave x a * f x :=
  (memLp_modulate a f).coeFn_toLp

omit [Fact (1 ≤ p)] in
private theorem modulateLp_add (a : Fin d → ℝ) (f g : LpSpace d p) :
    modulateLp a (f + g) = modulateLp a f + modulateLp a g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_modulateLp a (f + g), Lp.coeFn_add (modulateLp a f) (modulateLp a g),
    coeFn_modulateLp a f, coeFn_modulateLp a g, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

omit [Fact (1 ≤ p)] in
private theorem modulateLp_smul (a : Fin d → ℝ) (c : ℂ) (f : LpSpace d p) :
    modulateLp a (c • f) = c • modulateLp a f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_modulateLp a (c • f), Lp.coeFn_smul c (modulateLp a f),
    coeFn_modulateLp a f, Lp.coeFn_smul c f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [Fact (1 ≤ p)] in
private theorem norm_modulateLp (a : Fin d → ℝ) (f : LpSpace d p) :
    ‖modulateLp a f‖ ≤ 1 * ‖f‖ := by
  have : eLpNorm (modulateLp a f) p volume = eLpNorm f p volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_modulateLp a f] with x hx
    rw [hx, norm_mul, norm_planeWave, one_mul]
  rw [one_mul, Lp.norm_def, Lp.norm_def, this]

/-- Multiplication by the character `e^{2πi a·x}` on `L^p(ℝ^d)`. Body free, pinned by
`coeFn_modulate`. -/
noncomputable def modulate (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Fin d → ℝ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  LinearMap.mkContinuous
    { toFun := modulateLp a
      map_add' := modulateLp_add a
      map_smul' := modulateLp_smul a } 1 (norm_modulateLp a)

/-- `M_a f(x) = e^{2πi a·x} f(x)` almost everywhere (blueprint section 0, "Modulation"; used at
tex:693-696). -/
theorem coeFn_modulate (a : Fin d → ℝ) (f : LpSpace d p) :
    modulate p a f =ᵐ[volume] fun x => planeWave x a * f x :=
  coeFn_modulateLp a f

private theorem planeWave_mul_invFourier (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    planeWave x a * invFourier g x = invFourier (fun ξ => g (ξ - a)) x := by
  unfold invFourier
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self (fun ξ => planeWave x ξ * g (ξ - a)) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [add_sub_cancel_right, planeWave_add]
  ring

/-- Conjugating by the modulation `M_a` translates the symbol: `M_a T M_{-a}` has symbol
`m(· - a)`. -/
theorem HasSymbol.modulate_comp {T : LpSpace d p →L[ℂ] LpSpace d p} {m : (Fin d → ℝ) → ℂ}
    (hT : HasSymbol T m) (a : Fin d → ℝ) :
    HasSymbol ((modulate p a).comp (T.comp (modulate p (-a)))) fun ξ => m (ξ - a) := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  refine ⟨hT.measurable.comp (measurable_id.sub_const a), ⟨C, fun ξ => hC _⟩, ?_⟩
  intro f g hg hfg
  have h1 : modulate p (-a) f =ᵐ[volume] invFourier fun ξ => g (ξ + a) := by
    filter_upwards [coeFn_modulate (-a) f, hfg] with x hx hx'
    rw [hx, hx', planeWave_mul_invFourier]
    simp only [sub_neg_eq_add]
  have h2 := hT.ae_eq _ _ (hg.comp_add_right a) h1
  filter_upwards [coeFn_modulate a (T (modulate p (-a) f)), h2] with x hx hx2
  simp only [ContinuousLinearMap.comp_apply]
  rw [hx, hx2, planeWave_mul_invFourier]
  unfold invFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [sub_add_cancel]

end Operations

section Series

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem coeFn_finset_sum {ι : Type*} (F : ι → LpSpace d p) (s : Finset ι) :
    (∑ n ∈ s, F n : LpSpace d p) =ᵐ[volume] fun x => ∑ n ∈ s, F n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ n ∈ s, F n), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private theorem integrable_planeWave_mul (x : Fin d → ℝ) {g : (Fin d → ℝ) → ℂ}
    (hg : Integrable g volume) {m : (Fin d → ℝ) → ℂ} (hm : Measurable m) {C : ℝ}
    (hb : ∀ ξ, ‖m ξ‖ ≤ C) : Integrable (fun ξ => planeWave x ξ * (m ξ * g ξ)) volume := by
  refine (hg.norm.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (continuous_planeWave_right x).aestronglyMeasurable.mul
      (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · rw [norm_mul, norm_planeWave, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

private theorem sum_invFourier (g : (Fin d → ℝ) → ℂ) (hg : Integrable g volume)
    {ι : Type*} (s : Finset ι) (m : ι → (Fin d → ℝ) → ℂ) (hm : ∀ n, Measurable (m n))
    (hb : ∀ n, ∃ C : ℝ, ∀ ξ, ‖m n ξ‖ ≤ C) (x : Fin d → ℝ) :
    ∑ n ∈ s, invFourier (fun ξ => m n ξ * g ξ) x =
      invFourier (fun ξ => (∑ n ∈ s, m n ξ) * g ξ) x := by
  unfold invFourier
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Finset.sum_mul, Finset.mul_sum]
  · intro n _
    obtain ⟨C, hC⟩ := hb n
    exact integrable_planeWave_mul x hg (hm n) hC

/-- A series of operators with symbols `m n` which converges in `L^p` and whose symbols have
uniformly bounded partial sums converging a.e. to `mQ` has symbol `mQ`. -/
theorem HasSymbol.of_hasSum (_hp' : p < ⊤) {T : LpFamily d p} {Q : LpSpace d p →L[ℂ] LpSpace d p}
    {m : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} {mQ : (Fin d → ℝ) → ℂ}
    (hT : ∀ n, HasSymbol (T n) (m n)) (hQ : ∀ f, HasSum (fun n => T n f) (Q f))
    (hmQ : Measurable mQ) (hb : ∃ C : ℝ, ∀ ξ, ‖mQ ξ‖ ≤ C) {C : ℝ}
    (hC : ∀ (s : Finset (Fin d → ℤ)) ξ, ‖∑ n ∈ s, m n ξ‖ ≤ C)
    (hsum : ∀ᵐ ξ, HasSum (fun n => m n ξ) (mQ ξ)) : HasSymbol Q mQ := by
  refine ⟨hmQ, hb, ?_⟩
  intro f g hg hfg
  have hpart : ∀ s : Finset (Fin d → ℤ), (∑ n ∈ s, T n f : LpSpace d p) =ᵐ[volume]
      invFourier fun ξ => (∑ n ∈ s, m n ξ) * g ξ := by
    intro s
    have h1 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ n, T n f x =
        invFourier (fun ξ => m n ξ * g ξ) x := by
      rw [ae_all_iff]
      exact fun n => (hT n).ae_eq f g hg hfg
    filter_upwards [coeFn_finset_sum (fun n => T n f) s, h1] with x hx hx1
    rw [hx, Finset.sum_congr rfl fun n _ => hx1 n]
    exact sum_invFourier g hg s m (fun n => (hT n).measurable) (fun n => (hT n).exists_bound) x
  have hconv : ∀ x, Tendsto (fun s : Finset (Fin d → ℤ) =>
      invFourier (fun ξ => (∑ n ∈ s, m n ξ) * g ξ) x) atTop
      (𝓝 (invFourier (fun ξ => mQ ξ * g ξ) x)) := by
    intro x
    unfold invFourier
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => C * ‖g ξ‖) ?_ ?_
      (hg.norm.const_mul C) ?_
    · refine Filter.Eventually.of_forall fun s => ?_
      exact (continuous_planeWave_right x).aestronglyMeasurable.mul
        (((Finset.measurable_sum _ fun n _ => (hT n).measurable).aestronglyMeasurable).mul
          hg.aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_planeWave, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC s ξ) (norm_nonneg _)
    · filter_upwards [hsum] with ξ hξ
      have h5 : Tendsto (fun s : Finset (Fin d → ℤ) => ∑ n ∈ s, m n ξ) atTop (𝓝 (mQ ξ)) := hξ
      exact (h5.mul_const (g ξ)).const_mul _
  have hseq := Filter.exists_seq_tendsto (atTop : Filter (Finset (Fin d → ℤ)))
  obtain ⟨u, hu⟩ := hseq
  have hlp : Tendsto (fun k => (∑ n ∈ u k, T n f : LpSpace d p)) atTop (𝓝 (Q f)) :=
    (hQ f).comp hu
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlp
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ k, (∑ n ∈ u k, T n f : LpSpace d p) x =
      invFourier (fun ξ => (∑ n ∈ u k, m n ξ) * g ξ) x := by
    rw [ae_all_iff]
    exact fun k => hpart (u k)
  filter_upwards [hae, hall] with x hx hx2
  refine tendsto_nhds_unique hx ?_
  simp only [hx2]
  exact (hconv x).comp (hu.comp hns.tendsto_atTop)

end Series

section Dilation

/-- The linear map `x ↦ (2^{h_j} x_j)_j` of `ℝ^d`. -/
private noncomputable def dilL (h : Fin d → ℤ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun j => (2 : ℝ) ^ h j)

private theorem dilL_apply (h : Fin d → ℤ) (x : Fin d → ℝ) :
    dilL h x = fun j => (2 : ℝ) ^ h j * x j := by
  ext j; simp [dilL, Matrix.mulVec_diagonal]

private theorem det_dilL_ne (h : Fin d → ℤ) : LinearMap.det (dilL h) ≠ 0 := by
  rw [dilL, LinearMap.det_toLin', Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by positivity

private noncomputable def dilC (h : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det (dilL h))⁻¹|

private theorem dilC_ne_zero (h : Fin d → ℤ) : dilC h ≠ 0 := by
  rw [dilC, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.2 (inv_ne_zero (det_dilL_ne h))

private theorem dilC_ne_top (h : Fin d → ℤ) : dilC h ≠ ⊤ := ENNReal.ofReal_ne_top

private theorem map_dil (h : Fin d → ℤ) :
    (volume : Measure (Fin d → ℝ)).map (fun x => fun j => (2 : ℝ) ^ h j * x j) =
      dilC h • volume := by
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_dilL_ne h)
  have e : (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
    ext x; rw [dilL_apply]
  rw [e]; exact this

private theorem measurable_dil (h : Fin d → ℤ) :
    Measurable fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j := by fun_prop

private theorem qmp_dil (h : Fin d → ℤ) :
    QuasiMeasurePreserving (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j)
      volume volume := by
  refine ⟨(measurable_dil h).aemeasurable, ?_⟩
  rw [map_dil]; exact Measure.smul_absolutelyContinuous

private theorem volume_preimage_dil (h : Fin d → ℤ) (s : Set (Fin d → ℝ)) :
    volume ((fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) ⁻¹' s) = dilC h * volume s := by
  have e : (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
    ext x; rw [dilL_apply]
  rw [e]; exact Measure.addHaar_preimage_linearMap volume (det_dilL_ne h) s

private theorem dil_eq (h : Fin d → ℤ) :
    (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
  ext x; rw [dilL_apply]

private theorem dil_dil_neg (h : Fin d → ℤ) (x : Fin d → ℝ) :
    (fun j => (2 : ℝ) ^ h j * (fun j => (2 : ℝ) ^ (-h) j * x j) j) = x := by
  ext j
  simp only [Pi.neg_apply]
  rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
  simp

section Norms

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
variable {p : ℝ≥0∞}

private theorem eLpNorm_comp_dil (hp : p ≠ ⊤) (h : Fin d → ℤ) {F : (Fin d → ℝ) → ε}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (fun x : Fin d → ℝ => F fun j => (2 : ℝ) ^ h j * x j) p volume =
      dilC h ^ (1 / p).toReal * eLpNorm F p volume := by
  have hF' : AEStronglyMeasurable F
      ((volume : Measure (Fin d → ℝ)).map fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]; exact hF.smul_measure _
  have := eLpNorm_map_measure (p := p) hF' (measurable_dil h).aemeasurable
  rw [map_dil, eLpNorm_smul_measure_of_ne_top hp F _ hF, smul_eq_mul] at this
  exact this.symm

private theorem memLp_comp_dil [NormedAddCommGroup ε] (h : Fin d → ℤ)
    {F : (Fin d → ℝ) → ε} (hF : MemLp F p volume) :
    MemLp (fun x : Fin d → ℝ => F fun j => (2 : ℝ) ^ h j * x j) p volume := by
  have : MemLp F p ((volume : Measure (Fin d → ℝ)).map fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]; exact hF.smul_measure (dilC_ne_top h)
  exact this.comp_of_map (measurable_dil h).aemeasurable

end Norms

section LpOp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memLp_dilLp (h : Fin d → ℤ) (f : LpSpace d p) :
    MemLp (fun x : Fin d → ℝ => f fun j => (2 : ℝ) ^ h j * x j) p volume :=
  memLp_comp_dil h (Lp.memLp f)

/-- the dilation of an `L^p` class. -/
private noncomputable def dilLp (h : Fin d → ℤ) (f : LpSpace d p) : LpSpace d p :=
  (memLp_dilLp h f).toLp _

omit [Fact (1 ≤ p)] in
private theorem coeFn_dilLp (h : Fin d → ℤ) (f : LpSpace d p) :
    dilLp h f =ᵐ[volume] fun x : Fin d → ℝ => f fun j => (2 : ℝ) ^ h j * x j :=
  (memLp_dilLp h f).coeFn_toLp

omit [Fact (1 ≤ p)] in
private theorem dilLp_add (h : Fin d → ℤ) (f g : LpSpace d p) :
    dilLp h (f + g) = dilLp h f + dilLp h g := by
  refine Lp.ext ?_
  have h1 := (qmp_dil h).ae_eq_comp (Lp.coeFn_add f g)
  filter_upwards [coeFn_dilLp h (f + g), Lp.coeFn_add (dilLp h f) (dilLp h g),
    coeFn_dilLp h f, coeFn_dilLp h g, h1] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.add_apply, hx3, hx4]
  exact hx5

omit [Fact (1 ≤ p)] in
private theorem dilLp_smul (h : Fin d → ℤ) (c : ℂ) (f : LpSpace d p) :
    dilLp h (c • f) = c • dilLp h f := by
  refine Lp.ext ?_
  have h1 := (qmp_dil h).ae_eq_comp (Lp.coeFn_smul c f)
  filter_upwards [coeFn_dilLp h (c • f), Lp.coeFn_smul c (dilLp h f),
    coeFn_dilLp h f, h1] with x hx1 hx2 hx3 hx5
  rw [hx1, hx2, Pi.smul_apply, hx3]
  exact hx5

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_dilLp (hp' : p ≠ ⊤) (h : Fin d → ℤ) (f : LpSpace d p) :
    eLpNorm (dilLp h f) p volume = dilC h ^ (1 / p).toReal * eLpNorm f p volume := by
  rw [eLpNorm_congr_ae (coeFn_dilLp h f), eLpNorm_comp_dil hp' h (Lp.aestronglyMeasurable f)]

private noncomputable def dilCLM (hp' : p ≠ ⊤) (h : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  LinearMap.mkContinuous
    { toFun := dilLp h
      map_add' := dilLp_add h
      map_smul' := dilLp_smul h }
    ((dilC h ^ (1 / p).toReal).toReal) fun f => by
      change ‖dilLp h f‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_dilLp hp' h f, ENNReal.toReal_mul]

private theorem dilCLM_apply (hp' : p ≠ ⊤) (h : Fin d → ℤ) (f : LpSpace d p) :
    dilCLM hp' h f = dilLp h f := rfl


end LpOp

private theorem dil_neg_dil (h : Fin d → ℤ) (x : Fin d → ℝ) :
    (fun j => (2 : ℝ) ^ (-h) j * (fun j => (2 : ℝ) ^ h j * x j) j) = x := by
  simpa only [neg_neg] using dil_dil_neg (-h) x

private theorem planeWave_dil (h : Fin d → ℤ) (x ξ : Fin d → ℝ) :
    planeWave (fun j => (2 : ℝ) ^ h j * x j) ξ = planeWave x fun j => (2 : ℝ) ^ h j * ξ j := by
  unfold planeWave
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem invFourier_dil (h : Fin d → ℤ) {g : (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g volume) (x : Fin d → ℝ) :
    invFourier g (fun j => (2 : ℝ) ^ h j * x j) = invFourier
      (fun η => (((dilC h).toReal : ℝ) : ℂ) * g fun j => (2 : ℝ) ^ (-h) j * η j) x := by
  set H : (Fin d → ℝ) → ℂ := fun η => planeWave x η * g fun j => (2 : ℝ) ^ (-h) j * η j
    with hH
  have hHm : AEStronglyMeasurable H ((volume : Measure (Fin d → ℝ)).map
      fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]
    exact ((continuous_planeWave_right x).aestronglyMeasurable.mul
      (hg.comp_quasiMeasurePreserving (qmp_dil (-h)))).smul_measure _
  have h1 : invFourier g (fun j => (2 : ℝ) ^ h j * x j) =
      ∫ ξ : Fin d → ℝ, H fun j => (2 : ℝ) ^ h j * ξ j := by
    unfold invFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hH, planeWave_dil, dil_neg_dil]
  have h2 := integral_map (measurable_dil h).aemeasurable hHm
  rw [map_dil, integral_smul_measure] at h2
  rw [h1, ← h2, Complex.real_smul]
  unfold invFourier
  have h3 : (fun ξ => planeWave x ξ * ((((dilC h).toReal : ℝ) : ℂ) *
      g fun j => (2 : ℝ) ^ (-h) j * ξ j)) = fun ξ => (((dilC h).toReal : ℝ) : ℂ) * H ξ := by
    funext ξ
    simp only [hH]
    ring
  rw [h3, integral_const_mul]

private theorem integrable_comp_dil (h : Fin d → ℤ) {g : (Fin d → ℝ) → ℂ}
    (hg : Integrable g volume) :
    Integrable (fun x : Fin d → ℝ => g fun j => (2 : ℝ) ^ h j * x j) volume := by
  have h1 : Integrable g ((volume : Measure (Fin d → ℝ)).map
      fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]; exact hg.smul_measure (dilC_ne_top h)
  exact (integrable_map_measure h1.aestronglyMeasurable (measurable_dil h).aemeasurable).1 h1

private theorem integrable_symbol_mul {g : (Fin d → ℝ) → ℂ} (hg : Integrable g volume)
    {m : (Fin d → ℝ) → ℂ} (hm : Measurable m) {C : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ C) :
    Integrable (fun ξ => m ξ * g ξ) volume := by
  refine (hg.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

section DilApply

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem dilLp_ae_invFourier (h : Fin d → ℤ) {u : LpSpace d p} {g : (Fin d → ℝ) → ℂ}
    (hg : Integrable g volume) (hu : u =ᵐ[volume] invFourier g) :
    dilLp h u =ᵐ[volume] invFourier
      fun η => (((dilC h).toReal : ℝ) : ℂ) * g fun j => (2 : ℝ) ^ (-h) j * η j := by
  filter_upwards [coeFn_dilLp h u, (qmp_dil h).ae_eq_comp hu] with x h1 h2
  rw [h1]
  refine h2.trans ?_
  exact invFourier_dil h hg.aestronglyMeasurable x

/-- Dilation covariance of a family whose members have symbols that transform under dilation
(tex:509-511). -/
theorem isDilationCovariant_of_hasSymbol (hp' : p < ⊤) {T : LpFamily d p}
    {m : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (hT : ∀ n, HasSymbol (T n) (m n))
    (hm : ∀ (n h : Fin d → ℤ) (ξ : Fin d → ℝ),
      m (n + h) (fun j => (2 : ℝ) ^ h j * ξ j) = m n ξ) : IsDilationCovariant T := by
  intro n h f g hg
  have hp0 : p ≠ ⊤ := hp'.ne
  have key : (T (n + h)).comp (dilCLM hp0 h) = (dilCLM hp0 h).comp (T n) := by
    have hd := SchwartzMap.denseRange_toLpCLM (E := Fin d → ℝ) (F := ℂ) hp0
      (μ := (volume : Measure (Fin d → ℝ)))
    refine DFunLike.coe_injective (hd.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) ?_)
    funext φ
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, ContinuousLinearMap.comp_apply,
      dilCLM_apply]
    obtain ⟨hint, hfun⟩ := schwartz_eq_invFourier φ
    set g0 : (Fin d → ℝ) → ℂ := fun ξ => invFourier φ (-ξ) with hg0
    have hu : (φ.toLp p volume : LpSpace d p) =ᵐ[volume] invFourier g0 := by
      filter_upwards [SchwartzMap.coeFn_toLp φ p volume] with x hx
      rw [hx]
      exact hfun x
    have hgh : Integrable (fun η : Fin d → ℝ => (((dilC h).toReal : ℝ) : ℂ) *
        g0 fun j => (2 : ℝ) ^ (-h) j * η j) volume :=
      (integrable_comp_dil (-h) hint).const_mul _
    obtain ⟨C, hC⟩ := (hT n).exists_bound
    have hmg : Integrable (fun ξ => m n ξ * g0 ξ) volume :=
      integrable_symbol_mul hint (hT n).measurable hC
    have e1 := (hT (n + h)).ae_eq _ _ hgh (dilLp_ae_invFourier h hint hu)
    have e2 := dilLp_ae_invFourier h hmg ((hT n).ae_eq _ _ hint hu)
    refine Lp.ext ?_
    refine e1.trans (Filter.EventuallyEq.trans ?_ e2.symm)
    refine Filter.Eventually.of_forall fun x => ?_
    show invFourier _ x = invFourier _ x
    congr 1
    funext ξ
    have := hm n h fun j => (2 : ℝ) ^ (-h) j * ξ j
    rw [dil_dil_neg] at this
    rw [this]
    ring
  have hgd : g = dilLp h f := Lp.ext (hg.trans (coeFn_dilLp h f).symm)
  have hkey := DFunLike.congr_fun key f
  simp only [ContinuousLinearMap.comp_apply, dilCLM_apply] at hkey
  rw [hgd, hkey]
  exact coeFn_dilLp h (T n f)

end DilApply

end Dilation

section Product

private theorem hasSum_prod_pi_aux : ∀ {d : ℕ} {a : Fin d → ℤ → ℝ} {A : Fin d → ℝ}
    (_ : ∀ j n, 0 ≤ a j n) (_ : ∀ j, HasSum (a j) (A j)),
    HasSum (fun n : Fin d → ℤ => ∏ j, a j (n j)) (∏ j, A j) := by
  intro d
  induction d with
  | zero =>
    intro a A _ _
    simp
  | succ d ih =>
    intro a A h0 h
    have hrest := ih (a := fun j => a j.succ) (A := fun j => A j.succ)
      (fun j n => h0 _ _) (fun j => h _)
    have p1 : (0 : ℤ → ℝ) ≤ a 0 := fun n => h0 _ _
    have p2 : (0 : (Fin d → ℤ) → ℝ) ≤ fun n => ∏ j : Fin d, a j.succ (n j) :=
      fun n => Finset.prod_nonneg fun j _ => h0 _ _
    have s2 := Summable.mul_of_nonneg (h 0).summable hrest.summable p1 p2
    have h3 : HasSum (fun x : ℤ × (Fin d → ℤ) => a 0 x.1 * ∏ j : Fin d, a j.succ (x.2 j))
        (A 0 * ∏ j : Fin d, A j.succ) :=
      HasSum.mul (f := a 0) (g := fun n : Fin d → ℤ => ∏ j : Fin d, a j.succ (n j)) (h 0) hrest s2
    rw [Fin.prod_univ_succ]
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv fun _ => ℤ
    have he : ∀ x : ℤ × (Fin d → ℤ), e x = Fin.cons x.1 x.2 := fun x => rfl
    refine (e.hasSum_iff (f := fun n : Fin (d+1) → ℤ => ∏ j, a j (n j))
      (a := A 0 * ∏ j : Fin d, A j.succ)).1 ?_
    convert h3 using 2 with x
    simp only [Function.comp_apply, he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The sum over `ℤ^d` of a product of nonnegative summable one-variable sequences is the
product of the sums. -/
theorem hasSum_prod_pi {a : Fin d → ℤ → ℝ} {A : Fin d → ℝ} (h0 : ∀ j n, 0 ≤ a j n)
    (h : ∀ j, HasSum (a j) (A j)) :
    HasSum (fun n : Fin d → ℤ => ∏ j, a j (n j)) (∏ j, A j) :=
  hasSum_prod_pi_aux h0 h

end Product

end FourierHaarMultipliers
