-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.TorusShifts

import FourierHaarMultipliers.DyadicIndex
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.LpDilation
import FourierHaarMultipliers.TorusHaar
import FourierHaarMultipliers.TorusMaximal

/-!
# Shifts of the arrays on the torus: Haar shifts and `up`

Source: tex:804-906 (Section 5.2). Lemma `haarshift` (tex:827-833): downward shifts
(`h ≥ 0`) go through the dilation `σ_h` exactly as for the trigonometric blocks
(`TorusShifts`); upward shifts go through the line, where the Haar family is dilation covariant
and the arrays `extendArray (Λ_{-r})` and `extendArray Λ (· - r)` differ by the single operator
`λ_k(0) ∑_{m<r} ΔH_m`. Lemma `up` (tex:900-906) combines `torusMaximalSum_equiv` with
`torusHaar_shift`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace FourierHaarMultipliers

section HaarShift

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- the embedding of the circle as the diagonal of `𝕋^1` -/
private def circleEmb (s : UnitAddCircle) : UnitAddTorus (Fin 1) := fun _ => s

private theorem measurePreserving_circleEmb :
    MeasurePreserving circleEmb AddCircle.haarAddCircle (torusMeasure 1) := by
  exact (measurePreserving_funUnique (AddCircle.haarAddCircle : Measure UnitAddCircle)
    (Fin 1)).symm (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)

/-- the slice of a function on `𝕋^1` as a function on the circle -/
private noncomputable def circleSlice (g : TorusLp 1 p) : UnitAddCircle → ℂ :=
  fun s => g (circleEmb s)

private theorem integrable_circleSlice (g : TorusLp 1 p) :
    Integrable (circleSlice g) AddCircle.haarAddCircle := by
  have : Integrable (g : UnitAddTorus (Fin 1) → ℂ) (torusMeasure 1) :=
    (Lp.memLp g).integrable Fact.out
  exact measurePreserving_circleEmb.integrable_comp_of_integrable this


private theorem torusTensorHaarDifference_one (m : ℕ) (F : UnitAddTorus (Fin 1) → ℂ)
    (x : UnitAddTorus (Fin 1)) :
    torusTensorHaarDifference (fun _ => m) F x =
      torusHaarDifference m (fun s => F (circleEmb s)) (x 0) := by
  unfold torusTensorHaarDifference
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.foldr_cons, List.foldr_nil]
  congr 1
  funext s
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp [circleEmb]

private theorem coeFn_torusHaarBlock_one (hp : 1 < p) (hp' : p < ⊤) (m : ℕ) (g : TorusLp 1 p) :
    torusHaarBlock (fun _ => m) g =ᵐ[torusMeasure 1]
      fun x => torusHaarDifference m (circleSlice g) (x 0) := by
  filter_upwards [coeFn_torusHaarBlock hp hp' (fun _ => m) g] with x hx
  rw [hx, torusTensorHaarDifference_one]
  rfl


private theorem circleSlice_dil (h : ℕ) (f : TorusLp 1 p) :
    circleSlice (torusDil p h f) =ᵐ[AddCircle.haarAddCircle]
      fun s => circleSlice f ((2 ^ h : ℕ) • s) := by
  have := measurePreserving_circleEmb.quasiMeasurePreserving.ae_eq_comp (coeFn_torusDil h f)
  filter_upwards [this] with s hs
  exact hs

/-- `ΔH_{n+1+h} σ_h = σ_h ΔH_{n+1}` on `L^p(𝕋)` (tex:835-851, display `haardil`). -/
theorem torusHaarBlock_dil_shift (hp : 1 < p) (hp' : p < ⊤) (h n : ℕ) (f : TorusLp 1 p) :
    torusHaarBlock (fun _ => n + 1 + h) (torusDil p h f) =
      torusDil p h (torusHaarBlock (fun _ => n + 1) f) := by
  refine Lp.ext ?_
  have e1 := coeFn_torusHaarBlock_one hp hp' (n + 1 + h) (torusDil p h f)
  have e2 := coeFn_torusDil h (torusHaarBlock (fun _ => n + 1) f)
  have e3 := (measurePreserving_torusDilMap h).quasiMeasurePreserving.ae_eq_comp
    (coeFn_torusHaarBlock_one hp hp' (n + 1) f)
  have e4 := torusHaarDifference_congr_ae (circleSlice_dil h f) (n + 1 + h)
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  rw [h1, h2, h3, e4, torusHaarDifference_dil_succ (integrable_circleSlice f)]
  rfl

/-- `ΔH_m σ_h = 0` for `1 ≤ m ≤ h` on `L^p(𝕋)` (tex:835-851, display `haardil`). -/
theorem torusHaarBlock_dil_mid (hp : 1 < p) (hp' : p < ⊤) (h m : ℕ) (hm : 1 ≤ m) (hmh : m ≤ h)
    (f : TorusLp 1 p) : torusHaarBlock (fun _ => m) (torusDil p h f) = 0 := by
  refine Lp.ext ?_
  have e1 := coeFn_torusHaarBlock_one hp hp' m (torusDil p h f)
  have e4 := torusHaarDifference_congr_ae (circleSlice_dil h f) m
  filter_upwards [e1, Lp.coeFn_zero ℂ p (torusMeasure 1)] with x h1 h2
  rw [h1, h2, e4, torusHaarDifference_dil_mid (integrable_circleSlice f) m h hm hmh]
  rfl

/-- `ΔH_0 σ_h = ΔH_0` on `L^p(𝕋)` (tex:835-851). -/
theorem torusHaarBlock_dil_zero (hp : 1 < p) (hp' : p < ⊤) (h : ℕ) (f : TorusLp 1 p) :
    torusHaarBlock (fun _ => 0) (torusDil p h f) = torusHaarBlock (fun _ => 0) f := by
  refine Lp.ext ?_
  have e1 := coeFn_torusHaarBlock_one hp hp' 0 (torusDil p h f)
  have e2 := coeFn_torusHaarBlock_one hp hp' 0 f
  have e4 := torusHaarDifference_congr_ae (circleSlice_dil h f) 0
  filter_upwards [e1, e2] with x h1 h2
  rw [h1, h2, e4, torusHaarDifference_dil_zero (integrable_circleSlice f)]


private theorem eLpNorm_torusHaarBlock_zero_le (hp : 1 < p) (hp' : p < ⊤) (f : TorusLp 1 p) :
    eLpNorm (torusHaarBlock (fun _ => 0) f) p (torusMeasure 1) ≤ eLpNorm f p (torusMeasure 1) := by
  have hmp := measurePreserving_circleEmb
  have hint : ∫ s, circleSlice f s ∂AddCircle.haarAddCircle = ∫ t, f t ∂torusMeasure 1 := by
    have := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (φ := circleEmb) (f := (f : UnitAddTorus (Fin 1) → ℂ)) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact Lp.aestronglyMeasurable f)
    rw [hmp.map_eq] at this
    exact this.symm
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_const_integral_le f)
  filter_upwards [coeFn_torusHaarBlock_one hp hp' 0 f] with x hx
  rw [hx]
  change ∫ s, circleSlice f s ∂AddCircle.haarAddCircle = _
  exact hint


private theorem summable_nat_torusHaarBlock (hp : 1 < p) (hp' : p < ⊤) (lam : (Fin 1 → ℕ) → ℂ)
    (hlam : ∀ n, ‖lam n‖ ≤ 1) (g : TorusLp 1 p) :
    Summable fun m : ℕ => lam (fun _ => m) • torusHaarBlock (fun _ => m) g :=
  (Equiv.summable_iff (Equiv.funUnique (Fin 1) ℕ).symm).2
    ((hasSum_torusHaarBlock hp hp' g).2 lam hlam)

/-- Downward Haar shifts, `h ≥ 0` (tex:835-851): the bound grows by `2`. -/
theorem torusHaar_shift_nat (hp : 1 < p) (hp' : p < ⊤) (h : ℕ)
    (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hA : ∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
      (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) (f : TorusLp 1 p) :
    eLpNorm (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusHaarBlock n f) p
      (torusMeasure 1) ≤ (A + 2) * eLpNorm f p (torusMeasure 1) := by
  have e1 : (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusHaarBlock n f) =
      fun x => ⨆ k, ‖(∑' n : ℕ, Λ k (fun _ => n + h) • torusHaarBlock (fun _ => n) f :
        TorusLp 1 p) x‖ₑ := by
    funext x
    rw [torusMaximalSum_eq_nat]
    simp only [shiftArray_const_nat]
  have e2 : ∀ g : TorusLp 1 p, torusMaximalSum Λ (fun n => torusHaarBlock n g) =
      fun x => ⨆ k, ‖(∑' n : ℕ, Λ k (fun _ => n) • torusHaarBlock (fun _ => n) g :
        TorusLp 1 p) x‖ₑ := fun g => by
    funext x
    exact torusMaximalSum_eq_nat _ _ x
  rw [e1]
  refine eLpNorm_shift_dilation (measurePreserving_torusDilMap h) (torusDil p h)
    (coeFn_torusDil h) (eLpNorm_torusDil h) (fun m g => torusHaarBlock (fun _ => m) g) h
    (fun k m => Λ k (fun _ => m)) (fun k m => hΛ _ _) ?_ ?_ ?_
    (eLpNorm_torusHaarBlock_zero_le hp hp')
    (fun k g => summable_nat_torusHaarBlock hp hp' (Λ k) (hΛ k) g) f ?_ ?_
  · intro g n
    exact torusHaarBlock_dil_shift hp hp' h n g
  · intro g m hm hmh
    exact torusHaarBlock_dil_mid hp hp' h m hm hmh g
  · intro g
    exact torusHaarBlock_dil_zero hp hp' h g
  · intro k
    have := summable_nat_torusHaarBlock hp hp' (shiftArray (fun _ => (h : ℤ)) Λ k)
      (norm_shiftArray_le _ hΛ k) f
    simpa only [shiftArray_const_nat] using this
  · have := hA (torusDil p h f)
    rw [e2] at this
    exact this


/-- coefficient identity for the upward shift on the line -/
private theorem extendArray_shift_neg (r : ℕ) (hr : 1 ≤ r) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (k : ℕ)
    (n : Fin 1 → ℤ) :
    extendArray (shiftArray (fun _ => -(r : ℤ)) Λ) k n =
      extendArray Λ k (n + fun _ => -(r : ℤ)) -
        extendArray Λ k 0 * (if n 0 < r then 1 else 0) := by
  unfold extendArray shiftArray
  have hk : ∀ i : Fin 1, i = 0 := fun i => Fin.fin_one_eq_zero i
  by_cases hn : (r : ℤ) ≤ n 0
  · have h2 : ¬ (n 0 < r) := by omega
    simp only [Pi.add_apply, h2, ↓reduceIte, mul_zero, sub_zero]
    split_ifs with hc
    · congr 1
      funext i
      rw [hk i]
      omega
    · exact absurd (fun i => by rw [hk i]; omega) hc
  · have h2 : n 0 < r := by omega
    simp only [Pi.add_apply, h2, ↓reduceIte, mul_one]
    have hc : ¬ ∀ i : Fin 1, (0 : ℤ) ≤ ((n i).toNat : ℤ) + -(r : ℤ) := fun h => by
      have := h 0
      omega
    simp only [hc, ↓reduceIte]
    have : (fun i : Fin 1 => (n i + -(r : ℤ)).toNat) = fun i => ((0 : Fin 1 → ℤ) i).toNat := by
      funext i
      rw [hk i]
      simp only [Pi.zero_apply]
      omega
    rw [this, sub_self]


private theorem line_bound_neg (hp : 1 < p) (hp' : p < ⊤) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ lam : (Fin 1 → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → ∀ f : LpSpace 1 p,
      Summable (fun n => lam n • haarL p n f) ∧ ‖∑' n, lam n • haarL p n f‖ ≤ C * ‖f‖)
    (r : ℕ) (hr : 1 ≤ r) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hA : ∀ F : LpSpace 1 p, eLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n F) p
      volume ≤ A * eLpNorm F p volume) (F : LpSpace 1 p) :
    eLpNorm (maximalSum (extendArray (shiftArray (fun _ => -(r : ℤ)) Λ)) fun n => haarBlock n F)
      p volume ≤ (A + ENNReal.ofReal C) * eLpNorm F p volume := by
  have hB : ∀ G : LpSpace 1 p, (fun n => haarBlock n G) = fun n => haarL p n G := fun G =>
    funext fun n => haarBlock_eq_haarL hp hp' n G
  simp only [hB] at hA ⊢
  have hS := IsDilationCovariant.eLpNorm_maximalSum_shift hp' (isDilationCovariant_haarL hp hp')
    (extendArray Λ) hA (fun _ => -(r : ℤ)) F
  set χ : (Fin 1 → ℤ) → ℂ := fun n => if n 0 < r then 1 else 0 with hχ
  have hχ1 : ∀ n, ‖χ n‖ ≤ 1 := fun n => by
    by_cases h : n 0 < r <;> simp [hχ, h]
  have hext : ∀ k n, ‖extendArray Λ k n‖ ≤ 1 := fun k n => hΛ _ _
  set G : LpSpace 1 p := ∑' n, χ n • haarL p n F with hG
  have hGn : eLpNorm G p volume ≤ ENNReal.ofReal C * eLpNorm F p volume := by
    have h1 := ((hC χ hχ1 F).2 : ‖G‖ ≤ C * ‖F‖)
    have h2 : ENNReal.ofReal ‖G‖ ≤ ENNReal.ofReal (C * ‖F‖) := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul hC0, ofReal_norm, ofReal_norm, Lp.eNorm_def, Lp.eNorm_def] at h2
    exact h2
  have hmain : ∀ k, ∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)),
      ‖(∑' n, extendArray (shiftArray (fun _ => -(r : ℤ)) Λ) k n • haarL p n F : LpSpace 1 p) x‖ₑ ≤
        ‖(∑' n, extendArray Λ k (n + fun _ => -(r : ℤ)) • haarL p n F : LpSpace 1 p) x‖ₑ +
          ‖G x‖ₑ := by
    intro k
    have hs1 := (hC (fun n => extendArray Λ k (n + fun _ => -(r : ℤ))) (fun n => hext _ _) F).1
    have hs2 := (hC χ hχ1 F).1
    have heq : (∑' n, extendArray (shiftArray (fun _ => -(r : ℤ)) Λ) k n • haarL p n F :
        LpSpace 1 p) = (∑' n, extendArray Λ k (n + fun _ => -(r : ℤ)) • haarL p n F :
        LpSpace 1 p) - extendArray Λ k 0 • G := by
      have h1 : (fun n => extendArray (shiftArray (fun _ => -(r : ℤ)) Λ) k n • haarL p n F) =
          fun n => extendArray Λ k (n + fun _ => -(r : ℤ)) • haarL p n F -
            extendArray Λ k 0 • (χ n • haarL p n F) := by
        funext n
        rw [extendArray_shift_neg r hr Λ k n, sub_smul, mul_smul]
      rw [h1, hs1.tsum_sub (hs2.const_smul _), hG, tsum_const_smul'']
    rw [heq]
    filter_upwards [Lp.coeFn_sub (∑' n, extendArray Λ k (n + fun _ => -(r : ℤ)) • haarL p n F :
        LpSpace 1 p) (extendArray Λ k 0 • G), Lp.coeFn_smul (extendArray Λ k 0) G] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
    refine eNorm_sub_le.trans (add_le_add le_rfl ?_)
    rw [eNorm_mul]
    calc ‖extendArray Λ k 0‖ₑ * ‖G x‖ₑ ≤ 1 * ‖G x‖ₑ := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hext _ _)
      _ = ‖G x‖ₑ := one_mul _
  set M : (Fin 1 → ℝ) → ℝ≥0∞ := maximalSum (fun k n => extendArray Λ k (n + fun _ => -(r : ℤ)))
    (fun n => haarL p n F) with hM
  have hmeas : AEStronglyMeasurable (maximalSum (extendArray (shiftArray (fun _ => -(r : ℤ)) Λ))
      fun n => haarL p n F) volume :=
    (AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable _).eNorm).aestronglyMeasurable
  have hGm : eLpNorm (fun x => ‖G x‖ₑ) p volume = eLpNorm G p volume :=
    eLpNorm_eNorm _ (Lp.aestronglyMeasurable G)
  calc eLpNorm (maximalSum (extendArray (shiftArray (fun _ => -(r : ℤ)) Λ))
        fun n => haarL p n F) p volume ≤ eLpNorm (fun x => M x + ‖G x‖ₑ) p volume := by
        refine eLpNorm_mono_eNorm_ae hmeas ?_
        filter_upwards [ae_all_iff.2 hmain] with x hx
        rw [eNorm_eq_self, eNorm_eq_self]
        exact iSup_le fun k => (hx k).trans (add_le_add (le_iSup (fun k =>
          ‖(∑' n, extendArray Λ k (n + fun _ => -(r : ℤ)) • haarL p n F : LpSpace 1 p) x‖ₑ) k)
          le_rfl)
    _ ≤ eLpNorm M p volume + eLpNorm (fun x => ‖G x‖ₑ) p volume :=
        eLpNorm_add_le (f := M) (g := fun x => ‖G x‖ₑ) Fact.out
    _ ≤ A * eLpNorm F p volume + ENNReal.ofReal C * eLpNorm F p volume := by
        rw [hGm]
        exact add_le_add hS hGn
    _ = (A + ENNReal.ofReal C) * eLpNorm F p volume := (add_mul _ _ _).symm


/-- Lemma `haarshift` (tex:827-833). -/
theorem torusHaar_shift (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (h : Fin 1 → ℤ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) →
      ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
          (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum (shiftArray h Λ) fun n => torusHaarBlock n f) p
          (torusMeasure 1) ≤ (A + C) * eLpNorm f p (torusMeasure 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_tsum_smul_haarL_le 1 hp hp'
  set Cn : ℝ≥0 := ⟨C, hC0⟩ with hCn
  refine ⟨max (2 : ℝ≥0) Cn, fun h Λ hΛ A hA f => ?_⟩
  have hh : h = fun _ => h 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  by_cases h0 : 0 ≤ h 0
  · have : h = fun _ => ((h 0).toNat : ℤ) := by
      funext i; rw [Fin.fin_one_eq_zero i]; exact (Int.toNat_of_nonneg h0).symm
    rw [this]
    refine (torusHaar_shift_nat hp hp' _ Λ hΛ A hA f).trans ?_
    gcongr
    exact_mod_cast le_max_left _ _
  · set r := (-(h 0)).toNat with hr
    have hr1 : 1 ≤ r := by omega
    have : h = fun _ => -(r : ℤ) := by
      funext i; rw [Fin.fin_one_eq_zero i]; omega
    rw [this]
    have hΛ' := norm_shiftArray_le (fun _ : Fin 1 => -(r : ℤ)) hΛ
    refine (torusHaar_le_iff hp hp' _ hΛ' (A + max (2 : ℝ≥0) Cn)).1.2 (fun F => ?_) f
    refine (line_bound_neg hp hp' C hC0 hC r hr1 Λ hΛ A
      ((torusHaar_le_iff hp hp' Λ hΛ A).1.1 hA) F).trans ?_
    gcongr
    have : ENNReal.ofReal C = (Cn : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hC0]
      rfl
    rw [this]
    exact_mod_cast le_max_right _ _


/-- Lemma `up` (tex:900-906), with a constant that does not grow with `h`. -/
theorem torusBlock_shift_up (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
          (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ C * (A + 1) * eLpNorm f p (torusMeasure 1) := by
  obtain ⟨C0, hC0⟩ := torusMaximalSum_equiv 1 (p := p) hp hp'
  obtain ⟨C1, hC1⟩ := torusHaar_shift hp hp'
  refine ⟨C0 * (C0 + C1), fun h Λ hΛ A hA f => ?_⟩
  have hH := (hC0 Λ hΛ).2.2 A |>.2.1 hA
  have hsh := hC1 (fun _ => -(h : ℤ)) Λ hΛ ((C0 : ℝ≥0∞) * A) hH
  have hΛ' := norm_shiftArray_le (fun _ : Fin 1 => -(h : ℤ)) hΛ
  have h3 := ((hC0 _ hΛ').2.2 ((C0 : ℝ≥0∞) * A + C1)).1 hsh f
  refine h3.trans ?_
  have : (C0 : ℝ≥0∞) * ((C0 : ℝ≥0∞) * A + C1) ≤ (C0 : ℝ≥0∞) * (C0 + C1) * (A + 1) := by
    rw [mul_assoc]
    gcongr
    calc (C0 : ℝ≥0∞) * A + C1 ≤ (C0 * A + C1) + (C0 + C1 * A) := le_self_add
      _ = (C0 + C1) * (A + 1) := by ring
  push_cast
  gcongr


private theorem norm_mFourier_one (j : Fin 1 → ℤ) (t : UnitAddTorus (Fin 1)) :
    ‖UnitAddTorus.mFourier j t‖ = 1 := by
  have h : UnitAddTorus.mFourier j t * conj (UnitAddTorus.mFourier j t) = 1 := by
    rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel,
      UnitAddTorus.mFourier_zero]
    rfl
  have h2 := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg (UnitAddTorus.mFourier j t)]

private theorem eLpNorm_torusChar (j : Fin 1 → ℤ) :
    eLpNorm (torusChar p j) p (torusMeasure 1) = 1 := by
  have hp0 : p ≠ 0 := fun h0 => by
    have := (Fact.out : 1 ≤ p); rw [h0] at this; simp at this
  have : eLpNorm (torusChar p j) p (torusMeasure 1) = eLpNorm (fun _ => (1 : ℂ)) p
      (torusMeasure 1) := by
    refine eLpNorm_congr_norm_ae (f := (torusChar p j : UnitAddTorus (Fin 1) → ℂ))
      (g := fun _ => (1 : ℂ)) (Lp.aestronglyMeasurable _) aestronglyMeasurable_const ?_
    filter_upwards [coeFn_torusChar (p := p) j] with t ht
    rw [ht, norm_mFourier_one, norm_one]
  rw [this, eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _)]
  simp

/-- Testing on a character shows that the entries of `Λ` are at most `A` (tex:812-818). -/
theorem enorm_array_le {A : ℝ≥0∞} {Λ : ℕ → (Fin 1 → ℕ) → ℂ}
    (hA : ∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
      (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) (k : ℕ) (n : Fin 1 → ℕ) :
    ‖Λ k n‖ₑ ≤ A := by
  classical
  obtain ⟨j0, hj0⟩ := exists_mem_frequencyBlock (n 0)
  set f : TorusLp 1 p := torusChar p fun _ => j0 with hf
  have hblk : ∀ n' : Fin 1 → ℕ, torusBlock n' f = if n' = n then f else 0 := by
    intro n'
    have h1 : n' = fun _ => n' 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    have h2 : n = fun _ => n 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [h1, torusBlock_torusChar]
    have : j0 ∈ frequencyBlock (n' 0) ↔ (fun _ : Fin 1 => n' 0) = n := by
      rw [mem_frequencyBlock_iff]
      rw [mem_frequencyBlock_iff] at hj0
      constructor
      · intro h
        rw [h2]
        have : n' 0 = n 0 := h.symm.trans hj0
        rw [this]
      · intro h
        have : n' 0 = n 0 := congrFun h 0
        rw [this]; exact hj0
    simp only [this]
    rfl
  have hsum : ∀ k', (∑' n', Λ k' n' • torusBlock n' f : TorusLp 1 p) = Λ k' n • f := by
    intro k'
    rw [tsum_eq_single n (fun n' hn' => by simp only [hblk, hn', ↓reduceIte, smul_zero]),
      hblk]
    simp only [↓reduceIte]
  have hmax : ∀ x, torusMaximalSum Λ (fun n' => torusBlock n' f) x =
      ⨆ k', ‖(Λ k' n • f : TorusLp 1 p) x‖ₑ := fun x => by
    unfold torusMaximalSum
    simp only [hsum]
  have h1 := hA f
  have h2 : eLpNorm (fun x => ‖(Λ k n • f : TorusLp 1 p) x‖ₑ) p (torusMeasure 1) ≤
      eLpNorm (torusMaximalSum Λ fun n' => torusBlock n' f) p (torusMeasure 1) := by
    refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _).eNorm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [hmax, eNorm_eq_self, eNorm_eq_self]
    exact le_iSup (fun k' => ‖(Λ k' n • f : TorusLp 1 p) x‖ₑ) k
  have h3 : eLpNorm (fun x => ‖(Λ k n • f : TorusLp 1 p) x‖ₑ) p (torusMeasure 1) = ‖Λ k n‖ₑ := by
    rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _),
      eLpNorm_congr_ae (Lp.coeFn_smul (Λ k n) f), eLpNorm_const_smul, hf, eLpNorm_torusChar,
      mul_one]
  rw [hf, eLpNorm_torusChar, mul_one] at h1
  rw [← h3]
  exact h2.trans h1


private theorem shiftArray_nnreal_mul {d : ℕ} (c : ℝ≥0) (h : Fin d → ℤ) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (k : ℕ) (n : Fin d → ℕ) :
    shiftArray h (fun k n => (c : ℂ) * Λ k n) k n = (c : ℂ) * shiftArray h Λ k n := by
  unfold shiftArray
  split_ifs
  · rfl
  · simp

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_nnreal_mul (c : ℝ≥0) (F : UnitAddTorus (Fin 1) → ℝ≥0∞) :
    eLpNorm (fun x => (c : ℝ≥0∞) * F x) p (torusMeasure 1) =
      c * eLpNorm F p (torusMeasure 1) := by
  have := eLpNorm_const_smul_nnreal (p := p) (μ := torusMeasure 1) (f := F) (c := c)
  simpa [ENNReal.smul_def, Pi.smul_def] using this

private theorem torusMaximalSum_nnreal_mul (c : ℝ≥0) (hc : c ≠ 0) (Λ : ℕ → (Fin 1 → ℕ) → ℂ)
    (u : (Fin 1 → ℕ) → TorusLp 1 p) :
    torusMaximalSum (fun k n => (c : ℂ) * Λ k n) u =ᵐ[torusMeasure 1]
      fun x => (c : ℝ≥0∞) * torusMaximalSum Λ u x := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h1 : ∀ k, (∑' n, ((c : ℂ) * Λ k n) • u n : TorusLp 1 p) =
      (c : ℂ) • (∑' n, Λ k n • u n : TorusLp 1 p) := fun k => by
    simp only [mul_smul]
    exact tsum_const_smul'' _
  have h2 : ∀ᵐ x ∂torusMeasure 1, ∀ k,
      ((c : ℂ) • (∑' n, Λ k n • u n : TorusLp 1 p) : TorusLp 1 p) x =
        (c : ℂ) • (∑' n, Λ k n • u n : TorusLp 1 p) x :=
    ae_all_iff.2 fun k => by
      filter_upwards [Lp.coeFn_smul (c : ℂ) (∑' n, Λ k n • u n : TorusLp 1 p)] with x hx
      exact hx
  filter_upwards [h2] with x hx
  unfold torusMaximalSum
  simp only [h1, hx, eNorm_smul, ENNReal.mul_iSup]
  simp [eNorm_eq_nnNorm]


/-- Lemma `up` without the normalisation `|λ_k(n)| ≤ 1` (tex:812-814, 900-906). -/
theorem torusBlock_shift_up_of_all (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (A : ℝ≥0∞),
      (∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
          (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ C * (A + 1) * eLpNorm f p (torusMeasure 1) := by
  obtain ⟨C, hC⟩ := torusBlock_shift_up hp hp'
  refine ⟨2 * C + 1, fun h Λ A hA f => ?_⟩
  by_cases hAt : A = ⊤
  · by_cases hf0 : eLpNorm f p (torusMeasure 1) = 0
    · have hf : f = 0 := by
        have : ‖f‖ = 0 := by rw [Lp.norm_def, hf0]; simp
        exact norm_eq_zero.1 this
      have hu : ∀ n : Fin 1 → ℕ, torusBlock n f = 0 := fun n => by
        rw [hf, torusBlock_eq_torusMultiplier, map_zero]
      have : torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) (fun n => torusBlock n f) =ᵐ[
          torusMeasure 1] 0 := by
        have h0 : ∀ᵐ x ∂torusMeasure 1, ∀ k, ((∑' n, shiftArray (fun _ => -(h : ℤ)) Λ k n •
            torusBlock n f : TorusLp 1 p) : UnitAddTorus (Fin 1) → ℂ) x = 0 := by
          refine ae_all_iff.2 fun k => ?_
          simp only [hu, smul_zero, tsum_zero]
          exact Lp.coeFn_zero ℂ p _
        filter_upwards [h0] with x hx
        unfold torusMaximalSum
        simp [hx]
      rw [eLpNorm_congr_ae this, eLpNorm_zero]
      exact zero_le
    · have : ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) * (A + 1) * eLpNorm f p (torusMeasure 1) = ⊤ := by
        rw [hAt, top_add, ENNReal.mul_top (by simp), ENNReal.top_mul hf0]
      rw [this]
      exact le_top
  · set M : ℝ≥0 := max A.toNNReal 1 with hM
    have hM0 : M ≠ 0 := by
      have : (1 : ℝ≥0) ≤ M := le_max_right _ _
      exact (lt_of_lt_of_le one_pos this).ne'
    have hMA : (M : ℝ≥0∞) ≤ A + 1 := by
      rw [hM]
      push_cast
      refine max_le ?_ le_add_self
      exact (ENNReal.coe_toNNReal hAt).le.trans le_self_add
    have hbd : ∀ k n, ‖((M⁻¹ : ℝ≥0) : ℂ) * Λ k n‖ ≤ 1 := by
      intro k n
      have h1 := enorm_array_le hA k n
      have h2 : ‖Λ k n‖ ≤ (M : ℝ) := by
        have : ‖Λ k n‖₊ ≤ M := by
          have h3 : ((‖Λ k n‖₊ : ℝ≥0) : ℝ≥0∞) ≤ A := by
            simpa only [eNorm_eq_nnNorm] using h1
          have h4 : ‖Λ k n‖₊ ≤ A.toNNReal := ENNReal.le_toNNReal_of_coe_le h3 hAt
          exact h4.trans (le_max_left _ _)
        exact_mod_cast this
      rw [norm_mul, Complex.norm_real, NNReal.coe_inv]
      have hMpos : (0 : ℝ) < M := by exact_mod_cast pos_iff_ne_zero.2 hM0
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hMpos), inv_mul_le_iff₀ hMpos]
      linarith
    have hA' : ∀ g : TorusLp 1 p, eLpNorm (torusMaximalSum (fun k n => ((M⁻¹ : ℝ≥0) : ℂ) * Λ k n)
        fun n => torusBlock n g) p (torusMeasure 1) ≤ ((M⁻¹ : ℝ≥0) * A) *
          eLpNorm g p (torusMeasure 1) := by
      intro g
      rw [eLpNorm_congr_ae (torusMaximalSum_nnreal_mul _ (inv_ne_zero hM0) _ _),
        eLpNorm_nnreal_mul, mul_assoc]
      gcongr
      exact hA g
    have hA1 : ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * A ≤ 1 := by
      have : A ≤ M := by
        rw [← ENNReal.coe_toNNReal hAt]
        exact_mod_cast le_max_left _ _
      calc ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * A ≤ ((M⁻¹ : ℝ≥0) : ℝ≥0∞) * M := by gcongr
        _ = 1 := by
          rw [← ENNReal.coe_mul, inv_mul_cancel₀ hM0]; simp
    have key := hC h _ hbd _ hA' f
    have hsh : (shiftArray (fun _ => -(h : ℤ)) fun k n => ((M⁻¹ : ℝ≥0) : ℂ) * Λ k n) =
        fun k n => ((M⁻¹ : ℝ≥0) : ℂ) * shiftArray (fun _ => -(h : ℤ)) Λ k n := by
      funext k n; exact shiftArray_nnreal_mul _ _ _ _ _
    rw [hsh, eLpNorm_congr_ae (torusMaximalSum_nnreal_mul _ (inv_ne_zero hM0) _ _),
      eLpNorm_nnreal_mul] at key
    have hX : eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f)
        p (torusMeasure 1) = (M : ℝ≥0∞) * (((M⁻¹ : ℝ≥0) : ℝ≥0∞) * eLpNorm
          (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f)
          p (torusMeasure 1)) := by
      rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hM0]; simp
    rw [hX]
    calc (M : ℝ≥0∞) * (((M⁻¹ : ℝ≥0) : ℝ≥0∞) * eLpNorm (torusMaximalSum
          (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p (torusMeasure 1))
        ≤ (M : ℝ≥0∞) * (C * (((M⁻¹ : ℝ≥0) : ℝ≥0∞) * A + 1) * eLpNorm f p (torusMeasure 1)) := by
          gcongr
      _ ≤ (A + 1) * (C * (1 + 1) * eLpNorm f p (torusMeasure 1)) := by
          gcongr
      _ = (2 * C) * (A + 1) * eLpNorm f p (torusMeasure 1) := by
          have : (1 + 1 : ℝ≥0∞) = 2 := one_add_one_eq_two
          rw [this]; ring
      _ ≤ ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) * (A + 1) * eLpNorm f p (torusMeasure 1) := by
          gcongr
          push_cast
          exact le_self_add

end HaarShift


end FourierHaarMultipliers
