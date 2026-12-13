-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.HaarBlock
import FourierHaarMultipliers.HaarLittlewoodPaley
import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.Frozen.HaarResolution
import FourierHaarMultipliers.DyadicIntervalAPI
import FourierHaarMultipliers.DyadicAverage
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import FourierHaarMultipliers.StrongMaximalFunctionAPI

/-!
# The lower bound of Theorem T4 for `ℋ*_Λ`

Source: tex:1147-1195, replaced by blueprint Section 8 (`docs/BLUEPRINT-PHASE6-2026-12-12.md`).
With the Rademacher functions `r_l` on `[0,1)` one has `ΔH_n r_l = δ_{nl} r_l`; the Haar
Littlewood-Paley inequality (`lintegral_haar_sum_le`) gives Khintchine's bound
`‖r_1 + ... + r_m‖_p ≤ C_p √m`; the `(2^m)^d` rows indexed by `d`-tuples of subsets of
`{1, ..., m}` give `max_k |∑ λ_k(𝐧) ΔH_𝐧 f| ≥ (m/2)^d` on `[0,1)^d` for `f(x) = ∏ F(x_j)`,
`F = r_1 + ... + r_m`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- The Rademacher function `r_l` on `[0,1)`. -/
private noncomputable def rademacher (l : ℤ) (x : ℝ) : ℂ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then (-1 : ℂ) ^ ⌊(2 : ℝ) ^ l * x⌋ else 0

private theorem mem_Ico_iff_floor (k : ℕ) (x : ℝ) :
    x ∈ Set.Ico (0 : ℝ) 1 ↔
      0 ≤ ⌊(2 : ℝ) ^ (k : ℤ) * x⌋ ∧ ⌊(2 : ℝ) ^ (k : ℤ) * x⌋ < (2 : ℤ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
  rw [Int.floor_nonneg, Int.floor_lt, Set.mem_Ico]
  have e : (((2 : ℤ) ^ k : ℤ) : ℝ) = (2 : ℝ) ^ (k : ℤ) := by push_cast; rw [zpow_natCast]
  rw [e]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      rw [not_le] at h
      nlinarith
    · by_contra h
      rw [not_lt] at h
      nlinarith

private theorem rademacher_apply (k : ℕ) (x : ℝ) :
    rademacher k x = if 0 ≤ ⌊(2 : ℝ) ^ (k : ℤ) * x⌋ ∧ ⌊(2 : ℝ) ^ (k : ℤ) * x⌋ < (2 : ℤ) ^ k
      then (-1 : ℂ) ^ ⌊(2 : ℝ) ^ (k : ℤ) * x⌋ else 0 := by
  unfold rademacher
  simp only [mem_Ico_iff_floor k x]

private theorem haarAverage_of_const_on (n : ℤ) (f : ℝ → ℂ) (x : ℝ) (c : ℂ)
    (h : ∀ t ∈ dyadicInterval n x, f t = c) : haarAverage n f x = c := by
  unfold haarAverage
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval n x) h, setIntegral_const]
  rw [Measure.real, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity), smul_smul]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

private theorem haarAverage_self (k : ℕ) (x : ℝ) :
    haarAverage k (rademacher k) x = rademacher k x := by
  refine haarAverage_of_const_on _ _ _ _ fun t ht => ?_
  rw [rademacher_apply, rademacher_apply, mem_dyadicInterval_iff_floor_eq.mp ht]


private theorem measurable_rademacher (l : ℤ) : Measurable (rademacher l) := by
  unfold rademacher
  refine Measurable.ite measurableSet_Ico ?_ measurable_const
  have h1 : Measurable fun x : ℝ => ⌊(2 : ℝ) ^ l * x⌋ :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_from_top (f := fun j : ℤ => (-1 : ℂ) ^ j)).comp h1

private theorem norm_rademacher_le (l : ℤ) (x : ℝ) : ‖rademacher l x‖ ≤ 1 := by
  unfold rademacher
  split_ifs
  · simp
  · simp

private theorem integrable_rademacher (l : ℤ) : Integrable (rademacher l) := by
  have h : rademacher l = (Set.Ico (0 : ℝ) 1).indicator fun x => (-1 : ℂ) ^ ⌊(2 : ℝ) ^ l * x⌋ := by
    funext x
    simp only [rademacher, Set.indicator_apply]
  have hm : Measurable fun x : ℝ => (-1 : ℂ) ^ ⌊(2 : ℝ) ^ l * x⌋ :=
    (measurable_from_top (f := fun j : ℤ => (-1 : ℂ) ^ j)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  rw [h]
  refine (integrable_indicator_iff measurableSet_Ico).2 ?_
  refine Measure.integrableOn_of_bounded (μ := volume) (s := Set.Ico (0 : ℝ) 1) (M := 1)
    (by simp) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simp

private theorem haarAverage_pred (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    haarAverage ((k : ℤ) - 1) (rademacher k) x = 0 := by
  set q : ℤ := ⌊(2 : ℝ) ^ ((k : ℤ) - 1) * x⌋ with hq
  set h : ℝ := (2 : ℝ) ^ (-(k : ℤ)) with hh
  set a : ℝ := dyadicLeft ((k : ℤ) - 1) x with ha
  have hh0 : 0 < h := by positivity
  have hE : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
  have h2h : (2 : ℝ) ^ (-((k : ℤ) - 1)) = 2 * h := by
    rw [hh, show -((k : ℤ) - 1) = -(k : ℤ) + 1 by ring, zpow_add_one₀ (by norm_num)]
    ring
  have hI0 : dyadicInterval ((k : ℤ) - 1) x = Set.Ico a (a + 2 * h) := by
    rw [dyadicInterval_eq, h2h]
  have hI : dyadicInterval ((k : ℤ) - 1) x = Set.Ico a (a + h) ∪ Set.Ico (a + h) (a + 2 * h) := by
    rw [hI0, Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have hak : (2 : ℝ) ^ (k : ℤ) * a = 2 * q := by
    rw [ha, dyadicLeft_eq, ← mul_assoc, ← zpow_add₀ (by norm_num)]
    have : (k : ℤ) + -((k : ℤ) - 1) = 1 := by ring
    rw [this]
    simp
    rfl
  have hkh : (2 : ℝ) ^ (k : ℤ) * h = 1 := by
    rw [hh, ← zpow_add₀ (by norm_num)]
    simp
  have first : ∀ t ∈ Set.Ico a (a + h), ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ = 2 * q := by
    intro t ht
    rw [Int.floor_eq_iff]
    have h1 := mul_le_mul_of_nonneg_left ht.1 hE.le
    have h2 := mul_lt_mul_of_pos_left ht.2 hE
    push_cast
    constructor <;> nlinarith
  have second : ∀ t ∈ Set.Ico (a + h) (a + 2 * h), ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ = 2 * q + 1 := by
    intro t ht
    rw [Int.floor_eq_iff]
    have h1 := mul_le_mul_of_nonneg_left ht.1 hE.le
    have h2 := mul_lt_mul_of_pos_left ht.2 hE
    push_cast
    constructor <;> nlinarith
  have hpow : ((2 : ℤ) ^ k) = 2 * 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]; ring
  set c : ℂ := if 0 ≤ 2 * q ∧ 2 * q < (2 : ℤ) ^ k then (-1 : ℂ) ^ (2 * q) else 0 with hc
  have hneg : (if 0 ≤ 2 * q + 1 ∧ 2 * q + 1 < (2 : ℤ) ^ k then (-1 : ℂ) ^ (2 * q + 1) else 0) =
      -c := by
    rw [hc]
    by_cases hcond : 0 ≤ 2 * q ∧ 2 * q < (2 : ℤ) ^ k
    · have hcond' : 0 ≤ 2 * q + 1 ∧ 2 * q + 1 < (2 : ℤ) ^ k := by omega
      simp only [hcond, hcond', and_self, ↓reduceIte, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring
    · have hcond' : ¬ (0 ≤ 2 * q + 1 ∧ 2 * q + 1 < (2 : ℤ) ^ k) := by omega
      simp only [hcond, hcond', ↓reduceIte]
      simp
  have e1 : ∀ t ∈ Set.Ico a (a + h), rademacher k t = c := by
    intro t ht
    rw [rademacher_apply, first t ht]
  have e2 : ∀ t ∈ Set.Ico (a + h) (a + 2 * h), rademacher k t = -c := by
    intro t ht
    rw [rademacher_apply, second t ht, hneg]
  unfold haarAverage
  rw [hI, setIntegral_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico
    (integrable_rademacher k).integrableOn (integrable_rademacher k).integrableOn,
    setIntegral_congr_fun measurableSet_Ico e1, setIntegral_congr_fun measurableSet_Ico e2,
    setIntegral_const, setIntegral_const]
  have v1 : volume.real (Set.Ico a (a + h)) = h := by
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring_nf
  have v2 : volume.real (Set.Ico (a + h) (a + 2 * h)) = h := by
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring_nf
  rw [v1, v2]
  simp

private theorem haarDifference_rademacher (l : ℤ) (hl : 1 ≤ l) (n : ℤ) (x : ℝ) :
    haarDifference n (rademacher l) x = if n = l then rademacher l x else 0 := by
  lift l to ℕ using (by omega)
  have hΔ : dyadicDifference (l : ℤ) (rademacher l) = rademacher l := by
    funext y
    change haarAverage l (rademacher l) y - haarAverage ((l : ℤ) - 1) (rademacher l) y = _
    rw [haarAverage_self, haarAverage_pred l (by omega) y, sub_zero]
  have := dyadicDifference_dyadicDifference (integrable_rademacher l).locallyIntegrable n l x
  rw [hΔ] at this
  exact this

private theorem haarDifference_sum (s : Finset ℤ) (n : ℤ) (g : ℤ → ℝ → ℂ)
    (hg : ∀ l ∈ s, Integrable (g l)) (x : ℝ) :
    haarDifference n (fun y => ∑ l ∈ s, g l y) x = ∑ l ∈ s, haarDifference n (g l) x := by
  unfold haarDifference haarAverage
  rw [integral_finsetSum _ (fun l hl => (hg l hl).integrableOn),
    integral_finsetSum _ (fun l hl => (hg l hl).integrableOn)]
  simp only [Finset.smul_sum, Finset.sum_sub_distrib]

/-- The sum `r_1 + ... + r_m`. -/
private noncomputable def radSum (m : ℕ) (y : ℝ) : ℂ := ∑ l ∈ Finset.Icc (1 : ℤ) m, rademacher l y

private theorem haarDifference_radSum (m : ℕ) (n : ℤ) (y : ℝ) :
    haarDifference n (radSum m) y = if n ∈ Finset.Icc (1 : ℤ) m then rademacher n y else 0 := by
  unfold radSum
  rw [haarDifference_sum _ _ (fun l => rademacher l) (fun l _ => integrable_rademacher l)]
  rw [Finset.sum_congr rfl (fun l hl => haarDifference_rademacher l (Finset.mem_Icc.1 hl).1 n y)]
  exact Finset.sum_ite_eq _ _ _

private theorem enorm_rademacher_of_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (l : ℤ) :
    ‖rademacher l x‖ₑ = 1 := by
  unfold rademacher
  simp only [hx, ↓reduceIte]
  rw [← ofReal_norm]
  simp

private theorem rademacher_of_notMem {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) (l : ℤ) :
    rademacher l x = 0 := by
  unfold rademacher
  simp only [hx, ↓reduceIte]

private theorem measurable_radSum (m : ℕ) : Measurable (radSum m) := by
  unfold radSum
  exact Finset.measurable_fun_sum _ fun l _ => measurable_rademacher l

private theorem khintchine {pr : ℝ} (hp : 1 < pr) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : ℕ,
    ∫⁻ x, ‖radSum m x‖ₑ ^ pr ≤ C * (m : ℝ≥0∞) ^ (pr / 2) := by
  obtain ⟨C, hC, h⟩ := lintegral_haar_sum_le hp
  refine ⟨C, hC, fun m => ?_⟩
  have h1 := h ℂ (Finset.Icc (1 : ℤ) m) (fun n => rademacher n)
    (fun n => (measurable_rademacher n).aestronglyMeasurable)
  have e1 : ∀ x, ∑ n ∈ Finset.Icc (1 : ℤ) m, dyadicDifference n (rademacher n) x = radSum m x := by
    intro x
    unfold radSum
    refine Finset.sum_congr rfl fun n hn => ?_
    exact haarDifference_rademacher n (Finset.mem_Icc.1 hn).1 n x |>.trans (by simp)
  simp only [e1] at h1
  have hpos : 0 < pr / 2 := by linarith
  have e2 : ∀ x, (∑ n ∈ Finset.Icc (1 : ℤ) m, ‖rademacher n x‖ₑ ^ (2 : ℝ)) ^ (pr / 2) =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ => (m : ℝ≥0∞) ^ (pr / 2)) x := by
    intro x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      simp only [enorm_rademacher_of_mem hx, ENNReal.one_rpow, Finset.sum_const, Int.card_Icc,
        nsmul_eq_mul, mul_one]
      simp
    · rw [Set.indicator_of_notMem hx]
      simp only [rademacher_of_notMem hx, eNorm_zero]
      rw [ENNReal.zero_rpow_of_pos (by norm_num)]
      simp [ENNReal.zero_rpow_of_pos hpos]
  simp only [e2] at h1
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico] at h1
  simpa using h1

section Tensor

variable {d : ℕ}

private theorem ae_ae_update (i : Fin d) {P : (Fin d → ℝ) → Prop} (hP : ∀ᵐ y, P y) :
    ∀ᵐ x : Fin d → ℝ, ∀ᵐ s : ℝ, P (Function.update x i s) := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have h1 : ∀ᵐ q ∂(volume : Measure ((Fin m → ℝ) × ℝ)),
        P ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm q.swap) := by
      have h0 := (mp.symm _).quasiMeasurePreserving.ae hP
      rw [Measure.volume_eq_prod] at h0 ⊢
      exact (Measure.measurePreserving_swap).quasiMeasurePreserving.ae h0
    rw [Measure.volume_eq_prod] at h1
    have h2 := Measure.ae_ae_of_ae_prod h1
    have h3 : ∀ᵐ x : Fin (m + 1) → ℝ, ∀ᵐ s : ℝ,
        P ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
          (s, i.removeNth x)) := by
      refine ((Measure.quasiMeasurePreserving_snd.comp mp.quasiMeasurePreserving).ae h2).mono ?_
      intro x hx
      exact hx
    refine h3.mono fun x hx => hx.mono fun s hs => ?_
    convert hs using 2
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private theorem haarDifference_congr_ae (n : ℤ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (x : ℝ) :
    haarDifference n f x = haarDifference n g x := by
  unfold haarDifference haarAverage
  have e : ∀ m, ∫ t in dyadicInterval m x, f t = ∫ t in dyadicInterval m x, g t := fun m =>
    setIntegral_congr_ae (s := dyadicInterval m x) measurableSet_Ico (h.mono fun t ht _ => ht)
  rw [e, e]

private theorem tensorHaarDifference_congr_ae (n : Fin d → ℤ) {F G : (Fin d → ℝ) → ℂ}
    (h : F =ᵐ[volume] G) : tensorHaarDifference n F =ᵐ[volume] tensorHaarDifference n G := by
  unfold tensorHaarDifference
  generalize List.finRange d = l
  induction l with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldr_cons]
    filter_upwards [ae_ae_update i ih] with x hx
    exact (haarDifference_congr_ae (n i) hx (x i))

private theorem haarDifference_mul_const (n : ℤ) (F : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    haarDifference n (fun s => F s * c) x = haarDifference n F x * c := by
  simp only [haarDifference, haarAverage, integral_mul_const, smul_mul_assoc, sub_mul]

private theorem foldr_prod (n : Fin d → ℤ) (F : ℝ → ℂ) (l : List (Fin d)) (hl : l.Nodup)
    (x : Fin d → ℝ) :
    l.foldr (fun j g x => haarDifference (n j) (fun s => g (Function.update x j s)) (x j))
        (fun y => ∏ j, F (y j)) x =
      ∏ j, (if j ∈ l then haarDifference (n j) F (x j) else F (x j)) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons]
    have e1 : ∀ s : ℝ, l.foldr (fun j g x => haarDifference (n j)
        (fun s => g (Function.update x j s)) (x j)) (fun y => ∏ j, F (y j))
          (Function.update x i s) =
        F s * ∏ j ∈ Finset.univ.erase i,
          (if j ∈ l then haarDifference (n j) F (x j) else F (x j)) := by
      intro s
      rw [ih hl.2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, hl.1, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [e1]
    rw [haarDifference_mul_const, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [List.mem_cons, true_or, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [this, false_or]

private theorem tensorHaarDifference_prod (n : Fin d → ℤ) (F : ℝ → ℂ) (x : Fin d → ℝ) :
    tensorHaarDifference n (fun y => ∏ j, F (y j)) x = ∏ j, haarDifference (n j) F (x j) := by
  unfold tensorHaarDifference
  rw [foldr_prod n F _ (List.nodup_finRange d)]
  simp only [List.mem_finRange, ↓reduceIte]

end Tensor

section Norms

private theorem lintegral_prod_pi' :
    ∀ {d : ℕ} (g : Fin d → ℝ → ℝ≥0∞), (∀ j, Measurable (g j)) →
      ∫⁻ y : Fin d → ℝ, ∏ j, g j (y j) = ∏ j, ∫⁻ t, g j t := by
  intro d
  induction d with
  | zero =>
    intro g _
    rw [volume_pi, Measure.pi_of_empty _ (fun i => i.elim0)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
  | succ d ih =>
    intro g hg
    have hF : Measurable fun y : Fin (d + 1) → ℝ => ∏ j, g j (y j) :=
      Finset.measurable_prod _ fun j _ => (hg j).comp (measurable_pi_apply j)
    rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × (Fin d → ℝ) => ∏ j, g j ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j))
        (hF.comp (measurePreserving_finCons d).measurable).aemeasurable]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hm : Measurable fun t : Fin d → ℝ => ∏ j : Fin d, g j.succ (t j) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    have e : ∀ s : ℝ, ∫⁻ t : Fin d → ℝ, g 0 s * ∏ j : Fin d, g j.succ (t j) =
        g 0 s * ∏ j : Fin d, ∫⁻ t, g j.succ t := fun s => by
      rw [lintegral_const_mul _ hm, ih (fun j => g j.succ) fun j => hg j.succ]
    simp only [e]
    rw [lintegral_mul_const _ (hg 0)]

private theorem eNorm_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, eNorm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private theorem eLpNorm_prod_pow {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (F : ℝ → ℂ)
    (hF : Measurable F) :
    eLpNorm (fun x : Fin d → ℝ => ∏ j, F (x j)) p volume = eLpNorm F p volume ^ d := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hP : Measurable fun x : Fin d → ℝ => ∏ j, F (x j) :=
    Finset.measurable_prod _ fun j _ => hF.comp (measurable_pi_apply j)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hP.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hF.aestronglyMeasurable]
  have e : ∀ x : Fin d → ℝ, ‖∏ j, F (x j)‖ₑ ^ p.toReal = ∏ j, ‖F (x j)‖ₑ ^ p.toReal := by
    intro x
    rw [eNorm_prod_complex, ENNReal.prod_rpow_of_nonneg hpr.le]
  simp only [e]
  rw [lintegral_prod_pi' (fun _ => fun t => ‖F t‖ₑ ^ p.toReal)
    (fun _ => hF.eNorm.pow_const _), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

private theorem eLpNorm_radSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ m : ℕ, eLpNorm (radSum m) p volume ≤ ENNReal.ofReal (κ * √m) := by
  have hp0 : p ≠ 0 := by positivity
  have hpr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
    simpa using this
  obtain ⟨C, hC, h⟩ := khintchine hpr
  have hK : C ^ (1 / p.toReal) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hC
  refine ⟨(C ^ (1 / p.toReal)).toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne (measurable_radSum m).aestronglyMeasurable]
  calc (∫⁻ x, ‖radSum m x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (C * (m : ℝ≥0∞) ^ (p.toReal / 2)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (h m) (by positivity)
    _ = C ^ (1 / p.toReal) * ((m : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        have : p.toReal / 2 * (1 / p.toReal) = 1 / 2 := by field_simp
        rw [this]
    _ = ENNReal.ofReal ((C ^ (1 / p.toReal)).toReal * √m) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK,
          Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_natCast]

end Norms

section Rows

private theorem coeFn_finsetSum_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (u : ι → LpSpace d p) :
    (↑(∑ i ∈ s, c i • u i : LpSpace d p) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun x => ∑ i ∈ s, c i * u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ p volume
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • u i) (∑ j ∈ s, c j • u j), Lp.coeFn_smul (c i) (u i),
      ih] with t h1 h2 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h4, smul_eq_mul]

private theorem rademacher_cases {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (l : ℤ) :
    rademacher l y = 1 ∨ rademacher l y = -1 := by
  unfold rademacher
  simp only [hy, ↓reduceIte]
  rcases Int.even_or_odd ⌊(2 : ℝ) ^ l * y⌋ with h | h
  · exact Or.inl (h.neg_one_zpow)
  · exact Or.inr (h.neg_one_zpow)

private theorem exists_sign_set (m : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃ s : Finset ℤ, s ⊆ Finset.Icc (1 : ℤ) m ∧ (m : ℝ) / 2 ≤ s.card ∧
      ‖∑ l ∈ s, rademacher l y‖ = s.card := by
  classical
  have hcard : ((Finset.Icc (1 : ℤ) m).filter fun l => rademacher l y = 1).card +
      ((Finset.Icc (1 : ℤ) m).filter fun l => ¬ rademacher l y = 1).card = m := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  set pos := (Finset.Icc (1 : ℤ) m).filter fun l => rademacher l y = 1 with hpos
  set neg := (Finset.Icc (1 : ℤ) m).filter fun l => ¬ rademacher l y = 1 with hneg
  by_cases h : (m : ℝ) ≤ 2 * pos.card
  · refine ⟨pos, Finset.filter_subset _ _, by linarith, ?_⟩
    have : ∑ l ∈ pos, rademacher l y = (pos.card : ℂ) := by
      rw [Finset.sum_congr rfl (fun l hl => (Finset.mem_filter.1 hl).2)]
      simp [hpos]
    rw [this]
    simp
  · refine ⟨neg, Finset.filter_subset _ _, ?_, ?_⟩
    · have : (pos.card : ℝ) + neg.card = m := by exact_mod_cast hcard
      linarith
    · have : ∑ l ∈ neg, rademacher l y = -(neg.card : ℂ) := by
        rw [Finset.sum_congr rfl (fun l hl => (rademacher_cases hy l).resolve_left
          (Finset.mem_filter.1 hl).2)]
        simp [hneg]
      rw [this]
      simp

private abbrev RowIdx (d m : ℕ) := Fin d → ↥(Finset.Icc (1 : ℤ) m).powerset

private def rowOf {d m : ℕ} (σ : RowIdx d m) (n : Fin d → ℤ) : ℂ :=
  ∏ j, if n j ∈ (σ j).1 then 1 else 0

private noncomputable def rows (d m : ℕ) (k : ℕ) (n : Fin d → ℤ) : ℂ :=
  if hk : k < Fintype.card (RowIdx d m) then
    rowOf ((Fintype.equivFin (RowIdx d m)).symm ⟨k, hk⟩) n else 0

private theorem norm_rowOf_le {d m : ℕ} (σ : RowIdx d m) (n : Fin d → ℤ) : ‖rowOf σ n‖ ≤ 1 := by
  unfold rowOf
  rw [norm_prod]
  calc ∏ j, ‖if n j ∈ (σ j).1 then (1 : ℂ) else 0‖ ≤ ∏ _j : Fin d, (1 : ℝ) :=
        by gcongr with j; split_ifs <;> simp
    _ = 1 := by simp

private theorem norm_rows_le (d m k : ℕ) (n : Fin d → ℤ) : ‖rows d m k n‖ ≤ 1 := by
  unfold rows
  split_ifs
  · exact norm_rowOf_le _ _
  · simp

private theorem rows_zero_or_one (d m k : ℕ) (n : Fin d → ℤ) :
    rows d m k n = 0 ∨ rows d m k n = 1 := by
  unfold rows
  split_ifs
  · unfold rowOf
    rw [Finset.prod_ite_zero]
    split_ifs <;> simp
  · exact Or.inl rfl

private theorem card_rowIdx (d m : ℕ) : Fintype.card (RowIdx d m) = (2 ^ m) ^ d := by
  simp [Fintype.card_pi, Finset.prod_const]

private theorem rows_eq_zero_of_le (d m k : ℕ) (hk : (2 ^ m) ^ d ≤ k) : rows d m k = 0 := by
  funext n
  unfold rows
  rw [dite_eq_right_iff.2 (fun h => absurd h (by rw [card_rowIdx]; omega))]
  rfl

private theorem rowOf_eq_zero {d m : ℕ} (σ : RowIdx d m) (n : Fin d → ℤ)
    (hn : n ∉ Fintype.piFinset fun _ : Fin d => Finset.Icc (1 : ℤ) m) : rowOf σ n = 0 := by
  rw [Fintype.mem_piFinset] at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  unfold rowOf
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have : n j ∉ (σ j).1 := fun h => hj (Finset.mem_powerset.1 (σ j).2 h)
  simp [this]

private theorem rows_eq_zero {d m : ℕ} (k : ℕ) (n : Fin d → ℤ)
    (hn : n ∉ Fintype.piFinset fun _ : Fin d => Finset.Icc (1 : ℤ) m) : rows d m k n = 0 := by
  unfold rows
  split_ifs
  · exact rowOf_eq_zero _ _ hn
  · rfl

private theorem rows_equivFin {d m : ℕ} (σ : RowIdx d m) (n : Fin d → ℤ) :
    rows d m ((Fintype.equivFin (RowIdx d m) σ : Fin _) : ℕ) n = rowOf σ n := by
  unfold rows
  simp only [(Fintype.equivFin (RowIdx d m) σ).2, ↓reduceDIte, Fin.eta,
    Equiv.symm_apply_apply]

private theorem rowSum {d m : ℕ} (σ : RowIdx d m) (x : Fin d → ℝ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) m),
      rowOf σ n * ∏ j, (if n j ∈ Finset.Icc (1 : ℤ) m then rademacher (n j) (x j) else 0) =
    ∏ j, ∑ l ∈ (σ j).1, rademacher l (x j) := by
  unfold rowOf
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun _ : Fin d => Finset.Icc (1 : ℤ) m)
    (fun j l => (if l ∈ (σ j).1 then (1 : ℂ) else 0) *
      (if l ∈ Finset.Icc (1 : ℤ) m then rademacher l (x j) else 0))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsub : (σ j).1 ⊆ Finset.Icc (1 : ℤ) m := Finset.mem_powerset.1 (σ j).2
  rw [Finset.sum_congr rfl (g := fun l => if l ∈ (σ j).1 then rademacher l (x j) else 0)]
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  · intro l hl
    simp only [hl, ↓reduceIte]
    split_ifs <;> simp

end Rows

section Main

private theorem exists_rows {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ m : ℕ, eLpNorm (radSum m) p volume ≤ ENNReal.ofReal (κ * √m))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : LpSpace d p, eLpNorm f p volume ≤ ENNReal.ofReal ((κ * √m) ^ d) ∧
      ENNReal.ofReal (((m : ℝ) / 2) ^ d) ≤
        eLpNorm (maximalSum (rows d m) fun n => haarBlock n f) p volume := by
  classical
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  obtain ⟨P, hPdef⟩ : ∃ P : (Fin d → ℝ) → ℂ, P = fun x => ∏ j, radSum m (x j) := ⟨_, rfl⟩
  have hPm : Measurable P := by
    rw [hPdef]
    exact Finset.measurable_prod _ fun j _ => (measurable_radSum m).comp (measurable_pi_apply j)
  have hPn : eLpNorm P p volume ≤ ENNReal.ofReal ((κ * √m) ^ d) := by
    rw [hPdef, eLpNorm_prod_pow hp0 hp'.ne _ (measurable_radSum m),
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (hκ m) d
  have hP : MemLp P p volume := lt_of_le_of_lt hPn ENNReal.ofReal_lt_top
  obtain ⟨f, hfdef⟩ : ∃ f : LpSpace d p, f = hP.toLp P := ⟨_, rfl⟩
  have hfP : (f : (Fin d → ℝ) → ℂ) =ᵐ[volume] P := by rw [hfdef]; exact MemLp.coeFn_toLp hP
  refine ⟨f, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hfP]
    exact hPn
  -- the blocks of `f`
  have hblock : ∀ᵐ x : Fin d → ℝ, ∀ n : Fin d → ℤ, (haarBlock n f : LpSpace d p) x =
      ∏ j, (if n j ∈ Finset.Icc (1 : ℤ) m then rademacher (n j) (x j) else 0) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(FourierHaarMultipliers.hasSum_haarBlock d hp hp' f).1 n,
      tensorHaarDifference_congr_ae n hfP] with x h1 h2
    rw [h1, h2, hPdef, tensorHaarDifference_prod]
    simp only [haarDifference_radSum]
  set S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (1 : ℤ) m with hS
  have hsum : ∀ k, (∑' n, rows d m k n • haarBlock n f : LpSpace d p) =
      ∑ n ∈ S, rows d m k n • haarBlock n f := by
    intro k
    refine tsum_eq_sum fun n hn => ?_
    rw [rows_eq_zero k n hn, zero_smul]
  have hae : ∀ᵐ x : Fin d → ℝ, ∀ k, ((∑' n, rows d m k n • haarBlock n f : LpSpace d p) :
      (Fin d → ℝ) → ℂ) x = ∑ n ∈ S, rows d m k n *
        ∏ j, (if n j ∈ Finset.Icc (1 : ℤ) m then rademacher (n j) (x j) else 0) := by
    have h2 : ∀ k, ∀ᵐ x : Fin d → ℝ, (↑(∑ n ∈ S, rows d m k n • haarBlock n f : LpSpace d p) :
        (Fin d → ℝ) → ℂ) x = ∑ n ∈ S, rows d m k n * (haarBlock n f : LpSpace d p) x :=
      fun k => coeFn_finsetSum_smul S _ _
    filter_upwards [hblock, ae_all_iff.2 h2] with x hx hx2 k
    rw [hsum k, hx2 k]
    exact Finset.sum_congr rfl fun n _ => by rw [hx n]
  set cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1 with hcube
  have hpoint : ∀ᵐ x : Fin d → ℝ, x ∈ cube →
      ENNReal.ofReal (((m : ℝ) / 2) ^ d) ≤ maximalSum (rows d m) (fun n => haarBlock n f) x := by
    filter_upwards [hae] with x hx hxc
    have hxj : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1 := fun j => hxc j (Set.mem_univ j)
    choose s hs1 hs2 hs3 using fun j => exists_sign_set m (hxj j)
    let σ : RowIdx d m := fun j => ⟨s j, Finset.mem_powerset.2 (hs1 j)⟩
    refine le_trans ?_ (le_iSup _ ((Fintype.equivFin (RowIdx d m) σ : Fin _) : ℕ))
    rw [hx]
    simp only [rows_equivFin]
    rw [rowSum, eNorm_prod_complex]
    have hfac : ∀ j, ENNReal.ofReal ((m : ℝ) / 2) ≤ ‖∑ l ∈ (σ j).1, rademacher l (x j)‖ₑ := by
      intro j
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      change (m : ℝ) / 2 ≤ ‖∑ l ∈ s j, rademacher l (x j)‖
      rw [hs3 j]
      exact hs2 j
    calc ENNReal.ofReal (((m : ℝ) / 2) ^ d) = ∏ _j : Fin d, ENNReal.ofReal ((m : ℝ) / 2) := by
          rw [ENNReal.ofReal_pow (by positivity), Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun j _ => hfac j
  have hcube_meas : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol : volume cube = 1 := by
    rw [hcube, volume_pi_pi]
    simp
  calc ENNReal.ofReal (((m : ℝ) / 2) ^ d)
      = eLpNorm (cube.indicator fun _ => ENNReal.ofReal (((m : ℝ) / 2) ^ d)) p volume := by
        rw [eLpNorm_indicator_const hcube_meas.nullMeasurableSet hp0 hp'.ne, hvol]
        simp
    _ ≤ _ := by
        refine eLpNorm_mono_eNorm_ae (measurable_const.indicator hcube_meas).aestronglyMeasurable ?_
        filter_upwards [hpoint] with x hx
        by_cases hxc : x ∈ cube
        · rw [Set.indicator_of_mem hxc]
          simpa using hx hxc
        · rw [Set.indicator_of_notMem hxc]
          simp

end Main

private theorem eLpNorm_maximalSum_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℤ) → ℂ) :
    eLpNorm (maximalSum Λ fun n => haarBlock n (0 : LpSpace d p)) p volume = 0 := by
  have hb : ∀ n : Fin d → ℤ, haarBlock n (0 : LpSpace d p) = 0 := fun n => by
    rw [haarBlock_eq_haarL hp hp' n 0, map_zero]
  have h0 : ∀ k, ∀ᵐ x : Fin d → ℝ,
      ((∑' n, Λ k n • haarBlock n (0 : LpSpace d p) : LpSpace d p) :
        (Fin d → ℝ) → ℂ) x = 0 := by
    intro k
    simp only [hb, smul_zero, tsum_zero]
    exact (Lp.coeFn_zero ℂ p volume).mono fun x hx => hx
  have : maximalSum Λ (fun n => haarBlock n (0 : LpSpace d p)) =ᵐ[volume] 0 := by
    filter_upwards [ae_all_iff.2 h0] with x hx
    simp only [maximalSum, hx, eNorm_zero, Pi.zero_apply]
    exact iSup_const
  rw [eLpNorm_congr_ae this]
  exact eLpNorm_zero

/-- **Lower bound of Theorem T4 for `ℋ*_Λ`** (tex:1147-1195, replaced by blueprint Section 8):
for every `1 < p < ∞` there is a constant `C` such that for every `N ≥ 2` some array `Λ` with
`N` rows and entries `0` and `1`, and some `f ≠ 0`, satisfy
`(1 + log N)^{d/2} ‖f‖_p ≤ C ‖ℋ*_Λ f‖_p`. -/
theorem exists_boundedArrays_haarBlock_ge_log (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) : ∃ C : ℝ≥0, ∀ N : ℕ, 2 ≤ N → ∃ Λ ∈ boundedArrays N d,
      (∀ k n, Λ k n = 0 ∨ Λ k n = 1) ∧ ∃ f : LpSpace d p, f ≠ 0 ∧
      ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume ≤
        C * eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume := by
  obtain ⟨κ, hκ0, hκ⟩ := eLpNorm_radSum_le hp hp'
  set c₁ : ℝ := (1 + 2 * (d : ℝ)) ^ ((d : ℝ) / 2) * κ ^ d * 2 ^ d with hc₁
  set c₂ : ℝ := (1 + (d : ℝ)) ^ ((d : ℝ) / 2) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨Real.toNNReal (c₁ + c₂), fun N hN => ?_⟩
  have hCe : ((Real.toNNReal (c₁ + c₂) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (c₁ + c₂) := rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hbig : 1 ≤ d ∧ 2 ^ d ≤ N
  · -- the main case
    obtain ⟨hd, hdN⟩ := hbig
    set m : ℕ := Nat.log 2 N / d with hm
    have hdm : d ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hdN
    have hm1 : 1 ≤ m := Nat.div_pos hdm hd
    have hmd : m * d ≤ Nat.log 2 N := Nat.div_mul_le_self _ _
    have hcardN : (2 ^ m) ^ d ≤ N := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by norm_num) hmd).trans (Nat.pow_log_le_self 2 (by omega))
    have hlt : Nat.log 2 N < (m + 1) * d := by
      have := Nat.lt_div_mul_add (a := Nat.log 2 N) hd
      rw [add_mul, one_mul]
      exact this
    have hNlt : (N : ℝ) < 2 ^ ((m + 1) * d) := by
      have h1 : N < 2 ^ (Nat.log 2 N).succ := Nat.lt_pow_succ_log_self (by norm_num) N
      have h2 : 2 ^ (Nat.log 2 N).succ ≤ 2 ^ ((m + 1) * d) :=
        Nat.pow_le_pow_right (by norm_num) hlt
      exact_mod_cast h1.trans_le h2
    have hlog : Real.log N < ((m : ℝ) + 1) * d := by
      have h1 := Real.log_lt_log hN0 hNlt
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      push_cast at h1
      have hmd0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * d := by positivity
      nlinarith
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hbase : 1 + Real.log N ≤ (1 + 2 * (d : ℝ)) * m := by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith
    obtain ⟨f, hfn, hfl⟩ := exists_rows (d := d) hp hp' κ hκ0 hκ m hm1
    have hmpos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    have hfne : f ≠ 0 := by
      rintro rfl
      rw [eLpNorm_maximalSum_zero hp hp'] at hfl
      have : (0 : ℝ≥0∞) < ENNReal.ofReal (((m : ℝ) / 2) ^ d) := ENNReal.ofReal_pos.2 (by positivity)
      exact absurd hfl (not_le.2 this)
    refine ⟨rows d m, ⟨norm_rows_le d m, fun k hk => rows_eq_zero_of_le d m k (hcardN.trans hk)⟩,
      rows_zero_or_one d m, f, hfne, ?_⟩
    have hb0 : 0 ≤ (1 + Real.log N) ^ ((d : ℝ) / 2) := by positivity
    have hreal : (1 + Real.log N) ^ ((d : ℝ) / 2) * (κ * √m) ^ d ≤
        (c₁ + c₂) * ((m : ℝ) / 2) ^ d := by
      have hs : (m : ℝ) = (√m) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have h1 : (1 + Real.log N) ^ ((d : ℝ) / 2) ≤
          (1 + 2 * (d : ℝ)) ^ ((d : ℝ) / 2) * (√m) ^ d := by
        calc (1 + Real.log N) ^ ((d : ℝ) / 2) ≤ ((1 + 2 * (d : ℝ)) * m) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
          _ = (1 + 2 * (d : ℝ)) ^ ((d : ℝ) / 2) * (m : ℝ) ^ ((d : ℝ) / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = _ := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1
              ring
      calc (1 + Real.log N) ^ ((d : ℝ) / 2) * (κ * √m) ^ d
          ≤ ((1 + 2 * (d : ℝ)) ^ ((d : ℝ) / 2) * (√m) ^ d) * (κ * √m) ^ d := by gcongr
        _ = c₁ * ((m : ℝ) / 2) ^ d := by
            rw [hc₁]
            conv_rhs => rw [hs]
            rw [div_pow]
            field_simp
            ring
        _ ≤ (c₁ + c₂) * ((m : ℝ) / 2) ^ d := by
            have : 0 ≤ c₂ * ((m : ℝ) / 2) ^ d := by positivity
            nlinarith
    calc ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume
        ≤ ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
            ENNReal.ofReal ((κ * √m) ^ d) := by gcongr
      _ = ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2) * (κ * √m) ^ d) :=
          (ENNReal.ofReal_mul hb0).symm
      _ ≤ ENNReal.ofReal ((c₁ + c₂) * ((m : ℝ) / 2) ^ d) := ENNReal.ofReal_le_ofReal hreal
      _ = ((Real.toNNReal (c₁ + c₂) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (((m : ℝ) / 2) ^ d) := by
          rw [hCe, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by gcongr
  · -- the small case: a single row `≡ 1`
    obtain ⟨f, hfn, hfl⟩ := exists_rows (d := d) hp hp' κ hκ0 hκ 1 le_rfl
    have hfne : f ≠ 0 := by
      rintro rfl
      rw [eLpNorm_maximalSum_zero hp hp'] at hfl
      have : (0 : ℝ≥0∞) < ENNReal.ofReal ((((1 : ℕ) : ℝ) / 2) ^ d) :=
        ENNReal.ofReal_pos.2 (by positivity)
      exact absurd hfl (not_le.2 this)
    set Λ : ℕ → (Fin d → ℤ) → ℂ := fun k _ => if k = 0 then 1 else 0 with hΛ
    have hb : (1 + Real.log N) ^ ((d : ℝ) / 2) ≤ c₂ := by
      rcases Nat.eq_zero_or_pos d with h0 | hd
      · subst h0
        simp [hc₂]
      · have hdN : N < 2 ^ d := by
          by_contra h
          exact hbig ⟨hd, not_lt.1 h⟩
        have h1 : Real.log N ≤ d := by
          have h2 : (N : ℝ) < 2 ^ d := by exact_mod_cast hdN
          have h3 := Real.log_lt_log hN0 h2
          rw [Real.log_pow] at h3
          have h4 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have h5 : (0 : ℝ) ≤ d := by positivity
          nlinarith
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hmax : eLpNorm f p volume ≤ eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume := by
      refine eLpNorm_mono_eNorm_ae (Lp.stronglyMeasurable f).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun x => ?_
      have hsum : (∑' n, Λ 0 n • haarBlock n f : LpSpace d p) = f := by
        simp only [hΛ, ↓reduceIte, one_smul]
        exact ((FourierHaarMultipliers.hasSum_haarBlock d hp hp' f).2.1).tsum_eq
      calc ‖(f : (Fin d → ℝ) → ℂ) x‖ₑ
          = ‖(∑' n, Λ 0 n • haarBlock n f : LpSpace d p) x‖ₑ := by rw [hsum]
        _ ≤ maximalSum Λ (fun n => haarBlock n f) x := le_iSup (fun k =>
            ‖(∑' n, Λ k n • haarBlock n f : LpSpace d p) x‖ₑ) 0
        _ = ‖maximalSum Λ (fun n => haarBlock n f) x‖ₑ := (eNorm_eq_self _).symm
    refine ⟨Λ, ⟨fun k n => ?_, fun k hk => ?_⟩, fun k n => ?_, f, hfne, ?_⟩
    · simp only [hΛ]
      split_ifs <;> simp
    · funext n
      simp only [hΛ, show ¬ k = 0 by omega, ↓reduceIte, Pi.zero_apply]
    · simp only [hΛ]
      split_ifs <;> simp
    · calc ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume
          ≤ ENNReal.ofReal (c₁ + c₂) * eLpNorm f p volume := by
            gcongr
            exact hb.trans (le_add_of_nonneg_left hc₁0)
        _ ≤ _ := by
            rw [← hCe]
            gcongr

end FourierHaarMultipliers
