-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.DyadicAverage
import FourierHaarMultipliers.MaximalTheorem
import FourierHaarMultipliers.StrongMaximalFunctionAPI
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# The Haar box sums converge to the identity in `L^p(ℝ^d)`

Source: tex:211-214 (`∑_𝐧 ΔH_𝐧 = I`) and tex:472-479 (the operators `ΔH_𝐧` on `ℝ^d`);
blueprint `docs/BLUEPRINT-PHASE3-RD-2026-12-12.md` §4.

For `1 < p < ∞` the sum of `ΔH_𝐧` over the box `[-N, N]^d` is `tensorL` of the kernel
`E_N - E_{-N-1}`, where `E_n` has kernel `2^n 1_{I_n(x)}(y)` (telescoping). These operators are
uniformly bounded by `2^d` (a `d`-dimensional Schur test for the positive kernel
`∏_j (e_N + e_{-N-1})`), so it suffices to treat continuous compactly supported `f`. For those,
expanding the product `∏_j (e_N - e_{-N-1}) - ∏_j e_N` telescopically, the term `∏_j e_N` tends to
`f` by continuity, the rest is bounded by `δ_N → 0`, and the domination by the product of one
dimensional maximal functions of `1_{[-R,R]}` gives `L^p` convergence by dominated convergence.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

private lemma sum_Icc_sub_succ {G : Type*} [AddCommGroup G] (g : ℤ → G) (m n : ℤ) (h : m ≤ n + 1) :
    ∑ a ∈ Finset.Icc m n, (g a - g (a - 1)) = g n - g (m - 1) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  have hn : ((n + 1 - m).toNat : ℤ) = n + 1 - m := Int.toNat_of_nonneg (by omega)
  have := Finset.sum_range_sub (fun i : ℕ => g (m - 1 + i)) (n + 1 - m).toNat
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have e : ∀ i : ℕ, g (m + i) - g (m + i - 1) = g (m - 1 + ((i + 1 : ℕ) : ℤ)) - g (m - 1 + i) :=
    fun i => by
      have h1 : m + (i : ℤ) = m - 1 + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : m + (i : ℤ) - 1 = m - 1 + i := by ring
      rw [h2, h1]
  simp only [e]
  rw [this, hn]
  have e1 : m - 1 + (n + 1 - m) = n := by ring
  rw [e1, Nat.cast_zero, add_zero]

private lemma lintegral_prod_pi (d : ℕ) (G : Fin d → ℝ → ℝ≥0∞) (hG : ∀ j, Measurable (G j)) :
    ∫⁻ y : Fin d → ℝ, ∏ j, G j (y j) = ∏ j, ∫⁻ s, G j s := by
  induction d with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty _ (fun i => i.elim0)]
    simp only [lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty]
  | succ d ih =>
    have hF : Measurable fun t : Fin (d + 1) → ℝ => ∏ j, G j (t j) :=
      Finset.measurable_prod _ fun j _ => (hG j).comp (measurable_pi_apply j)
    have hc : Measurable fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) :=
      (measurePreserving_finCons d).measurable
    rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × (Fin d → ℝ) =>
        ∏ j, G j ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j)) (hF.comp hc).aemeasurable,
      Fin.prod_univ_succ]
    have e : ∀ (s : ℝ) (t : Fin d → ℝ), (∏ j, G j ((Fin.cons s t : Fin (d + 1) → ℝ) j)) =
        G 0 s * ∏ j : Fin d, G j.succ (t j) := fun s t => by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [e]
    have hm : Measurable fun t : Fin d → ℝ => ∏ j : Fin d, G j.succ (t j) :=
      Finset.measurable_prod _ fun j _ => (hG j.succ).comp (measurable_pi_apply j)
    simp only [lintegral_const_mul _ hm, ih (fun j => G j.succ) (fun j => hG j.succ)]
    exact lintegral_mul_const _ (hG 0)


/-- Schur test for a nonnegative kernel with row and column integrals at most `B`. -/
private lemma schur_core {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {q : ℝ} (hq : 1 < q) {Kt : α → α → ℝ≥0∞} (hK : Measurable (Function.uncurry Kt))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hrow : ∀ x, ∫⁻ y, Kt x y ∂μ ≤ B)
    (hcol : ∀ y, ∫⁻ x, Kt x y ∂μ ≤ B) {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, Kt x y * g y ∂μ) ^ q ∂μ ≤ B ^ q * ∫⁻ y, g y ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  have hconj := Real.HolderConjugate.conjExponent hq
  set q' := Real.conjExponent q with hq'
  have hKx : ∀ x, Measurable (Kt x) := fun x => hK.comp measurable_prodMk_left
  have step : ∀ x, (∫⁻ y, Kt x y * g y ∂μ) ^ q ≤ B ^ (q - 1) * ∫⁻ y, Kt x y * g y ^ q ∂μ := by
    intro x
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (f := fun y => Kt x y ^ (1 / q) * g y) (g := fun y => Kt x y ^ (1 / q'))
      (((hKx x).pow_const _).mul hg).aemeasurable ((hKx x).pow_const _).aemeasurable
    have e1 : ∀ y, (Kt x y ^ (1 / q) * g y) ^ q = Kt x y * g y ^ q := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    have e2 : ∀ y, (Kt x y ^ (1 / q')) ^ q' = Kt x y := fun y => by
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hconj.symm.pos.ne', ENNReal.rpow_one]
    have hsum : 1 / q + 1 / q' = 1 := by
      have := hconj.inv_add_inv_eq_one
      simpa only [one_div] using this
    have e3 : ∀ y, (Kt x y ^ (1 / q) * g y) * Kt x y ^ (1 / q') = Kt x y * g y := fun y => by
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by
        have := hconj.symm.pos; positivity), hsum, ENNReal.rpow_one]
    simp only [Pi.mul_apply, e1, e2, e3] at hH
    have hq'0 : 0 < q' := hconj.symm.pos
    have hpow : (∫⁻ y, Kt x y * g y ∂μ) ^ q ≤
        ((∫⁻ y, Kt x y * g y ^ q ∂μ) ^ (1 / q) * (∫⁻ y, Kt x y ∂μ) ^ (1 / q')) ^ q :=
      ENNReal.rpow_le_rpow hH hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at hpow
    have hexp : 1 / q' * q = q - 1 := by
      have : q' = q / (q - 1) := by
        rw [hq']; unfold Real.conjExponent; field_simp
      rw [this]; field_simp
    rw [hexp, mul_comm] at hpow
    exact hpow.trans (mul_le_mul_left
      (ENNReal.rpow_le_rpow (hrow x) (show (0 : ℝ) ≤ q - 1 by linarith)) _)
  have hgq : Measurable fun y => g y ^ q := hg.pow_const q
  have hjm : Measurable fun p : α × α => Kt p.1 p.2 * g p.2 ^ q :=
    hK.mul (hgq.comp measurable_snd)
  calc ∫⁻ x, (∫⁻ y, Kt x y * g y ∂μ) ^ q ∂μ
      ≤ ∫⁻ x, B ^ (q - 1) * ∫⁻ y, Kt x y * g y ^ q ∂μ ∂μ := lintegral_mono step
    _ = B ^ (q - 1) * ∫⁻ x, ∫⁻ y, Kt x y * g y ^ q ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB)]
    _ = B ^ (q - 1) * ∫⁻ y, ∫⁻ x, Kt x y * g y ^ q ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hjm.aemeasurable]
    _ ≤ B ^ (q - 1) * ∫⁻ y, B * g y ^ q ∂μ := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) _
        rw [lintegral_mul_const _ (show Measurable fun x => Kt x y from
          hK.comp (measurable_id.prodMk measurable_const))]
        exact mul_le_mul_left (hcol y) _
    _ = B ^ q * ∫⁻ y, g y ^ q ∂μ := by
        have hBq : B ^ (q - 1) * B = B ^ q :=
          calc B ^ (q - 1) * B = B ^ (q - 1) * B ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = B ^ (q - 1 + 1) := (ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one).symm
            _ = B ^ q := by rw [sub_add_cancel]
        rw [lintegral_const_mul _ hgq, ← mul_assoc, hBq]


private lemma measurable_prod_kernel {d : ℕ} {K : Fin d → ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ j, Measurable (Function.uncurry (K j))) :
    Measurable (Function.uncurry fun x y : Fin d → ℝ => ∏ j, K j (x j) (y j)) :=
  Finset.measurable_prod _ fun j _ => by
    have h : Measurable fun a : (Fin d → ℝ) × (Fin d → ℝ) => (a.1 j, a.2 j) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact (hK j).comp h

/-- The `d`-dimensional Schur test for a product kernel. -/
private lemma schur_pi {q : ℝ} (hq : 1 < q) {d : ℕ} {K : Fin d → ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ j, Measurable (Function.uncurry (K j))) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hrow : ∀ j x, ∫⁻ y, K j x y ≤ A) (hcol : ∀ j y, ∫⁻ x, K j x y ≤ A)
    {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, (∏ j, K j (x j) (y j)) * g y) ^ q ≤
      (A ^ d) ^ q * ∫⁻ y, g y ^ q := by
  refine schur_core hq (measurable_prod_kernel hK) (ENNReal.pow_ne_top hA) (fun x => ?_)
    (fun y => ?_) hg
  · rw [lintegral_prod_pi d (fun j => K j (x j)) (fun j => (hK j).comp measurable_prodMk_left)]
    calc ∏ j, ∫⁻ s, K j (x j) s ≤ ∏ _j : Fin d, A := by gcongr with j; exact hrow j _
      _ = A ^ d := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [lintegral_prod_pi d (fun j => fun s => K j s (y j))
      (fun j => (hK j).comp (measurable_id.prodMk measurable_const))]
    calc ∏ j, ∫⁻ s, K j s (y j) ≤ ∏ _j : Fin d, A := by gcongr with j; exact hcol j _
      _ = A ^ d := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The kernel `2^n 1_{I_n(x)}(y)`. -/
private noncomputable def eK (n : ℤ) (x y : ℝ) : ℝ≥0∞ :=
  (dyadicInterval n x).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n)) y

private lemma eK_comm (n : ℤ) (x y : ℝ) : eK n x y = eK n y x := by
  have : y ∈ dyadicInterval n x ↔ x ∈ dyadicInterval n y := by
    simp only [mem_dyadicInterval_iff_floor_eq]
    exact eq_comm
  unfold eK
  by_cases h : y ∈ dyadicInterval n x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.mpr h'))]

private lemma measurable_eK (n : ℤ) : Measurable (Function.uncurry (eK n)) := by
  have hS : MeasurableSet {p : ℝ × ℝ | ⌊(2 : ℝ) ^ n * p.2⌋ = ⌊(2 : ℝ) ^ n * p.1⌋} :=
    measurableSet_eq_fun
      (Int.measurable_floor.comp ((measurable_snd).const_mul _))
      (Int.measurable_floor.comp ((measurable_fst).const_mul _))
  have : Function.uncurry (eK n) =
      Set.indicator {p : ℝ × ℝ | ⌊(2 : ℝ) ^ n * p.2⌋ = ⌊(2 : ℝ) ^ n * p.1⌋}
        (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n)) := by
    funext p
    simp only [Function.uncurry, eK]
    by_cases h : p.2 ∈ dyadicInterval n p.1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      exact mem_dyadicInterval_iff_floor_eq.mp h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      exact fun h' => h (mem_dyadicInterval_iff_floor_eq.mpr h')
  rw [this]
  exact measurable_const.indicator hS

private lemma ofReal_zpow_mul_volume' (n : ℤ) (x : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ n) * volume (dyadicInterval n x) = 1 := by
  rw [volume_dyadicInterval, ← ENNReal.ofReal_mul (by positivity), zpow_neg,
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

private lemma lintegral_eK_mul (n : ℤ) (x : ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ y, eK n x y * φ y = eDyadicAverage n φ x := by
  have : ∀ y, eK n x y * φ y =
      (dyadicInterval n x).indicator (fun y => ENNReal.ofReal ((2 : ℝ) ^ n) * φ y) y := by
    intro y
    unfold eK
    by_cases h : y ∈ dyadicInterval n x
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h, zero_mul]
  simp only [this]
  rw [lintegral_indicator (measurableSet_dyadicInterval n x), eDyadicAverage,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma lintegral_eK_right (n : ℤ) (x : ℝ) : ∫⁻ y, eK n x y = 1 := by
  have := lintegral_eK_mul n x (fun _ => 1)
  simp only [mul_one] at this
  rw [this, eDyadicAverage, setLIntegral_const, one_mul, ofReal_zpow_mul_volume']

private lemma lintegral_eK_left (n : ℤ) (y : ℝ) : ∫⁻ x, eK n x y = 1 := by
  simp only [eK_comm n _ y]
  exact lintegral_eK_right n y


/-- The complex kernel `2^n 1_{I_n(x)}(y)`. -/
private noncomputable def eC (n : ℤ) (x y : ℝ) : ℂ :=
  (dyadicInterval n x).indicator (fun _ => (((2 : ℝ) ^ n : ℝ) : ℂ)) y

private lemma enorm_eC (n : ℤ) (x y : ℝ) : ‖eC n x y‖ₑ = eK n x y := by
  unfold eC eK
  rw [eNorm_indicator_eq_indicator_eNorm]
  congr 1
  funext _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma measurable_eC (n : ℤ) : Measurable (Function.uncurry (eC n)) := by
  have hS : MeasurableSet {p : ℝ × ℝ | ⌊(2 : ℝ) ^ n * p.2⌋ = ⌊(2 : ℝ) ^ n * p.1⌋} :=
    measurableSet_eq_fun
      (Int.measurable_floor.comp ((measurable_snd).const_mul _))
      (Int.measurable_floor.comp ((measurable_fst).const_mul _))
  have : Function.uncurry (eC n) =
      Set.indicator {p : ℝ × ℝ | ⌊(2 : ℝ) ^ n * p.2⌋ = ⌊(2 : ℝ) ^ n * p.1⌋}
        (fun _ => (((2 : ℝ) ^ n : ℝ) : ℂ)) := by
    funext p
    simp only [Function.uncurry, eC]
    by_cases h : p.2 ∈ dyadicInterval n p.1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      exact mem_dyadicInterval_iff_floor_eq.mp h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      exact fun h' => h (mem_dyadicInterval_iff_floor_eq.mpr h')
  rw [this]
  exact measurable_const.indicator hS

private lemma integrable_eC (n : ℤ) (x : ℝ) : Integrable (eC n x) := by
  unfold eC
  rw [integrable_indicator_iff (measurableSet_dyadicInterval n x)]
  exact integrableOn_const (by rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top)

private lemma integral_eC (n : ℤ) (x : ℝ) : ∫ y, eC n x y = 1 := by
  unfold eC
  rw [integral_indicator_const _ (measurableSet_dyadicInterval n x), measureReal_def,
    volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    ← Complex.ofReal_mul, zpow_neg, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]


/-- The Schur test above, for an a.e.-measurable function. -/
private lemma schur_pi' {q : ℝ} (hq : 1 < q) {d : ℕ} {K : Fin d → ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ j, Measurable (Function.uncurry (K j))) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hrow : ∀ j x, ∫⁻ y, K j x y ≤ A) (hcol : ∀ j y, ∫⁻ x, K j x y ≤ A)
    {g : (Fin d → ℝ) → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, (∏ j, K j (x j) (y j)) * g y) ^ q ≤
      (A ^ d) ^ q * ∫⁻ y, g y ^ q := by
  have h1 : ∀ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, (∏ j, K j (x j) (y j)) * g y =
      ∫⁻ y : Fin d → ℝ, (∏ j, K j (x j) (y j)) * hg.mk g y := fun x =>
    lintegral_congr_ae (hg.ae_eq_mk.mono fun y hy => by simp only [hy])
  have h2 : ∫⁻ y, g y ^ q = ∫⁻ y, hg.mk g y ^ q :=
    lintegral_congr_ae (hg.ae_eq_mk.mono fun y hy => by simp only [hy])
  simp only [h1, h2]
  exact schur_pi hq hK hA hrow hcol hg.measurable_mk

private lemma measurable_eK_right (n : ℤ) (x : ℝ) : Measurable (eK n x) :=
  (measurable_eK n).of_uncurry_left

private lemma measurable_eK_left (n : ℤ) (y : ℝ) : Measurable fun x => eK n x y :=
  (measurable_eK n).of_uncurry_right

private lemma lintegral_eK_add_right (n m : ℤ) (x : ℝ) :
    ∫⁻ y, (eK n x y + eK m x y) = 2 := by
  rw [lintegral_add_left (measurable_eK_right n x),
    lintegral_eK_right, lintegral_eK_right, one_add_one_eq_two]

private lemma lintegral_eK_add_left (n m : ℤ) (y : ℝ) :
    ∫⁻ x, (eK n x y + eK m x y) = 2 := by
  rw [lintegral_add_left (measurable_eK_left n y), lintegral_eK_left, lintegral_eK_left,
    one_add_one_eq_two]

/-- The kernel of the box sum: `∑_{a ∈ [-N, N]} ΔH_a = E_N - E_{-N-1}`. -/
private noncomputable def pk (N : ℕ) (x y : ℝ) : ℂ := eC N x y - eC (-(N : ℤ) - 1) x y

private lemma eNorm_pk_le (N : ℕ) (x y : ℝ) :
    ‖pk N x y‖ₑ ≤ eK N x y + eK (-(N : ℤ) - 1) x y := by
  unfold pk
  refine (eNorm_sub_le).trans ?_
  rw [enorm_eC, enorm_eC]

/-- The box-sum operator as an integral operator. -/
private noncomputable def Tn {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y, (∏ j, pk N (x j) (y j)) * f y

private lemma eNorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, eNorm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private lemma eNorm_Tn_le {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ‖Tn N f x‖ₑ ≤ ∫⁻ y : Fin d → ℝ,
      (∏ j, (eK N (x j) (y j) + eK (-(N : ℤ) - 1) (x j) (y j))) * ‖f y‖ₑ := by
  refine eNorm_integral_le_lintegral_eNorm _ |>.trans (lintegral_mono fun y => ?_)
  rw [eNorm_mul, eNorm_finset_prod]
  gcongr with j
  exact eNorm_pk_le N _ _

private lemma lintegral_rpow_Tn_le {q : ℝ} (hq : 1 < q) {d : ℕ} (N : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : AEMeasurable fun y => ‖f y‖ₑ) :
    ∫⁻ x, ‖Tn N f x‖ₑ ^ q ≤ (2 ^ d) ^ q * ∫⁻ y, ‖f y‖ₑ ^ q := by
  have hK : ∀ _j : Fin d, Measurable (Function.uncurry fun x y : ℝ =>
      eK N x y + eK (-(N : ℤ) - 1) x y) := fun _ => (measurable_eK N).add (measurable_eK _)
  refine (lintegral_mono fun x => ENNReal.rpow_le_rpow (eNorm_Tn_le N f x)
    (by linarith)).trans ?_
  exact schur_pi' hq hK (A := 2) (by norm_num) (fun _ x => (lintegral_eK_add_right _ _ x).le)
    (fun _ y => (lintegral_eK_add_left _ _ y).le) hf


/-- The indicator of `[-R, R]`. -/
private noncomputable def indJ (R : ℝ) : ℝ → ℝ≥0∞ := (Set.Icc (-R) R).indicator fun _ => 1

private lemma measurable_indJ (R : ℝ) : Measurable (indJ R) :=
  measurable_const.indicator measurableSet_Icc

private lemma indJ_le_one (R s : ℝ) : indJ R s ≤ 1 := by
  unfold indJ
  by_cases h : s ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; exact zero_le

private lemma prod_indJ_le_one {d : ℕ} (R : ℝ) (y : Fin d → ℝ) : ∏ j, indJ R (y j) ≤ 1 := by
  calc ∏ j, indJ R (y j) ≤ ∏ _j : Fin d, (1 : ℝ≥0∞) := by
        gcongr with j; exact indJ_le_one R _
    _ = 1 := Finset.prod_const_one

/-- Integral of a product kernel against the box `[-R, R]^d`. -/
private lemma lintegral_prod_box {d : ℕ} (R : ℝ) (c : Fin d → ℝ → ℝ≥0∞)
    (hc : ∀ j, Measurable (c j)) (m : ℝ≥0∞) :
    ∫⁻ y : Fin d → ℝ, (∏ j, c j (y j)) * (m * ∏ j, indJ R (y j)) =
      m * ∏ j, ∫⁻ s, c j s * indJ R s := by
  have e : ∀ y : Fin d → ℝ, (∏ j, c j (y j)) * (m * ∏ j, indJ R (y j)) =
      m * ∏ j, (c j (y j) * indJ R (y j)) := fun y => by
    rw [Finset.prod_mul_distrib]; ring
  simp only [e]
  have hm : Measurable fun y : Fin d → ℝ => ∏ j, (c j (y j) * indJ R (y j)) :=
    Finset.measurable_prod _ fun j _ =>
      ((hc j).mul (measurable_indJ R)).comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ hm,
    lintegral_prod_pi d (fun j s => c j s * indJ R s) fun j => (hc j).mul (measurable_indJ R)]

/-- The averages `E_n 1_{[-R,R]}` are at most `1`. -/
private lemma eDyadicAverage_indJ_le_one (n : ℤ) (R x : ℝ) : eDyadicAverage n (indJ R) x ≤ 1 := by
  rw [← lintegral_eK_mul]
  calc ∫⁻ y, eK n x y * indJ R y ≤ ∫⁻ y, eK n x y * 1 :=
        lintegral_mono fun y => mul_le_mul_right (indJ_le_one R y) _
    _ = 1 := by simp only [mul_one]; exact lintegral_eK_right n x

/-- The averages `E_n 1_{[-R,R]}` are at most `2^n · 2R`. -/
private lemma eDyadicAverage_indJ_le (n : ℤ) (R x : ℝ) :
    eDyadicAverage n (indJ R) x ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (2 * R) := by
  unfold eDyadicAverage
  refine mul_le_mul_right ?_ _
  calc ∫⁻ t in dyadicInterval n x, indJ R t ≤ ∫⁻ t, indJ R t := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * R) := by
        unfold indJ
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
        congr 1; ring

private lemma lintegral_eK_add_mul_indJ (N : ℕ) (R x : ℝ) :
    ∫⁻ s, (eK N x s + eK (-(N : ℤ) - 1) x s) * indJ R s =
      eDyadicAverage N (indJ R) x + eDyadicAverage (-(N : ℤ) - 1) (indJ R) x := by
  simp only [add_mul]
  rw [lintegral_add_left (f := fun s => eK N x s * indJ R s)
    ((measurable_eK_right _ x).mul (measurable_indJ R)), lintegral_eK_mul, lintegral_eK_mul]

/-- Domination of the box sum of a function bounded by `m` on `[-R, R]^d`. -/
private lemma eNorm_Tn_le_box {d : ℕ} (N : ℕ) (R : ℝ) (m : ℝ≥0∞) {g : (Fin d → ℝ) → ℂ}
    (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) (x : Fin d → ℝ) :
    ‖Tn N g x‖ₑ ≤ m * ∏ j, (eDyadicAverage N (indJ R) (x j) +
      eDyadicAverage (-(N : ℤ) - 1) (indJ R) (x j)) := by
  refine (eNorm_Tn_le N g x).trans ?_
  refine (lintegral_mono fun y => mul_le_mul_right (hg y) _).trans ?_
  rw [lintegral_prod_box R (fun j s => eK N (x j) s + eK (-(N : ℤ) - 1) (x j) s)
    (fun j => (measurable_eK_right _ _).add (measurable_eK_right _ _))]
  simp only [lintegral_eK_add_mul_indJ]
  exact le_rfl


private lemma prod_split {d : ℕ} (i : Fin d) (A B C : Fin d → ℝ≥0∞) :
    ∏ j, (if j < i then A j else if j = i then B j else C j) =
      (∏ j ∈ Finset.univ.filter (· < i), A j) * B i *
        ∏ j ∈ Finset.univ.filter (i < ·), C j := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j < i)]
  have h1 : ∏ j ∈ Finset.univ.filter (· < i), (if j < i then A j else if j = i then B j else C j)
      = ∏ j ∈ Finset.univ.filter (· < i), A j :=
    Finset.prod_congr rfl fun j hj => by
      rw [Finset.mem_filter] at hj; simp only [hj.2, ite_true]
  have hset : Finset.univ.filter (fun j => ¬ j < i) =
      insert i (Finset.univ.filter (i < ·)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact ⟨fun h => (eq_or_lt_of_le h).elim (fun h => Or.inl h.symm) Or.inr,
      fun h => h.elim (fun h => h.symm.le) le_of_lt⟩
  have h2 : ∏ j ∈ Finset.univ.filter (i < ·), (if j < i then A j else if j = i then B j else C j)
      = ∏ j ∈ Finset.univ.filter (i < ·), C j :=
    Finset.prod_congr rfl fun j hj => by
      rw [Finset.mem_filter] at hj
      simp only [not_lt.mpr hj.2.le, ite_false, ne_of_gt hj.2, ite_false]
  rw [h1, hset, Finset.prod_insert (by simp only [Finset.mem_filter, lt_irrefl, and_false,
    not_false_eq_true]), h2]
  simp only [lt_irrefl, ite_false, ite_true]
  ring


/-- The `i`-th kernel in the telescoping expansion of `∏ (a - b) - ∏ a`. -/
private noncomputable def cf (N : ℕ) {d : ℕ} (i j : Fin d) (u v : ℝ) : ℝ≥0∞ :=
  if j < i then eK N u v + eK (-(N : ℤ) - 1) u v
  else if j = i then eK (-(N : ℤ) - 1) u v else eK N u v

private lemma eNorm_prod_pk_sub_le {d : ℕ} (N : ℕ) (x y : Fin d → ℝ) :
    ‖(∏ j, pk N (x j) (y j)) - ∏ j, eC N (x j) (y j)‖ₑ ≤ ∑ i, ∏ j, cf N i j (x j) (y j) := by
  have h := Finset.prod_sub_ordered Finset.univ (fun j => eC N (x j) (y j))
    (fun j => eC (-(N : ℤ) - 1) (x j) (y j))
  have h' : (∏ j, pk N (x j) (y j)) - ∏ j, eC N (x j) (y j) =
      -(∑ i, eC (-(N : ℤ) - 1) (x i) (y i) * (∏ j ∈ Finset.univ.filter (· < i), pk N (x j) (y j)) *
        ∏ j ∈ Finset.univ.filter (i < ·), eC N (x j) (y j)) := by
    have e : ∏ j, pk N (x j) (y j) = ∏ j, (eC N (x j) (y j) - eC (-(N : ℤ) - 1) (x j) (y j)) :=
      rfl
    rw [e, h]
    simp only [pk]
    ring
  rw [h', eNorm_neg]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs := prod_split i (fun j => eK N (x j) (y j) + eK (-(N : ℤ) - 1) (x j) (y j))
    (fun j => eK (-(N : ℤ) - 1) (x j) (y j)) (fun j => eK N (x j) (y j))
  have e2 : ∏ j, cf N i j (x j) (y j) = _ := hs
  rw [e2, eNorm_mul, eNorm_mul, eNorm_finset_prod, eNorm_finset_prod, enorm_eC]
  have h1 : ∏ j ∈ Finset.univ.filter (· < i), ‖pk N (x j) (y j)‖ₑ ≤
      ∏ j ∈ Finset.univ.filter (· < i),
        (eK N (x j) (y j) + eK (-(N : ℤ) - 1) (x j) (y j)) := by
    gcongr with j hj
    exact eNorm_pk_le N _ _
  have h2 : ∏ j ∈ Finset.univ.filter (i < ·), ‖eC N (x j) (y j)‖ₑ ≤
      ∏ j ∈ Finset.univ.filter (i < ·), eK N (x j) (y j) := by
    gcongr with j hj
    exact (enorm_eC _ _ _).le
  calc _ ≤ eK (-(N : ℤ) - 1) (x i) (y i) * (∏ j ∈ Finset.univ.filter (· < i),
        (eK N (x j) (y j) + eK (-(N : ℤ) - 1) (x j) (y j))) *
        ∏ j ∈ Finset.univ.filter (i < ·), eK N (x j) (y j) := by gcongr
    _ = _ := by ring


private lemma measurable_cf (N : ℕ) {d : ℕ} (i j : Fin d) (u : ℝ) : Measurable (cf N i j u) := by
  unfold cf
  split_ifs
  · exact (measurable_eK_right _ u).add (measurable_eK_right _ u)
  · exact measurable_eK_right _ u
  · exact measurable_eK_right _ u

/-- The averaged-kernel `E_N`-integral operator. -/
private noncomputable def An {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y, (∏ j, eC N (x j) (y j)) * f y

private lemma norm_le_of_eNorm_le {z : ℂ} {m : ℝ≥0∞} (hm : m ≠ ⊤) (h : ‖z‖ₑ ≤ m) :
    ‖z‖ ≤ m.toReal := by
  have := ENNReal.toReal_mono hm h
  rwa [toReal_eNorm] at this

private lemma integrable_prod_mul {d : ℕ} {k : Fin d → ℝ → ℂ} (hk : ∀ j, Integrable (k j))
    {g : (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g) {M : ℝ} (hb : ∀ y, ‖g y‖ ≤ M) :
    Integrable fun y : Fin d → ℝ => (∏ j, k j (y j)) * g y :=
  (Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) hk).mul_bdd hg
    (Filter.Eventually.of_forall hb)

private lemma integrable_pk (N : ℕ) (x : ℝ) : Integrable (pk N x) :=
  (integrable_eC _ x).sub (integrable_eC _ x)

/-- `δ_N`: the uniform bound for `E_{-N-1} 1_{[-R,R]}`. -/
private noncomputable def dl (N : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ) - 1)) * ENNReal.ofReal (2 * R)

private lemma eNorm_Tn_sub_An_le {d : ℕ} (N : ℕ) (R : ℝ) {m : ℝ≥0∞} (hm : m ≠ ⊤)
    {g : (Fin d → ℝ) → ℂ} (hgc : Continuous g)
    (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) (x : Fin d → ℝ) :
    ‖Tn N g x - An N g x‖ₑ ≤ d * (m * (dl N R * 2 ^ d)) := by
  have hb : ∀ y, ‖g y‖ ≤ m.toReal := fun y => norm_le_of_eNorm_le hm
    ((hg y).trans (by simpa only [mul_one] using mul_le_mul_right (prod_indJ_le_one R y) m))
  have i1 := integrable_prod_mul (fun j => integrable_pk N (x j)) hgc.aestronglyMeasurable hb
  have i2 := integrable_prod_mul (fun j => integrable_eC N (x j)) hgc.aestronglyMeasurable hb
  have e : Tn N g x - An N g x = ∫ y, ((∏ j, pk N (x j) (y j)) - ∏ j, eC N (x j) (y j)) * g y := by
    rw [Tn, An, ← integral_sub i1 i2]
    simp only [sub_mul]
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have step : ∀ y : Fin d → ℝ, ‖((∏ j, pk N (x j) (y j)) - ∏ j, eC N (x j) (y j)) * g y‖ₑ ≤
      ∑ i, (∏ j, cf N i j (x j) (y j)) * (m * ∏ j, indJ R (y j)) := fun y => by
    rw [eNorm_mul, ← Finset.sum_mul]
    exact mul_le_mul (eNorm_prod_pk_sub_le N x y) (hg y) zero_le zero_le
  refine (lintegral_mono step).trans ?_
  have hmeas : ∀ i : Fin d, Measurable fun y : Fin d → ℝ =>
      (∏ j, cf N i j (x j) (y j)) * (m * ∏ j, indJ R (y j)) := fun i =>
    (Finset.measurable_prod _ fun j _ =>
      (measurable_cf N i j (x j)).comp (measurable_pi_apply j)).mul
      (measurable_const.mul (Finset.measurable_prod _ fun j _ =>
        (measurable_indJ R).comp (measurable_pi_apply j)))
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  calc ∑ i, ∫⁻ y : Fin d → ℝ, (∏ j, cf N i j (x j) (y j)) * (m * ∏ j, indJ R (y j))
      ≤ ∑ _ : Fin d, m * (dl N R * 2 ^ d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_prod_box R (fun j s => cf N i j (x j) s) (fun j => measurable_cf N i j _)]
        refine mul_le_mul_right ?_ m
        have hγ : ∀ j : Fin d, ∫⁻ s, cf N i j (x j) s * indJ R s ≤ if j = i then dl N R else 2 := by
          intro j
          unfold cf
          by_cases h1 : j < i
          · simp only [h1, h1.ne, ↓reduceIte]
            rw [lintegral_eK_add_mul_indJ]
            exact (add_le_add (eDyadicAverage_indJ_le_one _ _ _)
              (eDyadicAverage_indJ_le_one _ _ _)).trans (one_add_one_eq_two).le
          · by_cases h2 : j = i
            · subst h2
              simp only [lt_irrefl, ↓reduceIte]
              rw [lintegral_eK_mul]
              exact eDyadicAverage_indJ_le _ _ _
            · simp only [h1, h2, ↓reduceIte]
              rw [lintegral_eK_mul]
              exact (eDyadicAverage_indJ_le_one _ _ _).trans one_le_two
        calc ∏ j, ∫⁻ s, cf N i j (x j) s * indJ R s ≤ ∏ j, (if j = i then dl N R else 2) := by
              gcongr with j; exact hγ j
          _ = dl N R * ∏ j ∈ Finset.univ.erase i, (2 : ℝ≥0∞) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              congr 1
              · simp only [↓reduceIte]
              exact Finset.prod_congr rfl fun j hj => by
                simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
          _ ≤ dl N R * 2 ^ d := by
              rw [Finset.prod_const]
              gcongr
              · exact one_le_two
              · calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
                  _ = d := by rw [Finset.card_univ, Fintype.card_fin]
    _ = d * (m * (dl N R * 2 ^ d)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


private lemma mem_of_eK_ne_zero {n : ℤ} {x y : ℝ} (h : eK n x y ≠ 0) : y ∈ dyadicInterval n x := by
  by_contra hy
  exact h (by unfold eK; rw [Set.indicator_of_notMem hy])

private lemma integral_prod_eC {d : ℕ} (N : ℕ) (x : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, ∏ j, eC N (x j) (y j) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (fun j s => eC N (x j) s)]
  simp only [integral_eC, Finset.prod_const_one]

private lemma tendsto_An {d : ℕ} {g : (Fin d → ℝ) → ℂ} (hgc : Continuous g) (R : ℝ) {m : ℝ≥0∞}
    (hm : m ≠ ⊤) (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) (x : Fin d → ℝ) :
    Tendsto (fun N : ℕ => ‖An N g x - g x‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hgc.continuousAt ε.toReal hr
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hb : ∀ y, ‖g y‖ ≤ m.toReal := fun y => norm_le_of_eNorm_le hm
    ((hg y).trans (by simpa only [mul_one] using mul_le_mul_right (prod_indJ_le_one R y) m))
  have i2 := integrable_prod_mul (fun j => integrable_eC N (x j)) hgc.aestronglyMeasurable hb
  have i3 : Integrable fun y : Fin d → ℝ => (∏ j, eC N (x j) (y j)) * g x :=
    (Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ))
      (fun j => integrable_eC N (x j))).mul_const _
  have e : An N g x - g x = ∫ y, (∏ j, eC N (x j) (y j)) * (g y - g x) := by
    have : ∫ y : Fin d → ℝ, (∏ j, eC N (x j) (y j)) * g x = g x := by
      rw [integral_mul_const, integral_prod_eC, one_mul]
    calc An N g x - g x = (∫ y, (∏ j, eC N (x j) (y j)) * g y) -
          ∫ y : Fin d → ℝ, (∏ j, eC N (x j) (y j)) * g x := by rw [An, this]
      _ = ∫ y, ((∏ j, eC N (x j) (y j)) * g y - (∏ j, eC N (x j) (y j)) * g x) :=
          (integral_sub i2 i3).symm
      _ = _ := by simp only [mul_sub]
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hp : ∀ y : Fin d → ℝ, ‖(∏ j, eC N (x j) (y j)) * (g y - g x)‖ₑ ≤
      (∏ j, eK N (x j) (y j)) * ε := fun y => by
    rw [eNorm_mul, eNorm_finset_prod]
    simp only [enorm_eC]
    by_cases h0 : ∏ j, eK N (x j) (y j) = 0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_right ?_ _
      have hall : ∀ j, eK N (x j) (y j) ≠ 0 := fun j => (Finset.prod_ne_zero_iff.mp h0) j
        (Finset.mem_univ j)
      have hdist : dist y x < δ := by
        rw [dist_pi_lt_iff hδ]
        intro j
        have h1 := abs_sub_lt_of_mem_dyadicInterval (mem_of_eK_ne_zero (hall j))
        rw [Real.dist_eq, abs_sub_comm]
        refine h1.trans_le ?_
        have : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2) ^ N := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [this]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans hN0.le
      have := hδg hdist
      rw [dist_eq_norm] at this
      calc ‖g y - g x‖ₑ = ENNReal.ofReal ‖g y - g x‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal this.le
        _ = ε := ENNReal.ofReal_toReal hεt
  refine (lintegral_mono hp).trans ?_
  have hmeas : Measurable fun y : Fin d → ℝ => ∏ j, eK N (x j) (y j) :=
    Finset.measurable_prod _ fun j _ => (measurable_eK_right N (x j)).comp (measurable_pi_apply j)
  rw [lintegral_mul_const _ hmeas,
    lintegral_prod_pi d (fun j s => eK N (x j) s) fun j => measurable_eK_right N (x j)]
  simp only [lintegral_eK_right, Finset.prod_const_one, one_mul]
  exact le_rfl


private lemma measurable_uncurry_pk (N : ℕ) : Measurable (Function.uncurry (pk N)) :=
  (measurable_eC _).sub (measurable_eC _)

private lemma measurable_Tn {d : ℕ} (N : ℕ) {g : (Fin d → ℝ) → ℂ} (hg : Measurable g) :
    Measurable (Tn N g) := by
  have hpk : ∀ j : Fin d, Measurable fun a : (Fin d → ℝ) × (Fin d → ℝ) => pk N (a.1 j) (a.2 j) :=
    fun j => by
      have h : Measurable fun a : (Fin d → ℝ) × (Fin d → ℝ) => (a.1 j, a.2 j) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (measurable_uncurry_pk N).comp h
  have hF : Measurable fun a : (Fin d → ℝ) × (Fin d → ℝ) => (∏ j, pk N (a.1 j) (a.2 j)) * g a.2 :=
    (Finset.measurable_prod _ fun j _ => hpk j).mul (hg.comp measurable_snd)
  exact (hF.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

private lemma lintegral_prod_rpow_lt_top {d : ℕ} {q : ℝ} (hq : 0 < q) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hf : ∫⁻ s, G s ^ q ≠ ⊤) :
    ∫⁻ x : Fin d → ℝ, (∏ j, G (x j)) ^ q ≠ ⊤ := by
  simp only [← ENNReal.prod_rpow_of_nonneg hq.le]
  rw [lintegral_prod_pi d (fun _ s => G s ^ q) fun _ => hG.pow_const q]
  exact ENNReal.prod_ne_top fun _ _ => hf

private lemma indJ_rpow {q : ℝ} (hq : 0 < q) (R s : ℝ) : indJ R s ^ q = indJ R s := by
  unfold indJ
  by_cases h : s ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem h, ENNReal.one_rpow]
  · simp only [Set.indicator_of_notMem h, ENNReal.zero_rpow_of_pos hq]

private lemma tendsto_dl (R : ℝ) : Tendsto (fun N : ℕ => dl N R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ) - 1))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => ((1 / 2 : ℝ)) ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun N => ?_
    congr 1
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow,
      pow_succ, zpow_neg_one]
    ring
  have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * R)) h1
    (Or.inr ENNReal.ofReal_ne_top)
  unfold dl
  simpa only [zero_mul] using this


/-- Pointwise bound `‖Tn N g x - g x‖ₑ ≤ ‖Tn N g x - An N g x‖ₑ + ‖An N g x - g x‖ₑ`. -/
private lemma tendsto_eNorm_Tn_sub {d : ℕ} {g : (Fin d → ℝ) → ℂ} (hgc : Continuous g) (R : ℝ)
    {m : ℝ≥0∞} (hm : m ≠ ⊤) (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) (x : Fin d → ℝ) :
    Tendsto (fun N : ℕ => ‖Tn N g x - g x‖ₑ) atTop (𝓝 0) := by
  have hB : Tendsto (fun N : ℕ => (d * (m * 2 ^ d)) * dl N R) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞) * (m * 2 ^ d)) (tendsto_dl R)
      (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
        (ENNReal.mul_ne_top hm (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))))
    simpa only [mul_zero] using this
  have hs := hB.add (tendsto_An hgc R hm hg x)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le) fun N => ?_
  calc ‖Tn N g x - g x‖ₑ = ‖(Tn N g x - An N g x) + (An N g x - g x)‖ₑ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Tn N g x - An N g x‖ₑ + ‖An N g x - g x‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
        gcongr
        refine (eNorm_Tn_sub_An_le N R hm hgc hg x).trans (le_of_eq ?_)
        ring


private lemma lintegral_indJ_rpow {q : ℝ} (hq0 : 0 < q) (R : ℝ) :
    ∫⁻ s, indJ R s ^ q = ENNReal.ofReal (2 * R) := by
  simp only [indJ_rpow hq0]
  unfold indJ
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
  congr 1; ring

private lemma lintegral_maximal_rpow_ne_top {q : ℝ} (hq : 1 < q) (R : ℝ) :
    ∫⁻ s, (4 * eMaximalFunction 1 (indJ R) s) ^ q ≠ ⊤ := by
  have hq0 : 0 < q := by linarith
  have hMm : Measurable (eMaximalFunction 1 (indJ R)) := measurable_eMaximalFunction one_pos _
  obtain ⟨C, hC, hCle⟩ := lintegral_eMaximalFunction_rpow_le one_pos hq
  have h1 : ∫⁻ s, (4 * eMaximalFunction 1 (indJ R) s) ^ q =
      4 ^ q * ∫⁻ s, eMaximalFunction 1 (indJ R) s ^ q := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact lintegral_const_mul _ (hMm.pow_const q)
  have h2 := hCle (indJ R) (measurable_indJ R).aemeasurable
  rw [lintegral_indJ_rpow hq0] at h2
  rw [h1]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by norm_num))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) h2)

private lemma lintegral_bound_ne_top {q : ℝ} (hq : 1 < q) {d : ℕ} (R : ℝ) {m : ℝ≥0∞}
    (hm : m ≠ ⊤) :
    ∫⁻ x : Fin d → ℝ, (m * ∏ j, (4 * eMaximalFunction 1 (indJ R) (x j)) +
      m * ∏ j, indJ R (x j)) ^ q ≠ ⊤ := by
  have hq0 : 0 < q := by linarith
  have hMm : Measurable (eMaximalFunction 1 (indJ R)) := measurable_eMaximalFunction one_pos _
  have hP1 : Measurable fun x : (Fin d → ℝ) => ∏ j, (4 * eMaximalFunction 1 (indJ R) (x j)) :=
    Finset.measurable_prod _ fun j _ => (measurable_const.mul hMm).comp (measurable_pi_apply j)
  have hP2 : Measurable fun x : (Fin d → ℝ) => ∏ j, indJ R (x j) :=
    Finset.measurable_prod _ fun j _ => (measurable_indJ R).comp (measurable_pi_apply j)
  have hle : ∀ x : Fin d → ℝ, (m * ∏ j, (4 * eMaximalFunction 1 (indJ R) (x j)) +
      m * ∏ j, indJ R (x j)) ^ q ≤ 2 ^ (q - 1) * (m ^ q *
        (∏ j, (4 * eMaximalFunction 1 (indJ R) (x j))) ^ q +
        m ^ q * (∏ j, indJ R (x j)) ^ q) := fun x => by
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq.le).trans (le_of_eq ?_)
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  have hA := lintegral_prod_rpow_lt_top (d := d) hq0
    (G := fun s => 4 * eMaximalFunction 1 (indJ R) s)
    (measurable_const.mul hMm) (lintegral_maximal_rpow_ne_top hq R)
  have hB := lintegral_prod_rpow_lt_top (d := d) hq0 (measurable_indJ R)
    (by rw [lintegral_indJ_rpow hq0]; exact ENNReal.ofReal_ne_top)
  have hmq : m ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le hm
  have h2q : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  have e : ∫⁻ x : Fin d → ℝ, 2 ^ (q - 1) *
      (m ^ q * (∏ j, (4 * eMaximalFunction 1 (indJ R) (x j))) ^ q +
        m ^ q * (∏ j, indJ R (x j)) ^ q) =
      2 ^ (q - 1) * (m ^ q *
        (∫⁻ x : Fin d → ℝ, (∏ j, (4 * eMaximalFunction 1 (indJ R) (x j))) ^ q) +
        m ^ q * ∫⁻ x : Fin d → ℝ, (∏ j, indJ R (x j)) ^ q) := by
    rw [lintegral_const_mul' _ _ h2q, lintegral_add_left ((hP1.pow_const q).const_mul _),
      lintegral_const_mul _ (hP1.pow_const q), lintegral_const_mul _ (hP2.pow_const q)]
  rw [e]
  exact ENNReal.mul_ne_top h2q (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hmq hA,
    ENNReal.mul_ne_top hmq hB⟩)

private lemma eNorm_Tn_sub_le_bound {d : ℕ} {g : (Fin d → ℝ) → ℂ} (R : ℝ) {m : ℝ≥0∞}
    (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) (N : ℕ) (x : Fin d → ℝ) :
    ‖Tn N g x - g x‖ₑ ≤ m * ∏ j, (4 * eMaximalFunction 1 (indJ R) (x j)) +
      m * ∏ j, indJ R (x j) := by
  calc ‖Tn N g x - g x‖ₑ ≤ ‖Tn N g x‖ₑ + ‖g x‖ₑ := eNorm_sub_le
    _ ≤ _ := by
        gcongr
        · refine (eNorm_Tn_le_box N R m hg x).trans ?_
          gcongr with j
          calc _ ≤ 2 * eMaximalFunction 1 (indJ R) (x j) + 2 * eMaximalFunction 1 (indJ R) (x j) :=
                add_le_add (eDyadicAverage_le_eMaximalFunction _ _ _)
                  (eDyadicAverage_le_eMaximalFunction _ _ _)
            _ = 4 * eMaximalFunction 1 (indJ R) (x j) := by ring
        · exact hg x

/-- For a continuous function bounded by `m` on `[-R,R]^d` and zero outside, the box sums converge
in `L^q`. -/
private lemma tendsto_lintegral_Tn_sub {q : ℝ} (hq : 1 < q) {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hgc : Continuous g) (R : ℝ) {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (hg : ∀ y, ‖g y‖ₑ ≤ m * ∏ j, indJ R (y j)) :
    Tendsto (fun N : ℕ => ∫⁻ x, ‖Tn N g x - g x‖ₑ ^ q) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hlim : ∀ x, Tendsto (fun N : ℕ => ‖Tn N g x - g x‖ₑ ^ q) atTop (𝓝 0) := fun x => by
    have := ((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp
      (tendsto_eNorm_Tn_sub hgc R hm hg x)
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos hq0] at this
  have hmeas : ∀ N : ℕ, Measurable fun x => ‖Tn N g x - g x‖ₑ ^ q := fun N =>
    ((measurable_Tn N hgc.measurable).sub hgc.measurable).eNorm.pow_const q
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (N : ℕ) x => ‖Tn N g x - g x‖ₑ ^ q) (f := fun _ => 0)
    (fun x : Fin d → ℝ => (m * ∏ j, (4 * eMaximalFunction 1 (indJ R) (x j)) +
      m * ∏ j, indJ R (x j)) ^ q)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun N => Eventually.of_forall fun x =>
      ENNReal.rpow_le_rpow (eNorm_Tn_sub_le_bound R hg N x) hq0.le)
    (lintegral_bound_ne_top hq R hm) (Eventually.of_forall hlim)
  simpa only [lintegral_zero] using this


section LpPart

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma one_lt_toReal (hp : 1 < p) (hp' : p < ⊤) : 1 < p.toReal := by
  have := ENNReal.toReal_strict_mono hp'.ne hp
  rwa [ENNReal.toReal_one] at this

omit [Fact (1 ≤ p)] in
private lemma eLpNorm_Tn_le (hp : 1 < p) (hp' : p < ⊤) (N : ℕ) (f : LpSpace d p)
    (hTm : AEStronglyMeasurable (Tn N (f : (Fin d → ℝ) → ℂ)) volume) :
    eLpNorm (Tn N (f : (Fin d → ℝ) → ℂ)) p volume ≤
      2 ^ d * eLpNorm (f : (Fin d → ℝ) → ℂ) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq := one_lt_toReal hp hp'
  have hq0 : 0 < p.toReal := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hTm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne (Lp.aestronglyMeasurable f)]
  have h := lintegral_rpow_Tn_le hq N (f := (f : (Fin d → ℝ) → ℂ))
    (Lp.aestronglyMeasurable f).aemeasurable.eNorm
  calc (∫⁻ x, ‖Tn N (f : (Fin d → ℝ) → ℂ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((2 ^ d) ^ p.toReal * ∫⁻ y, ‖(f : (Fin d → ℝ) → ℂ) y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]


private lemma norm_le_of_ae (hp : 1 < p) (hp' : p < ⊤) (Φ : ℕ → LpSpace d p →L[ℂ] LpSpace d p)
    (hΦ : ∀ (N : ℕ) (f : LpSpace d p), Φ N f =ᵐ[volume] Tn N (f : (Fin d → ℝ) → ℂ)) (N : ℕ) :
    ‖Φ N‖ ≤ 2 ^ d := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hTm : AEStronglyMeasurable (Tn N (f : (Fin d → ℝ) → ℂ)) volume :=
    (Lp.aestronglyMeasurable (Φ N f)).congr (hΦ N f)
  have h := eLpNorm_Tn_le hp hp' N f hTm
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hΦ N f)]
  have h2 : (2 ^ d * eLpNorm (f : (Fin d → ℝ) → ℂ) p volume).toReal =
      2 ^ d * (eLpNorm (f : (Fin d → ℝ) → ℂ) p volume).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [← h2]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (Lp.eLpNorm_ne_top f)) h

/-- Uniformly bounded operators converging on a dense set converge everywhere. -/
private lemma tendsto_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : ℕ → E →L[ℂ] E) {C : ℝ} (hC : ∀ N, ‖Φ N‖ ≤ C) (D : E → Prop)
    (hD : ∀ (f : E) (ε : ℝ), 0 < ε → ∃ g, D g ∧ ‖f - g‖ < ε)
    (h : ∀ g, D g → Tendsto (fun N => Φ N g) atTop (𝓝 g)) (f : E) :
    Tendsto (fun N => Φ N f) atTop (𝓝 f) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 < C + 1 := by linarith
  obtain ⟨g, hg, hfg⟩ := hD f (ε / 2 / (C + 1)) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (h g hg) (ε / 2) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 : ‖Φ N (f - g)‖ ≤ C * ‖f - g‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC N) (norm_nonneg _))
  have h2 := hN0 N hN
  rw [dist_eq_norm] at h2 ⊢
  have h3 : Φ N f - f = Φ N (f - g) + (Φ N g - g) + (g - f) := by
    rw [map_sub]; abel
  rw [h3]
  have h4 : ‖f - g‖ * (C + 1) < ε / 2 := by
    rw [lt_div_iff₀ hK] at hfg
    exact hfg
  calc ‖Φ N (f - g) + (Φ N g - g) + (g - f)‖
      ≤ ‖Φ N (f - g)‖ + ‖Φ N g - g‖ + ‖g - f‖ := norm_add₃_le
    _ < ε := by
        rw [norm_sub_rev g f]
        nlinarith [norm_nonneg (f - g)]


/-- Continuous compactly supported representatives. -/
private def IsCcClass (u : LpSpace d p) : Prop :=
  ∃ g : (Fin d → ℝ) → ℂ, Continuous g ∧ HasCompactSupport g ∧ (u : (Fin d → ℝ) → ℂ) =ᵐ[volume] g

omit [Fact (1 ≤ p)] in
private lemma exists_isCcClass_close (hp' : p < ⊤) (f : LpSpace d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : LpSpace d p, IsCcClass u ∧ ‖f - u‖ < ε := by
  obtain ⟨g, hgs, hgn, hgc, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp'.ne
    (ε := ENNReal.ofReal (ε / 2))
    (by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using by positivity)
  refine ⟨hgm.toLp g, ⟨g, hgc, hgs, hgm.coeFn_toLp⟩, ?_⟩
  have hsub : ((f - hgm.toLp g : LpSpace d p) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      (f : (Fin d → ℝ) → ℂ) - g :=
    (Lp.coeFn_sub _ _).trans (by
      filter_upwards [hgm.coeFn_toLp] with x hx
      simp only [Pi.sub_apply, hx])
  rw [Lp.norm_def, eLpNorm_congr_ae hsub]
  calc (eLpNorm ((f : (Fin d → ℝ) → ℂ) - g) p volume).toReal ≤ (ENNReal.ofReal (ε / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hgn
    _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := by linarith

private lemma exists_box {g : (Fin d → ℝ) → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∃ (R M : ℝ), ∀ y, ‖g y‖ₑ ≤ ENNReal.ofReal M * ∏ j, indJ R (y j) := by
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hgs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp
    hgs.isCompact.isBounded
  refine ⟨R, M, fun y => ?_⟩
  by_cases hy : g y = 0
  · simp only [hy, eNorm_zero]; exact zero_le
  · have hyR : y ∈ Metric.closedBall (0 : Fin d → ℝ) R :=
      hR (subset_tsupport _ (Function.mem_support.mpr hy))
    have h1 : ∏ j, indJ R (y j) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hj : ‖y j‖ ≤ R := (norm_le_pi_norm y j).trans
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hyR)
      have : y j ∈ Set.Icc (-R) R := by
        rw [Set.mem_Icc, ← abs_le]; simpa only [Real.norm_eq_abs] using hj
      simp only [indJ, Set.indicator_of_mem this]
    rw [h1, mul_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM y)

private lemma tendsto_of_isCcClass (hp : 1 < p) (hp' : p < ⊤)
    (Φ : ℕ → LpSpace d p →L[ℂ] LpSpace d p)
    (hΦ : ∀ (N : ℕ) (f : LpSpace d p), Φ N f =ᵐ[volume] Tn N (f : (Fin d → ℝ) → ℂ))
    (u : LpSpace d p) (hu : IsCcClass u) : Tendsto (fun N => Φ N u) atTop (𝓝 u) := by
  obtain ⟨g, hgc, hgs, hug⟩ := hu
  obtain ⟨R, M, hbox⟩ := exists_box hgc hgs
  have hq := one_lt_toReal hp hp'
  have hq0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hT := tendsto_lintegral_Tn_sub hq hgc R ENNReal.ofReal_ne_top hbox
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hT
  rw [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity)] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hTg : ∀ N, Tn N (u : (Fin d → ℝ) → ℂ) = Tn N g := fun N => by
    funext x
    unfold Tn
    exact integral_congr_ae (by filter_upwards [hug] with y hy; rw [hy])
  refine h2.congr fun N => ?_
  have hsub : ((Φ N u - u : LpSpace d p) : (Fin d → ℝ) → ℂ) =ᵐ[volume] Tn N g - g := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [hΦ N u, hug] with x hx hx2
    simp only [Pi.sub_apply, hx, hx2, hTg]
  have hmeas : AEStronglyMeasurable (Tn N g - g) volume :=
    ((measurable_Tn N hgc.measurable).sub hgc.measurable).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hsub, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hmeas]
  rfl

end LpPart


private lemma haarKernel_eq (n : ℤ) (x y : ℝ) : haarKernel n x y = eC n x y - eC (n - 1) x y := rfl

private lemma sum_haarKernel (N : ℕ) (x y : ℝ) :
    ∑ a ∈ Finset.Icc (-(N : ℤ)) N, haarKernel a x y = pk N x y := by
  simp only [haarKernel_eq]
  rw [sum_Icc_sub_succ (fun n => eC n x y) (-(N : ℤ)) N (by omega)]
  rfl

private lemma tensorIntegral_box_eq {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → ℂ) :
    tensorIntegral (fun _ x y => ∑ a ∈ Finset.Icc (-(N : ℤ)) N, haarKernel a x y) f = Tn N f := by
  funext x
  simp only [tensorIntegral, sum_haarKernel, Tn]

/-- **`∑_𝐧 ΔH_𝐧 = I`, box form** (tex:211-214, blueprint §4): for `1 < p < ∞` the partial sums of
`ΔH_𝐧 f` over the boxes `[-N, N]^d` converge to `f` in `L^p(ℝ^d)`. -/
theorem tendsto_sum_box_haarL {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (f : LpSpace d p) :
    Tendsto (fun N : ℕ => ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N),
      haarL p n f) atTop (𝓝 f) := by
  set Φ : ℕ → LpSpace d p →L[ℂ] LpSpace d p := fun N =>
    tensorL p (fun _ x y => ∑ a ∈ Finset.Icc (-(N : ℤ)) N, haarKernel a x y) with hΦdef
  have hsum : ∀ N : ℕ, ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N),
      haarL p n f = Φ N f := fun N =>
    sum_piFinset_tensorL hp hp' (k := fun _ a => haarKernel a)
      (fun _ a => isSchurKernel_haarKernel a) (Finset.Icc (-(N : ℤ)) N) f
  have hΦ : ∀ (N : ℕ) (g : LpSpace d p), Φ N g =ᵐ[volume] Tn N (g : (Fin d → ℝ) → ℂ) := by
    intro N g
    have hk : ∀ _j : Fin d, IsSchurKernel fun x y : ℝ =>
        ∑ a ∈ Finset.Icc (-(N : ℤ)) N, haarKernel a x y :=
      fun _ => IsSchurKernel.sum _ fun a _ => isSchurKernel_haarKernel a
    have := coeFn_tensorL hp hp' hk g
    rwa [tensorIntegral_box_eq] at this
  simp only [hsum]
  exact tendsto_of_dense Φ (norm_le_of_ae hp hp' Φ hΦ) IsCcClass
    (fun f ε hε => exists_isCcClass_close hp' f hε) (tendsto_of_isCcClass hp hp' Φ hΦ) f

end FourierHaarMultipliers
