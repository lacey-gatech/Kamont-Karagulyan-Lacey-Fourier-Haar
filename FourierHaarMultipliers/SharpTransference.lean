-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.SharpBlocks
public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsDilationCovariant
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder

import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.OrthantProjection
import FourierHaarMultipliers.SmoothMultiplierKernel
import FourierHaarMultipliers.SymbolOperations
import FourierHaarMultipliers.SymbolPairing
import FourierHaarMultipliers.Frozen.TransferenceForward
import FourierHaarMultipliers.Frozen.TransferenceReverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Holder

/-!
# Theorem T1 in terms of symbols

Source: tex:221-232 (statement), tex:670-711 (proof), blueprint section 5. The sharp dyadic blocks
`T_𝐧` with symbols `1_{D_𝐧}` are subordinate to the kernels of a fixed smooth bump `φ` with band
`ν = 0` (`exists_isSubordinate_sharpBlock`), mutually orthogonal (`sharpBlock_apply_apply`),
resolve the identity (`hasSum_sharpBlock`) and are dilation covariant
(`isDilationCovariant_sharpBlock`). Theorem T2 then gives `maximalSum_sharpBlock_equiv`. A duality
argument, which is not in the paper (it cites the classical theorem, tex:699-704), gives the
Littlewood-Paley inequalities (`squareFunction_sharpBlock_equiv`).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

section Transference

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

private lemma blockSymbol_apply (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    blockSymbol n ξ =
      if ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1) then 1 else 0 := by
  simp only [blockSymbol, Set.indicator, Set.mem_ofPred_eq]

private lemma blockSymbol_neg (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    blockSymbol n (-ξ) = blockSymbol n ξ := by
  simp only [blockSymbol_apply, Pi.neg_apply, abs_neg]

private lemma eq_of_mem_blocks {m n : Fin d → ℤ} {ξ : Fin d → ℝ}
    (hm : ∀ j, (2 : ℝ) ^ m j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (m j + 1))
    (hn : ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)) : m = n := by
  funext j
  have h1 : (2 : ℝ) ^ m j < (2 : ℝ) ^ (n j + 1) := (hm j).1.trans_le (hn j).2
  have h2 : (2 : ℝ) ^ n j < (2 : ℝ) ^ (m j + 1) := (hn j).1.trans_le (hm j).2
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h1 h2
  omega

private lemma blockSymbol_mul (m n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    blockSymbol m ξ * blockSymbol n ξ = if m = n then blockSymbol n ξ else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [ite_true]
    rw [blockSymbol_apply]
    split_ifs <;> simp
  · simp only [hmn, ite_false]
    rw [blockSymbol_apply, blockSymbol_apply]
    split_ifs with h1 h2
    · exact absurd (eq_of_mem_blocks h1 h2) hmn
    all_goals simp

private lemma hasSymbol_zero : HasSymbol (0 : LpSpace d p →L[ℂ] LpSpace d p)
    fun _ => 0 := by
  have h := (hasSymbol_id (d := d) (p := p)).const_smul (0 : ℂ)
  convert h using 1
  · exact (zero_smul ℂ (ContinuousLinearMap.id ℂ (LpSpace d p))).symm
  · funext ξ
    exact (zero_mul _).symm

/-- The sharp dyadic blocks are mutually orthogonal projections (tex:707-708). -/
theorem sharpBlock_apply_apply (hp' : p < ⊤) {T : LpFamily d p}
    (hT : ∀ n, HasSymbol (T n) (blockSymbol n)) (m n : Fin d → ℤ) (f : LpSpace d p) :
    T m (T n f) = if m = n then T n f else 0 := by
  have hc := (hT m).comp (hT n)
  by_cases hmn : m = n
  · subst hmn
    simp only [ite_true]
    have h2 : HasSymbol ((T m).comp (T m)) (blockSymbol m) := by
      convert hc using 1
      funext ξ
      simpa only [ite_true] using (blockSymbol_mul m m ξ).symm
    have := HasSymbol.ext hp' h2 (hT m)
    exact DFunLike.congr_fun this f
  · simp only [hmn, ite_false]
    have h2 : HasSymbol ((T m).comp (T n)) fun _ => 0 := by
      convert hc using 1
      funext ξ
      simpa only [hmn, ite_false] using (blockSymbol_mul m n ξ).symm
    have := HasSymbol.ext hp' h2 (hasSymbol_zero)
    exact DFunLike.congr_fun this f


omit [Fact (1 ≤ p)] in
private lemma exists_conj (hp : 1 < p) (hp' : p < ⊤) :
    ∃ q : ℝ≥0∞, ∃ _ : Fact (1 ≤ q), ∃ _ : ENNReal.HolderConjugate p q, 1 < q ∧ q < ⊤ := by
  have h1 : 1 ≤ p := hp.le
  have hc : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ :=
    ENNReal.holderConjugate_iff.2 (by
      rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 h1)])
  refine ⟨(1 - p⁻¹)⁻¹, ⟨ENNReal.HolderConjugate.one_le _ p⟩, hc, ?_, ?_⟩
  · exact (ENNReal.HolderConjugate.lt_top_iff_one_lt p _).1 hp'
  · exact lt_top_iff_ne_top.2 ((ENNReal.HolderConjugate.ne_top_iff_ne_one _ p).2 hp.ne')

private lemma square_ae_eq [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {T : LpFamily d p} {T' : LpFamily d p'} (hT : ∀ n, HasSymbol (T n) (blockSymbol n))
    (hT' : ∀ n, HasSymbol (T' n) (blockSymbol n)) (f : LpSpace d p) (g : LpSpace d p')
    (hfg : f =ᵐ[volume] g) :
    squareFunction (fun n => T n f) =ᵐ[volume] squareFunction (fun n => T' n g) := by
  have h : ∀ᵐ x ∂volume, ∀ n, T n f x = T' n g x :=
    ae_all_iff.2 fun n =>
      HasSymbol.ae_eq_conj hp hp' (hT n) (hT' n) (blockSymbol_neg n) f g hfg
  filter_upwards [h] with x hx
  simp only [squareFunction, hx]

/-- Any families with symbols `1_{D_𝐧}` on `L^p` and `L^{p'}` are subordinate to one fixed
adapted kernel family with band `0` and a constant depending only on `d` and `p` (tex:693-705). -/
theorem exists_isSubordinate_sharpBlock (d : ℕ) [ENNReal.HolderConjugate p p'] (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ (K : ℤ → ℝ → ℝ → ℂ) (μ : ℝ) (B : ℝ≥0), 0 < μ ∧ IsAdaptedKernelFamily μ 1 K ∧
      ∀ (T : LpFamily d p) (T' : LpFamily d p'), (∀ n, HasSymbol (T n) (blockSymbol n)) →
        (∀ n, HasSymbol (T' n) (blockSymbol n)) → IsSubordinate K 0 B T T' := by
  have hq1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq2 : p' < ⊤ :=
    lt_top_iff_ne_top.2 ((ENNReal.HolderConjugate.ne_top_iff_ne_one p' p).2 hp.ne')
  obtain ⟨φ, hφ, hc, h0, hone⟩ := exists_blockBump
  obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hφ hc h0
  obtain ⟨T0, hT0, C0, hC0⟩ := exists_sharpBlock d hp hp'
  obtain ⟨T0', hT0', C0', hC0'⟩ := exists_sharpBlock d hq1 hq2
  refine ⟨multiplierKernel φ, μ, max C0 C0', hμ, hK, fun T T' hT hT' => ?_⟩
  have e1 : T = T0 := funext fun n => HasSymbol.ext hp' (hT n) (hT0 n)
  have e2 : T' = T0' := funext fun n => HasSymbol.ext hq2 (hT' n) (hT0' n)
  subst e1 e2
  have hb0 : (C0 : ℝ≥0∞) ≤ (max C0 C0' : ℝ≥0) := ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hb1 : (C0' : ℝ≥0∞) ≤ (max C0 C0' : ℝ≥0) := ENNReal.coe_le_coe.2 (le_max_right _ _)
  refine isSubordinate_of_hasSymbol hp hp' hφ hc h0 hT hT'
    (fun n ξ => (blockSymbol_neg n ξ).symm) ?_ ?_ ?_ ?_ ?_
  · intro n ξ
    have hs : Fintype.piFinset (fun _ : Fin d => Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)) =
        {0} := by
      ext i
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero,
        neg_zero, funext_iff, Pi.zero_apply]
      simp only [le_antisymm_iff, and_comm, forall_and]
    rw [hs, Finset.sum_singleton, blockSymbol_apply]
    split_ifs with h
    · rw [one_mul]
      refine Finset.prod_eq_one fun j _ => ?_
      simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      refine hone _ ?_ ?_
      · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg]
        calc (1 : ℝ) = ((2 : ℝ) ^ n j)⁻¹ * (2 : ℝ) ^ n j := by
              rw [inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
          _ ≤ _ := mul_le_mul_of_nonneg_left (h j).1.le (by positivity)
      · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg]
        calc ((2 : ℝ) ^ n j)⁻¹ * |ξ j| ≤ ((2 : ℝ) ^ n j)⁻¹ * (2 : ℝ) ^ (n j + 1) :=
              mul_le_mul_of_nonneg_left (h j).2 (by positivity)
          _ = 2 := by
              rw [zpow_add₀ (by norm_num), zpow_one, ← mul_assoc,
                inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_mul]
    · exact zero_mul _
  · exact fun f => (hC0 f).trans (mul_le_mul_left hb0 _)
  · intro f hf
    have hmem : MemLp f p' volume := hf
    let g : LpSpace d p' := hmem.toLp f
    have hfg : f =ᵐ[volume] g := hmem.coeFn_toLp.symm
    calc eLpNorm (squareFunction fun n => T n f) p' volume
        = eLpNorm (squareFunction fun n => T' n g) p' volume :=
          eLpNorm_congr_ae (square_ae_eq hp hp' hT hT' f g hfg)
      _ ≤ C0' * eLpNorm g p' volume := hC0' g
      _ ≤ (max C0 C0' : ℝ≥0) * eLpNorm f p' volume := by
          rw [eLpNorm_congr_ae hfg.symm]
          exact mul_le_mul_left hb1 _
  · intro g hg
    have hmem : MemLp g p volume := hg
    let f : LpSpace d p := hmem.toLp g
    have hfg : f =ᵐ[volume] g := hmem.coeFn_toLp
    calc eLpNorm (squareFunction fun n => T' n g) p volume
        = eLpNorm (squareFunction fun n => T n f) p volume :=
          (eLpNorm_congr_ae (square_ae_eq hp hp' hT hT' f g hfg)).symm
      _ ≤ C0 * eLpNorm f p volume := hC0 f
      _ ≤ (max C0 C0' : ℝ≥0) * eLpNorm g p volume := by
          rw [eLpNorm_congr_ae hfg]
          exact mul_le_mul_left hb0 _
  · exact fun g => (hC0' g).trans (mul_le_mul_left hb1 _)


/-- The sharp dyadic blocks are dilation covariant (tex:509-511, 708-709). -/
theorem isDilationCovariant_sharpBlock (hp' : p < ⊤) {T : LpFamily d p}
    (hT : ∀ n, HasSymbol (T n) (blockSymbol n)) : IsDilationCovariant T := by
  refine isDilationCovariant_of_hasSymbol hp' hT fun n h ξ => ?_
  rw [blockSymbol_apply, blockSymbol_apply]
  refine if_congr (forall_congr' fun j => ?_) rfl rfl
  have h2 : (0 : ℝ) < (2 : ℝ) ^ h j := zpow_pos (by norm_num) _
  have e1 : (2 : ℝ) ^ ((n + h) j) = (2 : ℝ) ^ n j * (2 : ℝ) ^ h j := by
    rw [Pi.add_apply, zpow_add₀ (by norm_num)]
  have e2 : (2 : ℝ) ^ ((n + h) j + 1) = (2 : ℝ) ^ (n j + 1) * (2 : ℝ) ^ h j := by
    rw [Pi.add_apply, add_right_comm, zpow_add₀ (by norm_num)]
  rw [abs_mul, abs_of_pos h2, e1, e2, mul_comm ((2 : ℝ) ^ h j) |ξ j|,
    mul_lt_mul_iff_left₀ h2, mul_le_mul_iff_left₀ h2]

private lemma blockSymbol_eq_ite {n₀ : Fin d → ℤ} {ξ : Fin d → ℝ}
    (h : ∀ j, (2 : ℝ) ^ n₀ j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n₀ j + 1)) (m : Fin d → ℤ) :
    blockSymbol m ξ = if m = n₀ then 1 else 0 := by
  by_cases hm : m = n₀
  · subst hm
    simp only [blockSymbol_apply, h, and_self, implies_true, eq_self, ite_true]
  · have h2 : ¬ ∀ j, (2 : ℝ) ^ m j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (m j + 1) :=
      fun h' => hm (eq_of_mem_blocks h' h)
    simp only [blockSymbol_apply, hm, h2, ite_false]

private lemma norm_sum_blockSymbol_le (s : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) :
    ‖∑ n ∈ s, blockSymbol n ξ‖ ≤ 1 := by
  by_cases h : ∃ n₀ : Fin d → ℤ, ∀ j, (2 : ℝ) ^ n₀ j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n₀ j + 1)
  · obtain ⟨n₀, hn₀⟩ := h
    simp only [blockSymbol_eq_ite hn₀, Finset.sum_ite_eq']
    split_ifs <;> simp
  · have hn : ∀ n : Fin d → ℤ, ¬ ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1) :=
      fun n hn => h ⟨n, hn⟩
    simp only [blockSymbol_apply, hn, ite_false, Finset.sum_const_zero, norm_zero, zero_le_one]

private lemma hasSum_blockSymbol {ξ : Fin d → ℝ} (h : ∀ j, ξ j ≠ 0) :
    HasSum (fun n => blockSymbol n ξ) 1 := by
  have hN : ∀ j, ∃ k : ℤ, |ξ j| ∈ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := fun j =>
    exists_mem_Ioc_zpow (abs_pos.2 (h j)) (by norm_num)
  choose N hN using hN
  have := hasSum_ite_eq (α := ℂ) N 1
  simpa only [blockSymbol_eq_ite fun j => hN j] using this

private lemma ae_forall_ne_zero : ∀ᵐ ξ : Fin d → ℝ, ∀ j, ξ j ≠ 0 :=
  ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) j 0

/-- The sharp dyadic blocks resolve the identity in `L^p`, `1 < p < ∞` (tex:707-708). -/
theorem hasSum_sharpBlock (hp : 1 < p) (hp' : p < ⊤) {T : LpFamily d p}
    (hT : ∀ n, HasSymbol (T n) (blockSymbol n)) (f : LpSpace d p) :
    HasSum (fun n => T n f) f := by
  obtain ⟨q, hqf, hqc, hq1, hq2⟩ := exists_conj hp hp'
  obtain ⟨K, μ, B, hμ, hK, hsub⟩ := exists_isSubordinate_sharpBlock (p := p) (p' := q) d hp hp'
  obtain ⟨T', hT', -⟩ := exists_sharpBlock d hq1 hq2
  obtain ⟨Q, hQ, hsum⟩ := exists_hasSymbol_of_isSubordinate hp hp' hμ one_pos hK
    (hsub T T' hT hT') hT (mQ := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ (C := 1)
    norm_sum_blockSymbol_le (ae_forall_ne_zero.mono fun ξ hξ => hasSum_blockSymbol hξ)
  have hQid : Q = ContinuousLinearMap.id ℂ (LpSpace d p) := HasSymbol.ext hp' hQ hasSymbol_id
  subst hQid
  exact hsum f

/-- The Littlewood-Paley inequalities for the sharp dyadic blocks (tex:699-704). -/
theorem squareFunction_sharpBlock_equiv (d : ℕ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ f : LpSpace d p,
        eLpNorm (squareFunction fun n => T n f) p volume ≤ C * eLpNorm f p volume ∧
        eLpNorm f p volume ≤ C * eLpNorm (squareFunction fun n => T n f) p volume := by
  obtain ⟨q, hqf, hqc, hq1, hq2⟩ := exists_conj hp hp'
  obtain ⟨K, μ, B, hμ, hK, hsub⟩ := exists_isSubordinate_sharpBlock (p := p) (p' := q) d hp hp'
  obtain ⟨T', hT', -⟩ := exists_sharpBlock d hq1 hq2
  refine ⟨B, fun T hT f => ⟨(hsub T T' hT hT').square_le f, ?_⟩⟩
  have hS := hsub T T' hT hT'
  have hsum := hasSum_sharpBlock hp hp' hT f
  have hmain : ‖f‖ₑ ≤ B * eLpNorm (squareFunction fun n => T n f) p volume := by
    refine enorm_le_of_forall_integral_mul_le (p' := q) hp hp' f fun g => ?_
    have hsumg : HasSum (fun n => ∫ x, T n f x * g x) (∫ x, f x * g x) := by
      have := hsum.mapL (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p q).flip g)
      simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
        ContinuousLinearMap.mul_apply', Function.comp_def] using this
    have key : ∀ n, ∫ x, T n f x * g x = ∫ x, T n f x * T' n g x := fun n => by
      have h1 := hS.integral_mul_eq n (T n f) g
      simp only [sharpBlock_apply_apply hp' hT n n f, eq_self, ite_true] at h1
      exact h1
    have hE : ∀ E : Finset (Fin d → ℤ), ‖∑ n ∈ E, ∫ x, T n f x * g x‖ₑ ≤
        (B * eLpNorm (squareFunction fun n => T n f) p volume) * ‖g‖ₑ := fun E => by
      simp only [key]
      refine (enorm_sum_integral_mul_le (p' := q) hp hp' E (F := fun n => (T n f : _ → ℂ))
        (G := fun n => (T' n g : _ → ℂ)) (fun n => Lp.memLp _) fun n => Lp.memLp _).trans ?_
      have hm : eLpNorm (squareFunction fun n => if n ∈ E then (T n f : _ → ℂ) else 0) p volume ≤
          eLpNorm (squareFunction fun n => T n f) p volume :=
        eLpNorm_squareFunction_mono p
          (fun n => by split_ifs; exacts [Lp.aestronglyMeasurable _, aestronglyMeasurable_zero])
          (fun n => Eventually.of_forall fun x => by split_ifs <;> simp)
      have hg : eLpNorm (squareFunction fun n => T' n g) q volume ≤ B * ‖g‖ₑ := by
        rw [Lp.eNorm_def]
        exact hS.adjoint_square_le_conj g
      calc _ ≤ eLpNorm (squareFunction fun n => T n f) p volume * (B * ‖g‖ₑ) :=
            mul_le_mul' hm hg
        _ = _ := by ring
    exact le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp hsumg)
      (Eventually.of_forall hE)
  rwa [Lp.eNorm_def] at hmain


/-- Theorem T1 in terms of symbols (tex:221-232). -/
theorem maximalSum_sharpBlock_equiv (d : ℕ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
        (∀ k f, Summable fun n => Λ k n • T n f) ∧
        ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
                C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => T n f) p ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => T n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤
                C * A * eLpNorm f p volume) := by
  obtain ⟨q, hqf, hqc, hq1, hq2⟩ := exists_conj hp hp'
  obtain ⟨K, μ, B, hμ, hK, hsub⟩ := exists_isSubordinate_sharpBlock (p := p) (p' := q) d hp hp'
  obtain ⟨T', hT', -⟩ := exists_sharpBlock d hq1 hq2
  obtain ⟨C1, hC1⟩ := FourierHaarMultipliers.maximalSum_le_haar d (p := p) (p' := q) 0 hμ
    one_pos hp hp'
  obtain ⟨C2, hC2⟩ := FourierHaarMultipliers.haar_le_maximalSum d (p := p) (p' := q) 0 hμ
    one_pos hp hp'
  refine ⟨max C1 C2 * B, fun T hT Λ hΛ => ?_⟩
  have hS := hsub T T' hT hT'
  obtain ⟨hsm, hF⟩ := hC1 K hK B T T' hS Λ hΛ
  have hR := hC2 K hK B T T' hS (sharpBlock_apply_apply hp' hT) (hasSum_sharpBlock hp hp' hT)
    (isDilationCovariant_sharpBlock hp' hT) Λ hΛ
  have hc1 : (C1 : ℝ≥0∞) * B ≤ ((max C1 C2 * B : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_max_left _ _) _)
  have hc2 : (C2 : ℝ≥0∞) * B ≤ ((max C1 C2 * B : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_max_right _ _) _)
  refine ⟨hsm, fun A => ⟨fun h f => ?_, fun h f => ?_, fun h f => ?_, fun h f => ?_⟩⟩
  · exact ((hF A).1 h f).trans (by gcongr)
  · exact ((hR A).1 h f).trans (by gcongr)
  · exact ((hF A).2 h f).trans (by gcongr)
  · exact ((hR A).2 h f).trans (by gcongr)

end Transference
end FourierHaarMultipliers
