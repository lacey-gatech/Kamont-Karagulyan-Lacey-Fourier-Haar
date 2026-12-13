-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.SquareFunction
import FourierHaarMultipliers.KernelSquareFunction
import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.MarcinkiewiczZygmund
import FourierHaarMultipliers.OrthantProjection
import FourierHaarMultipliers.SmoothMultiplierKernel
import FourierHaarMultipliers.SymbolOperations

/-!
# The sharp dyadic blocks and the upper Littlewood-Paley inequality

Source: tex:207-210 (`D_𝐧`), tex:693-704 (the sharp blocks and their square function), blueprint
Section 4 (`docs/BLUEPRINT-PHASE4-2026-12-12.md`).

* `blockSymbol`: the indicator of `D_𝐧`.
* `exists_sharpBlock`: operators `𝒯_𝐧` with symbol `1_{D_𝐧}` and
  `‖(∑_𝐧 |𝒯_𝐧 f|²)^{1/2}‖_p ≤ C ‖f‖_p`. One has `1_{D_𝐧} = ∑_s ± 1_O(ξ - a(s,𝐧))` almost
  everywhere (`4^d` terms), so `𝒯_𝐧 = ∑_s ± M_a P M_{-a}`; and `𝒯_𝐧 = 𝒯_𝐧 𝒰_𝐧` for the smooth
  block `𝒰_𝐧`, to which the Marcinkiewicz-Zygmund extension of `P` applies.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The indicator function of the dyadic rectangle `D_𝐧` (tex:207-210). -/
@[expose] noncomputable def blockSymbol (n : Fin d → ℤ) : (Fin d → ℝ) → ℂ :=
  {ξ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}.indicator fun _ => 1

private lemma measurableSet_block (n : Fin d → ℤ) :
    MeasurableSet {ξ : Fin d → ℝ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have : Measurable fun ξ : Fin d → ℝ => |ξ j| := by fun_prop
  exact (measurableSet_lt measurable_const this).inter (measurableSet_le this measurable_const)

private lemma measurable_blockSymbol (n : Fin d → ℤ) : Measurable (blockSymbol n) :=
  measurable_const.indicator (measurableSet_block n)

private lemma norm_blockSymbol_le (n : Fin d → ℤ) (ξ : Fin d → ℝ) : ‖blockSymbol n ξ‖ ≤ 1 := by
  unfold blockSymbol
  by_cases h : ξ ∈ {ξ : Fin d → ℝ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma oneVar (A t : ℝ) (hA : 0 < A) (h1 : t ≠ A) (h2 : t ≠ 2 * A) (h3 : t ≠ -(2 * A))
    (h4 : t ≠ -A) :
    ((if 0 < t - A then (1 : ℂ) else 0) - (if 0 < t - 2 * A then 1 else 0) +
      (if 0 < t + 2 * A then 1 else 0) - (if 0 < t + A then 1 else 0)) =
      if A < |t| ∧ |t| ≤ 2 * A then 1 else 0 := by
  simp only [lt_abs, abs_le]
  rcases lt_or_gt_of_ne h1 with a1 | a1 <;> rcases lt_or_gt_of_ne h2 with a2 | a2 <;>
    rcases lt_or_gt_of_ne h3 with a3 | a3 <;> rcases lt_or_gt_of_ne h4 with a4 | a4 <;>
    split_ifs <;> first | (exfalso; grind) | norm_num

/-- The four shifts of the one-dimensional decomposition of `1_{2^m < |ξ| ≤ 2^{m+1}}`. -/
private noncomputable def shift4 (m : ℤ) : Fin 4 → ℝ :=
  ![(2 : ℝ) ^ m, (2 : ℝ) ^ (m + 1), -(2 : ℝ) ^ (m + 1), -(2 : ℝ) ^ m]

private def sgn4 : Fin 4 → ℂ := ![1, -1, 1, -1]

private lemma sum_shift4 (m : ℤ) (t : ℝ) (h1 : t ≠ (2 : ℝ) ^ m) (h2 : t ≠ (2 : ℝ) ^ (m + 1))
    (h3 : t ≠ -(2 : ℝ) ^ (m + 1)) (h4 : t ≠ -(2 : ℝ) ^ m) :
    ∑ k, sgn4 k * (if 0 < t - shift4 m k then (1 : ℂ) else 0) =
      if (2 : ℝ) ^ m < |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) then 1 else 0 := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have h2A : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
    rw [zpow_add_one₀ (by norm_num), mul_comm]
  rw [h2A] at h2 h3 ⊢
  rw [Fin.sum_univ_four]
  simp only [sgn4, shift4, h2A]
  have := oneVar _ t hA h1 h2 (by simpa using h3) (by simpa using h4)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_neg_eq_add]
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact this

open Classical in
private lemma indicator_eq_prod (q : Fin d → ℝ → Prop) (ξ : Fin d → ℝ) :
    {ξ : Fin d → ℝ | ∀ j, q j (ξ j)}.indicator (fun _ => (1 : ℂ)) ξ =
      ∏ j, if q j (ξ j) then (1 : ℂ) else 0 := by
  by_cases h : ∀ j, q j (ξ j)
  · rw [Set.indicator_of_mem (by exact h)]
    exact (Finset.prod_eq_one fun j _ => by simp only [h j, ite_true]).symm
  · rw [Set.indicator_of_notMem (by exact h)]
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ite_false])).symm

/-- The shift vector `a(s, 𝐧)`. -/
private noncomputable def shiftVec (n : Fin d → ℤ) (s : Fin d → Fin 4) : Fin d → ℝ :=
  fun j => shift4 (n j) (s j)

private lemma sum_block (n : Fin d → ℤ) (ξ : Fin d → ℝ)
    (hξ : ∀ j, ξ j ≠ (2 : ℝ) ^ n j ∧ ξ j ≠ (2 : ℝ) ^ (n j + 1) ∧ ξ j ≠ -(2 : ℝ) ^ (n j + 1) ∧
      ξ j ≠ -(2 : ℝ) ^ n j) :
    ∑ s : Fin d → Fin 4, (∏ j, sgn4 (s j)) *
        ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - shiftVec n s)) =
      blockSymbol n ξ := by
  classical
  have e1 : ∀ s : Fin d → Fin 4, (∏ j, sgn4 (s j)) *
      ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - shiftVec n s)) =
      ∏ j, (sgn4 (s j) * if 0 < ξ j - shift4 (n j) (s j) then (1 : ℂ) else 0) := by
    intro s
    rw [indicator_eq_prod (fun _ x => 0 < x), Finset.prod_mul_distrib]
    rfl
  simp only [e1]
  have e2 := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin 4)))
    (fun j k => sgn4 k * if 0 < ξ j - shift4 (n j) k then (1 : ℂ) else 0)
  rw [Fintype.piFinset_univ] at e2
  rw [← e2]
  have e3 : ∀ j, ∑ k, sgn4 k * (if 0 < ξ j - shift4 (n j) k then (1 : ℂ) else 0) =
      if (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1) then 1 else 0 := fun j =>
    sum_shift4 (n j) (ξ j) (hξ j).1 (hξ j).2.1 (hξ j).2.2.1 (hξ j).2.2.2
  simp only [e3]
  unfold blockSymbol
  rw [indicator_eq_prod (fun j x => (2 : ℝ) ^ n j < |x| ∧ |x| ≤ (2 : ℝ) ^ (n j + 1))]
  exact Finset.prod_congr rfl fun j _ => by congr

private lemma ae_good (n : Fin d → ℤ) : ∀ᵐ ξ : Fin d → ℝ, ∀ j, ξ j ≠ (2 : ℝ) ^ n j ∧
    ξ j ≠ (2 : ℝ) ^ (n j + 1) ∧ ξ j ≠ -(2 : ℝ) ^ (n j + 1) ∧ ξ j ≠ -(2 : ℝ) ^ n j := by
  rw [ae_all_iff]
  intro j
  have h : ∀ c : ℝ, ∀ᵐ ξ : Fin d → ℝ, ξ j ≠ c := fun c => by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) j c
  filter_upwards [h ((2 : ℝ) ^ n j), h ((2 : ℝ) ^ (n j + 1)), h (-(2 : ℝ) ^ (n j + 1)),
    h (-(2 : ℝ) ^ n j)] with ξ a b c e
  exact ⟨a, b, c, e⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One of the `4^d` terms `± M_a P M_{-a}`. -/
private noncomputable def blockTerm (P : LpSpace d p →L[ℂ] LpSpace d p) (n : Fin d → ℤ)
    (s : Fin d → Fin 4) : LpSpace d p →L[ℂ] LpSpace d p :=
  (∏ j, sgn4 (s j)) •
    ((modulate p (shiftVec n s)).comp (P.comp (modulate p (-shiftVec n s))))

private lemma hasSymbol_blockTerm {P : LpSpace d p →L[ℂ] LpSpace d p}
    (hP : HasSymbol P ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator fun _ => 1))
    (n : Fin d → ℤ) (s : Fin d → Fin 4) :
    HasSymbol (blockTerm P n s) fun ξ => (∏ j, sgn4 (s j)) *
      ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - shiftVec n s)) :=
  (hP.modulate_comp (shiftVec n s)).const_smul _

/-- The sharp block operator `𝒯_𝐧 = ∑_s ± M_a P M_{-a}`. -/
private noncomputable def sharpOp (P : LpSpace d p →L[ℂ] LpSpace d p) (n : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  ∑ s : Fin d → Fin 4, blockTerm P n s

private lemma hasSymbol_sharpOp {P : LpSpace d p →L[ℂ] LpSpace d p}
    (hP : HasSymbol P ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator fun _ => 1))
    (n : Fin d → ℤ) : HasSymbol (sharpOp P n) (blockSymbol n) :=
  (HasSymbol.sum Finset.univ fun s _ => hasSymbol_blockTerm hP n s).congr
    (measurable_blockSymbol n) ⟨1, norm_blockSymbol_le n⟩
    (by filter_upwards [ae_good n] with ξ hξ using sum_block n ξ hξ)

omit [Fact (1 ≤ p)] in
private lemma eLpNorm_squareFunction_congr {F G : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hG : ∀ n, AEStronglyMeasurable (G n) volume)
    (h : ∀ n, ∀ᵐ x, ‖F n x‖ₑ = ‖G n x‖ₑ) :
    eLpNorm (squareFunction F) p volume = eLpNorm (squareFunction G) p volume :=
  le_antisymm (eLpNorm_squareFunction_mono p hF fun n => (h n).mono fun _ hx => hx.le)
    (eLpNorm_squareFunction_mono p hG fun n => (h n).mono fun _ hx => hx.ge)

private lemma enorm_modulate_ae (a : Fin d → ℝ) (u : LpSpace d p) :
    ∀ᵐ x, ‖modulate p a u x‖ₑ = ‖u x‖ₑ := by
  filter_upwards [coeFn_modulate a u] with x hx
  rw [hx, eNorm_mul, eNorm_eq_nnNorm (planeWave x a)]
  have : ‖planeWave x a‖₊ = 1 := NNReal.eq (by simpa using norm_planeWave x a)
  rw [this]
  simp

private lemma enorm_blockTerm_ae (P : LpSpace d p →L[ℂ] LpSpace d p) (n : Fin d → ℤ)
    (s : Fin d → Fin 4) (u : LpSpace d p) :
    ∀ᵐ x, ‖blockTerm P n s u x‖ₑ = ‖P (modulate p (-shiftVec n s) u) x‖ₑ := by
  have hc : ‖∏ j, sgn4 (s j)‖ₑ = 1 := by
    rw [eNorm_eq_nnNorm]
    have : ∀ k, ‖sgn4 k‖₊ = 1 := by
      intro k; fin_cases k <;> simp [sgn4]
    simp [Finset.prod_eq_one, this]
  filter_upwards [Lp.coeFn_smul (∏ j, sgn4 (s j))
    ((modulate p (shiftVec n s)).comp (P.comp (modulate p (-shiftVec n s))) u),
    enorm_modulate_ae (shiftVec n s) (P (modulate p (-shiftVec n s) u))] with x h1 h2
  unfold blockTerm
  rw [smul_apply, h1, Pi.smul_apply, smul_eq_mul, eNorm_mul, hc, one_mul]
  exact h2

private lemma blockSymbol_mul_prod (φ : ℝ → ℂ) (h1 : ∀ ξ : ℝ, 1 ≤ |ξ| → |ξ| ≤ 2 → φ ξ = 1)
    (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    blockSymbol n ξ * ∏ j, φ ((2 : ℝ) ^ (-(n j)) * ξ j) = blockSymbol n ξ := by
  by_cases h : ξ ∈ {ξ : Fin d → ℝ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}
  · have : ∀ j, φ ((2 : ℝ) ^ (-(n j)) * ξ j) = 1 := by
      intro j
      obtain ⟨hj1, hj2⟩ := h j
      apply h1
      · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg]
        rw [← div_eq_inv_mul, le_div_iff₀ (zpow_pos (by norm_num) _)]
        linarith
      · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg]
        rw [← div_eq_inv_mul, div_le_iff₀ (zpow_pos (by norm_num) _)]
        rw [zpow_add_one₀ (by norm_num)] at hj2
        linarith
    rw [Finset.prod_eq_one fun j _ => this j, mul_one]
  · have : blockSymbol n ξ = 0 := Set.indicator_of_notMem h _
    simp [this]

/-- Sharp dyadic blocks exist with the upper Littlewood-Paley inequality (tex:699-704, upper
inequality; blueprint Section 4). The operator `𝒯_𝐧` is `∑_s ± M_a P M_{-a}`, `P` the projection to
the orthant. -/
theorem exists_sharpBlock (d : ℕ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) ∧
      ∃ C : ℝ≥0, ∀ f : LpSpace d p,
        eLpNorm (squareFunction fun n => T n f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨P, hP⟩ := exists_orthantProjection d hp hp'
  obtain ⟨φ, hφ, hc, h0, h1⟩ := exists_blockBump
  obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hφ hc h0
  obtain ⟨C0, hC0⟩ := eLpNorm_squareFunction_tensorKernelOperator_le d hμ one_pos hp hp'
  have hsym := fun n => hasSymbol_sharpOp hP n
  refine ⟨sharpOp P, hsym, ((Fintype.card (Fin d → Fin 4) : ℝ≥0) * ‖P‖₊ * C0), ?_⟩
  intro f
  have hrep : ∀ n, sharpOp P n f =
      sharpOp P n (kernelL p (multiplierKernel φ) n f) := by
    intro n
    have hcomp := (hsym n).comp
      (hasSymbol_kernelL_multiplierKernel (d := d) (p := p) hp hp' hφ hc h0 n)
    have e : (fun ξ => blockSymbol n ξ * ∏ j, φ ((2 : ℝ) ^ (-(n j)) * ξ j)) =
        blockSymbol n := funext fun ξ => blockSymbol_mul_prod φ h1 n ξ
    rw [e] at hcomp
    have := HasSymbol.ext hp' hcomp (hsym n)
    exact (congrArg (fun A => A f) this).symm
  -- the pieces
  set U : (Fin d → ℤ) → LpSpace d p := fun n => kernelL p (multiplierKernel φ) n f with hU
  have hUae : ∀ n, U n =ᵐ[volume] tensorKernelOperator (multiplierKernel φ) n f := fun n =>
    coeFn_kernelL hp hp' one_pos hK n f
  have hU2 : eLpNorm (squareFunction fun n => U n) p volume ≤ C0 * eLpNorm f p volume := by
    have := hC0 _ hK f (Lp.memLp f)
    refine le_trans (le_of_eq (eLpNorm_squareFunction_congr
      (fun n => Lp.aestronglyMeasurable (U n)) ?_ ?_)) this
    · exact fun n => (Lp.aestronglyMeasurable (U n)).congr (hUae n)
    · intro n; filter_upwards [hUae n] with x hx using by rw [hx]
  have hsq : ∀ s : Fin d → Fin 4,
      eLpNorm (squareFunction fun n => blockTerm P n s (U n)) p volume ≤
        ‖P‖ₑ * (C0 * eLpNorm f p volume) := by
    intro s
    set g : (Fin d → ℤ) → LpSpace d p := fun n => modulate p (-shiftVec n s) (U n) with hg
    calc eLpNorm (squareFunction fun n => blockTerm P n s (U n)) p volume
        = eLpNorm (squareFunction fun n => P (g n)) p volume :=
          eLpNorm_squareFunction_congr (fun n => Lp.aestronglyMeasurable _)
            (fun n => Lp.aestronglyMeasurable _) (fun n => enorm_blockTerm_ae P n s (U n))
      _ ≤ ‖P‖ₑ * eLpNorm (squareFunction fun n => g n) p volume :=
          eLpNorm_squareFunction_apply_le hp' P g
      _ = ‖P‖ₑ * eLpNorm (squareFunction fun n => U n) p volume := by
          rw [eLpNorm_squareFunction_congr (fun n => Lp.aestronglyMeasurable _)
            (fun n => Lp.aestronglyMeasurable _) (fun n => enorm_modulate_ae _ (U n))]
      _ ≤ _ := by gcongr
  have hT : ∀ n, ∀ᵐ x, ‖sharpOp P n f x‖ₑ ≤
      ∑' s : Fin d → Fin 4, ‖blockTerm P n s (U n) x‖ₑ := by
    intro n
    have hsum : sharpOp P n f = ∑ s, blockTerm P n s (U n) := by
      rw [hrep n]
      unfold sharpOp
      simp only [sum_apply]
      rfl
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun s => blockTerm P n s (U n))] with x hx
    rw [hsum, hx, tsum_fintype]
    simpa only [Finset.sum_apply] using eNorm_sum_le Finset.univ
      (fun s => blockTerm P n s (U n) x)
  calc eLpNorm (squareFunction fun n => sharpOp P n f) p volume
      ≤ ∑' s : Fin d → Fin 4, eLpNorm (squareFunction fun n => blockTerm P n s (U n)) p volume :=
        eLpNorm_squareFunction_le_tsum (G := fun s n => ⇑(blockTerm P n s (U n))) hp.le
          (fun n => Lp.aestronglyMeasurable _) (fun s n => Lp.aestronglyMeasurable _) hT
    _ ≤ ∑' s : Fin d → Fin 4, ‖P‖ₑ * (C0 * eLpNorm f p volume) := tsum_le_tsum hsq
    _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [ENNReal.coe_mul, ENNReal.coe_natCast, eNorm_eq_nnNorm]
        ring

end FourierHaarMultipliers
