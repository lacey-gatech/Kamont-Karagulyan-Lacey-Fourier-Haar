-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.DyadicAverage

import FourierHaarMultipliers.MaximalTheorem
import FourierHaarMultipliers.TwoPointInequality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Haar Littlewood-Paley inequality for `1 < p ≤ 2`, `H`-valued, in one dimension

Source: the Haar Littlewood-Paley inequality (y21), tex:396-400; proofs from blueprint sections
4b and 4c (`docs/BLUEPRINT-PHASE3-2026-12-12.md`) with the referee's repairs
(`docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md`, section 4). There is no proof in the paper; this
is the groundwork for the Haar Littlewood-Paley inequality (tex:396-400).

* `lintegral_haar_square_le_of_le_two` (upper bound, 4b): for `1 < p ≤ 2`,
  `∫ (∑_{n ∈ F} ‖D_n G‖²) ^ (p / 2) ≤ C ∫ ‖G‖ ^ p`. The two-point inequality (module
  `TwoPointInequality`), integrated over each dyadic interval, telescopes into
  `∫ S² m ^ (p - 2) ≲ ∫ ‖G‖ ^ p` for the running maximum `m`; Hölder and the maximal theorem
  finish.
* `lintegral_haar_sum_le_square_of_le_two` (lower bound, 4c): for `1 < p ≤ 2` and any family
  `G n` of `L ^ p` functions, `∫ ‖∑_{n ∈ F} D_n G_n‖ ^ p ≤ C ∫ (∑_{n ∈ F} ‖D_n G_n‖²) ^ (p / 2)`.
  One normalises `e_n = S_n ^ (-θ) D_n G_n`, uses orthogonality of the `e_n` in `L²`, Abel
  summation, Hölder and the maximal theorem at exponent `2`. The index set is made an interval
  by extending the differences by `0`.

The constants depend on `p` only (they are quantified before `H`, `F` and `G`).
-/

public section


namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

section Upper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem measurable_finset_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable fun x => s.sup fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self _ _)).sup
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
private theorem dyadicDifference_eq_sub (n : ℤ) (G : ℝ → H) (x : ℝ) :
    dyadicDifference n G x = dyadicAverage n G x - dyadicAverage (n - 1) G x := rfl

omit [CompleteSpace H] in
private theorem measurable_enorm_dyadicAverage (n : ℤ) (G : ℝ → H) :
    Measurable fun x => ‖dyadicAverage n G x‖ₑ :=
  (stronglyMeasurable_dyadicAverage n G).eNorm

omit [CompleteSpace H] in
private theorem measurable_enorm_dyadicDifference (n : ℤ) (G : ℝ → H) :
    Measurable fun x => ‖dyadicDifference n G x‖ₑ := by
  have : StronglyMeasurable (dyadicDifference n G) :=
    (stronglyMeasurable_dyadicAverage n G).sub (stronglyMeasurable_dyadicAverage (n - 1) G)
  exact this.eNorm

omit [CompleteSpace H] in
private theorem two_point_step {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {G : ℝ → H}
    (hG : LocallyIntegrable G) (n : ℤ) (x : ℝ) {m : ℝ≥0∞}
    (h1 : ‖dyadicAverage n G x‖ₑ ≤ m) (h2 : ‖dyadicAverage (n - 1) G x‖ₑ ≤ m) (hm : m ≠ ⊤) :
    ‖dyadicAverage (n - 1) G x‖ₑ ^ p +
        ENNReal.ofReal (p * (p - 1) / 4) *
          (‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * m) ^ (p - 2)) ≤
      eDyadicAverage (n - 1) (fun y => ‖dyadicAverage n G y‖ₑ ^ p) x := by
  rw [eDyadicAverage_comp_dyadicAverage hG (fun v => ‖v‖ₑ ^ p) n x]
  have hd := dyadicDifference_eq_sub n G x
  have hbound : ‖dyadicAverage (n - 1) G x‖ₑ + ‖dyadicDifference n G x‖ₑ ≤ 3 * m := by
    have : ‖dyadicDifference n G x‖ₑ ≤ m + m := by
      rw [hd]; exact (eNorm_sub_le).trans (add_le_add h1 h2)
    calc _ ≤ m + (m + m) := add_le_add h2 this
      _ = 3 * m := by ring
  have := enorm_two_point hp hp2 (dyadicAverage (n - 1) G x) (dyadicDifference n G x) hbound
    (ENNReal.mul_ne_top (by simp) hm)
  exact this


omit [CompleteSpace H] in
private theorem step_integral {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {G : ℝ → H}
    (hG : LocallyIntegrable G) (n : ℤ) {m : ℝ → ℝ≥0∞}
    (h1 : ∀ x, ‖dyadicAverage n G x‖ₑ ≤ m x) (h2 : ∀ x, ‖dyadicAverage (n - 1) G x‖ₑ ≤ m x)
    (hm : ∀ x, m x ≠ ⊤) :
    (∫⁻ x, ‖dyadicAverage (n - 1) G x‖ₑ ^ p) +
      ENNReal.ofReal (p * (p - 1) / 4) *
        ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2) ≤
      ∫⁻ x, ‖dyadicAverage n G x‖ₑ ^ p := by
  have hmeas : Measurable fun x => ‖dyadicAverage (n - 1) G x‖ₑ ^ p :=
    (measurable_enorm_dyadicAverage (n - 1) G).pow_const p
  have hmeas' : Measurable fun y => ‖dyadicAverage n G y‖ₑ ^ p :=
    (measurable_enorm_dyadicAverage n G).pow_const p
  calc _ = ∫⁻ x, (‖dyadicAverage (n - 1) G x‖ₑ ^ p +
        ENNReal.ofReal (p * (p - 1) / 4) *
          (‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2))) := by
        rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x, eDyadicAverage (n - 1) (fun y => ‖dyadicAverage n G y‖ₑ ^ p) x :=
        lintegral_mono fun x => two_point_step hp hp2 hG n x (h1 x) (h2 x) (hm x)
    _ = ∫⁻ x, ‖dyadicAverage n G x‖ₑ ^ p := lintegral_eDyadicAverage hmeas'.aemeasurable (n - 1)

omit [CompleteSpace H] in
private theorem telescoping {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {G : ℝ → H}
    (hG : LocallyIntegrable G) (A B : ℤ) {m : ℝ → ℝ≥0∞}
    (h1 : ∀ n, A - 1 ≤ n → n ≤ B → ∀ x, ‖dyadicAverage n G x‖ₑ ≤ m x)
    (hm : ∀ x, m x ≠ ⊤) (k : ℕ) :
    A - 1 + k ≤ B → (∫⁻ x, ‖dyadicAverage (A - 1) G x‖ₑ ^ p) +
      ENNReal.ofReal (p * (p - 1) / 4) * ∑ n ∈ Finset.Icc A (A - 1 + k),
        ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2) ≤
      ∫⁻ x, ‖dyadicAverage (A - 1 + k) G x‖ₑ ^ p := by
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hbB
    have ih' := ih (by push_cast at hbB; omega)
    set b : ℤ := A - 1 + k with hb
    have hbk : A - 1 + ((k + 1 : ℕ) : ℤ) = b + 1 := by rw [hb]; push_cast; ring
    rw [hbk] at hbB ⊢
    have hset : Finset.Icc A (b + 1) = insert (b + 1) (Finset.Icc A b) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs := step_integral hp hp2 hG (b + 1) (m := m)
      (fun x => h1 (b + 1) (by omega) hbB x)
      (fun x => by simpa using h1 b (by omega) (by omega) x) hm
    rw [add_sub_cancel_right] at hs
    rw [hset, Finset.sum_insert (by simp)]
    calc _ = ((∫⁻ x, ‖dyadicAverage (A - 1) G x‖ₑ ^ p) +
          ENNReal.ofReal (p * (p - 1) / 4) * ∑ n ∈ Finset.Icc A b,
            ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2)) +
          ENNReal.ofReal (p * (p - 1) / 4) *
            ∫⁻ x, ‖dyadicDifference (b + 1) G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2) := by ring
      _ ≤ (∫⁻ x, ‖dyadicAverage b G x‖ₑ ^ p) +
          ENNReal.ofReal (p * (p - 1) / 4) *
            ∫⁻ x, ‖dyadicDifference (b + 1) G x‖ₑ ^ (2 : ℝ) * (3 * m x) ^ (p - 2) := by gcongr
      _ ≤ _ := hs


/-- Running maximum of `‖E_n G‖ₑ` over the indices `A - 1, …, B`. -/
private noncomputable def runMax (G : ℝ → H) (A B : ℤ) (x : ℝ) : ℝ≥0∞ :=
  (Finset.Icc (A - 1) B).sup fun n => ‖dyadicAverage n G x‖ₑ

omit [CompleteSpace H] in
private theorem runMax_ne_top (G : ℝ → H) (A B : ℤ) (x : ℝ) : runMax G A B x ≠ ⊤ := by
  unfold runMax
  refine ne_of_lt ?_
  rw [Finset.sup_lt_iff (by simp)]
  intro n _
  exact eNorm_lt_top

omit [CompleteSpace H] in
private theorem le_runMax (G : ℝ → H) {A B n : ℤ} (h : A - 1 ≤ n) (h' : n ≤ B) (x : ℝ) :
    ‖dyadicAverage n G x‖ₑ ≤ runMax G A B x :=
  Finset.le_sup (f := fun n => ‖dyadicAverage n G x‖ₑ) (Finset.mem_Icc.2 ⟨h, h'⟩)

omit [CompleteSpace H] in
private theorem measurable_runMax (G : ℝ → H) (A B : ℤ) : Measurable (runMax G A B) :=
  measurable_finset_sup _ (fun n x => ‖dyadicAverage n G x‖ₑ)
    (fun n _ => measurable_enorm_dyadicAverage n G)

omit [CompleteSpace H] in
private theorem runMax_le_maximal (G : ℝ → H) (A B : ℤ) (x : ℝ) :
    runMax G A B x ≤ 2 * eMaximalFunction 1 (fun t => ‖G t‖ₑ) x :=
  Finset.sup_le fun n _ =>
    (enorm_dyadicAverage_le n G x).trans (eDyadicAverage_le_eMaximalFunction n _ x)

omit [CompleteSpace H] in
private theorem key_upper {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {G : ℝ → H}
    (hG : AEStronglyMeasurable G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) {A B : ℤ} (hAB : A ≤ B)
    {F : Finset ℤ} (hF : F ⊆ Finset.Icc A B) :
    ENNReal.ofReal (p * (p - 1) / 4) *
      ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) * (3 * runMax G A B x) ^ (p - 2) ≤
      ∫⁻ x, ‖G x‖ₑ ^ p := by
  have hLI := locallyIntegrable_of_lintegral_rpow hp.le hG hGp
  have tele := telescoping hp hp2 hLI A B (m := runMax G A B)
    (fun n h h' x => le_runMax G h h' x) (runMax_ne_top G A B) ((B - (A - 1)).toNat)
  have hk : A - 1 + ((B - (A - 1)).toNat : ℤ) = B := by omega
  rw [hk] at tele
  have tele' := tele le_rfl
  have hmeasD : ∀ n, Measurable fun x =>
      ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * runMax G A B x) ^ (p - 2) :=
    fun n => ((measurable_enorm_dyadicDifference n G).pow_const _).mul
      ((measurable_runMax G A B).const_mul 3 |>.pow_const _)
  have e : ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) * (3 * runMax G A B x) ^ (p - 2) =
      ∑ n ∈ F, ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * runMax G A B x) ^ (p - 2) := by
    simp_rw [Finset.sum_mul]
    exact lintegral_finsetSum _ (fun n _ => hmeasD n)
  rw [e]
  calc _ ≤ ENNReal.ofReal (p * (p - 1) / 4) * ∑ n ∈ Finset.Icc A B,
        ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) * (3 * runMax G A B x) ^ (p - 2) := by
        gcongr
    _ ≤ _ := le_add_self.trans tele'
    _ ≤ _ := lintegral_enorm_dyadicAverage_rpow_le hp.le hG B


/-- Hölder step for the upper bound: `∫ T ^ (p / 2) ≤ (∫ T M ^ (p - 2)) ^ (p / 2)
(∫ M ^ p) ^ ((2 - p) / 2)` for `1 < p < 2`, when `T` vanishes where `M` does. -/
private theorem holder_step {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {T M : ℝ → ℝ≥0∞}
    (hT : Measurable T) (hM : Measurable M) (hMt : ∀ x, M x ≠ ⊤)
    (hT0 : ∀ x, M x = 0 → T x = 0) :
    ∫⁻ x, T x ^ (p / 2) ≤
      (∫⁻ x, T x * M x ^ (p - 2)) ^ (p / 2) * (∫⁻ x, M x ^ p) ^ ((2 - p) / 2) := by
  have hp0 : 0 < p / 2 := by linarith
  have hq0 : 0 < p * (2 - p) / 2 := by nlinarith
  have hP : (2 / p).HolderConjugate (2 / (2 - p)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    field_simp; ring
  have hf : AEMeasurable (fun x => (T x * M x ^ (p - 2)) ^ (p / 2)) volume :=
    ((hT.mul (hM.pow_const _)).pow_const _).aemeasurable
  have hg : AEMeasurable (fun x => M x ^ (p * (2 - p) / 2)) volume :=
    (hM.pow_const _).aemeasurable
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hP hf hg
  have e1 : ∀ x, T x ^ (p / 2) =
      ((T x * M x ^ (p - 2)) ^ (p / 2)) * M x ^ (p * (2 - p) / 2) := by
    intro x
    by_cases h0 : M x = 0
    · rw [hT0 x h0, h0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos hq0, mul_zero]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ h0 (hMt x)]
      have : (p - 2) * (p / 2) + p * (2 - p) / 2 = 0 := by ring
      rw [this, ENNReal.rpow_zero, mul_one]
  have e2 : ∀ x, ((T x * M x ^ (p - 2)) ^ (p / 2)) ^ (2 / p) = T x * M x ^ (p - 2) := by
    intro x
    rw [← ENNReal.rpow_mul]
    have : p / 2 * (2 / p) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  have e3 : ∀ x, (M x ^ (p * (2 - p) / 2)) ^ (2 / (2 - p)) = M x ^ p := by
    intro x
    rw [← ENNReal.rpow_mul]
    have : p * (2 - p) / 2 * (2 / (2 - p)) = p := by field_simp
    rw [this]
  simp only [Pi.mul_apply, e2, e3, one_div_div] at key
  calc ∫⁻ x, T x ^ (p / 2) = ∫⁻ x, (T x * M x ^ (p - 2)) ^ (p / 2) * M x ^ (p * (2 - p) / 2) :=
        lintegral_congr e1
    _ ≤ _ := key


omit [CompleteSpace H] in
private theorem enorm_dyadicDifference_le_runMax (G : ℝ → H) {A B n : ℤ} (h1 : A ≤ n) (h2 : n ≤ B)
    (x : ℝ) : ‖dyadicDifference n G x‖ₑ ≤ runMax G A B x + runMax G A B x := by
  rw [dyadicDifference_eq_sub]
  exact eNorm_sub_le.trans
    (add_le_add (le_runMax G (by omega) h2 x) (le_runMax G (by omega) (by omega) x))

end Upper

/-- **Haar square function bound, `1 < p ≤ 2`** (blueprint section 4b, with the referee's repair of
the two-point inequality and the case `p = 2`): `‖(∑_{n ∈ F} ‖D_n G‖²)^{1/2}‖_p ≤ C ‖G‖_p` with
`C` depending on `p` only. This is the upper half of the Haar Littlewood-Paley inequality (y21),
tex:396-400, for `1 < p ≤ 2`. -/
theorem lintegral_haar_square_le_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℝ → H), AEStronglyMeasurable G →
        ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
          C * ∫⁻ x, ‖G x‖ₑ ^ p := by
  obtain ⟨CK, hCK, hK⟩ := lintegral_eMaximalFunction_rpow_le (q := 1) (s := p) one_pos hp
  set c : ℝ≥0∞ := ENNReal.ofReal (p * (p - 1) / 4) with hc
  have hc0 : c ≠ 0 := by
    have : 0 < p * (p - 1) / 4 := by
      have : 0 < p - 1 := by linarith
      positivity
    simpa [hc] using this
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0 : 0 < p / 2 := by linarith
  set D' : ℝ≥0∞ := 6 ^ p * (CK + 1) with hD'
  have hD't : D' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_ne_top.2 ⟨hCK, ENNReal.one_ne_top⟩)
  set C0 : ℝ≥0∞ := c⁻¹ ^ (p / 2) * D' ^ ((2 - p) / 2) with hC0
  have hC0t : C0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.2 hc0))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hD't)
  refine ⟨C0 + 1, ENNReal.add_ne_top.2 ⟨hC0t, ENNReal.one_ne_top⟩, ?_⟩
  intro H _ _ _ F G hG
  by_cases hY : ∫⁻ x, ‖G x‖ₑ ^ p = ⊤
  · rw [hY, ENNReal.mul_top (by simp)]
    exact le_top
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hp0]
  set A := F.min' hne
  set B := F.max' hne
  have hAB : A ≤ B := F.min'_le_max' hne
  have hF : F ⊆ Finset.Icc A B := fun n hn =>
    Finset.mem_Icc.2 ⟨F.min'_le n hn, F.le_max' n hn⟩
  have key := key_upper hp hp2 hG hY hAB hF
  set T : ℝ → ℝ≥0∞ := fun x => ∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) with hT
  set M : ℝ → ℝ≥0∞ := fun x => 3 * runMax G A B x with hM
  have hTm : Measurable T := Finset.measurable_sum _ fun n _ =>
    (measurable_enorm_dyadicDifference n G).pow_const _
  have hMm : Measurable M := (measurable_runMax G A B).const_mul 3
  have hMt : ∀ x, M x ≠ ⊤ := fun x => ENNReal.mul_ne_top (by simp) (runMax_ne_top G A B x)
  have hT0 : ∀ x, M x = 0 → T x = 0 := by
    intro x h0
    have hm0 : runMax G A B x = 0 := by
      simpa [hM] using h0
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := Finset.mem_Icc.1 (hF hn)
    have := enorm_dyadicDifference_le_runMax G hn'.1 hn'.2 x
    rw [hm0, add_zero] at this
    rw [le_zero_iff.1 this, ENNReal.zero_rpow_of_pos (by norm_num)]
  have hJ : ∫⁻ x, T x * M x ^ (p - 2) ≤ c⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ p := by
    calc _ = c⁻¹ * (c * ∫⁻ x, T x * M x ^ (p - 2)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
      _ ≤ _ := by gcongr
  rcases hp2.lt_or_eq with hlt | heq
  · have hH := holder_step hp hlt hTm hMm hMt hT0
    have hMp : ∫⁻ x, M x ^ p ≤ D' * ∫⁻ x, ‖G x‖ₑ ^ p := by
      have h1 : ∀ x, M x ^ p ≤ 6 ^ p * eMaximalFunction 1 (fun t => ‖G t‖ₑ) x ^ p := by
        intro x
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        refine ENNReal.rpow_le_rpow ?_ (by linarith)
        calc M x = 3 * runMax G A B x := rfl
          _ ≤ 3 * (2 * eMaximalFunction 1 (fun t => ‖G t‖ₑ) x) := by
            gcongr; exact runMax_le_maximal G A B x
          _ = 6 * eMaximalFunction 1 (fun t => ‖G t‖ₑ) x := by ring
      have hφ : AEMeasurable (fun t => ‖G t‖ₑ) volume := hG.eNorm
      calc ∫⁻ x, M x ^ p ≤ ∫⁻ x, 6 ^ p * eMaximalFunction 1 (fun t => ‖G t‖ₑ) x ^ p :=
            lintegral_mono h1
        _ = 6 ^ p * ∫⁻ x, eMaximalFunction 1 (fun t => ‖G t‖ₑ) x ^ p :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        _ ≤ 6 ^ p * (CK * ∫⁻ x, ‖G x‖ₑ ^ p) := by gcongr; exact hK _ hφ
        _ ≤ D' * ∫⁻ x, ‖G x‖ₑ ^ p := by
            rw [← mul_assoc]
            have h6 : 6 ^ p * CK ≤ D' := by
              rw [hD']; gcongr; exact le_self_add
            exact mul_le_mul_left h6 _
    set Y := ∫⁻ x, ‖G x‖ₑ ^ p with hYdef
    calc ∫⁻ x, T x ^ (p / 2) ≤
          (∫⁻ x, T x * M x ^ (p - 2)) ^ (p / 2) * (∫⁻ x, M x ^ p) ^ ((2 - p) / 2) := hH
      _ ≤ (c⁻¹ * Y) ^ (p / 2) * (D' * Y) ^ ((2 - p) / 2) := by
          gcongr
      _ = C0 * Y := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ (2 - p) / 2), hC0]
          have : Y = Y ^ (p / 2) * Y ^ ((2 - p) / 2) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hp0.le (by linarith)]
            have : p / 2 + (2 - p) / 2 = 1 := by ring
            rw [this, ENNReal.rpow_one]
          conv_rhs => rw [this]
          ring
      _ ≤ (C0 + 1) * Y := by gcongr; exact le_self_add
  · subst heq
    have hJ' : ∫⁻ x, T x ≤ c⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) := by
      simpa [hM, sub_self, ENNReal.rpow_zero] using hJ
    calc ∫⁻ x, T x ^ ((2 : ℝ) / 2) = ∫⁻ x, T x := by simp
      _ ≤ _ := hJ'
      _ ≤ (C0 + 1) * ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) := by
          gcongr
          have : C0 = c⁻¹ := by simp [hC0]
          rw [this]; exact le_self_add


section Lower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `f` is constant on every dyadic interval of generation `k`. -/
private def IsGen {β : Type*} (k : ℤ) (f : ℝ → β) : Prop :=
  ∀ x y, y ∈ dyadicInterval k x → f y = f x

private theorem IsGen.mono {β : Type*} {k j : ℤ} {f : ℝ → β} (h : IsGen k f) (hkj : k ≤ j) :
    IsGen j f :=
  fun x y hy => h x y (dyadicInterval_subset_of_le hkj x hy)

private theorem IsGen.comp {β γ : Type*} {k : ℤ} {f : ℝ → β} (h : IsGen k f) (φ : β → γ) :
    IsGen k (fun x => φ (f x)) :=
  fun x y hy => by simp only [h x y hy]

private theorem IsGen.add {β : Type*} [Add β] {k : ℤ} {f g : ℝ → β} (hf : IsGen k f)
    (hg : IsGen k g) : IsGen k (fun x => f x + g x) :=
  fun x y hy => by simp only [hf x y hy, hg x y hy]

private theorem IsGen.smul {β : Type*} [SMul ℝ β] {k : ℤ} {s : ℝ → ℝ} {f : ℝ → β}
    (hs : IsGen k s) (hf : IsGen k f) : IsGen k (fun x => s x • f x) :=
  fun x y hy => by simp only [hs x y hy, hf x y hy]

private theorem IsGen.sum {β : Type*} [AddCommMonoid β] {k : ℤ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → β} (h : ∀ n ∈ s, IsGen k (f n)) : IsGen k (fun x => ∑ n ∈ s, f n x) :=
  fun x y hy => Finset.sum_congr rfl fun n hn => h n hn x y hy

omit [CompleteSpace H] in
private theorem isGen_dyadicAverage (n : ℤ) (G : ℝ → H) : IsGen n (dyadicAverage n G) :=
  fun _ _ hy => dyadicAverage_eq_of_mem hy G

private theorem dyadicAverage_of_isGen {n : ℤ} {f : ℝ → H} (h : IsGen n f) (x : ℝ) :
    dyadicAverage n f x = f x := by
  unfold dyadicAverage
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval n x) (g := fun _ => f x)
    (fun y hy => h x y hy), setIntegral_const, measureReal_def, volume_dyadicInterval,
    ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _), smul_smul, ← zpow_add₀ (by norm_num)]
  simp

omit [CompleteSpace H] in
private theorem dyadicAverage_smul_of_isGen {k : ℤ} {s : ℝ → ℝ} (hs : IsGen k s) (f : ℝ → H)
    (x : ℝ) : dyadicAverage k (fun y => s y • f y) x = s x • dyadicAverage k f x := by
  unfold dyadicAverage
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval k x) (g := fun y => s x • f y)
    (fun y hy => by simp only [hs x y hy]), integral_smul, smul_comm]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem integrableOn_dyadicInterval {f : ℝ → H} (hf : LocallyIntegrable f) (n : ℤ)
    (x : ℝ) : IntegrableOn f (dyadicInterval n x) := by
  refine (hf.integrableOn_isCompact (isCompact_Icc (a := dyadicLeft n x)
    (b := dyadicLeft n x + (2 : ℝ) ^ (-n)))).mono_set ?_
  rw [dyadicInterval_eq]
  exact Set.Ico_subset_Icc_self

omit [CompleteSpace H] in
private theorem dyadicAverage_add {f g : ℝ → H} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (n : ℤ) (x : ℝ) :
    dyadicAverage n (fun y => f y + g y) x = dyadicAverage n f x + dyadicAverage n g x := by
  unfold dyadicAverage
  rw [integral_add (integrableOn_dyadicInterval hf n x) (integrableOn_dyadicInterval hg n x),
    smul_add]

omit [CompleteSpace H] in
private theorem dyadicAverage_zero (n : ℤ) (x : ℝ) :
    dyadicAverage n (fun _ : ℝ => (0 : H)) x = 0 := by
  simp [dyadicAverage]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem locallyIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → H}
    (h : ∀ i ∈ s, LocallyIntegrable (f i)) : LocallyIntegrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locallyIntegrable_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
private theorem dyadicAverage_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → H}
    (h : ∀ i ∈ s, LocallyIntegrable (f i)) (n : ℤ) (x : ℝ) :
    dyadicAverage n (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dyadicAverage n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dyadicAverage_zero n x
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, LocallyIntegrable (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [dyadicAverage_add (h a (Finset.mem_insert_self _ _)) (locallyIntegrable_sum s h1),
      ih h1]


/-- A family of "martingale differences" `e n` on the index set `s`: `e n` is constant on
dyadic intervals of generation `n`, has vanishing average over generation `n - 1`, and is
square integrable. -/
private structure DiffOn (s : Finset ℤ) (e : ℤ → ℝ → H) : Prop where
  isGen : ∀ n ∈ s, IsGen n (e n)
  avg_zero : ∀ n ∈ s, ∀ x, dyadicAverage (n - 1) (e n) x = 0
  meas : ∀ n ∈ s, StronglyMeasurable (e n)
  fin : ∀ n ∈ s, ∫⁻ x, ‖e n x‖ₑ ^ (2 : ℝ) ≠ ⊤

omit [CompleteSpace H] in
private theorem DiffOn.locallyIntegrable {s : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    {n : ℤ} (hn : n ∈ s) : LocallyIntegrable (e n) :=
  locallyIntegrable_of_lintegral_rpow (p := 2) (by norm_num) (h.meas n hn).aestronglyMeasurable
    (h.fin n hn)

private theorem DiffOn.dyadicAverage_of_le {s : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    {n k : ℤ} (hn : n ∈ s) (hnk : n ≤ k) (x : ℝ) : dyadicAverage k (e n) x = e n x :=
  dyadicAverage_of_isGen ((h.isGen n hn).mono hnk) x

private theorem DiffOn.dyadicAverage_of_gt {s : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    {n k : ℤ} (hn : n ∈ s) (hkn : k < n) (x : ℝ) : dyadicAverage k (e n) x = 0 := by
  have h1 := dyadicAverage_dyadicAverage (h.locallyIntegrable hn) k (n - 1) x
  have h2 : dyadicAverage (n - 1) (e n) = fun _ => 0 := funext (h.avg_zero n hn)
  rw [h2, dyadicAverage_zero, min_eq_left (by omega)] at h1
  exact h1.symm

private theorem DiffOn.dyadicAverage_sum_eq {s t : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    (hts : t ⊆ s) (k : ℤ) (x : ℝ) :
    dyadicAverage k (fun y => ∑ n ∈ t, e n y) x = ∑ n ∈ t.filter (· ≤ k), e n x := by
  rw [dyadicAverage_sum t (fun n hn => h.locallyIntegrable (hts hn)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    exact h.dyadicAverage_of_le (hts hn) hnk x
  · simp only [hnk, ↓reduceIte]
    exact h.dyadicAverage_of_gt (hts hn) (not_le.1 hnk) x

omit [CompleteSpace H] in
private theorem DiffOn.isGen_sum {s t : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    (hts : t ⊆ s) {k : ℤ} (hk : ∀ n ∈ t, n ≤ k) : IsGen k (fun x => ∑ n ∈ t, e n x) :=
  IsGen.sum t fun n hn => (h.isGen n (hts hn)).mono (hk n hn)


private theorem DiffOn.lintegral_sum_sq {s : Finset ℤ} {e : ℤ → ℝ → H} (h : DiffOn s e)
    (t : Finset ℤ) (hts : t ⊆ s) :
    ∫⁻ x, ‖∑ n ∈ t, e n x‖ₑ ^ (2 : ℝ) = ∑ n ∈ t, ∫⁻ x, ‖e n x‖ₑ ^ (2 : ℝ) := by
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t hlt ih =>
    have hat : a ∉ t := fun ha => lt_irrefl _ (hlt a ha)
    have hts' : t ⊆ s := fun n hn => hts (Finset.mem_insert_of_mem hn)
    have ha : a ∈ s := hts (Finset.mem_insert_self _ _)
    have ih' := ih hts'
    set W : ℝ → H := fun x => ∑ n ∈ t, e n x with hW
    have hWgen : IsGen (a - 1) W := h.isGen_sum hts' fun n hn => by have := hlt n hn; omega
    have hWli : LocallyIntegrable W :=
      locallyIntegrable_sum t fun n hn => h.locallyIntegrable (hts' hn)
    have hWm : StronglyMeasurable W := by
      have := Finset.stronglyMeasurable_sum t fun n hn => h.meas n (hts' hn)
      simpa [hW, Finset.sum_fn] using this
    have hea := h.locallyIntegrable ha
    set V : ℝ → H := fun x => e a x + W x with hV
    have hVe : ∀ x, ∑ n ∈ insert a t, e n x = V x := fun x => by
      rw [Finset.sum_insert hat]
    simp only [hVe]
    rw [Finset.sum_insert hat, ← ih']
    have hVgen : IsGen a V := IsGen.add (h.isGen a ha) (hWgen.mono (by omega))
    have hVli : LocallyIntegrable V := hea.add hWli
    have hEa : ∀ y, dyadicAverage a V y = V y := dyadicAverage_of_isGen hVgen
    have hEa1 : ∀ y, dyadicAverage (a - 1) V y = W y := fun y => by
      rw [hV, dyadicAverage_add hea hWli, h.avg_zero a ha, zero_add,
        dyadicAverage_of_isGen hWgen]
    have hpt : ∀ x, eDyadicAverage (a - 1) (fun y => ‖V y‖ₑ ^ (2 : ℝ)) x =
        ‖W x‖ₑ ^ (2 : ℝ) + ‖e a x‖ₑ ^ (2 : ℝ) := by
      intro x
      have hD : dyadicDifference a V x = e a x := by
        rw [dyadicDifference, hEa, hEa1]; simp [hV]
      have := eDyadicAverage_comp_dyadicAverage hVli (fun v => ‖v‖ₑ ^ (2 : ℝ)) a x
      simp only [hEa] at this
      rw [this, hEa1, hD]
      exact enorm_parallelogram (W x) (e a x)
    have hVm : StronglyMeasurable V := (h.meas a ha).add hWm
    have hWm' : Measurable fun x => ‖W x‖ₑ ^ (2 : ℝ) := hWm.eNorm.pow_const _
    calc ∫⁻ x, ‖V x‖ₑ ^ (2 : ℝ) = ∫⁻ x, eDyadicAverage (a - 1) (fun y => ‖V y‖ₑ ^ (2 : ℝ)) x :=
          (lintegral_eDyadicAverage (hVm.eNorm.pow_const _).aemeasurable (a - 1)).symm
      _ = ∫⁻ x, (‖W x‖ₑ ^ (2 : ℝ) + ‖e a x‖ₑ ^ (2 : ℝ)) := lintegral_congr hpt
      _ = _ := by rw [lintegral_add_left hWm', add_comm]


omit [CompleteSpace H] in
/-- Summation by parts with a nondecreasing nonnegative weight (blueprint section 4c). -/
private theorem abel_bound {A B : ℤ} (hAB : A ≤ B) (s : ℤ → ℝ) (hs0 : ∀ n, 0 ≤ s n)
    (hs : ∀ n, A ≤ n → n < B → s n ≤ s (n + 1)) (W : ℤ → H) (hW : W (A - 1) = 0) (w : ℝ)
    (hw : ∀ k, A - 1 ≤ k → k ≤ B → ‖W k‖ ≤ w) :
    ‖∑ n ∈ Finset.Icc A B, s n • (W n - W (n - 1))‖ ≤ 2 * s B * w := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw (A - 1) le_rfl (by omega))
  have claim : ∀ j : ℕ, A + j ≤ B →
      ‖∑ n ∈ Finset.Icc A (A + j), s n • (W n - W (n - 1)) - s (A + j) • W (A + j)‖ ≤
        (s (A + j) - s A) * w := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hW]
    | succ j ih =>
      intro hj
      have ih' := ih (by push_cast at hj; omega)
      set b : ℤ := A + j with hb
      have hbk : A + ((j + 1 : ℕ) : ℤ) = b + 1 := by rw [hb]; push_cast; ring
      rw [hbk] at hj ⊢
      have hset : Finset.Icc A (b + 1) = insert (b + 1) (Finset.Icc A b) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hmono : s b ≤ s (b + 1) := hs b (by omega) (by omega)
      have hWb : ‖W b‖ ≤ w := hw b (by omega) (by omega)
      have e1 : s (b + 1) • (W (b + 1) - W (b + 1 - 1)) +
          ∑ n ∈ Finset.Icc A b, s n • (W n - W (n - 1)) - s (b + 1) • W (b + 1) =
          (∑ n ∈ Finset.Icc A b, s n • (W n - W (n - 1)) - s b • W b) -
            (s (b + 1) - s b) • W b := by
        rw [add_sub_cancel_right]
        simp only [sub_smul, smul_sub]
        abel
      rw [e1]
      calc _ ≤ ‖∑ n ∈ Finset.Icc A b, s n • (W n - W (n - 1)) - s b • W b‖ +
            ‖(s (b + 1) - s b) • W b‖ := norm_sub_le _ _
        _ ≤ (s b - s A) * w + (s (b + 1) - s b) * w := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hmono)]
          exact mul_le_mul_of_nonneg_left hWb (sub_nonneg.2 hmono)
        _ = (s (b + 1) - s A) * w := by ring
  have hk : A + ((B - A).toNat : ℤ) = B := by omega
  have c := claim (B - A).toNat (by omega)
  rw [hk] at c
  calc _ = ‖(∑ n ∈ Finset.Icc A B, s n • (W n - W (n - 1)) - s B • W B) + s B • W B‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖∑ n ∈ Finset.Icc A B, s n • (W n - W (n - 1)) - s B • W B‖ + ‖s B • W B‖ :=
        norm_add_le _ _
    _ ≤ (s B - s A) * w + s B * w := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg (hs0 B)]
        exact mul_le_mul_of_nonneg_left (hw B (by omega) le_rfl) (hs0 B)
    _ ≤ 2 * s B * w := by nlinarith [hs0 A]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Tangent-line bound for the concave power `x ↦ x ^ q`. -/
private theorem tangent_rpow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u v : ℝ} (hu : 0 < u)
    (hv : 0 ≤ v) : v ^ q ≤ u ^ q + q * u ^ (q - 1) * (v - u) := by
  have h := rpow_one_add_le_one_add_mul_self (s := v / u - 1) (by
    have : 0 ≤ v / u := div_nonneg hv hu.le
    linarith) hq0 hq1
  rw [add_sub_cancel, Real.div_rpow hv hu.le, div_le_iff₀ (Real.rpow_pos_of_pos hu _)] at h
  have e : u ^ q = u ^ (q - 1) * u := by
    rw [← Real.rpow_add_one hu.ne']; ring_nf
  calc v ^ q ≤ (1 + q * (v / u - 1)) * u ^ q := h
    _ = u ^ q + q * u ^ (q - 1) * (v - u) := by
        rw [e]; field_simp


/-- Weighted telescoping bound for the squares `a n ^ 2`, via the tangent line of `u ↦ u ^ q`. -/
private theorem sum_u_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (A : ℤ) (a : ℤ → ℝ) (k : ℕ) :
    q * ∑ n ∈ Finset.Icc A (A - 1 + k),
        (∑ m ∈ Finset.Icc A n, a m ^ 2) ^ (q - 1) * a n ^ 2 ≤
      (∑ m ∈ Finset.Icc A (A - 1 + k), a m ^ 2) ^ q := by
  induction k with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ k ih =>
    set b : ℤ := A - 1 + k with hb
    have hbk : A - 1 + ((k + 1 : ℕ) : ℤ) = b + 1 := by rw [hb]; push_cast; ring
    rw [hbk]
    have hset : Finset.Icc A (b + 1) = insert (b + 1) (Finset.Icc A b) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : ∑ m ∈ Finset.Icc A (b + 1), a m ^ 2 =
        a (b + 1) ^ 2 + ∑ m ∈ Finset.Icc A b, a m ^ 2 := by
      rw [hset, Finset.sum_insert (by simp)]
    set U := ∑ m ∈ Finset.Icc A b, a m ^ 2 with hU
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun m _ => sq_nonneg _
    rw [hset, Finset.sum_insert (by simp), mul_add, hsum]
    rw [hset] at hsum
    have key : q * ((a (b + 1) ^ 2 + U) ^ (q - 1) * a (b + 1) ^ 2) ≤
        (a (b + 1) ^ 2 + U) ^ q - U ^ q := by
      rcases (add_nonneg (sq_nonneg (a (b + 1))) hU0).eq_or_lt with h0 | hpos
      · have ha : a (b + 1) ^ 2 = 0 := by linarith [sq_nonneg (a (b + 1))]
        have hu : U = 0 := by linarith [sq_nonneg (a (b + 1))]
        rw [ha, hu]; simp [Real.zero_rpow hq0.ne']
      · have := tangent_rpow hq0.le hq1.le hpos hU0
        nlinarith
    have ih' : q * ∑ n ∈ Finset.Icc A b, (∑ m ∈ Finset.Icc A n, a m ^ 2) ^ (q - 1) * a n ^ 2 ≤
        U ^ q := ih
    have hsum' : ∑ m ∈ insert (b + 1) (Finset.Icc A b), a m ^ 2 =
        a (b + 1) ^ 2 + U := by
      rw [Finset.sum_insert (by simp)]
    rw [hsum']
    linarith


/-- Running square sum `U_n(x) = ∑_{A ≤ m ≤ n} ‖d_m(x)‖²`. -/
private noncomputable def Usum (A : ℤ) (d : ℤ → ℝ → H) (n : ℤ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc A n, ‖d m x‖ ^ 2

/-- The normalised differences `e_n = U_n ^ (-β) d_n`, `β = (2 - p) / 4` (blueprint section 4c,
where `S_n ^ (-θ) = U_n ^ (-β)`). -/
private noncomputable def eFam (p : ℝ) (A : ℤ) (d : ℤ → ℝ → H) (n : ℤ) (x : ℝ) : H :=
  ((Usum A d n x) ^ ((2 - p) / 4))⁻¹ • d n x

/-- Hypotheses on the (zero-extended) family of dyadic differences. -/
private structure LowHyp (A B : ℤ) (d : ℤ → ℝ → H) : Prop where
  isGen : ∀ n ∈ Finset.Icc A B, IsGen n (d n)
  isGen_norm : ∀ n ∈ Finset.Icc A B, IsGen (n - 1) (fun x => ‖d n x‖)
  avg_zero : ∀ n ∈ Finset.Icc A B, ∀ x, dyadicAverage (n - 1) (d n) x = 0
  meas : ∀ n ∈ Finset.Icc A B, StronglyMeasurable (d n)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem Usum_nonneg (A : ℤ) (d : ℤ → ℝ → H) (n : ℤ) (x : ℝ) : 0 ≤ Usum A d n x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem Usum_succ {A n : ℤ} (hn : A ≤ n) (d : ℤ → ℝ → H) (x : ℝ) :
    Usum A d n x = Usum A d (n - 1) x + ‖d n x‖ ^ 2 := by
  have hset : Finset.Icc A n = insert n (Finset.Icc A (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  unfold Usum
  rw [hset, Finset.sum_insert (by simp), add_comm]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem sq_le_Usum {A n : ℤ} (hn : A ≤ n) (d : ℤ → ℝ → H) (x : ℝ) :
    ‖d n x‖ ^ 2 ≤ Usum A d n x := by
  rw [Usum_succ hn]
  linarith [Usum_nonneg A d (n - 1) x]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem Usum_mono {A n : ℤ} (hn : A ≤ n) (d : ℤ → ℝ → H) (x : ℝ) :
    Usum A d n x ≤ Usum A d (n + 1) x := by
  rw [Usum_succ (by omega : A ≤ n + 1), add_sub_cancel_right]
  linarith [sq_nonneg ‖d (n + 1) x‖]

omit [CompleteSpace H] in
private theorem Usum_isGen {A B : ℤ} {d : ℤ → ℝ → H} (h : LowHyp A B d) {n : ℤ}
    (hn : n ∈ Finset.Icc A B) : IsGen (n - 1) (Usum A d n) := by
  rw [Finset.mem_Icc] at hn
  refine IsGen.sum _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  exact ((h.isGen_norm m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)).mono (by omega)).comp (· ^ 2)

omit [CompleteSpace H] in
private theorem measurable_Usum {A B : ℤ} {d : ℤ → ℝ → H} (h : LowHyp A B d) {n : ℤ}
    (hn : n ≤ B) : Measurable (Usum A d n) := by
  refine Finset.measurable_sum _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  exact (h.meas m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)).norm.measurable.pow_const _

omit [CompleteSpace H] in
private theorem norm_eFam_sq {p : ℝ} (A : ℤ) (d : ℤ → ℝ → H) (n : ℤ) (x : ℝ) :
    ‖eFam p A d n x‖ ^ 2 = (Usum A d n x) ^ (p / 2 - 1) * ‖d n x‖ ^ 2 := by
  unfold eFam
  have hU := Usum_nonneg A d n x
  rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg hU _), inv_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hU, ← Real.rpow_neg hU]
  congr 1
  push_cast
  ring

omit [CompleteSpace H] in
private theorem smul_eFam {p : ℝ} {A n : ℤ} (hn : A ≤ n) (d : ℤ → ℝ → H)
    (x : ℝ) : (Usum A d n x) ^ ((2 - p) / 4) • eFam p A d n x = d n x := by
  unfold eFam
  by_cases h0 : Usum A d n x = 0
  · have : ‖d n x‖ ^ 2 ≤ 0 := h0 ▸ sq_le_Usum hn d x
    have hd : d n x = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖d n x‖, norm_nonneg (d n x)])
    simp [hd]
  · have : (Usum A d n x) ^ ((2 - p) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (Usum_nonneg A d n x) (Ne.symm h0)) _).ne'
    rw [smul_smul, mul_inv_cancel₀ this, one_smul]

omit [CompleteSpace H] in
private theorem norm_eFam_sq_le {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A n : ℤ} (hn : A ≤ n)
    (d : ℤ → ℝ → H) (x : ℝ) : ‖eFam p A d n x‖ ^ 2 ≤ ‖d n x‖ ^ p := by
  rw [norm_eFam_sq]
  rcases (norm_nonneg (d n x)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hsq : 0 < ‖d n x‖ ^ 2 := by positivity
    have h1 : (Usum A d n x) ^ (p / 2 - 1) ≤ (‖d n x‖ ^ 2) ^ (p / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hsq (sq_le_Usum hn d x) (by linarith)
    calc _ ≤ (‖d n x‖ ^ 2) ^ (p / 2 - 1) * ‖d n x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (‖d n x‖ ^ 2) ^ (p / 2) := by
          rw [Real.rpow_sub_one hsq.ne']; field_simp
      _ = ‖d n x‖ ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring


omit [CompleteSpace H] in
private theorem diffOn_eFam {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A B : ℤ} {d : ℤ → ℝ → H}
    (h : LowHyp A B d) (hfin : ∀ n ∈ Finset.Icc A B, ∫⁻ x, ‖d n x‖ₑ ^ p ≠ ⊤) :
    DiffOn (Finset.Icc A B) (eFam p A d) := by
  have hs : ∀ n ∈ Finset.Icc A B,
      IsGen n (fun x => ((Usum A d n x) ^ ((2 - p) / 4))⁻¹) := fun n hn =>
    ((Usum_isGen h hn).comp (fun u => (u ^ ((2 - p) / 4))⁻¹)).mono (by omega)
  have hs' : ∀ n ∈ Finset.Icc A B,
      IsGen (n - 1) (fun x => ((Usum A d n x) ^ ((2 - p) / 4))⁻¹) := fun n hn =>
    (Usum_isGen h hn).comp (fun u => (u ^ ((2 - p) / 4))⁻¹)
  refine ⟨fun n hn => IsGen.smul (hs n hn) (h.isGen n hn), fun n hn x => ?_,
    fun n hn => ?_, fun n hn => ?_⟩
  · have := dyadicAverage_smul_of_isGen (hs' n hn) (d n) x
    unfold eFam
    rw [this, h.avg_zero n hn x, smul_zero]
  · exact ((((measurable_Usum h (Finset.mem_Icc.1 hn).2).pow_const _).inv).stronglyMeasurable).smul
      (h.meas n hn)
  · refine ne_top_of_le_ne_top (hfin n hn) (lintegral_mono fun x => ?_)
    rw [enorm_rpow_two_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by linarith)]
    exact ENNReal.ofReal_le_ofReal (norm_eFam_sq_le hp hp2 (Finset.mem_Icc.1 hn).1 d x)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem Tot_eq (A B : ℤ) (d : ℤ → ℝ → H) (x : ℝ) :
    ∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Usum A d B x) := by
  unfold Usum
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun n _ => enorm_rpow_two_eq _

omit [CompleteSpace H] in
private theorem pointwise_abel {p : ℝ} (hp2 : p < 2) {A B : ℤ} (hAB : A ≤ B) (d : ℤ → ℝ → H)
    (x : ℝ) (w : ℝ)
    (hw : ∀ k, A - 1 ≤ k → k ≤ B → ‖∑ n ∈ Finset.Icc A k, eFam p A d n x‖ ≤ w) :
    ‖∑ n ∈ Finset.Icc A B, d n x‖ ≤ 2 * (Usum A d B x) ^ ((2 - p) / 4) * w := by
  have hβ : 0 ≤ (2 - p) / 4 := by linarith
  have key := abel_bound hAB (fun n => (Usum A d n x) ^ ((2 - p) / 4))
    (fun n => Real.rpow_nonneg (Usum_nonneg A d n x) _)
    (fun n hn _ => Real.rpow_le_rpow (Usum_nonneg A d n x) (Usum_mono hn d x) hβ)
    (fun k => ∑ n ∈ Finset.Icc A k, eFam p A d n x) (by simp) w hw
  have e : ∑ n ∈ Finset.Icc A B, (Usum A d n x) ^ ((2 - p) / 4) •
        ((∑ m ∈ Finset.Icc A n, eFam p A d m x) - ∑ m ∈ Finset.Icc A (n - 1), eFam p A d m x) =
      ∑ n ∈ Finset.Icc A B, d n x := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Icc.1 hn
    have hset : Finset.Icc A n = insert n (Finset.Icc A (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), add_sub_cancel_right, smul_eFam hn'.1]
  rw [e] at key
  exact key


private theorem rpow_combine (X Z : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Z ^ a * (X * Z) ^ b = X ^ b * Z := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hb, mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hb,
    hab, ENNReal.rpow_one]

/-- The lower bound for the (zero-extended) family of differences, `1 < p < 2`. The constant
depends only on `p` and the constant `CK` of the maximal theorem at exponent `2`. -/
private theorem lower_core {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {CK : ℝ≥0∞}
    (hK : ∀ φ : ℝ → ℝ≥0∞, AEMeasurable φ →
      ∫⁻ x, eMaximalFunction 1 φ x ^ (2 : ℝ) ≤ CK * ∫⁻ x, φ x ^ (2 : ℝ))
    {A B : ℤ} (hAB : A ≤ B) {d : ℤ → ℝ → H} (h : LowHyp A B d)
    (hfin : ∀ n ∈ Finset.Icc A B, ∫⁻ x, ‖d n x‖ₑ ^ p ≠ ⊤) :
    ∫⁻ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ^ p ≤
      (2 ^ p * (2 ^ (2 : ℝ) * CK * ENNReal.ofReal (p / 2)⁻¹) ^ (p / 2)) *
        ∫⁻ x, (∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hDiff := diffOn_eFam hp hp2 h hfin
  have hβ : 0 ≤ (2 - p) / 4 := by linarith
  set W : ℝ → H := fun x => ∑ n ∈ Finset.Icc A B, eFam p A d n x with hW
  have hWm : StronglyMeasurable W := by
    have := Finset.stronglyMeasurable_sum (Finset.Icc A B) fun n hn => hDiff.meas n hn
    simpa [hW, Finset.sum_fn] using this
  have hWli : LocallyIntegrable W :=
    locallyIntegrable_sum _ fun n hn => hDiff.locallyIntegrable hn
  have hWavg : ∀ k, A - 1 ≤ k → k ≤ B → ∀ x,
      dyadicAverage k W x = ∑ n ∈ Finset.Icc A k, eFam p A d n x := by
    intro k hk1 hk2 x
    rw [hDiff.dyadicAverage_sum_eq (subset_refl _) k x]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  set Tot : ℝ → ℝ≥0∞ := fun x => ∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ) with hTotdef
  have hTotm : Measurable Tot :=
    Finset.measurable_sum _ fun n hn => (h.meas n hn).eNorm.pow_const _
  set wE : ℝ → ℝ≥0∞ := runMax W A B with hwE
  -- Step A: the pointwise Abel bound
  have hA : ∀ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ≤ 2 * Tot x ^ ((2 - p) / 4) * wE x := by
    intro x
    have hw : ∀ k, A - 1 ≤ k → k ≤ B →
        ‖∑ n ∈ Finset.Icc A k, eFam p A d n x‖ ≤ (wE x).toReal := by
      intro k hk1 hk2
      rw [← hWavg k hk1 hk2 x, ← toReal_eNorm]
      exact ENNReal.toReal_mono (runMax_ne_top W A B x) (le_runMax W hk1 hk2 x)
    have hab := pointwise_abel hp2 hAB d x _ hw
    have hU := Usum_nonneg A d B x
    have hTotx : Tot x = ENNReal.ofReal (Usum A d B x) := Tot_eq A B d x
    calc ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ = ENNReal.ofReal ‖∑ n ∈ Finset.Icc A B, d n x‖ :=
          (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (2 * (Usum A d B x) ^ ((2 - p) / 4) * (wE x).toReal) :=
          ENNReal.ofReal_le_ofReal hab
      _ = 2 * Tot x ^ ((2 - p) / 4) * wE x := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal (runMax_ne_top W A B x), hTotx,
            ENNReal.ofReal_rpow_of_nonneg hU hβ]
          simp only [ENNReal.ofReal_ofNat]
          rfl
  -- Step B
  have hB : ∀ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ^ p ≤
      2 ^ p * (Tot x ^ ((2 - p) / 4 * p) * wE x ^ p) := by
    intro x
    calc _ ≤ (2 * Tot x ^ ((2 - p) / 4) * wE x) ^ p := ENNReal.rpow_le_rpow (hA x) (by linarith)
      _ = 2 ^ p * (Tot x ^ ((2 - p) / 4 * p) * wE x ^ p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, mul_assoc]
  -- Step C: Hölder
  have h2p : (2 - p) ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hQ : (2 / (2 - p)).HolderConjugate (2 / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    field_simp; ring
  have hf : Measurable fun x => Tot x ^ ((2 - p) / 4 * p) := hTotm.pow_const _
  have hg : Measurable fun x => wE x ^ p := (measurable_runMax W A B).pow_const _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hQ hf.aemeasurable hg.aemeasurable
  have hfQ : ∀ x, (Tot x ^ ((2 - p) / 4 * p)) ^ (2 / (2 - p)) = Tot x ^ (p / 2) := by
    intro x; rw [← ENNReal.rpow_mul]; congr 1; field_simp; ring
  have hgP : ∀ x, (wE x ^ p) ^ (2 / p) = wE x ^ (2 : ℝ) := by
    intro x; rw [← ENNReal.rpow_mul]; congr 1; field_simp
  simp only [Pi.mul_apply, hfQ, hgP, one_div_div] at hH
  -- Step D: the maximal theorem and orthogonality
  set Z := ∫⁻ x, Tot x ^ (p / 2) with hZ
  have hWmeas : AEMeasurable (fun t => ‖W t‖ₑ) volume := hWm.eNorm.aemeasurable
  have hD1 : ∫⁻ x, wE x ^ (2 : ℝ) ≤ 2 ^ (2 : ℝ) * (CK * ∫⁻ x, ‖W x‖ₑ ^ (2 : ℝ)) := by
    calc ∫⁻ x, wE x ^ (2 : ℝ) ≤
          ∫⁻ x, 2 ^ (2 : ℝ) * eMaximalFunction 1 (fun t => ‖W t‖ₑ) x ^ (2 : ℝ) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          exact ENNReal.rpow_le_rpow (runMax_le_maximal W A B x) (by norm_num)
      _ = 2 ^ (2 : ℝ) * ∫⁻ x, eMaximalFunction 1 (fun t => ‖W t‖ₑ) x ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
      _ ≤ _ := by gcongr; exact hK _ hWmeas
  have hpyth : ∫⁻ x, ‖W x‖ₑ ^ (2 : ℝ) =
      ∑ n ∈ Finset.Icc A B, ∫⁻ x, ‖eFam p A d n x‖ₑ ^ (2 : ℝ) :=
    hDiff.lintegral_sum_sq _ (subset_refl _)
  have hq0 : 0 < p / 2 := by linarith
  have hq1 : p / 2 < 1 := by linarith
  have hsumE : ∑ n ∈ Finset.Icc A B, ∫⁻ x, ‖eFam p A d n x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (p / 2)⁻¹ * Z := by
    rw [← lintegral_finsetSum _ fun n hn => (hDiff.meas n hn).eNorm.pow_const _]
    calc ∫⁻ x, ∑ n ∈ Finset.Icc A B, ‖eFam p A d n x‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ x, ENNReal.ofReal (p / 2)⁻¹ * Tot x ^ (p / 2) := by
          refine lintegral_mono fun x => ?_
          have hU := Usum_nonneg A d B x
          have hs := sum_u_bound hq0 hq1 A (fun n => ‖d n x‖) ((B - (A - 1)).toNat)
          have hk : A - 1 + ((B - (A - 1)).toNat : ℤ) = B := by omega
          rw [hk] at hs
          have hs' : ∑ n ∈ Finset.Icc A B, ‖eFam p A d n x‖ ^ 2 ≤
              (p / 2)⁻¹ * Usum A d B x ^ (p / 2) := by
            rw [le_inv_mul_iff₀ hq0]
            simp only [norm_eFam_sq]
            exact hs
          calc ∑ n ∈ Finset.Icc A B, ‖eFam p A d n x‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∑ n ∈ Finset.Icc A B, ‖eFam p A d n x‖ ^ 2) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _]
                exact Finset.sum_congr rfl fun n _ => enorm_rpow_two_eq _
            _ ≤ ENNReal.ofReal ((p / 2)⁻¹ * Usum A d B x ^ (p / 2)) :=
                ENNReal.ofReal_le_ofReal hs'
            _ = ENNReal.ofReal (p / 2)⁻¹ * Tot x ^ (p / 2) := by
                rw [ENNReal.ofReal_mul (by positivity), hTotdef]
                simp only
                rw [Tot_eq, ENNReal.ofReal_rpow_of_nonneg hU hq0.le]
      _ = ENNReal.ofReal (p / 2)⁻¹ * Z := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step E: combine
  have hmain : ∫⁻ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ^ p ≤
      2 ^ p * ∫⁻ x, Tot x ^ ((2 - p) / 4 * p) * wE x ^ p := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
    exact lintegral_mono hB
  have hwE2 : (∫⁻ x, wE x ^ (2 : ℝ)) ≤ (2 ^ (2 : ℝ) * CK * ENNReal.ofReal (p / 2)⁻¹) * Z := by
    calc _ ≤ _ := hD1
      _ ≤ 2 ^ (2 : ℝ) * (CK * (ENNReal.ofReal (p / 2)⁻¹ * Z)) := by
          rw [hpyth]; gcongr
      _ = _ := by ring
  calc ∫⁻ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ^ p ≤
        2 ^ p * ∫⁻ x, Tot x ^ ((2 - p) / 4 * p) * wE x ^ p :=
        hmain
    _ ≤ 2 ^ p * (Z ^ ((2 - p) / 2) *
          ((2 ^ (2 : ℝ) * CK * ENNReal.ofReal (p / 2)⁻¹) * Z) ^ (p / 2)) := by
        gcongr
        refine hH.trans ?_
        gcongr
    _ = _ := by
        rw [rpow_combine _ _ (by linarith) hq0.le (by ring), ← mul_assoc]


/-- The `p = 2` case of the lower bound: orthogonality. -/
private theorem lower_two {A B : ℤ} {d : ℤ → ℝ → H} (h : LowHyp A B d)
    (hfin : ∀ n ∈ Finset.Icc A B, ∫⁻ x, ‖d n x‖ₑ ^ (2 : ℝ) ≠ ⊤) :
    ∫⁻ x, ‖∑ n ∈ Finset.Icc A B, d n x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x, ∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ) := by
  have hD : DiffOn (Finset.Icc A B) d := ⟨h.isGen, h.avg_zero, h.meas, hfin⟩
  rw [hD.lintegral_sum_sq _ (subset_refl _), lintegral_finsetSum _ fun n hn =>
    (h.meas n hn).eNorm.pow_const _]

omit [CompleteSpace H] in
/-- The dyadic difference of an `L ^ p` function is in `L ^ p`. -/
private theorem lintegral_dyadicDifference_rpow_ne_top {p : ℝ} (hp : 1 < p) {G : ℝ → H}
    (hG : AEStronglyMeasurable G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) (n : ℤ) :
    ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ p ≠ ⊤ := by
  have hm1 : Measurable fun x => ‖dyadicAverage n G x‖ₑ ^ p :=
    (measurable_enorm_dyadicAverage n G).pow_const _
  have h1 := lintegral_enorm_dyadicAverage_rpow_le hp.le hG n
  have h2 := lintegral_enorm_dyadicAverage_rpow_le hp.le hG (n - 1)
  refine ne_top_of_le_ne_top (b := ∫⁻ x, 2 ^ (p - 1) * (‖dyadicAverage n G x‖ₑ ^ p +
    ‖dyadicAverage (n - 1) G x‖ₑ ^ p)) ?_ (lintegral_mono fun x => ?_)
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
      lintegral_add_left hm1]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hGp h1, ne_top_of_le_ne_top hGp h2⟩)
  · rw [dyadicDifference_eq_sub]
    exact (ENNReal.rpow_le_rpow eNorm_sub_le (by linarith)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le)

end Lower

/-- **Haar lower bound, `1 < p ≤ 2`** (blueprint section 4c): for an arbitrary family of `L ^ p`
functions `G n`, `‖∑_{n ∈ F} D_n G_n‖_p ≤ C ‖(∑_{n ∈ F} ‖D_n G_n‖²)^{1/2}‖_p` with `C` depending on
`p` only. This is the lower half of the Haar Littlewood-Paley inequality (y21), tex:396-400, for
`1 < p ≤ 2`, in the form needed for the vector-valued bound. -/
theorem lintegral_haar_sum_le_square_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℤ → ℝ → H), (∀ n, AEStronglyMeasurable (G n)) →
        (∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ≠ ⊤) →
        ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p ≤
          C * ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n (G n) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨CK, hCK, hK⟩ := lintegral_eMaximalFunction_rpow_le (q := 1) (s := 2) one_pos one_lt_two
  have hp0 : 0 < p / 2 := by linarith
  refine ⟨(2 ^ p * (2 ^ (2 : ℝ) * CK * ENNReal.ofReal (p / 2)⁻¹) ^ (p / 2)) + 1,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (by simp)) (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)) hCK) ENNReal.ofReal_ne_top)),
      ENNReal.one_ne_top⟩, ?_⟩
  intro H _ _ _ F G hGm hGp
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  set A := F.min' hne
  set B := F.max' hne
  have hAB : A ≤ B := F.min'_le_max' hne
  have hF : F ⊆ Finset.Icc A B := fun n hn =>
    Finset.mem_Icc.2 ⟨F.min'_le n hn, F.le_max' n hn⟩
  classical
  set d : ℤ → ℝ → H := fun n x => if n ∈ F then dyadicDifference n (G n) x else 0 with hd
  have hdF : ∀ n ∈ F, d n = dyadicDifference n (G n) := fun n hn => by
    funext x; simp [hd, hn]
  have hdn : ∀ n, n ∉ F → d n = fun _ => 0 := fun n hn => by
    funext x; simp [hd, hn]
  have hsum1 : ∀ x, ∑ n ∈ F, dyadicDifference n (G n) x = ∑ n ∈ Finset.Icc A B, d n x := by
    intro x
    rw [← Finset.sum_subset hF (fun n _ hn => by simp [hd, hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hd, hn]
  have hsum2 : ∀ x, ∑ n ∈ F, ‖dyadicDifference n (G n) x‖ₑ ^ (2 : ℝ) =
      ∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [← Finset.sum_subset hF (fun n _ hn => by simp [hd, hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hd, hn]
  have hLI : ∀ n, LocallyIntegrable (G n) := fun n =>
    locallyIntegrable_of_lintegral_rpow hp.le (hGm n) (hGp n)
  have hLow : LowHyp A B d := by
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn x => ?_, fun n hn => ?_⟩
    · by_cases hnF : n ∈ F
      · rw [hdF n hnF]
        intro x y hy
        rw [dyadicDifference_eq_sub, dyadicDifference_eq_sub,
          isGen_dyadicAverage n _ x y hy,
          ((isGen_dyadicAverage (n - 1) (G n)).mono (by omega)) x y hy]
      · rw [hdn n hnF]; intro x y _; rfl
    · by_cases hnF : n ∈ F
      · rw [hdF n hnF]
        intro x y hy
        have := enorm_dyadicDifference_eq_of_mem (hLI n) hy
        have h2 := congrArg ENNReal.toReal this
        simpa only [toReal_eNorm] using h2
      · rw [hdn n hnF]; intro x y _; simp
    · by_cases hnF : n ∈ F
      · rw [hdF n hnF]
        have hg : IsGen n (dyadicDifference n (G n)) := fun x y hy => by
          rw [dyadicDifference_eq_sub, dyadicDifference_eq_sub,
            isGen_dyadicAverage n _ x y hy,
            ((isGen_dyadicAverage (n - 1) (G n)).mono (by omega)) x y hy]
        have h1 : dyadicDifference n (dyadicDifference n (G n)) x =
            dyadicDifference n (G n) x := by
          simpa using dyadicDifference_dyadicDifference (hLI n) n n x
        rw [dyadicDifference_eq_sub, dyadicAverage_of_isGen hg x] at h1
        have : dyadicAverage (n - 1) (dyadicDifference n (G n)) x = 0 := by
          simpa using h1
        exact this
      · rw [hdn n hnF]; exact dyadicAverage_zero _ x
    · by_cases hnF : n ∈ F
      · rw [hdF n hnF]
        exact (stronglyMeasurable_dyadicAverage n (G n)).sub
          (stronglyMeasurable_dyadicAverage (n - 1) (G n))
      · rw [hdn n hnF]; exact stronglyMeasurable_const
  have hfin : ∀ n ∈ Finset.Icc A B, ∫⁻ x, ‖d n x‖ₑ ^ p ≠ ⊤ := fun n _ => by
    by_cases hnF : n ∈ F
    · rw [hdF n hnF]; exact lintegral_dyadicDifference_rpow_ne_top hp (hGm n) (hGp n) n
    · rw [hdn n hnF]; simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  simp only [hsum1, hsum2]
  rcases hp2.lt_or_eq with hlt | heq
  · refine (lower_core hp hlt hK hAB hLow hfin).trans ?_
    gcongr
    exact le_self_add
  · subst heq
    have h2 := lower_two hLow hfin
    calc _ = ∫⁻ x, ∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ) := h2
      _ = ∫⁻ x, (∑ n ∈ Finset.Icc A B, ‖d n x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 2) := by
          simp
      _ ≤ _ := le_mul_of_one_le_left' le_add_self

end FourierHaarMultipliers
