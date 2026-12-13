-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TensorHaarDifference
public import FourierHaarMultipliers.HaarLittlewoodPaley
import FourierHaarMultipliers.DyadicAverage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The Littlewood-Paley inequalities for the product Haar differences `ΔH_𝐧`

Source: tex:396-400 (the `d`-dimensional analogue of display (y21) "follows from (y21) by
iteration") and tex:477-479, the definition of `ΔH_𝐧` on `ℝ^d`.

`lintegral_tensorHaar_square_le` bounds `‖(∑_{𝐧∈E} |ΔH_𝐧 f|²)^{1/2}‖_p` by `C_p^d ‖f‖_p`, and
`lintegral_tensorHaar_sum_le` bounds `‖∑_{𝐧∈E} ΔH_𝐧 g_𝐧‖_p` by `C_p^d ‖(∑_{𝐧∈E} |g_𝐧|²)^{1/2}‖_p`,
for `1 < p < ∞` and every finite set `E ⊂ ℤ^d`.

The proof treats one coordinate at a time. The one-dimensional inequalities of
`HaarLittlewoodPaley` for functions with values in `ℓ²(ι)` are integrated over the lines in the
direction of the coordinate `j` (`lintegral_le_of_lmarginal_le`). The index set `ι` grows from one
coordinate to the next, so both inductions (over the coordinates `l`, coordinate `0` outermost)
are stated for a finite box of multi-indices supported on `l` and for a family of functions
indexed by an arbitrary finite type. Bochner integrals of non-integrable functions are `0`, so on
each line the vector of line functions must be locally integrable: on a line where the right-hand
side is infinite the inequality is trivial (the constant is `≥ 1`), and for the lower bound the
line functions are in `L^p` for almost every line, by the upper bound already proved.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Function
open scoped ENNReal

section Helpers

variable {d : ℕ}

private noncomputable def lineHaar (j : Fin d) (m : ℤ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  haarDifference m (fun s => u (Function.update x j s)) (x j)

private noncomputable def partialHaar (l : List (Fin d)) (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  l.foldr (fun j g x => haarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f

private lemma partialHaar_eq_foldr (l : List (Fin d)) (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) :
    partialHaar l n f =
      l.foldr (fun j g x => haarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f :=
  rfl

private lemma partialHaar_nil (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) : partialHaar [] n f = f := rfl

private lemma partialHaar_cons (j : Fin d) (l : List (Fin d)) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) :
    partialHaar (j :: l) n f = lineHaar j (n j) (partialHaar l n f) := rfl

private lemma tensorHaarDifference_eq (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) :
    tensorHaarDifference n f = partialHaar (List.finRange d) n f := by
  unfold tensorHaarDifference
  exact (partialHaar_eq_foldr (List.finRange d) n f).symm

private lemma partialHaar_congr {l : List (Fin d)} {n n' : Fin d → ℤ} (h : ∀ i ∈ l, n i = n' i)
    (f : (Fin d → ℝ) → ℂ) : partialHaar l n f = partialHaar l n' f := by
  induction l with
  | nil => rw [partialHaar_nil, partialHaar_nil]
  | cons j l ih =>
    rw [partialHaar_cons, partialHaar_cons, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    have := h j List.mem_cons_self
    rw [this]

private lemma measurableSet_cell (j : Fin d) (n : ℤ) :
    MeasurableSet {p : (Fin d → ℝ) × ℝ | p.2 ∈ dyadicInterval n (p.1 j)} := by
  simp_rw [mem_dyadicInterval_iff_floor_eq]
  exact measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    (Int.measurable_floor.comp
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)))

private lemma stronglyMeasurable_update_comp {u : (Fin d → ℝ) → ℂ} (hu : StronglyMeasurable u)
    (j : Fin d) :
    StronglyMeasurable fun p : (Fin d → ℝ) × ℝ => u (Function.update p.1 j p.2) :=
  hu.comp_measurable (by
    exact measurable_pi_iff.mpr fun i => by
      by_cases h : i = j
      · subst h; simpa only [update_self] using measurable_snd
      · rw [show (fun p : (Fin d → ℝ) × ℝ => Function.update p.1 j p.2 i) = fun p => p.1 i from
          funext fun p => Function.update_of_ne h _ _]
        exact (measurable_pi_apply i).comp measurable_fst)

private lemma stronglyMeasurable_lineAvg {u : (Fin d → ℝ) → ℂ} (hu : StronglyMeasurable u)
    (j : Fin d) (n : ℤ) :
    StronglyMeasurable fun x : Fin d → ℝ =>
      haarAverage n (fun s => u (Function.update x j s)) (x j) := by
  unfold haarAverage
  have h : ∀ x : Fin d → ℝ, (∫ t in dyadicInterval n (x j), u (Function.update x j t)) =
      ∫ t, {p : (Fin d → ℝ) × ℝ | p.2 ∈ dyadicInterval n (p.1 j)}.indicator
        (fun p => u (Function.update p.1 j p.2)) (x, t) := by
    intro x
    rw [← integral_indicator (measurableSet_dyadicInterval n (x j))]
    rfl
  simp_rw [h]
  exact (StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))
    (f := fun (x : Fin d → ℝ) (t : ℝ) =>
    {p : (Fin d → ℝ) × ℝ | p.2 ∈ dyadicInterval n (p.1 j)}.indicator
        (fun p => u (Function.update p.1 j p.2)) (x, t))
    ((stronglyMeasurable_update_comp hu j).indicator (measurableSet_cell j n))).const_smul
    ((2 : ℝ) ^ n)

private lemma stronglyMeasurable_lineHaar {u : (Fin d → ℝ) → ℂ} (hu : StronglyMeasurable u)
    (j : Fin d) (m : ℤ) : StronglyMeasurable (lineHaar j m u) :=
  (stronglyMeasurable_lineAvg hu j m).sub (stronglyMeasurable_lineAvg hu j (m - 1))

private lemma stronglyMeasurable_partialHaar (l : List (Fin d)) (n : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℂ}
    (hf : StronglyMeasurable f) : StronglyMeasurable (partialHaar l n f) := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact stronglyMeasurable_lineHaar ih j _


private lemma enorm_sq_euclid {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ₑ ^ (2 : ℝ) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
  calc ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ENNReal.ofReal (∑ i, ‖v i‖ ^ 2) := by rw [EuclideanSpace.norm_sq_eq]
    _ = ∑ i, ENNReal.ofReal (‖v i‖ ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)
    _ = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma enorm_rpow_euclid {ι : Type} [Fintype ι] {p : ℝ} (v : EuclideanSpace ℂ ι) :
    ‖v‖ₑ ^ p = (∑ i, ‖v i‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  rw [← enorm_sq_euclid, ← ENNReal.rpow_mul]
  congr 1
  ring

/-- The vector `(u_i(x ← s))_i` on the line through `x` in direction `j`. -/
private noncomputable def lineVec {ι : Type} [Fintype ι] (u : ι → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ)
    (j : Fin d) (s : ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => u i (Function.update x j s)

private lemma lineVec_apply {ι : Type} [Fintype ι] (u : ι → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ)
    (j : Fin d) (s : ℝ) (i : ι) : lineVec u x j s i = u i (Function.update x j s) := rfl

private lemma stronglyMeasurable_lineVec {ι : Type} [Fintype ι] {u : ι → (Fin d → ℝ) → ℂ}
    (hu : ∀ i, StronglyMeasurable (u i)) (x : Fin d → ℝ) (j : Fin d) :
    StronglyMeasurable (lineVec u x j) := by
  have h1 : Measurable fun s : ℝ => fun i => u i (Function.update x j s) :=
    measurable_pi_iff.mpr fun i =>
      (hu i).measurable.comp (continuous_const.update j continuous_id).measurable
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_stronglyMeasurable h1.stronglyMeasurable

private lemma lineHaar_update (u : (Fin d → ℝ) → ℂ) (j : Fin d) (m : ℤ) (x : Fin d → ℝ) (s : ℝ) :
    lineHaar j m u (Function.update x j s) =
      haarDifference m (fun t => u (Function.update x j t)) s := by
  unfold lineHaar
  simp only [Function.update_idem, Function.update_self]

private lemma integrableOn_dyadicInterval' {H : Type*} [NormedAddCommGroup H] {G : ℝ → H}
    (hG : LocallyIntegrable G) (m : ℤ) (x : ℝ) : IntegrableOn G (dyadicInterval m x) := by
  have h := hG.integrableOn_isCompact
    (isCompact_Icc (a := dyadicLeft m x) (b := dyadicLeft m x + (2 : ℝ) ^ (-m)))
  exact h.mono_set (by rw [dyadicInterval_eq]; exact Set.Ico_subset_Icc_self)

private lemma dyadicAverage_apply {ι : Type} [Fintype ι] {G : ℝ → EuclideanSpace ℂ ι} (n : ℤ)
    (x : ℝ)
    (hG : IntegrableOn G (dyadicInterval n x)) (i : ι) :
    dyadicAverage n G x i = haarAverage n (fun t => G t i) x := by
  unfold dyadicAverage haarAverage
  have := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm
    (μ := volume.restrict (dyadicInterval n x)) hG
  simp only [PiLp.smul_apply]
  congr 1
  exact this.symm

private lemma dyadicDifference_apply {ι : Type} [Fintype ι] {G : ℝ → EuclideanSpace ℂ ι} (n : ℤ)
    (x : ℝ)
    (hG : ∀ m y, IntegrableOn G (dyadicInterval m y)) (i : ι) :
    dyadicDifference n G x i = haarDifference n (fun t => G t i) x := by
  unfold dyadicDifference haarDifference
  simp only [PiLp.sub_apply]
  rw [dyadicAverage_apply n x (hG _ _), dyadicAverage_apply (n - 1) x (hG _ _)]

/-- The one-dimensional square function bound, for Euclidean-space valued functions. -/
private def SqB (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : Finset ℤ) (G : ℝ → EuclideanSpace ℂ ι), AEStronglyMeasurable G →
    ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤ C * ∫⁻ x, ‖G x‖ₑ ^ p

/-- The one-dimensional lower Littlewood-Paley bound, for Euclidean-space valued functions. -/
private def SumB (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : Finset ℤ) (G : ℤ → ℝ → EuclideanSpace ℂ ι),
    (∀ n, AEStronglyMeasurable (G n)) →
    ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p ≤
      C * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2)

private lemma exists_constants {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ 1 ≤ C ∧ SqB p C ∧ SumB p C := by
  obtain ⟨C₁, h₁, hC₁⟩ := lintegral_haar_square_le hp
  obtain ⟨C₂, h₂, hC₂⟩ := lintegral_haar_sum_le hp
  refine ⟨C₁ + C₂ + 1, by simp only [ne_eq, ENNReal.add_eq_top, h₁, h₂, or_self, ENNReal.one_ne_top,
    not_false_eq_true], le_add_self, fun ι _ F G hG => ?_, fun ι _ F G hG => ?_⟩
  · exact (hC₁ (EuclideanSpace ℂ ι) F G hG).trans
      (mul_le_mul_left ((le_self_add).trans le_self_add) _)
  · exact (hC₂ (EuclideanSpace ℂ ι) F G hG).trans
      (mul_le_mul_left ((le_add_self).trans le_self_add) _)

private lemma step_up {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤) (hC : SqB p C)
    {ι : Type} [Fintype ι] (j : Fin d) (F : Finset ℤ) {u : ι → (Fin d → ℝ) → ℂ}
    (hu : ∀ i, StronglyMeasurable (u i)) :
    ∫⁻ x, (∑ m ∈ F, ∑ i, ‖lineHaar j m (u i) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      C * ∫⁻ x, (∑ i, ‖u i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hmf : Measurable fun x : Fin d → ℝ =>
      (∑ m ∈ F, ∑ i, ‖lineHaar j m (u i) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
    (Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun i _ =>
      (stronglyMeasurable_lineHaar (hu i) j m).measurable.eNorm.pow_const _).pow_const _
  have hmg : Measurable fun x : Fin d → ℝ => C * (∑ i, ‖u i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
    ((Finset.measurable_sum _ fun i _ =>
      (hu i).measurable.eNorm.pow_const _).pow_const _).const_mul _
  rw [← lintegral_const_mul' _ _ hCt]
  refine lintegral_le_of_lmarginal_le (μ := fun _ : Fin d => (volume : Measure ℝ)) {j} hmf hmg ?_
  intro x
  rw [lmarginal_singleton, lmarginal_singleton]
  change ∫⁻ s, (∑ m ∈ F, ∑ i, ‖lineHaar j m (u i) (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
    ∫⁻ s, C * (∑ i, ‖u i (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2)
  have hG : ∀ s, ‖lineVec u x j s‖ₑ ^ p =
      (∑ i, ‖u i (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
    fun s => enorm_rpow_euclid (lineVec u x j s)
  simp_rw [← hG]
  rw [lintegral_const_mul' _ _ hCt]
  by_cases htop : ∫⁻ s, ‖lineVec u x j s‖ₑ ^ p = ⊤
  · rw [htop, ENNReal.mul_top hC0]; exact le_top
  have hmeas : AEStronglyMeasurable (lineVec u x j) :=
    (stronglyMeasurable_lineVec hu x j).aestronglyMeasurable
  have hloc := locallyIntegrable_of_lintegral_rpow hp.le hmeas htop
  have key : ∀ s, (∑ m ∈ F, ∑ i, ‖lineHaar j m (u i) (Function.update x j s)‖ₑ ^ (2 : ℝ)) =
      ∑ m ∈ F, ‖dyadicDifference m (lineVec u x j) s‖ₑ ^ (2 : ℝ) := by
    intro s
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [enorm_sq_euclid]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dyadicDifference_apply m s (integrableOn_dyadicInterval' hloc), lineHaar_update]
    rfl
  simp_rw [key]
  exact hC ι F (lineVec u x j) hmeas


/-- The box `[-N, N]^l` of multi-indices supported on the coordinates in `l`. -/
private def boxSet (l : List (Fin d)) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => if i ∈ l then Finset.Icc (-(N : ℤ)) N else {0}

private lemma mem_boxSet {l : List (Fin d)} {N : ℕ} {n : Fin d → ℤ} :
    n ∈ boxSet l N ↔ ∀ i, (i ∈ l → n i ∈ Finset.Icc (-(N : ℤ)) N) ∧ (i ∉ l → n i = 0) := by
  unfold boxSet
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ l
  · simp only [h, ↓reduceIte, Finset.mem_Icc, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
  · simp only [h, ↓reduceIte, Finset.mem_singleton, Finset.mem_Icc, IsEmpty.forall_iff,
      not_false_eq_true, forall_const, true_and]

private lemma boxSet_nil (N : ℕ) : boxSet ([] : List (Fin d)) N = {0} := by
  ext n
  rw [mem_boxSet, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact (h i).2 List.not_mem_nil
  · intro h i
    subst h
    simp only [List.not_mem_nil, Pi.zero_apply, Finset.mem_Icc, Left.neg_nonpos_iff,
      Nat.cast_nonneg, and_self, implies_true, not_false_eq_true]

private lemma sum_boxSet_cons {l : List (Fin d)} {j : Fin d} (hj : j ∉ l) (N : ℕ)
    {M : Type*} [AddCommMonoid M] (φ : (Fin d → ℤ) → M) :
    ∑ n ∈ boxSet (j :: l) N, φ n =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ∑ r ∈ boxSet l N, φ (Function.update r j m) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun n => (n j, Function.update n j 0))
    (fun q => Function.update q.2 j q.1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_boxSet] at hn
    rw [Finset.mem_product, mem_boxSet]
    refine ⟨((hn j).1 List.mem_cons_self), fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [hj, update_self, Finset.mem_Icc, Left.neg_nonpos_iff, Nat.cast_nonneg, and_self,
        implies_true, not_false_eq_true]
    · have := hn i
      simp only [List.mem_cons, hij, false_or] at this
      simp only [Function.update_of_ne hij]
      exact this
  · intro q hq
    rw [Finset.mem_product, mem_boxSet] at hq
    rw [mem_boxSet]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa only [List.mem_cons, true_or, update_self, Finset.mem_Icc, forall_const,
        not_true_eq_false, IsEmpty.forall_iff, and_true] using hq.1
    · have := hq.2 i
      simp only [List.mem_cons, hij, false_or, Function.update_of_ne hij]
      exact this
  · intro n _
    simp only [update_idem, update_eq_self]
  · intro q hq
    rw [Finset.mem_product, mem_boxSet] at hq
    have h0 : q.2 j = 0 := (hq.2 j).2 hj
    refine Prod.ext ?_ ?_
    · simp only [update_self]
    · simp only [Function.update_idem]
      funext i
      by_cases hij : i = j
      · subst hij; simp only [update_self, h0]
      · simp only [Function.update_of_ne hij]
  · intro n hn
    simp only [update_idem, update_eq_self]

private lemma partialHaar_cons_update {l : List (Fin d)} {j : Fin d} (hj : j ∉ l)
    (r : Fin d → ℤ) (m : ℤ)
    (f : (Fin d → ℝ) → ℂ) :
    partialHaar (j :: l) (Function.update r j m) f = lineHaar j m (partialHaar l r f) := by
  rw [partialHaar_cons, Function.update_self]
  congr 1
  exact partialHaar_congr (fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) _ _) f


private lemma upper_box {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤) (hC : SqB p C)
    (N : ℕ) : ∀ (l : List (Fin d)), l.Nodup → ∀ {f : (Fin d → ℝ) → ℂ}, StronglyMeasurable f →
      ∫⁻ x, (∑ n ∈ boxSet l N, ‖partialHaar l n f x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        C ^ l.length * ∫⁻ x, ‖f x‖ₑ ^ p := by
  intro l
  induction l with
  | nil =>
    intro _ f _
    rw [boxSet_nil]
    simp only [Finset.sum_singleton, partialHaar_nil, List.length_nil, pow_zero, one_mul]
    refine le_of_eq (lintegral_congr fun x => ?_)
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  | cons j l ih =>
    intro hnd f hf
    have hj : j ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    have h1 : ∀ x, (∑ n ∈ boxSet (j :: l) N, ‖partialHaar (j :: l) n f x‖ₑ ^ (2 : ℝ)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ∑ r : ↥(boxSet l N),
          ‖lineHaar j m (partialHaar l (r : Fin d → ℤ) f) x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [sum_boxSet_cons hj]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_coe_sort (boxSet l N)
        (fun r => ‖lineHaar j m (partialHaar l r f) x‖ₑ ^ (2 : ℝ))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [partialHaar_cons_update hj]
    simp_rw [h1]
    refine (step_up hp hC0 hCt hC j _
      (u := fun r : ↥(boxSet l N) => partialHaar l (r : Fin d → ℤ) f)
      (fun r => stronglyMeasurable_partialHaar l r hf)).trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (ih hl hf)
    rw [Finset.sum_coe_sort (boxSet l N) (fun r => ‖partialHaar l r f x‖ₑ ^ (2 : ℝ))]


private lemma measurable_line_lintegral {h : (Fin d → ℝ) → ℝ≥0∞} (hh : Measurable h) (j : Fin d) :
    Measurable fun x : Fin d → ℝ => ∫⁻ s, h (Function.update x j s) := by
  have := Measurable.lmarginal (μ := fun _ : Fin d => (volume : Measure ℝ))
    (s := ({j} : Finset (Fin d))) hh
  rwa [lmarginal_singleton] at this

private lemma ae_lintegral_line_ne_top {h : (Fin d → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (hfin : ∫⁻ x, h x ≠ ⊤) (j : Fin d) : ∀ᵐ x : Fin d → ℝ, ∫⁻ s, h (Function.update x j s) ≠ ⊤ := by
  set a : (Fin d → ℝ) → ℝ≥0∞ := fun x => ∫⁻ s, h (Function.update x j s) with ha
  have ham : Measurable a := measurable_line_lintegral hh j
  have hinv : ∀ x s, a (Function.update x j s) = a x := by
    intro x s
    simp only [ha, Function.update_idem]
  set A : Set (Fin d → ℝ) := {x | a x = ⊤} with hA
  have hAm : MeasurableSet A := ham (measurableSet_singleton ⊤)
  have hf : Measurable (A.indicator fun _ => (⊤ : ℝ≥0∞)) := measurable_const.indicator hAm
  have key : ∫⁻ x, A.indicator (fun _ => (⊤ : ℝ≥0∞)) x ≤ ∫⁻ x, h x := by
    have := lintegral_le_of_lmarginal_le (μ := fun _ : Fin d => (volume : Measure ℝ)) {j} hf hh ?_
    · exact this
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    change ∫⁻ s, A.indicator (fun _ => (⊤ : ℝ≥0∞)) (Function.update x j s) ≤ a x
    by_cases hx : a x = ⊤
    · rw [hx]; exact le_top
    · have : ∀ s, A.indicator (fun _ => (⊤ : ℝ≥0∞)) (Function.update x j s) = 0 := by
        intro s
        apply Set.indicator_of_notMem
        simp only [hA, Set.mem_ofPred_eq, hinv]
        exact hx
      simp only [this, lintegral_const, measure_univ_of_isAddLeftInvariant, zero_mul, zero_le]
  rw [lintegral_indicator_const hAm] at key
  have hlt : ⊤ * volume A ≠ ⊤ := ne_top_of_le_ne_top hfin key
  have h0 : volume A = 0 := by
    by_contra hne
    exact hlt (ENNReal.top_mul hne)
  have : ∀ᵐ x, x ∉ A := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [this] with x hx
  exact hx


private lemma haarDifference_finset_sum {κ : Type*} (B : Finset κ) (F : κ → ℝ → ℂ) (m : ℤ) (s : ℝ)
    (hF : ∀ r ∈ B, ∀ n y, IntegrableOn (F r) (dyadicInterval n y)) :
    haarDifference m (fun t => ∑ r ∈ B, F r t) s = ∑ r ∈ B, haarDifference m (F r) s := by
  have hav : ∀ n, haarAverage n (fun t => ∑ r ∈ B, F r t) s = ∑ r ∈ B, haarAverage n (F r) s := by
    intro n
    unfold haarAverage
    rw [integral_finsetSum B fun r hr => hF r hr n s, Finset.smul_sum]
  unfold haarDifference
  rw [hav, hav, ← Finset.sum_sub_distrib]

private lemma step_low {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : SumB p C)
    {ι : Type} [Fintype ι] (j : Fin d) (M : Finset ℤ) (B : Finset (Fin d → ℤ))
    {v : ι → ℤ → (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (hv : ∀ i m r, StronglyMeasurable (v i m r))
    (hfin : ∀ i, ∀ m ∈ M, ∀ r ∈ B, ∫⁻ x, ‖v i m r x‖ₑ ^ p ≠ ⊤) :
    ∫⁻ x, (∑ i, ‖∑ m ∈ M, ∑ r ∈ B, lineHaar j m (v i m r) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      C * ∫⁻ x, (∑ i, ∑ m ∈ M, ‖∑ r ∈ B, v i m r x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hmf : Measurable fun x : Fin d → ℝ =>
      (∑ i, ‖∑ m ∈ M, ∑ r ∈ B, lineHaar j m (v i m r) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
    (Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun m _ =>
      Finset.measurable_sum _ fun r _ =>
        (stronglyMeasurable_lineHaar (hv i m r) j m).measurable).eNorm.pow_const _).pow_const _
  have hmg : Measurable fun x : Fin d → ℝ =>
      (∑ i, ∑ m ∈ M, ‖∑ r ∈ B, v i m r x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun m _ =>
      (Finset.measurable_sum _ fun r _ => (hv i m r).measurable).eNorm.pow_const _).pow_const _
  let good : (Fin d → ℝ) → Prop := fun x =>
    ∀ i, ∀ m ∈ M, ∀ r ∈ B, ∫⁻ s, ‖v i m r (Function.update x j s)‖ₑ ^ p ≠ ⊤
  have hgood_ae : ∀ᵐ x, good x :=
    ae_all_iff.2 fun i => (Finset.eventually_all M).2 fun m hm =>
      (Finset.eventually_all B).2 fun r hr =>
        ae_lintegral_line_ne_top ((hv i m r).measurable.eNorm.pow_const _) (hfin i m hm r hr) j
  have hgood_meas : MeasurableSet {x | good x} := by
    have : {x | good x} = ⋂ i, ⋂ m ∈ M, ⋂ r ∈ B,
        {x : Fin d → ℝ | ∫⁻ s, ‖v i m r (Function.update x j s)‖ₑ ^ p ≠ ⊤} := by
      ext x; simp only [ne_eq, Set.mem_ofPred_eq, Set.mem_iInter, good]
    rw [this]
    exact MeasurableSet.iInter fun i => Finset.measurableSet_biInter M fun m _ =>
      Finset.measurableSet_biInter B fun r _ =>
        (measurable_line_lintegral ((hv i m r).measurable.eNorm.pow_const p) j)
          (measurableSet_singleton (⊤ : ℝ≥0∞)).compl
  have hgood_upd : ∀ x s, good (Function.update x j s) ↔ good x := by
    intro x s
    simp only [good, Function.update_idem]
  set f : (Fin d → ℝ) → ℝ≥0∞ := fun x =>
    (∑ i, ‖∑ m ∈ M, ∑ r ∈ B, lineHaar j m (v i m r) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) with hf
  have hind : ∫⁻ x, f x = ∫⁻ x, {x | good x}.indicator f x := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgood_ae] with x hx
    exact (Set.indicator_of_mem (show x ∈ {x | good x} from hx) f).symm
  rw [hind, ← lintegral_const_mul' _ _ hCt]
  refine lintegral_le_of_lmarginal_le (μ := fun _ : Fin d => (volume : Measure ℝ)) {j}
    (hmf.indicator hgood_meas) (hmg.const_mul C) ?_
  intro x
  rw [lmarginal_singleton, lmarginal_singleton]
  change ∫⁻ s, {x | good x}.indicator f (Function.update x j s) ≤
    ∫⁻ s, C * (∑ i, ∑ m ∈ M, ‖∑ r ∈ B, v i m r (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2)
  by_cases hx : good x
  swap
  · have : ∀ s, {x | good x}.indicator f (Function.update x j s) = 0 := fun s =>
      Set.indicator_of_notMem (fun h => hx ((hgood_upd x s).1 h)) _
    simp only [this, lintegral_const, measure_univ_of_isAddLeftInvariant, zero_mul,
      ENNReal.rpow_ofNat, zero_le]
  have : ∀ s, {x | good x}.indicator f (Function.update x j s) = f (Function.update x j s) :=
    fun s => Set.indicator_of_mem ((hgood_upd x s).2 hx) _
  simp_rw [this]
  rw [lintegral_const_mul' _ _ hCt]
  -- the line argument
  have hLI : ∀ i, ∀ m ∈ M, ∀ r ∈ B,
      LocallyIntegrable (fun t => v i m r (Function.update x j t)) := by
    intro i m hm r hr
    refine locallyIntegrable_of_lintegral_rpow hp.le ?_ (hx i m hm r hr)
    exact ((hv i m r).comp_measurable
      (continuous_const.update j continuous_id).measurable).aestronglyMeasurable
  let U : ι → ℤ → (Fin d → ℝ) → ℂ := fun i m y => ∑ r ∈ B, v i m r y
  have hU : ∀ m i, StronglyMeasurable (U i m) := fun m i =>
    Finset.stronglyMeasurable_fun_sum _ fun r _ => hv i m r
  let G : ℤ → ℝ → EuclideanSpace ℂ ι := fun m => lineVec (fun i => U i m) x j
  have hGm : ∀ m, AEStronglyMeasurable (G m) := fun m =>
    (stronglyMeasurable_lineVec (hU m) x j).aestronglyMeasurable
  have hGint : ∀ m ∈ M, ∀ n y, IntegrableOn (G m) (dyadicInterval n y) := by
    intro m hm n y
    refine integrable_piLp_iff.2 fun i => ?_
    exact integrable_finsetSum _ fun r hr => integrableOn_dyadicInterval' (hLI i m hm r hr) n y
  have hcomp : ∀ s i, (∑ m ∈ M, dyadicDifference m (G m) s) i =
      ∑ m ∈ M, ∑ r ∈ B, lineHaar j m (v i m r) (Function.update x j s) := by
    intro s i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [dyadicDifference_apply m s (hGint m hm)]
    have := haarDifference_finset_sum B (fun r t => v i m r (Function.update x j t)) m s
      (fun r hr n y => integrableOn_dyadicInterval' (hLI i m hm r hr) n y)
    simp_rw [lineHaar_update]
    exact this
  have hlhs : ∀ s, (∑ i, ‖∑ m ∈ M, ∑ r ∈ B, lineHaar j m (v i m r) (Function.update x j s)‖ₑ ^
      (2 : ℝ)) ^ (p / 2) = ‖∑ m ∈ M, dyadicDifference m (G m) s‖ₑ ^ p := by
    intro s
    rw [enorm_rpow_euclid]
    simp_rw [hcomp]
  have hrhs : ∀ s, (∑ i, ∑ m ∈ M, ‖∑ r ∈ B, v i m r (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2) =
      (∑ m ∈ M, ‖G m s‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    intro s
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [enorm_sq_euclid]
    rfl
  have e1 : ∫⁻ s, f (Function.update x j s) = ∫⁻ s, ‖∑ m ∈ M, dyadicDifference m (G m) s‖ₑ ^ p :=
    lintegral_congr fun s => hlhs s
  have e2 : ∫⁻ s, (∑ i, ∑ m ∈ M, ‖∑ r ∈ B, v i m r (Function.update x j s)‖ₑ ^ (2 : ℝ)) ^ (p / 2) =
      ∫⁻ s, (∑ m ∈ M, ‖G m s‖ₑ ^ (2 : ℝ)) ^ (p / 2) := lintegral_congr fun s => hrhs s
  rw [e1, e2]
  exact hC ι M G hGm


private lemma mem_boxSet_cons_update {l : List (Fin d)} {j : Fin d} (hj : j ∉ l) {N : ℕ}
    {r : Fin d → ℤ} (hr : r ∈ boxSet l N) {m : ℤ} (hm : m ∈ Finset.Icc (-(N : ℤ)) N) :
    Function.update r j m ∈ boxSet (j :: l) N := by
  rw [mem_boxSet] at hr ⊢
  intro i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    exact ⟨fun _ => hm, fun h => absurd List.mem_cons_self h⟩
  · have := hr i
    simp only [List.mem_cons, hij, false_or, Function.update_of_ne hij]
    exact this

private lemma rpow_le_of_sq_le {p : ℝ} (hp : 0 < p) {a S : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ S) :
    a ^ p ≤ S ^ (p / 2) := by
  calc a ^ p = (a ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ S ^ (p / 2) := ENNReal.rpow_le_rpow h (by positivity)

private lemma lower_box {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC1 : 1 ≤ C) (hCt : C ≠ ⊤) (hSq : SqB p C)
    (hSum : SumB p C) (N : ℕ) : ∀ (l : List (Fin d)), l.Nodup →
    ∀ (ι : Type) [Fintype ι] (g : ι → (Fin d → ℤ) → (Fin d → ℝ) → ℂ),
      (∀ i n, StronglyMeasurable (g i n)) →
      ∫⁻ x, (∑ i, ‖∑ n ∈ boxSet l N, partialHaar l n (g i n) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        C ^ l.length * ∫⁻ x, (∑ i, ∑ n ∈ boxSet l N, ‖g i n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC1).ne'
  intro l
  induction l with
  | nil =>
    intro _ ι _ g _
    simp only [boxSet_nil, Finset.sum_singleton, partialHaar_nil, List.length_nil, pow_zero,
      one_mul]
    exact le_rfl
  | cons j l ih =>
    intro hnd ι _ g hg
    have hj : j ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    by_cases htop : ∫⁻ x, (∑ i, ∑ n ∈ boxSet (j :: l) N, ‖g i n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) = ⊤
    · rw [htop, ENNReal.mul_top (pow_ne_zero _ hC0)]
      exact le_top
    set M : Finset ℤ := Finset.Icc (-(N : ℤ)) N with hM
    let v : ι → ℤ → (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun i m r =>
      partialHaar l r (g i (Function.update r j m))
    have hv : ∀ i m r, StronglyMeasurable (v i m r) := fun i m r =>
      stronglyMeasurable_partialHaar l r (hg i _)
    have hfin : ∀ i, ∀ m ∈ M, ∀ r ∈ boxSet l N, ∫⁻ x, ‖v i m r x‖ₑ ^ p ≠ ⊤ := by
      intro i m hm r hr
      have hmem := mem_boxSet_cons_update hj hr hm
      have h1 : ∫⁻ x, ‖v i m r x‖ₑ ^ p ≤ ∫⁻ x, (∑ r' ∈ boxSet l N,
          ‖partialHaar l r' (g i (Function.update r j m)) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
        lintegral_mono fun x => rpow_le_of_sq_le (by linarith)
          (Finset.single_le_sum (f := fun r' =>
            ‖partialHaar l r' (g i (Function.update r j m)) x‖ₑ ^ (2 : ℝ)) (fun _ _ => zero_le) hr)
      have h2 := upper_box hp hC0 hCt hSq N l hl (hg i (Function.update r j m))
      have h3 : ∫⁻ x, ‖g i (Function.update r j m) x‖ₑ ^ p ≠ ⊤ := by
        refine ne_top_of_le_ne_top htop (lintegral_mono fun x => rpow_le_of_sq_le (by linarith) ?_)
        exact (Finset.single_le_sum (f := fun n => ‖g i n x‖ₑ ^ (2 : ℝ))
          (fun _ _ => zero_le) hmem).trans
          (Finset.single_le_sum (f := fun i' => ∑ n ∈ boxSet (j :: l) N, ‖g i' n x‖ₑ ^ (2 : ℝ))
            (fun _ _ => zero_le) (Finset.mem_univ i))
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hCt) h3) (h1.trans h2)
    have hstep := step_low hp hCt hSum j M (boxSet l N) hv hfin
    let g' : ι × ↥M → (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun q r => g q.1 (Function.update r j q.2)
    have hg' : ∀ q n, StronglyMeasurable (g' q n) := fun q n => hg _ _
    have hih := ih hl (ι × ↥M) g' hg'
    have eL : ∀ x, (∑ i, ‖∑ n ∈ boxSet (j :: l) N, partialHaar (j :: l) n (g i n) x‖ₑ ^ (2 : ℝ)) =
        ∑ i, ‖∑ m ∈ M, ∑ r ∈ boxSet l N, lineHaar j m (v i m r) x‖ₑ ^ (2 : ℝ) := by
      intro x
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_boxSet_cons hj]
      refine congrArg (fun z => ‖z‖ₑ ^ (2 : ℝ)) (Finset.sum_congr rfl fun m _ => ?_)
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [partialHaar_cons_update hj]
    have eM : ∀ x, (∑ q : ι × ↥M, ‖∑ r ∈ boxSet l N, partialHaar l r (g' q r) x‖ₑ ^ (2 : ℝ)) =
        ∑ i, ∑ m ∈ M, ‖∑ r ∈ boxSet l N, v i m r x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_coe_sort M (fun m => ‖∑ r ∈ boxSet l N, v i m r x‖ₑ ^ (2 : ℝ))
    have eR : ∀ x, (∑ q : ι × ↥M, ∑ r ∈ boxSet l N, ‖g' q r x‖ₑ ^ (2 : ℝ)) =
        ∑ i, ∑ n ∈ boxSet (j :: l) N, ‖g i n x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_boxSet_cons hj]
      exact Finset.sum_coe_sort M
        (fun m => ∑ r ∈ boxSet l N, ‖g i (Function.update r j m) x‖ₑ ^ (2 : ℝ))
    simp_rw [eM, eR] at hih
    simp_rw [eL]
    rw [List.length_cons, pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul' le_rfl hih)


private lemma exists_boxN (E : Finset (Fin d → ℤ)) : ∃ N : ℕ, E ⊆ boxSet (List.finRange d) N := by
  refine ⟨E.sup fun n => Finset.univ.sup fun i => (n i).natAbs, fun n hn => ?_⟩
  rw [mem_boxSet]
  intro i
  refine ⟨fun _ => ?_, fun h => absurd (List.mem_finRange i) h⟩
  have h1 : (n i).natAbs ≤ Finset.univ.sup fun i => (n i).natAbs :=
    Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun i => (n i).natAbs) ≤
      E.sup fun n => Finset.univ.sup fun i => (n i).natAbs :=
    Finset.le_sup (f := fun n => Finset.univ.sup fun i => (n i).natAbs) hn
  rw [Finset.mem_Icc]
  omega

private lemma lineHaar_zero (j : Fin d) (m : ℤ) : lineHaar j m (fun _ => 0) = fun _ => 0 := by
  funext x
  unfold lineHaar haarDifference haarAverage
  simp only [integral_zero, smul_zero, sub_self]

private lemma partialHaar_zero (l : List (Fin d)) (n : Fin d → ℤ) :
    partialHaar l n (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [partialHaar_cons, ih, lineHaar_zero]


end Helpers

/-- The Littlewood-Paley square function bound for the product Haar differences `ΔH_𝐧` on `ℝ^d`:
`‖(∑_{𝐧∈E} |ΔH_𝐧 f|²)^{1/2}‖_p ≤ C ‖f‖_p` for every finite `E ⊂ ℤ^d`, with `C` independent
of `E` and `f` (tex:396-400, tex:477-479). -/
theorem lintegral_tensorHaar_square_le {p : ℝ} (hp : 1 < p) (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (E : Finset (Fin d → ℤ)) (f : (Fin d → ℝ) → ℂ), StronglyMeasurable f →
      ∫⁻ x, (∑ n ∈ E, ‖tensorHaarDifference n f x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  obtain ⟨C, hCt, hC1, hSq, -⟩ := exists_constants hp
  refine ⟨C ^ d, ENNReal.pow_ne_top hCt, fun E f hf => ?_⟩
  obtain ⟨N, hN⟩ := exists_boxN E
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC1).ne'
  have h := upper_box hp hC0 hCt hSq N (List.finRange d) (List.nodup_finRange d) hf
  rw [List.length_finRange] at h
  refine le_trans (lintegral_mono fun x => ?_) h
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  simp_rw [tensorHaarDifference_eq]
  exact Finset.sum_le_sum_of_subset hN

/-- The Littlewood-Paley lower bound for the product Haar differences `ΔH_𝐧` on `ℝ^d`:
`‖∑_{𝐧∈E} ΔH_𝐧 g_𝐧‖_p ≤ C ‖(∑_{𝐧∈E} |g_𝐧|²)^{1/2}‖_p` for every finite `E ⊂ ℤ^d`, with `C`
independent of `E` and `g` (tex:396-400, tex:477-479). -/
theorem lintegral_tensorHaar_sum_le {p : ℝ} (hp : 1 < p) (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (E : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → (Fin d → ℝ) → ℂ),
      (∀ n, StronglyMeasurable (g n)) →
      ∫⁻ x, ‖∑ n ∈ E, tensorHaarDifference n (g n) x‖ₑ ^ p ≤
        C * ∫⁻ x, (∑ n ∈ E, ‖g n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨C, hCt, hC1, hSq, hSum⟩ := exists_constants hp
  refine ⟨C ^ d, ENNReal.pow_ne_top hCt, fun E g hg => ?_⟩
  obtain ⟨N, hN⟩ := exists_boxN E
  let g' : Unit → (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun _ n => if n ∈ E then g n else fun _ => 0
  have hpos : ∀ i, ∀ n ∈ E, g' i n = g n := fun i n hn => by simp only [hn, ↓reduceIte, g']
  have hneg : ∀ i, ∀ n ∉ E, g' i n = fun _ => 0 := fun i n hn => by
    simp only [hn, ↓reduceIte, g']
  have hg' : ∀ i n, StronglyMeasurable (g' i n) := by
    intro i n
    by_cases hn : n ∈ E
    · rw [hpos i n hn]; exact hg n
    · rw [hneg i n hn]; exact stronglyMeasurable_const
  have h := lower_box hp hC1 hCt hSq hSum N (List.finRange d) (List.nodup_finRange d) Unit g' hg'
  rw [List.length_finRange] at h
  have e1 : ∀ x,
      ∑ n ∈ boxSet (List.finRange d) N, partialHaar (List.finRange d) n (g' default n) x =
      ∑ n ∈ E, tensorHaarDifference n (g n) x := by
    intro x
    rw [← Finset.sum_subset hN]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpos default n hn, tensorHaarDifference_eq]
    · intro n _ hn
      rw [hneg default n hn, partialHaar_zero]
  have e2 : ∀ x, ∑ n ∈ boxSet (List.finRange d) N, ‖g' default n x‖ₑ ^ (2 : ℝ) =
      ∑ n ∈ E, ‖g n x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [← Finset.sum_subset hN]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpos default n hn]
    · intro n _ hn
      rw [hneg default n hn]
      simp only [eNorm_zero]
      rw [ENNReal.zero_rpow_of_pos (by norm_num)]
  have e3 : ∀ a : ℂ, (‖a‖ₑ ^ (2 : ℝ)) ^ (p / 2) = ‖a‖ₑ ^ p := by
    intro a
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp_rw [Fintype.sum_unique, e1, e2, e3] at h
  exact h


end FourierHaarMultipliers
