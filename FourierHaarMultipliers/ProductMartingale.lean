-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import FourierHaarMultipliers.Frozen.ProductSystem
public import FourierHaarMultipliers.ProductFiltration

import FourierHaarMultipliers.MultiMartingale
import FourierHaarMultipliers.SmoothSpace
import FourierHaarMultipliers.WeakNorm

/-!
# Theorems T5 and T8 for product martingale difference systems

Theorem T5 (tex:1072-1077) and Theorem T8 (tex:1028-1033): the bounds for finite families of
Section 5 of the blueprint (`exists_multiMartingale_smooth_le`, and for T8 also
`exists_multiMartingale_maximal_le`) are applied to the product system
`g_𝐧 = ∏_j g^{(j)}_{n_j}(x_j)` with the filtrations `coordFiltration`, and passed to the limit
over the cubes `[-N, N]^d` in `L^p`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- The cube `[-N, N]^d` in `ℤ^d`. -/
private abbrev Q (d : ℕ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N

private theorem Q_mono {d : ℕ} : Monotone (Q d) := fun M N h =>
  Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by simpa using h) (by simpa using h)

private theorem Q_exh {d : ℕ} (s : Finset (Fin d → ℤ)) : ∃ N, s ⊆ Q d N := by
  classical
  refine ⟨s.sup fun n => Finset.univ.sup fun j => (n j).natAbs, fun n hn => ?_⟩
  rw [Fintype.mem_piFinset]
  intro j
  have h1 : (n j).natAbs ≤ s.sup fun n => Finset.univ.sup fun j => (n j).natAbs :=
    (Finset.le_sup (f := fun j => (n j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun n : Fin d → ℤ => Finset.univ.sup fun j => (n j).natAbs) hn)
  rw [Finset.mem_Icc]
  omega

private theorem Q_tendsto {d : ℕ} : Tendsto (Q d) atTop atTop :=
  tendsto_atTop_atTop.2 fun s => by
    obtain ⟨N, hN⟩ := Q_exh s
    exact ⟨N, fun M hM => hN.trans (Q_mono hM)⟩

/-- `eLpNorm` form of `exists_multiMartingale_smooth_le`. -/
private theorem core_smooth (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ {Ω 𝕜 X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [RCLike 𝕜]
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
      ∀ {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → 𝕜},
        IsMultiMartingaleDifference 𝒢 μ G → (∀ n, MemLp (G n) p μ) →
      ∀ (I : Fin d → Finset ℤ) (c : (Fin d → ℤ) → X), (∀ n, ‖c n‖ ≤ 1) →
        eLpNorm (∑ n ∈ Fintype.piFinset I, fun x => G n x • c n) p μ ≤
          C * (D : ℝ≥0∞) ^ d * eLpNorm (∑ n ∈ Fintype.piFinset I, G n) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
  have hq0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := exists_multiMartingale_smooth_le d hq
  refine ⟨C ^ (1 / p.toReal), ?_⟩
  intro Ω 𝕜 X m μ _ _ _ _ D hX 𝒢 G hG hGp I c hc
  have hfin : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p.toReal ∂μ < ⊤ := fun n =>
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp'.ne (hGp n).eLpNorm_lt_top
  have key := hC hX hG (fun n => (hGp n).aestronglyMeasurable) hfin I c hc
  have m1 : AEStronglyMeasurable (∑ n ∈ Fintype.piFinset I, fun x => G n x • c n) μ :=
    Finset.aestronglyMeasurable_sum _ fun n _ => (hGp n).aestronglyMeasurable.smul_const _
  have m2 : AEStronglyMeasurable (∑ n ∈ Fintype.piFinset I, G n) μ :=
    Finset.aestronglyMeasurable_sum _ fun n _ => (hGp n).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne m1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne m2]
  simp only [Finset.sum_apply]
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul]
  congr 2
  rw [mul_one_div, mul_div_cancel_right₀ _ hq0.ne', ENNReal.rpow_natCast]

private theorem coe_sum_toLp {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E]
    {p : ℝ≥0∞} (s : Finset ι) {u : ι → α → E} (hu : ∀ i, MemLp (u i) p μ) :
    ((∑ i ∈ s, (hu i).toLp (u i) : Lp E p μ) : α → E) =ᵐ[μ] ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans ((hu a).coeFn_toLp.add ih)

private theorem enorm_sum_toLp {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E]
    {p : ℝ≥0∞} (s : Finset ι) {u : ι → α → E} (hu : ∀ i, MemLp (u i) p μ) :
    ‖(∑ i ∈ s, (hu i).toLp (u i) : Lp E p μ)‖ₑ = eLpNorm (∑ i ∈ s, u i) p μ := by
  rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (coe_sum_toLp s hu)

/-- Theorem T5 (tex:1072-1077): `‖∑ λ_𝐧 g_𝐧‖_{L^p(ℝ^d, X)} ≲ D^d ‖∑ g_𝐧‖_{L^p(ℝ^d)}` for a
`D`-smooth Banach space `X`, a product martingale difference system `(g_𝐧)` and `λ_𝐧 ∈ X`,
`‖λ_𝐧‖ ≤ 1`. The sum `f = ∑ g_𝐧` is the limit in `L^p` of the sums over the cubes `[-N,N]^d`; the
sum `F = ∑ λ_𝐧 g_𝐧` then converges unconditionally in `L^p`. The constant `C` depends on `d` and
`p` only. -/
theorem productSystem_smooth_bound :
    ∀ (d : ℕ) {p : ℝ≥0∞}, 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (D : ℝ≥0), IsSmoothSpace D X →
      ∀ ℱ : Fin d → Filtration ℤ (inferInstance : MeasurableSpace ℝ),
      ∀ g : Fin d → ℤ → ℝ → 𝕜, (∀ j, IsMartingaleDifference (ℱ j) volume (g j)) →
        (∀ j n, MemLp (g j n) p volume) →
      ∀ f : (Fin d → ℝ) → 𝕜, MemLp f p volume →
        Tendsto (fun N : ℕ => eLpNorm
          (f - ∑ n ∈ Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N, productSystem g n) p volume)
          atTop (𝓝 0) →
      ∀ c : (Fin d → ℤ) → X, (∀ n, ‖c n‖ ≤ 1) →
        ∃ F : (Fin d → ℝ) → X, MemLp F p volume ∧
          Tendsto (fun s : Finset (Fin d → ℤ) => eLpNorm
            (F - ∑ n ∈ s, fun x => productSystem g n x • c n) p volume) atTop (𝓝 0) ∧
          eLpNorm F p volume ≤ C * D ^ d * eLpNorm f p volume := by
  intro d p hp hp'
  obtain ⟨C, hC⟩ := core_smooth d hp hp'
  refine ⟨C, ?_⟩
  intro 𝕜 X _ _ _ _ D hX ℱ g hg hgp f hf hfg c hc
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hG := isMultiMartingaleDifference_productSystem hp.le hg hgp
  have hGp : ∀ n, MemLp (productSystem g n) p volume := memLp_productSystem hp.le hgp
  have hu : ∀ n, MemLp (fun x => productSystem g n x • c n) p volume := fun n =>
    MemLp.of_le_mul (c := ‖c n‖) (hGp n) ((hGp n).aestronglyMeasurable.smul_const _)
      (Eventually.of_forall fun x => by rw [norm_smul, mul_comm])
  let U : (Fin d → ℤ) → Lp 𝕜 p (volume : Measure (Fin d → ℝ)) := fun n => (hGp n).toLp _
  let V : (Fin d → ℤ) → Lp X p (volume : Measure (Fin d → ℝ)) := fun n => (hu n).toLp _
  -- the bound of Section 5 for the family cut off outside `A`, with coefficients cut off to `t`
  have tail : ∀ (A t : Finset (Fin d → ℤ)), Disjoint t A → ∀ L, t ⊆ Q d L → A ⊆ Q d L →
      ‖∑ n ∈ t, V n‖ ≤ (C * D ^ d : ℝ≥0) * ‖∑ n ∈ Q d L, U n - ∑ n ∈ A, U n‖ := by
    classical
    intro A t ht L htL hAL
    have hG' : IsMultiMartingaleDifference (fun j => coordFiltration (ℱ j) j) volume
        (fun n => if n ∉ A then productSystem g n else 0) := fun j n =>
      (hG j n).ite fun i => Function.update n j i ∉ A
    have hGp' : ∀ n, MemLp (if n ∉ A then productSystem g n else 0) p volume := fun n => by
      split_ifs
      · exact MemLp.zero
      · exact hGp n
    have key := hC hX hG' hGp' (fun _ => Finset.Icc (-L : ℤ) L)
      (fun n => if n ∈ t then c n else 0) (fun n => by split_ifs; exacts [hc n, by simp])
    have e1 : (∑ n ∈ Q d L, fun x => (if n ∉ A then productSystem g n else 0) x •
        (if n ∈ t then c n else 0)) = ∑ n ∈ t, fun x => productSystem g n x • c n := by
      rw [← Finset.sum_subset htL (fun n _ hn => by ext x; simp [hn])]
      refine Finset.sum_congr rfl fun n hn => ?_
      ext x
      simp [hn, Finset.disjoint_left.1 ht hn]
    have e2 : (∑ n ∈ Q d L, if n ∉ A then productSystem g n else 0) =
        ∑ n ∈ Q d L \ A, productSystem g n := by
      rw [← Finset.sum_filter]; congr 1; ext n; simp [Finset.mem_sdiff]
    have e3 : ∑ n ∈ Q d L, U n - ∑ n ∈ A, U n = ∑ n ∈ Q d L \ A, U n := by
      rw [← Finset.sum_sdiff hAL]; abel
    rw [e3]
    have h4 : ‖∑ n ∈ t, V n‖ₑ ≤ ((C * D ^ d : ℝ≥0) : ℝ≥0∞) * ‖∑ n ∈ Q d L \ A, U n‖ₑ := by
      rw [enorm_sum_toLp _ hu, enorm_sum_toLp _ hGp, ← e1, ← e2]
      push_cast
      exact key
    have h5 := ENNReal.toReal_mono (by finiteness) h4
    simpa [ENNReal.toReal_mul] using h5
  set K : ℝ≥0 := C * D ^ d with hK
  let W : Lp 𝕜 p (volume : Measure (Fin d → ℝ)) := hf.toLp f
  have hW : Tendsto (fun N => ∑ n ∈ Q d N, U n) atTop (𝓝 W) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hfg.congr fun N => ?_
    rw [edist_comm, Lp.edist_def]
    exact (eLpNorm_congr_ae (hf.coeFn_toLp.sub (coe_sum_toLp (Q d N) hGp))).symm
  have hsum : Summable V := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hW.cauchySeq (ε / (K + 1)) (by positivity)
    refine ⟨Q d N, fun t ht => ?_⟩
    obtain ⟨L, hL⟩ := Q_exh t
    have h1 := tail (Q d N) t ht (max L N) (hL.trans (Q_mono (le_max_left _ _)))
      (Q_mono (le_max_right _ _))
    have h2 := hN (max L N) (le_max_right _ _)
    rw [dist_eq_norm] at h2
    have hK0 : (0 : ℝ) < K + 1 := by positivity
    rw [lt_div_iff₀ hK0] at h2
    have := norm_nonneg (∑ n ∈ Q d (max L N), U n - ∑ n ∈ Q d N, U n)
    nlinarith [K.coe_nonneg]
  obtain ⟨F, hF⟩ := hsum
  refine ⟨F, Lp.memLp F, ?_, ?_⟩
  · have := tendsto_iff_edist_tendsto_0.1 hF
    refine this.congr fun s => ?_
    rw [edist_comm, Lp.edist_def]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (coe_sum_toLp s hu))
  · have h1 : ‖F‖ ≤ K * ‖W‖ := by
      refine le_of_tendsto_of_tendsto (hF.comp Q_tendsto).norm (hW.norm.const_mul (K : ℝ))
        (Eventually.of_forall fun N => ?_)
      have := tail ∅ (Q d N) (Finset.disjoint_empty_right _) N subset_rfl (Finset.empty_subset _)
      simpa using this
    have h2 : ‖F‖ₑ ≤ (K : ℝ≥0∞) * ‖W‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h1
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hf.coeFn_toLp] at h2
    simpa [hK] using h2

/-- `eLpNorm` form of `exists_multiMartingale_maximal_le`, then the limit along cubes. -/
private theorem core_maximal (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
      {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → ℂ}, IsMultiMartingaleDifference 𝒢 μ G →
      ∀ (hGp : ∀ n, MemLp (G n) p μ), ∀ N : ℕ, 1 ≤ N → ∀ Λ ∈ boundedArrays N d,
      ∀ (W : Lp ℂ p μ) (v : ℕ → Lp ℂ p μ),
        Tendsto (fun L => ∑ n ∈ Q d L, (hGp n).toLp (G n)) atTop (𝓝 W) →
        (∀ k, Tendsto (fun L => ∑ n ∈ Q d L, Λ k n • (hGp n).toLp (G n)) atTop (𝓝 (v k))) →
        eLpNorm (fun x => ⨆ k, ‖v k x‖ₑ) p μ ≤
          C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm W p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
  have hq0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := exists_multiMartingale_maximal_le d hq
  refine ⟨C ^ (1 / p.toReal), ?_⟩
  intro Ω m μ 𝒢 G hG hGp N hN Λ hΛ W v hW hv
  have hfin : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p.toReal ∂μ < ⊤ := fun n =>
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp'.ne (hGp n).eLpNorm_lt_top
  have hlog : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith
  have hLp : ∀ k n, MemLp (Λ k n • G n) p μ := fun k n => (hGp n).const_smul _
  have hcoe : ∀ k L, ((∑ n ∈ Q d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) : Ω → ℂ) =ᵐ[μ]
      fun x => ∑ n ∈ Q d L, Λ k n * G n x := fun k L => by
    refine (coe_sum_toLp (Q d L) (hLp k)).trans (Eventually.of_forall fun x => ?_)
    simp [Finset.sum_apply]
  have step : ∀ L, eLpNorm (fun x => ⨆ k, ‖(∑ n ∈ Q d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) x‖ₑ)
      p μ ≤ (C ^ (1 / p.toReal) : ℝ≥0) * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
        eLpNorm (∑ n ∈ Q d L, (hGp n).toLp (G n) : Lp ℂ p μ) p μ := fun L => by
    have key := hC hG (fun n => (hGp n).aestronglyMeasurable) hfin
      (fun _ => Finset.Icc (-L : ℤ) L) N hN Λ hΛ
    have e1 : (fun x => ⨆ k, ‖(∑ n ∈ Q d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) x‖ₑ) =ᵐ[μ]
        fun x => ⨆ k, ‖∑ n ∈ Q d L, Λ k n * G n x‖ₑ := by
      filter_upwards [ae_all_iff.2 fun k => hcoe k L] with x hx
      simp only [hx]
    rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae (coe_sum_toLp (Q d L) hGp)]
    have m0 : ∀ n, AEStronglyMeasurable (G n) μ := fun n => (hGp n).aestronglyMeasurable
    have m1 : AEStronglyMeasurable (fun x => ⨆ k, ‖∑ n ∈ Q d L, Λ k n * G n x‖ₑ) μ :=
      (AEMeasurable.iSup fun k => (Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
        (m0 n).const_mul _).eNorm).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (∑ n ∈ Q d L, G n) μ :=
      Finset.aestronglyMeasurable_sum _ fun n _ => m0 n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne m1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne m2]
    simp only [Finset.sum_apply, eNorm_eq_self]
    refine (ENNReal.rpow_le_rpow key (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hlog]
    congr 4
    field_simp
  have hb : Tendsto (fun L => (C ^ (1 / p.toReal) : ℝ≥0) *
      ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
        eLpNorm (∑ n ∈ Q d L, (hGp n).toLp (G n) : Lp ℂ p μ) p μ) atTop
      (𝓝 ((C ^ (1 / p.toReal) : ℝ≥0) * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
        eLpNorm W p μ)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness))
    simp only [← Lp.eNorm_def]
    exact hW.eNorm
  exact eLpNorm_iSup_le_of_tendsto hp' hv hb step

/-- Theorem T8 (tex:1028-1033): `‖max_{k≤N} |∑ λ_k(𝐧) g_𝐧|‖_p ≲ (1 + log N)^{d/2} ‖∑ g_𝐧‖_p` for a
product martingale difference system and `Λ ∈ 𝕃_N^d`. Here `f = ∑ g_𝐧` and `F k = ∑ λ_k(𝐧) g_𝐧`,
understood as in `exists_productSystem_smooth_le`. The constant `C` depends on `d` and `p` only. -/
theorem productSystem_maximal_bound :
    ∀ (d : ℕ) {p : ℝ≥0∞}, 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ ℱ : Fin d → Filtration ℤ (inferInstance : MeasurableSpace ℝ),
      ∀ g : Fin d → ℤ → ℝ → ℂ, (∀ j, IsMartingaleDifference (ℱ j) volume (g j)) →
        (∀ j n, MemLp (g j n) p volume) →
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        Tendsto (fun N : ℕ => eLpNorm
          (f - ∑ n ∈ Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N, productSystem g n) p volume)
          atTop (𝓝 0) →
      ∀ N : ℕ, 1 ≤ N → ∀ Λ ∈ boundedArrays N d,
        ∃ F : ℕ → (Fin d → ℝ) → ℂ,
          (∀ k, MemLp (F k) p volume ∧ Tendsto (fun s : Finset (Fin d → ℤ) => eLpNorm
            (F k - ∑ n ∈ s, Λ k n • productSystem g n) p volume) atTop (𝓝 0)) ∧
          eLpNorm (fun x => ⨆ k, ‖F k x‖ₑ) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume := by
  intro d p hp hp'
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C₁, h₁⟩ := productSystem_smooth_bound d hp hp'
  obtain ⟨C, hC⟩ := core_maximal d hp hp'
  refine ⟨C, fun ℱ g hg hgp f hf hfg N hN Λ hΛ => ?_⟩
  have hs1 : IsSmoothSpace ((1 : ℝ≥0) : ℝ) ℂ := by simpa using isSmoothSpace_one_rclike ℂ
  choose F hF hFt _ using fun k => h₁ (1 : ℝ≥0) hs1 ℱ g hg hgp f hf hfg (Λ k) (hΛ.1 k)
  have hFt' : ∀ k, Tendsto (fun s : Finset (Fin d → ℤ) => eLpNorm
            (F k - ∑ n ∈ s, Λ k n • productSystem g n) p volume) atTop (𝓝 0) := fun k => by
    refine (hFt k).congr fun s => ?_
    congr 3
    ext n x
    simp [mul_comm]
  refine ⟨F, fun k => ⟨hF k, hFt' k⟩, ?_⟩
  have hGp : ∀ n, MemLp (productSystem g n) p volume := memLp_productSystem hp.le hgp
  have hLp : ∀ k n, MemLp (Λ k n • productSystem g n) p volume := fun k n => (hGp n).const_smul _
  have key := hC (isMultiMartingaleDifference_productSystem hp.le hg hgp) hGp N hN Λ hΛ (hf.toLp f)
    (fun k => (hF k).toLp (F k)) ?_ ?_
  · rw [eLpNorm_congr_ae hf.coeFn_toLp] at key
    refine (eLpNorm_congr_ae ?_).trans_le key
    filter_upwards [ae_all_iff.2 fun k => (hF k).coeFn_toLp] with x hx
    simp only [hx]
  · rw [tendsto_iff_edist_tendsto_0]
    refine hfg.congr fun L => ?_
    rw [edist_comm, Lp.edist_def]
    exact (eLpNorm_congr_ae (hf.coeFn_toLp.sub (coe_sum_toLp (Q d L) hGp))).symm
  · intro k
    rw [tendsto_iff_edist_tendsto_0]
    refine ((hFt' k).comp Q_tendsto).congr fun L => ?_
    rw [edist_comm, Lp.edist_def]
    exact (eLpNorm_congr_ae ((hF k).coeFn_toLp.sub (coe_sum_toLp (Q d L) (hLp k)))).symm


end FourierHaarMultipliers
