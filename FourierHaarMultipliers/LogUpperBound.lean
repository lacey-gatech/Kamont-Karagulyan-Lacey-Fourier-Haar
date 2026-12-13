-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.BoundedArrays

import FourierHaarMultipliers.HaarMartingale
import FourierHaarMultipliers.MultiMartingale
import FourierHaarMultipliers.ProductFiltration
import FourierHaarMultipliers.WeakNorm
import FourierHaarMultipliers.Frozen.HaarResolution

/-!
# The upper bound (t4)

For `1 < p < ∞`, `‖max_k |∑_𝐧 λ_k(𝐧) ΔH_𝐧 f|‖_p ≤ C (1 + log N)^{d/2} ‖f‖_p` for every
`Λ ∈ 𝕃_N^d` (tex:1017-1021). The family `(ΔH_𝐧 f)_𝐧` is a multi-parameter martingale difference
family for the coordinate dyadic filtrations (`isMultiMartingaleDifference_haarBlock`), so
Theorem T8 for finite boxes applies to the cubes `[-L, L]^d`; the bound passes to the limit
`L → ∞` since `∑_𝐧 ΔH_𝐧 f` and each row converge in `L^p` (frozen `hasSum_haarBlock`).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- The cube `[-N, N]^d` in `ℤ^d`. -/
private abbrev cube (d : ℕ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N

private theorem cube_mono {d : ℕ} : Monotone (cube d) := fun M N h =>
  Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by simpa using h) (by simpa using h)

private theorem cube_exh {d : ℕ} (s : Finset (Fin d → ℤ)) : ∃ N, s ⊆ cube d N := by
  classical
  refine ⟨s.sup fun n => Finset.univ.sup fun j => (n j).natAbs, fun n hn => ?_⟩
  rw [Fintype.mem_piFinset]
  intro j
  have h1 : (n j).natAbs ≤ s.sup fun n => Finset.univ.sup fun j => (n j).natAbs :=
    (Finset.le_sup (f := fun j => (n j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun n : Fin d → ℤ => Finset.univ.sup fun j => (n j).natAbs) hn)
  rw [Finset.mem_Icc]
  omega

private theorem cube_tendsto {d : ℕ} : Tendsto (cube d) atTop atTop :=
  tendsto_atTop_atTop.2 fun s => by
    obtain ⟨N, hN⟩ := cube_exh s
    exact ⟨N, fun M hM => hN.trans (cube_mono hM)⟩


private theorem coeFn_sum_toLp {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E]
    {p : ℝ≥0∞} (s : Finset ι) {u : ι → α → E} (hu : ∀ i, MemLp (u i) p μ) :
    ((∑ i ∈ s, (hu i).toLp (u i) : Lp E p μ) : α → E) =ᵐ[μ] ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans ((hu a).coeFn_toLp.add ih)


/-- `exists_multiMartingale_maximal_le` in `eLpNorm` form, then the limit along the cubes
`[-L, L]^d`. -/
private theorem maximal_cube_limit (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
      {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → ℂ}, IsMultiMartingaleDifference 𝒢 μ G →
      ∀ (hGp : ∀ n, MemLp (G n) p μ), ∀ N : ℕ, 1 ≤ N → ∀ Λ ∈ boundedArrays N d,
      ∀ (W : Lp ℂ p μ) (v : ℕ → Lp ℂ p μ),
        Tendsto (fun L => ∑ n ∈ cube d L, (hGp n).toLp (G n)) atTop (𝓝 W) →
        (∀ k, Tendsto (fun L => ∑ n ∈ cube d L, Λ k n • (hGp n).toLp (G n)) atTop (𝓝 (v k))) →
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
  have hcoe : ∀ k L, ((∑ n ∈ cube d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) : Ω → ℂ) =ᵐ[μ]
      fun x => ∑ n ∈ cube d L, Λ k n * G n x := fun k L => by
    refine (coeFn_sum_toLp (cube d L) (hLp k)).trans (Eventually.of_forall fun x => ?_)
    simp [Finset.sum_apply]
  have step : ∀ L, eLpNorm
      (fun x => ⨆ k, ‖(∑ n ∈ cube d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) x‖ₑ)
      p μ ≤ (C ^ (1 / p.toReal) : ℝ≥0) * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
        eLpNorm (∑ n ∈ cube d L, (hGp n).toLp (G n) : Lp ℂ p μ) p μ := fun L => by
    have key := hC hG (fun n => (hGp n).aestronglyMeasurable) hfin
      (fun _ => Finset.Icc (-L : ℤ) L) N hN Λ hΛ
    have e1 : (fun x => ⨆ k, ‖(∑ n ∈ cube d L, Λ k n • (hGp n).toLp (G n) : Lp ℂ p μ) x‖ₑ) =ᵐ[μ]
        fun x => ⨆ k, ‖∑ n ∈ cube d L, Λ k n * G n x‖ₑ := by
      filter_upwards [ae_all_iff.2 fun k => hcoe k L] with x hx
      simp only [hx]
    rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae (coeFn_sum_toLp (cube d L) hGp)]
    have m0 : ∀ n, AEStronglyMeasurable (G n) μ := fun n => (hGp n).aestronglyMeasurable
    have m1 : AEStronglyMeasurable (fun x => ⨆ k, ‖∑ n ∈ cube d L, Λ k n * G n x‖ₑ) μ :=
      (AEMeasurable.iSup fun k => (Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
        (m0 n).const_mul _).eNorm).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (∑ n ∈ cube d L, G n) μ :=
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
        eLpNorm (∑ n ∈ cube d L, (hGp n).toLp (G n) : Lp ℂ p μ) p μ) atTop
      (𝓝 ((C ^ (1 / p.toReal) : ℝ≥0) * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) *
        eLpNorm W p μ)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness))
    simp only [← Lp.eNorm_def]
    exact hW.eNorm
  exact eLpNorm_iSup_le_of_tendsto hp' hv hb step


/-- The upper bound (t4), tex:1017-1021. -/
theorem exists_maximalSum_haarBlock_le_log (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) : ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N → ∀ Λ ∈ boundedArrays N d, ∀ f : LpSpace d p,
      eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
        C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := maximal_cube_limit d hp hp'
  refine ⟨C, fun N hN Λ hΛ f => ?_⟩
  obtain ⟨-, hf, hs⟩ := FourierHaarMultipliers.hasSum_haarBlock d hp hp' f
  have hGp : ∀ n, MemLp (haarBlock n f : (Fin d → ℝ) → ℂ) p volume := fun n => Lp.memLp _
  have key := hC (isMultiMartingaleDifference_haarBlock hp hp' f) hGp N hN Λ hΛ f
    (fun k => ∑' n, Λ k n • haarBlock n f) ?_ ?_
  · exact key
  · exact (hf.comp cube_tendsto).congr fun L => by simp [Lp.toLp_coeFn]
  · intro k
    exact ((hs (Λ k) (hΛ.1 k)).hasSum.comp cube_tendsto).congr fun L => by simp [Lp.toLp_coeFn]

end FourierHaarMultipliers
