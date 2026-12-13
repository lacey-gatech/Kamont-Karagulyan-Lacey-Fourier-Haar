-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.CoordMaximalFunction
public import FourierHaarMultipliers.Frozen.MaximalFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.Rat

/-!
# The maximal function `M_q` of an `ℝ≥0∞`-valued function

Source: tex:381-387, display (r24). The frozen `maximalFunction` takes a `ℂ`-valued function.
When `M_q` is iterated coordinatewise (author ruling R7 in
`docs/PROPOSAL-PHASE2-2026-12-12.md`), the inner maximal functions are `ℝ≥0∞`-valued and may
be `⊤`, so they are no longer of the form `‖g‖ₑ` for a `ℂ`-valued `g`. This module therefore
introduces the project helper `eMaximalFunction`, which is `M_q` applied to an `ℝ≥0∞`-valued
function, and proves:

* `maximalFunction_eq_eMaximalFunction` and `coordMaximalFunction_eq_eMaximalFunction`: the
  frozen `maximalFunction` and `coordMaximalFunction` are instances of it;
* `eMaximalFunction_congr_ae`: it only depends on the a.e. class of the function;
* `ae_lt_top_of_eMaximalFunction_ne_top`: if it is finite at one point, the function is finite
  a.e.;
* `eMaximalFunction_eq_iSup_rat`: the supremum may be restricted to rational endpoints (this
  yields measurability in the point `x`);
* `lintegral_eNorm_mul_le_eMaximalFunction`: Lemma 2.3 (tex:405-414), whose hypothesis is
  stated for `ℂ`-valued functions `g`, transfers to `ℝ≥0∞`-valued functions `φ`; it is used for
  (pointd), tex:487-491.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal Topology

/-- One-dimensional `M_q` of an `ℝ≥0∞`-valued function (tex:381-385, display (r24)): the
supremum of `q`-averages of `φ` over open intervals containing `x`. Project helper, not
frozen. -/
noncomputable def eMaximalFunction (q : ℝ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, φ t ^ q) ^ (1 / q)

/-- The frozen `maximalFunction` is `eMaximalFunction` of `‖g ·‖ₑ` (tex:381-385). -/
theorem maximalFunction_eq_eMaximalFunction (q : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    maximalFunction q g x = eMaximalFunction q (fun t => ‖g t‖ₑ) x := rfl

/-- The frozen `coordMaximalFunction` is `eMaximalFunction` of the slice of `φ` through `x` in
the `j`-th coordinate (tex:381-387). -/
theorem coordMaximalFunction_eq_eMaximalFunction {d : ℕ} (q : ℝ) (j : Fin d)
    (φ : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    coordMaximalFunction q j φ x =
      eMaximalFunction q (fun s => φ (Function.update x j s)) (x j) := rfl

/-- `eMaximalFunction` only depends on the a.e. class of the function (tex:381-385). -/
theorem eMaximalFunction_congr_ae {q : ℝ} {φ ψ : ℝ → ℝ≥0∞} (h : φ =ᵐ[volume] ψ) (x : ℝ) :
    eMaximalFunction q φ x = eMaximalFunction q ψ x := by
  unfold eMaximalFunction
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ => ?_
  have : ∫⁻ t in Set.Ioo a b, φ t ^ q = ∫⁻ t in Set.Ioo a b, ψ t ^ q :=
    lintegral_congr_ae (ae_restrict_of_ae (h.mono fun t ht => by simp only [ht]))
  rw [this]

/-- If `M_q φ (x)` is finite for one `x` and `q > 0`, then `φ` is finite a.e.
(tex:381-385). -/
theorem ae_lt_top_of_eMaximalFunction_ne_top {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ) {x : ℝ} (h : eMaximalFunction q φ x ≠ ⊤) : ∀ᵐ t, φ t < ⊤ := by
  have key : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (x - (N + 1)) (x + (N + 1)))),
      φ t < ⊤ := by
    intro N
    have hN : (0 : ℝ) < N + 1 := by positivity
    have h1 : ((ENNReal.ofReal ((x + (N + 1)) - (x - (N + 1))))⁻¹ *
        ∫⁻ t in Set.Ioo (x - (N + 1)) (x + (N + 1)), φ t ^ q) ^ (1 / q) ≤
          eMaximalFunction q φ x :=
      le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup_of_le (by linarith) <|
        le_iSup_of_le (by linarith) le_rfl
    have h2 : ∫⁻ t in Set.Ioo (x - (N + 1)) (x + (N + 1)), φ t ^ q ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
        ENNReal.top_rpow_of_pos (by positivity)] at h1
      exact h (top_le_iff.mp h1)
    filter_upwards [ae_lt_top' (hφ.restrict.pow_const q) h2] with t ht
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_rpow_of_pos hq] at ht
    exact lt_irrefl _ ht
  have hU : (⋃ N : ℕ, Set.Ioo (x - ((N : ℝ) + 1)) (x + ((N : ℝ) + 1))) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |t - x|
    have := abs_lt.mp hN
    exact Set.mem_iUnion.mpr ⟨N, by constructor <;> linarith [this.1, this.2]⟩
  have := (ae_restrict_iUnion_iff (μ := volume)
    (fun N : ℕ => Set.Ioo (x - ((N : ℝ) + 1)) (x + ((N : ℝ) + 1))) (fun t => φ t < ⊤)).mpr key
  rwa [hU, Measure.restrict_univ] at this

/-- An interval `Set.Ioo a b` is exhausted by increasing intervals `Set.Ioo (u n) (v n)` with
rational endpoints `u n ↘ a` and `v n ↗ b`. -/
private theorem exists_rat_seq_Ioo {a b : ℝ} :
    ∃ u v : ℕ → ℚ, (∀ n, a < u n) ∧ (∀ n, (v n : ℝ) < b) ∧ Antitone u ∧ Monotone v ∧
      (∀ c, a < c → ∀ᶠ n in atTop, (u n : ℝ) < c) ∧ (∀ c, c < b → ∀ᶠ n in atTop, c < v n) ∧
      (⋃ n, Set.Ioo (u n : ℝ) (v n)) = Set.Ioo a b := by
  obtain ⟨u, hu, hua, hul⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨v, hv, hvb, hvl⟩ := Real.exists_seq_rat_strictMono_tendsto b
  refine ⟨u, v, hua, hvb, hu.antitone, hv.monotone, fun c hc => hul.eventually_lt_const hc,
    fun c hc => hvl.eventually_const_lt hc, ?_⟩
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨(hua n).trans h1, h2.trans (hvb n)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := ((hul.eventually_lt_const h1).and (hvl.eventually_const_lt h2)).exists
    exact ⟨n, hn⟩

/-- The `q`-average of `φ` over a real interval containing `x` is bounded by the supremum over
rational intervals containing `x`. -/
private theorem avg_le_iSup_rat {q : ℝ} (hq : 0 < q) (φ : ℝ → ℝ≥0∞) {x a b : ℝ} (ha : a < x)
    (hb : x < b) :
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, φ t ^ q) ^ (1 / q) ≤
      ⨆ (a : ℚ) (b : ℚ), if (a : ℝ) < x ∧ x < (b : ℝ) then
        ((ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ t in Set.Ioo (a : ℝ) b, φ t ^ q) ^ (1 / q)
      else 0 := by
  generalize hR : (⨆ (a : ℚ) (b : ℚ), if (a : ℝ) < x ∧ x < (b : ℝ) then
      ((ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ t in Set.Ioo (a : ℝ) b, φ t ^ q) ^ (1 / q)
      else 0) = R
  rw [one_div, ENNReal.rpow_inv_le_iff hq]
  obtain ⟨u, v, hua, hvb, hu, hv, hul, hvl, hU⟩ := exists_rat_seq_Ioo (a := a) (b := b)
  have hdir : Monotone fun n => Set.Ioo (u n : ℝ) (v n) := fun m n hmn =>
    Set.Ioo_subset_Ioo (by exact_mod_cast hu hmn) (by exact_mod_cast hv hmn)
  rw [← hU, setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le hdir),
    ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  obtain ⟨m, hm⟩ := ((hul x ha).and (hvl x hb)).exists
  have h1 : (u (max n m) : ℝ) < x :=
    lt_of_le_of_lt (by exact_mod_cast hu (le_max_right n m)) hm.1
  have h2 : x < (v (max n m) : ℝ) :=
    lt_of_lt_of_le hm.2 (by exact_mod_cast hv (le_max_right n m))
  have h3 : ((ENNReal.ofReal ((v (max n m) : ℝ) - u (max n m)))⁻¹ *
      ∫⁻ t in Set.Ioo (u (max n m) : ℝ) (v (max n m)), φ t ^ q) ^ (1 / q) ≤ R := by
    rw [← hR]
    refine le_iSup_of_le (u (max n m)) (le_iSup_of_le (v (max n m)) ?_)
    rw [ite_eq_left ⟨h1, h2⟩]
  rw [one_div, ENNReal.rpow_inv_le_iff hq] at h3
  refine le_trans ?_ h3
  gcongr
  · exact (hvb _).le
  · exact (hua _).le
  · exact hu (le_max_left n m)
  · exact hv (le_max_left n m)

/-- For `q > 0` the supremum defining `eMaximalFunction` may be restricted to intervals with
rational endpoints (tex:381-385). -/
theorem eMaximalFunction_eq_iSup_rat {q : ℝ} (hq : 0 < q) (φ : ℝ → ℝ≥0∞) (x : ℝ) :
    eMaximalFunction q φ x = ⨆ (a : ℚ) (b : ℚ), if (a : ℝ) < x ∧ x < (b : ℝ) then
      ((ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ t in Set.Ioo (a : ℝ) b, φ t ^ q) ^ (1 / q)
      else 0 := by
  apply le_antisymm
  · exact iSup_le fun a => iSup_le fun b => iSup_le fun ha => iSup_le fun hb =>
      avg_le_iSup_rat hq φ ha hb
  · refine iSup_le fun a => iSup_le fun b => ?_
    split_ifs with h
    · exact le_iSup_of_le (a : ℝ) <| le_iSup_of_le (b : ℝ) <| le_iSup_of_le h.1 <|
        le_iSup_of_le h.2 le_rfl
    · exact bot_le

/-- Lemma 2.3 (tex:405-414), stated for `ℂ`-valued functions `g` in the hypothesis `H`,
transfers to `ℝ≥0∞`-valued functions `φ`: if `∫ ‖k‖ₑ ‖g‖ₑ ≤ B · M_q g (x)` for all measurable
`g`, then `∫ ‖k‖ₑ φ ≤ B · M_q φ (x)`. Used for (pointd), tex:487-491. -/
theorem lintegral_eNorm_mul_le_eMaximalFunction {k : ℝ → ℂ} {q x : ℝ} {B : ℝ≥0∞} (hB : B ≠ 0)
    (hq : 0 < q)
    (H : ∀ g : ℝ → ℂ, AEMeasurable g → ∫⁻ t, ‖k t‖ₑ * ‖g t‖ₑ ≤ B * maximalFunction q g x)
    {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) :
    ∫⁻ t, ‖k t‖ₑ * φ t ≤ B * eMaximalFunction q φ x := by
  by_cases htop : eMaximalFunction q φ x = ⊤
  · rw [htop, ENNReal.mul_top hB]
    exact le_top
  have hfin := ae_lt_top_of_eMaximalFunction_ne_top hq hφ htop
  set g : ℝ → ℂ := fun t => ((φ t).toReal : ℂ) with hg
  have hgφ : (fun t => ‖g t‖ₑ) =ᵐ[volume] φ := by
    filter_upwards [hfin] with t ht
    simp only [hg]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ht.ne]
  have h1 := H g (Complex.measurable_ofReal.comp_aemeasurable hφ.ennreal_toReal)
  rw [maximalFunction_eq_eMaximalFunction, eMaximalFunction_congr_ae hgφ x] at h1
  refine le_trans (le_of_eq ?_) h1
  exact lintegral_congr_ae (hgφ.mono fun t ht => by simp only at ht ⊢; rw [ht])

end FourierHaarMultipliers
