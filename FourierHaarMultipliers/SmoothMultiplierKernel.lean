-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth multiplier kernels and dyadic bumps

Blueprint section 1 (`docs/BLUEPRINT-PHASE4-2026-12-12.md`); source tex:683-690. For `χ ∈ C_c^∞(ℝ)`
with `χ(0) = 0`, the kernels `K_n(x,y) = ∫ e^{2πi(x-y)ξ} χ(2^{-n}ξ) dξ` form an adapted family
with `δ = 1`, and reproduce `χ(2^{-n}ξ)` on plane waves. Also the half-line bump `θ` with
`∑ₙ θ(2^{-n}ξ) = 1_{ξ>0}` and the block bump `φ`.
-/

public section

open MeasureTheory Real
open scoped FourierTransform ContDiff SchwartzMap

namespace FourierHaarMultipliers

/-- The half-line bump `θ(ξ) = s(2ξ-1) - s(ξ-1)`. -/
private noncomputable def theta (ξ : ℝ) : ℝ :=
  smoothTransition (2 * ξ - 1) - smoothTransition (ξ - 1)

private lemma theta_eq_zero_of_le {t : ℝ} (h : t ≤ 1 / 2) : theta t = 0 := by
  unfold theta
  rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  simp

private lemma theta_eq_zero_of_ge {t : ℝ} (h : 2 ≤ t) : theta t = 0 := by
  unfold theta
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
  simp

private lemma theta_nonneg (t : ℝ) : 0 ≤ theta t := by
  rcases le_or_gt t 0 with h | h
  · rw [theta_eq_zero_of_le (by linarith)]
  · unfold theta
    have := smoothTransition.monotone (show t - 1 ≤ 2 * t - 1 by linarith)
    linarith

private lemma theta_contDiff : ContDiff ℝ ∞ theta := by
  unfold theta
  exact (smoothTransition.contDiff.comp (by fun_prop)).sub
    (smoothTransition.contDiff.comp (by fun_prop))

private lemma theta_triple {t : ℝ} (ht : 1 / 2 ≤ t) (ht2 : t ≤ 2) :
    theta (2 * t) + theta t + theta (t / 2) = 1 := by
  unfold theta
  have e1 : 2 * (t / 2) - 1 = t - 1 := by ring
  have e2 : 2 * (2 * t) - 1 = 4 * t - 1 := by ring
  rw [e1, e2, smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 1 by linarith),
    smoothTransition.zero_of_nonpos (show t / 2 - 1 ≤ 0 by linarith)]
  ring

private lemma sum_Ico_telescope (a : ℤ → ℝ) (L : ℤ) (M : ℕ) :
    ∑ n ∈ Finset.Ico L (L + M), (a (n - 1) - a n) = a (L - 1) - a (L + M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have : Finset.Ico L (L + ((M + 1 : ℕ) : ℤ)) = insert (L + M) (Finset.Ico L (L + M)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp)]
    push_cast
    rw [ih]
    have : L + (M + 1) - 1 = L + M := by ring
    rw [this]
    ring

private lemma theta_zpow (ξ : ℝ) (n : ℤ) :
    theta ((2 : ℝ) ^ (-n) * ξ) =
      smoothTransition ((2 : ℝ) ^ (-(n - 1)) * ξ - 1) -
        smoothTransition ((2 : ℝ) ^ (-n) * ξ - 1) := by
  unfold theta
  have : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    rw [show -(n - 1) = -n + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]; ring
  rw [this]
  ring_nf

private lemma theta_hasSum (ξ : ℝ) :
    HasSum (fun n : ℤ => theta ((2 : ℝ) ^ (-n) * ξ)) (if 0 < ξ then 1 else 0) := by
  rcases le_or_gt ξ 0 with hξ | hξ
  · simp only [not_lt.2 hξ, ite_false]
    have : ∀ n : ℤ, theta ((2 : ℝ) ^ (-n) * ξ) = 0 := fun n =>
      theta_eq_zero_of_le (by nlinarith [zpow_pos (show (0:ℝ) < 2 by norm_num) (-n)])
    simp only [this]
    exact hasSum_zero
  · simp only [hξ, ite_true]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (2 * ξ) (2 / ξ)) (show (1 : ℝ) < 2 by norm_num)
    have hN1 : 2 * ξ < 2 ^ N := lt_of_le_of_lt (le_max_left _ _) hN
    have hN2 : 2 / ξ < 2 ^ N := lt_of_le_of_lt (le_max_right _ _) hN
    have hN2' : 2 < 2 ^ N * ξ := by
      rwa [div_lt_iff₀ hξ] at hN2
    have hlow : ∀ n : ℤ, (N : ℤ) ≤ n → (2 : ℝ) ^ (-n) * ξ ≤ 1 / 2 := by
      intro n hn
      have h1 : (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(N : ℤ)) * 2 ^ N = 1 := by simp
      have h3 : (0 : ℝ) < 2 ^ (-(N : ℤ)) := zpow_pos (by norm_num) _
      nlinarith
    have hhigh : ∀ n : ℤ, n ≤ -(N : ℤ) → 2 ≤ (2 : ℝ) ^ (-n) * ξ := by
      intro n hn
      have h1 : (2 : ℝ) ^ ((N : ℤ)) ≤ (2 : ℝ) ^ (-n) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ ((N : ℤ)) = 2 ^ N := by simp
      rw [this] at h1
      nlinarith
    have hfin : HasSum (fun n : ℤ => theta ((2 : ℝ) ^ (-n) * ξ))
        (∑ n ∈ Finset.Ico (-(N : ℤ)) N, theta ((2 : ℝ) ^ (-n) * ξ)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn with hn | hn
      · exact theta_eq_zero_of_ge (hhigh n (by omega))
      · exact theta_eq_zero_of_le (hlow n hn)
    convert hfin using 1
    have := sum_Ico_telescope (fun n : ℤ => smoothTransition ((2 : ℝ) ^ (-n) * ξ - 1))
      (-(N : ℤ)) (2 * N)
    simp only [theta_zpow]
    have e : -(N : ℤ) + ((2 * N : ℕ) : ℤ) = N := by push_cast; ring
    rw [e] at this
    rw [this]
    have h1 : (2 : ℝ) ^ (-(-(N : ℤ) - 1)) * ξ - 1 = 2 ^ (N + 1) * ξ - 1 := by
      rw [show -(-(N : ℤ) - 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have h2 : (2 : ℝ) ^ (-((N : ℤ) - 1)) * ξ ≤ 1 := by
      have := hlow (N : ℤ) le_rfl
      have e : (2 : ℝ) ^ (-((N : ℤ) - 1)) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
        rw [show -((N : ℤ) - 1) = -(N : ℤ) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]; ring
      rw [e]; linarith
    rw [h1, smoothTransition.one_of_one_le (by rw [pow_succ]; nlinarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma theta_compactSupport : HasCompactSupport theta := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) ?_
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact theta_eq_zero_of_le hx.le
  · exact theta_eq_zero_of_ge hx.le

private lemma theta_zpow_identity (n : ℤ) (ξ : ℝ) :
    theta ((2 : ℝ) ^ (-n) * ξ) * ∑ i ∈ Finset.Icc (-1 : ℤ) 1, theta ((2 : ℝ) ^ (-(n + i)) * ξ) =
      theta ((2 : ℝ) ^ (-n) * ξ) := by
  set t : ℝ := (2 : ℝ) ^ (-n) * ξ with ht
  have e : ∀ i : ℤ, (2 : ℝ) ^ (-(n + i)) * ξ = (2 : ℝ) ^ (-i) * t := by
    intro i
    rw [ht, ← mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2; ring
  have hs : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [e]
  by_cases h : 1 / 2 < t ∧ t < 2
  · have := theta_triple h.1.le h.2.le
    have e1 : (2 : ℝ) ^ (-(-1 : ℤ)) * t = 2 * t := by simp
    have e2 : (2 : ℝ) ^ (-(0 : ℤ)) * t = t := by simp
    have e3 : (2 : ℝ) ^ (-(1 : ℤ)) * t = t / 2 := by simp [div_eq_inv_mul]
    rw [e1, e2, e3, ← add_assoc, this, mul_one]
  · have : theta t = 0 := by
      rw [not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact theta_eq_zero_of_le h
      · exact theta_eq_zero_of_ge h
    rw [this, zero_mul]

/-- A smooth compactly supported nonnegative bump `θ` with `∑ₙ θ(2⁻ⁿ ξ) = 1_{ξ>0}` and
`θ(2⁻ⁿ ξ) ∑_{|i|≤1} θ(2⁻⁽ⁿ⁺ⁱ⁾ ξ) = θ(2⁻ⁿ ξ)` (not in the source; blueprint section 1). -/
theorem exists_halfLineBump :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ θ 0 = 0 ∧ (∀ ξ, 0 ≤ θ ξ) ∧
      (∀ ξ, HasSum (fun n : ℤ => θ ((2 : ℝ) ^ (-n) * ξ)) (if 0 < ξ then 1 else 0)) ∧
      ∀ (n : ℤ) (ξ : ℝ), θ ((2 : ℝ) ^ (-n) * ξ) *
          ∑ i ∈ Finset.Icc (-1 : ℤ) 1, θ ((2 : ℝ) ^ (-(n + i)) * ξ) =
        θ ((2 : ℝ) ^ (-n) * ξ) :=
  ⟨theta, theta_contDiff, theta_compactSupport, theta_eq_zero_of_le (by norm_num), theta_nonneg,
    theta_hasSum, theta_zpow_identity⟩

/-- The one-sided block bump `ψ(ξ) = θ(2ξ) + θ(ξ) + θ(ξ/2)`. -/
private noncomputable def psi (ξ : ℝ) : ℝ := theta (2 * ξ) + theta ξ + theta (ξ / 2)

private lemma psi_eq_zero_of_le {ξ : ℝ} (h : ξ ≤ 1 / 4) : psi ξ = 0 := by
  unfold psi
  rw [theta_eq_zero_of_le (by linarith), theta_eq_zero_of_le (by linarith),
    theta_eq_zero_of_le (by linarith)]
  simp

private lemma psi_eq_zero_of_ge {ξ : ℝ} (h : 4 ≤ ξ) : psi ξ = 0 := by
  unfold psi
  rw [theta_eq_zero_of_ge (by linarith), theta_eq_zero_of_ge (by linarith),
    theta_eq_zero_of_ge (by linarith)]
  simp

private lemma psi_eq_one {ξ : ℝ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ 2) : psi ξ = 1 :=
  theta_triple (by linarith) h2

/-- A smooth compactly supported `φ` vanishing at `0` and equal to `1` on `1 ≤ |ξ| ≤ 2`
(tex:678-681, blueprint section 1). -/
theorem exists_blockBump :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ ξ : ℝ, 1 ≤ |ξ| → |ξ| ≤ 2 → φ ξ = 1 := by
  have hpsi : ContDiff ℝ ∞ psi := by
    unfold psi
    exact ((theta_contDiff.comp (by fun_prop)).add theta_contDiff).add
      (theta_contDiff.comp (by fun_prop))
  refine ⟨fun ξ => ((psi ξ + psi (-ξ) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (hpsi.add (hpsi.comp contDiff_neg))
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) ?_
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [psi_eq_zero_of_le (by linarith), psi_eq_zero_of_ge (by linarith)]
      simp
    · rw [psi_eq_zero_of_ge hx.le, psi_eq_zero_of_le (by linarith)]
      simp
  · beta_reduce
    rw [neg_zero, psi_eq_zero_of_le (by norm_num)]
    simp
  · intro ξ h1 h2
    beta_reduce
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h] at h1 h2
      rw [psi_eq_one h1 h2, psi_eq_zero_of_le (by linarith)]
      simp
    · rw [abs_of_nonpos h] at h1 h2
      rw [psi_eq_one h1 h2, psi_eq_zero_of_le (by linarith)]
      simp

/-- Polynomial decay of order two of a Schwartz function. -/
private lemma schwartz_decay_two (f : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B / (1 + |x|) ^ 2 := by
  refine ⟨2 ^ 2 * (Finset.Iic ((2 : ℕ), (0 : ℕ))).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f + 1, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((2 : ℕ), (0 : ℕ)))
    (k := 2) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  dsimp only at h
  rw [Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_comm ‖f x‖ ((1 + |x|) ^ 2)]

/-- Mean value estimate for a Schwartz function. -/
private lemma schwartz_diff_le (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t t' : ℝ, 2 * |t - t'| < |t| →
      ‖f t - f t'‖ ≤ C * |t - t'| / (1 + |t|) ^ 2 := by
  obtain ⟨B, hB, hBd⟩ := schwartz_decay_two (SchwartzMap.derivCLM ℝ ℂ f)
  refine ⟨4 * B, by positivity, fun t t' h => ?_⟩
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Set.uIcc t t')
    (C := 4 * B / (1 + |t|) ^ 2) (x := t') (y := t)
    (fun x _ => (f.differentiableAt (x := x)))
    (fun s hs => by
      have h1 : |s - t| ≤ |t' - t| := Set.abs_sub_left_of_mem_uIcc hs
      have h2 : |t - t'| = |t' - t| := abs_sub_comm _ _
      have h3 : |t| / 2 < |s| := by
        have := abs_sub_abs_le_abs_sub t s
        rw [abs_sub_comm] at this
        linarith
      have := hBd s
      rw [SchwartzMap.derivCLM_apply] at this
      refine this.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (1 + |t|) ≤ 2 * (1 + |s|) := by linarith
      have h5 : (1 + |t|) ^ 2 ≤ 4 * (1 + |s|) ^ 2 := by nlinarith [abs_nonneg t, abs_nonneg s]
      nlinarith)
    (convex_uIcc t t') Set.right_mem_uIcc Set.left_mem_uIcc
  rw [Real.norm_eq_abs] at key
  exact key.trans_eq (by ring)

/-- The inverse Fourier integral `x ↦ ∫ e^{2πi x ξ} χ(ξ) dξ`. -/
private noncomputable def kernelProfile (χ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) * χ ξ

private lemma fourierInv_apply_eq_integral (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) * g ξ := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  have h : (inner ℝ ξ x : ℝ) = x * ξ := by simp
  rw [h]
  congr 2
  push_cast
  ring

/-- The kernel of the one-dimensional Fourier multiplier with symbol `χ(2^{-n}ξ)` (tex:683-686). -/
@[expose] noncomputable def multiplierKernel (χ : ℝ → ℂ) (n : ℤ) (x y : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x - y) * ξ)) * χ ((2 : ℝ) ^ (-n) * ξ)

private lemma multiplierKernel_eq (χ : ℝ → ℂ) (n : ℤ) (x y : ℝ) :
    multiplierKernel χ n x y = (2 : ℝ) ^ n * kernelProfile χ ((2 : ℝ) ^ n * (x - y)) := by
  have h := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * (x - y) : ℝ) * ξ)) * χ ξ)
    ((2 : ℝ) ^ (-n))
  have h2 : ∀ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x - y) * ξ)) *
      χ ((2 : ℝ) ^ (-n) * ξ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((2 : ℝ) ^ n * (x - y) : ℝ) * (((2 : ℝ) ^ (-n) * ξ : ℝ) : ℂ))) *
        χ ((2 : ℝ) ^ (-n) * ξ) := by
    intro ξ
    have h3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-n) = 1 := by
      rw [← zpow_add₀ two_ne_zero]; simp
    have hr : ((2 : ℝ) ^ n * (x - y)) * ((2 : ℝ) ^ (-n) * ξ) = (x - y) * ξ := by
      calc _ = ((2 : ℝ) ^ n * (2 : ℝ) ^ (-n)) * ((x - y) * ξ) := by ring
        _ = _ := by rw [h3, one_mul]
    have h4 : ((x : ℂ) - y) * ξ = (((x - y) * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← hr, Complex.ofReal_mul]
  unfold multiplierKernel kernelProfile
  simp only [h2]
  rw [h, Complex.real_smul]
  congr 1
  rw [zpow_neg, inv_inv, abs_of_pos (zpow_pos (by norm_num) _)]
  simp

/-- The rescaled profile `2^n Φ(2^n a)`. -/
private noncomputable def scaledProfile (Φ : ℝ → ℂ) (n : ℤ) (a : ℝ) : ℂ :=
  ((2 : ℝ) ^ n : ℝ) * Φ ((2 : ℝ) ^ n * a)

private lemma scaledProfile_norm_le {Φ : 𝓢(ℝ, ℂ)} {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B / (1 + |x|) ^ 2)
    (n : ℤ) (a : ℝ) : ‖scaledProfile Φ n a‖ ≤ B * 2 ^ n / (1 + 2 ^ n * |a|) ^ 2 := by
  have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) _
  unfold scaledProfile
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have := hB ((2 : ℝ) ^ n * a)
  rw [abs_mul, abs_of_pos hp] at this
  calc (2 : ℝ) ^ n * ‖Φ ((2 : ℝ) ^ n * a)‖ ≤ 2 ^ n * (B / (1 + 2 ^ n * |a|) ^ 2) :=
        mul_le_mul_of_nonneg_left this hp.le
    _ = _ := by ring

private lemma scaledProfile_sub_le {Φ : 𝓢(ℝ, ℂ)} {C : ℝ}
    (hC : ∀ t t' : ℝ, 2 * |t - t'| < |t| → ‖Φ t - Φ t'‖ ≤ C * |t - t'| / (1 + |t|) ^ 2)
    (n : ℤ) (a b : ℝ) (h : 2 * |a - b| < |a|) :
    ‖scaledProfile Φ n a - scaledProfile Φ n b‖ ≤
      C * 2 ^ n * (2 ^ n * |a - b|) / (1 + 2 ^ n * |a|) ^ 2 := by
  have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) _
  unfold scaledProfile
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hd : (2 : ℝ) ^ n * a - 2 ^ n * b = 2 ^ n * (a - b) := by ring
  have := hC ((2 : ℝ) ^ n * a) ((2 : ℝ) ^ n * b) (by
    rw [hd, abs_mul, abs_mul, abs_of_pos hp]
    nlinarith)
  rw [hd, abs_mul, abs_mul, abs_of_pos hp] at this
  calc (2 : ℝ) ^ n * ‖Φ ((2 : ℝ) ^ n * a) - Φ ((2 : ℝ) ^ n * b)‖
      ≤ 2 ^ n * (C * (2 ^ n * |a - b|) / (1 + 2 ^ n * |a|) ^ 2) :=
        mul_le_mul_of_nonneg_left this hp.le
    _ = _ := by ring

private lemma integral_scaledProfile (Φ : ℝ → ℂ) (n : ℤ) :
    ∫ a : ℝ, scaledProfile Φ n a = ∫ a : ℝ, Φ a := by
  unfold scaledProfile
  have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) _
  rw [integral_const_mul, Measure.integral_comp_mul_left Φ ((2 : ℝ) ^ n), Complex.real_smul,
    abs_of_pos (inv_pos.2 hp), ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
  simp

private lemma coe_fourierInv_eq_kernelProfile {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ⇑(𝓕⁻ (hc.toSchwartzMap hχ) : 𝓢(ℝ, ℂ)) = kernelProfile χ := by
  funext x
  have h := congrFun (SchwartzMap.fourierInv_coe (hc.toSchwartzMap hχ)) x
  rw [h, fourierInv_apply_eq_integral]
  rfl

private lemma integral_kernelProfile {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (h0 : χ 0 = 0) : ∫ x : ℝ, kernelProfile χ x = 0 := by
  set S := hc.toSchwartzMap hχ with hS
  have h1 : (𝓕 (𝓕⁻ S : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = S := FourierInvPair.fourier_fourierInv_eq S
  have h2 := congrFun (congrArg DFunLike.coe h1) 0
  rw [SchwartzMap.fourier_coe, coe_fourierInv_eq_kernelProfile hχ hc, Real.fourier_real_eq] at h2
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at h2
  rw [h2]
  simp [hS, h0]

private lemma integral_fourierInv_mul_exp (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    ∫ y : ℝ, (𝓕⁻ g : 𝓢(ℝ, ℂ)) (x - y) * Complex.exp (2 * Real.pi * Complex.I * (y * ξ)) =
      g ξ * Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) := by
  have h := integral_sub_left_eq_self
    (fun z : ℝ => (𝓕⁻ g : 𝓢(ℝ, ℂ)) z *
      Complex.exp (2 * Real.pi * Complex.I * ((x - z : ℝ) * ξ))) volume x
  simp only [sub_sub_cancel] at h
  rw [h]
  have h1 : (𝓕 (𝓕⁻ g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = g := FourierInvPair.fourier_fourierInv_eq g
  have h2 := congrFun (congrArg DFunLike.coe h1) ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h2
  have h3 : ∀ z : ℝ, (𝓕⁻ g : 𝓢(ℝ, ℂ)) z *
      Complex.exp (2 * Real.pi * Complex.I * ((x - z : ℝ) * ξ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) *
        (Complex.exp (↑(-2 * Real.pi * z * ξ) * Complex.I) • (𝓕⁻ g : 𝓢(ℝ, ℂ)) z) := by
    intro z
    have e : Complex.exp (2 * Real.pi * Complex.I * ((x - z : ℝ) * ξ)) =
        Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) *
          Complex.exp (↑(-2 * Real.pi * z * ξ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [smul_eq_mul, e]
    ring
  simp only [h3]
  rw [integral_const_mul]
  rw [mul_comm, h2]

/-- Fourier inversion: the kernel reproduces the symbol on plane waves (tex:683-690). -/
theorem integral_multiplierKernel_mul_exp {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (n : ℤ) (x ξ : ℝ) :
    ∫ y : ℝ, multiplierKernel χ n x y * Complex.exp (2 * Real.pi * Complex.I * (y * ξ)) =
      χ ((2 : ℝ) ^ (-n) * ξ) * Complex.exp (2 * Real.pi * Complex.I * (x * ξ)) := by
  have hne : (2 : ℝ) ^ (-n) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hg : ContDiff ℝ ∞ (fun η : ℝ => χ ((2 : ℝ) ^ (-n) * η)) :=
    hχ.comp (contDiff_const.mul contDiff_id)
  have hgc : HasCompactSupport (fun η : ℝ => χ ((2 : ℝ) ^ (-n) * η)) :=
    hc.comp_homeomorph (Homeomorph.mulLeft₀ _ hne)
  have key := integral_fourierInv_mul_exp (hgc.toSchwartzMap hg) x ξ
  rw [show (⇑(𝓕⁻ (hgc.toSchwartzMap hg) : 𝓢(ℝ, ℂ))) = _ from
    coe_fourierInv_eq_kernelProfile hg hgc] at key
  convert key using 3 with y
  · unfold multiplierKernel kernelProfile
    simp only [Complex.ofReal_sub]
  · rfl

private lemma multiplierKernel_eq_scaledProfile {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (n : ℤ) (x y : ℝ) :
    multiplierKernel χ n x y =
      scaledProfile (𝓕⁻ (hc.toSchwartzMap hχ) : 𝓢(ℝ, ℂ)) n (x - y) := by
  rw [multiplierKernel_eq, scaledProfile, coe_fourierInv_eq_kernelProfile hχ hc]
  simp only [Complex.ofReal_zpow, Complex.ofReal_ofNat]

private lemma rpow_one_add_one (a : ℝ) : a ^ ((1 : ℝ) + 1) = a ^ 2 := by
  rw [one_add_one_eq_two, Real.rpow_two]

/-- The kernels `K_n(x,y) = 2ⁿ Φ(2ⁿ(x-y))` form an adapted family with `δ = 1` (tex:684-690). -/
theorem isAdaptedKernelFamily_multiplierKernel {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (h0 : χ 0 = 0) :
    ∃ μ : ℝ, 0 < μ ∧ IsAdaptedKernelFamily μ 1 (multiplierKernel χ) := by
  set Φ : 𝓢(ℝ, ℂ) := 𝓕⁻ (hc.toSchwartzMap hχ) with hΦ
  obtain ⟨B, hB, hBd⟩ := schwartz_decay_two Φ
  obtain ⟨C, hC, hCd⟩ := schwartz_diff_le Φ
  have hprof : ⇑Φ = kernelProfile χ := coe_fourierInv_eq_kernelProfile hχ hc
  have hK := multiplierKernel_eq_scaledProfile hχ hc
  rw [← hΦ] at hK
  have hp : ∀ n : ℤ, (0 : ℝ) < 2 ^ n := fun n => zpow_pos (by norm_num) _
  refine ⟨B + C, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have : Function.uncurry (multiplierKernel χ n) =
        fun q : ℝ × ℝ => scaledProfile Φ n (q.1 - q.2) := by
      funext q; exact hK n q.1 q.2
    rw [this]
    refine Continuous.measurable ?_
    unfold scaledProfile
    exact (continuous_const.mul (Φ.continuous.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))))
  · intro n x y
    rw [hK, rpow_one_add_one]
    refine (scaledProfile_norm_le hBd n (x - y)).trans ?_
    gcongr
    linarith
  · intro n x y y' h
    rw [hK, hK, rpow_one_add_one, Real.rpow_one]
    have := scaledProfile_sub_le hCd n (x - y) (x - y') (by
      rw [show x - y - (x - y') = y' - y by ring, abs_sub_comm]; exact h)
    have e : |x - y - (x - y')| = |y - y'| := by
      rw [show x - y - (x - y') = -(y - y') by ring, abs_neg]
    rw [e] at this
    refine this.trans ?_
    gcongr
    linarith
  · intro n x
    have h1 : ∫ y : ℝ, multiplierKernel χ n x y = ∫ a : ℝ, scaledProfile Φ n a := by
      simp only [hK]
      exact integral_sub_left_eq_self (fun a => scaledProfile Φ n a) volume x
    rw [h1, integral_scaledProfile, hprof]
    exact integral_kernelProfile hχ hc h0
  · intro n x x' y h
    rw [hK, hK, rpow_one_add_one, Real.rpow_one]
    have := scaledProfile_sub_le hCd n (x - y) (x' - y) (by
      rw [show x - y - (x' - y) = x - x' by ring]; exact h)
    have e : |x - y - (x' - y)| = |x - x'| := by
      rw [show x - y - (x' - y) = x - x' by ring]
    rw [e] at this
    refine this.trans ?_
    gcongr
    linarith
  · intro n y
    have h1 : ∫ x : ℝ, multiplierKernel χ n x y = ∫ a : ℝ, scaledProfile Φ n a := by
      simp only [hK]
      exact integral_sub_right_eq_self (fun a => scaledProfile Φ n a) y
    rw [h1, integral_scaledProfile, hprof]
    exact integral_kernelProfile hχ hc h0

end FourierHaarMultipliers
