-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TensorHaarKernel
public import FourierHaarMultipliers.Frozen.MaximalSum
import FourierHaarMultipliers.TransferenceSeries
import FourierHaarMultipliers.HaarBlockEstimates
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The operators `U_𝐧` on `L^p(ℝ^d)`: the Haar side of Theorem T3

Source: tex:728-731 (the operators `ΔH_𝐧` on `𝕋^d`), blueprint section 2
(`docs/BLUEPRINT-PHASE5-2026-12-12.md`). `U_𝐧` is the product operator with factors `ΔH_{n_j}`
if `n_j ≥ 1` and `H_0` if `n_j = 0`. Since `H_0 ΔH_m = ΔH_m` for `m ≤ 0` and `= 0` for `m ≥ 1`,
`U_𝐧 f = ∑_{𝐦⁺ = 𝐧} ΔH_𝐦 f`, and `∑_𝐧 λ(𝐧) U_𝐧 f = ∑_𝐦 λ(𝐦⁺) ΔH_𝐦 f`. The kernels are
invariant under integer translations and live in the unit cube.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ}

/-- The kernel of the averaging operator `H_k`: `2^k 1_{I_k(x)}(y)`. -/
noncomputable def dyadicKernel (k : ℤ) (x y : ℝ) : ℂ :=
  (dyadicInterval k x).indicator (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) y

/-- The kernel of `H_0`: `1` if `y ∈ I_0(x)` and `0` otherwise. -/
noncomputable def unitKernel (x y : ℝ) : ℂ :=
  (dyadicInterval 0 x).indicator (fun _ => (1 : ℂ)) y

/-- `H_0` is the dyadic kernel of generation `0`. -/
theorem unitKernel_eq_dyadicKernel : unitKernel = dyadicKernel 0 := by
  funext x y
  simp only [unitKernel, dyadicKernel, zpow_zero, Complex.ofReal_one]

private theorem mem_dyadicInterval_comm' {n : ℤ} {x y : ℝ} :
    y ∈ dyadicInterval n x ↔ x ∈ dyadicInterval n y := by
  rw [mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq]
  exact eq_comm

/-- The dyadic kernels are symmetric. -/
theorem dyadicKernel_comm (k : ℤ) (x y : ℝ) : dyadicKernel k x y = dyadicKernel k y x := by
  unfold dyadicKernel
  by_cases h : y ∈ dyadicInterval k x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_dyadicInterval_comm'.mp h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h (mem_dyadicInterval_comm'.mpr h'))]

/-- The kernel of `H_0` is symmetric. -/
theorem unitKernel_comm (x y : ℝ) : unitKernel x y = unitKernel y x := by
  simp only [unitKernel_eq_dyadicKernel, dyadicKernel_comm 0 x y]

private theorem measurableSet_mem_dyadicInterval' (n : ℤ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ dyadicInterval n p.1} := by
  simp only [mem_dyadicInterval_iff_floor_eq]
  exact measurableSet_eq_fun
    (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    (Int.measurable_floor.comp (measurable_const.mul measurable_fst))

/-- The dyadic kernels are jointly measurable. -/
theorem measurable_dyadicKernel (k : ℤ) : Measurable (Function.uncurry (dyadicKernel k)) := by
  have : Function.uncurry (dyadicKernel k) =
      {p : ℝ × ℝ | p.2 ∈ dyadicInterval k p.1}.indicator
        (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) := by
    funext p
    rfl
  rw [this]
  exact measurable_const.indicator (measurableSet_mem_dyadicInterval' k)

/-- The rows of a dyadic kernel have `L¹` norm `1`. -/
theorem lintegral_enorm_dyadicKernel (k : ℤ) (x : ℝ) :
    ∫⁻ y, ‖dyadicKernel k x y‖ₑ = 1 := by
  have : ∀ y, ‖dyadicKernel k x y‖ₑ =
      (dyadicInterval k x).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ k)) y := by
    intro y
    unfold dyadicKernel
    by_cases h : y ∈ dyadicInterval k x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (zpow_pos (by norm_num) _).le]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  simp only [this]
  rw [lintegral_indicator (measurableSet_dyadicInterval _ _), setLIntegral_const,
    volume_dyadicInterval, ← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num)]
  simp

/-- The dyadic kernels are of Schur class. -/
theorem isSchurKernel_dyadicKernel (k : ℤ) : IsSchurKernel (dyadicKernel k) :=
  ⟨measurable_dyadicKernel k, 1, ENNReal.one_ne_top,
    fun x => (lintegral_enorm_dyadicKernel k x).le, fun y => by
      simp only [dyadicKernel_comm k _ y, lintegral_enorm_dyadicKernel]
      exact le_rfl⟩

/-- The kernel of `H_0` is of Schur class. -/
theorem isSchurKernel_unitKernel : IsSchurKernel unitKernel := by
  rw [unitKernel_eq_dyadicKernel]; exact isSchurKernel_dyadicKernel 0

private theorem volume_real_dyadicInterval' (n : ℤ) (x : ℝ) :
    volume.real (dyadicInterval n x) = (2 : ℝ) ^ (-n) := by
  rw [measureReal_def, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity)]

/-- `E_m` applied to the `k`-th dyadic kernel is the kernel of generation `min m k`. -/
theorem avg_dyadicKernel (m k : ℤ) (x z : ℝ) :
    (2 : ℝ) ^ m • (∫ u in dyadicInterval m x, dyadicKernel k u z) =
      dyadicKernel (min m k) x z := by
  have e1 : ∀ u, dyadicKernel k u z = (dyadicInterval k z).indicator
      (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) u := fun u => by
    rw [dyadicKernel_comm]; rfl
  simp only [e1]
  rw [setIntegral_indicator (measurableSet_dyadicInterval _ _), setIntegral_const]
  have hc : ∀ n : ℤ, (2 : ℂ) ^ n ≠ 0 := fun n => zpow_ne_zero n two_ne_zero
  rcases le_total m k with hmk | hkm
  · rw [min_eq_left hmk]
    by_cases hz : z ∈ dyadicInterval m x
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = dyadicInterval k z := by
        apply Set.inter_eq_right.mpr
        have := dyadicInterval_subset_of_le hmk z
        rwa [dyadicInterval_eq_of_mem hz] at this
      rw [hI, volume_real_dyadicInterval']
      unfold dyadicKernel
      rw [Set.indicator_of_mem hz]
      simp only [Complex.real_smul]
      push_cast
      rw [zpow_neg, inv_mul_cancel₀ (hc k), mul_one]
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u ⟨hu1, hu2⟩ => hz ?_
        have h3 : u ∈ dyadicInterval m z :=
          dyadicInterval_subset_of_le hmk z
            (dyadicInterval_eq_of_mem hu2 ▸ mem_dyadicInterval_self k u)
        rw [← dyadicInterval_eq_of_mem hu1, dyadicInterval_eq_of_mem h3]
        exact mem_dyadicInterval_self m z
      rw [hI]
      unfold dyadicKernel
      rw [Set.indicator_of_notMem hz]
      simp
  · rw [min_eq_right hkm]
    by_cases hz : z ∈ dyadicInterval k x
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = dyadicInterval m x := by
        apply Set.inter_eq_left.mpr
        have := dyadicInterval_subset_of_le hkm x
        have hz' : x ∈ dyadicInterval k z := mem_dyadicInterval_comm'.mp hz
        rwa [dyadicInterval_eq_of_mem hz'] at this
      rw [hI, volume_real_dyadicInterval']
      unfold dyadicKernel
      rw [Set.indicator_of_mem hz]
      simp only [Complex.real_smul]
      push_cast
      rw [zpow_neg, mul_inv_cancel_left₀ (hc m)]
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u ⟨hu1, hu2⟩ => hz ?_
        have h3 : u ∈ dyadicInterval k x := dyadicInterval_subset_of_le hkm x hu1
        rw [← dyadicInterval_eq_of_mem h3, dyadicInterval_eq_of_mem hu2]
        exact mem_dyadicInterval_self k z
      rw [hI]
      unfold dyadicKernel
      rw [Set.indicator_of_notMem hz]
      simp

/-- The columns of a dyadic kernel are integrable. -/
theorem integrable_dyadicKernel (k : ℤ) (z : ℝ) : Integrable fun u => dyadicKernel k u z := by
  have e1 : ∀ u, dyadicKernel k u z = (dyadicInterval k z).indicator
      (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) u := fun u => by
    rw [dyadicKernel_comm]; rfl
  simp only [e1]
  refine (integrable_indicator_iff (measurableSet_dyadicInterval _ _)).mpr
    (integrableOn_const ?_)
  rw [volume_dyadicInterval]
  exact ENNReal.ofReal_ne_top

/-- `ΔH_n = H_n - H_{n-1}` at the level of kernels. -/
theorem haarKernel_eq_dyadicKernel (n : ℤ) (x y : ℝ) :
    haarKernel n x y = dyadicKernel n x y - dyadicKernel (n - 1) x y := rfl

/-- `H_0 ΔH_a = ΔH_a` for `a ≤ 0` and `0` for `a ≥ 1`, at the level of kernels. -/
theorem kernelComp_unitKernel_haarKernel (a : ℤ) (x z : ℝ) :
    kernelComp unitKernel (haarKernel a) x z = if a ≤ 0 then haarKernel a x z else 0 := by
  unfold kernelComp
  have e : ∀ y, unitKernel x y * haarKernel a y z =
      (dyadicInterval 0 x).indicator (fun y => haarKernel a y z) y := by
    intro y
    unfold unitKernel
    by_cases h : y ∈ dyadicInterval 0 x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  simp only [e]
  rw [integral_indicator (measurableSet_dyadicInterval _ _)]
  have h1 : (2 : ℝ) ^ (0 : ℤ) • (∫ u in dyadicInterval 0 x, haarKernel a u z) =
      dyadicKernel (min 0 a) x z - dyadicKernel (min 0 (a - 1)) x z := by
    simp only [haarKernel_eq_dyadicKernel]
    rw [integral_sub (integrable_dyadicKernel a z).integrableOn
      (integrable_dyadicKernel (a - 1) z).integrableOn, smul_sub, avg_dyadicKernel,
      avg_dyadicKernel]
  rw [zpow_zero, one_smul] at h1
  rw [h1]
  split_ifs with h
  · rw [min_eq_right h, min_eq_right (by omega : a - 1 ≤ 0), haarKernel_eq_dyadicKernel]
  · rw [min_eq_left (by omega : 0 ≤ a), min_eq_left (by omega : 0 ≤ a - 1), sub_self]


/-- The one-variable kernel of the operator `U_n` on the torus side: `H_0` for `n = 0` and `ΔH_n`
for `n ≥ 1`. -/
noncomputable def torusLineKernel (n : ℕ) : ℝ → ℝ → ℂ :=
  if n = 0 then unitKernel else haarKernel n

/-- `U_0` has the kernel of `H_0`. -/
theorem torusLineKernel_zero : torusLineKernel 0 = unitKernel := by simp [torusLineKernel]

/-- `U_n` has the kernel of `ΔH_n` for `n ≠ 0`. -/
theorem torusLineKernel_of_ne_zero {n : ℕ} (hn : n ≠ 0) : torusLineKernel n = haarKernel n := by
  simp [torusLineKernel, hn]

/-- The kernels of the operators `U_n` are of Schur class. -/
theorem isSchurKernel_torusLineKernel (n : ℕ) : IsSchurKernel (torusLineKernel n) := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero]; exact isSchurKernel_unitKernel
  · rw [torusLineKernel_of_ne_zero hn]; exact isSchurKernel_haarKernel _

/-- The kernels of the operators `U_n` are symmetric. -/
theorem torusLineKernel_comm (n : ℕ) (x y : ℝ) :
    torusLineKernel n x y = torusLineKernel n y x := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero]; exact unitKernel_comm x y
  · rw [torusLineKernel_of_ne_zero hn]; exact haarKernel_comm _ x y

/-- The kernels of the operators `U_n` are real. -/
theorem conj_torusLineKernel (n : ℕ) (x y : ℝ) :
    conj (torusLineKernel n x y) = torusLineKernel n x y := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero]
    unfold unitKernel
    by_cases h : y ∈ dyadicInterval 0 x
    · simp only [Set.indicator_of_mem h, map_one]
    · simp only [Set.indicator_of_notMem h, map_zero]
  · rw [torusLineKernel_of_ne_zero hn]
    unfold haarKernel
    simp only [map_sub]
    have h1 : ∀ (s : Set ℝ) (c : ℝ), conj (s.indicator (fun _ => ((c : ℝ) : ℂ)) y) =
        s.indicator (fun _ => ((c : ℝ) : ℂ)) y := by
      intro s c
      by_cases h : y ∈ s
      · simp only [Set.indicator_of_mem h, Complex.conj_ofReal]
      · simp only [Set.indicator_of_notMem h, map_zero]
    rw [h1, h1]

/-- `U_n ΔH_a = ΔH_a` if `a⁺ = n` and `0` otherwise, for kernels. -/
theorem kernelComp_torusLineKernel_haarKernel (n : ℕ) (a : ℤ) (x z : ℝ) :
    kernelComp (torusLineKernel n) (haarKernel a) x z =
      if a.toNat = n then haarKernel a x z else 0 := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero, kernelComp_unitKernel_haarKernel]
    simp only [Int.toNat_eq_zero]
  · rw [torusLineKernel_of_ne_zero hn, kernelComp_haarKernel]
    have : ((n : ℤ) = a) ↔ a.toNat = n := by omega
    simp only [this]

/-- The operator `U_𝐧` on `L^p(ℝ^d)`: the product of `H_0` and `ΔH_n`. -/
noncomputable def haarPlusL (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : Fin d → ℕ) :
    LpSpace d p →L[ℂ] LpSpace d p := tensorL p fun j => torusLineKernel (n j)

/-- `𝐦 ↦ 𝐦^+`. -/
def posPart (m : Fin d → ℤ) : Fin d → ℕ := fun j => (m j).toNat

section HaarPlus

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `U_𝐧 ΔH_𝐚 = ΔH_𝐚` if `𝐚⁺ = 𝐧` and `0` otherwise. -/
theorem haarPlusL_haarL (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ) (a : Fin d → ℤ)
    (f : LpSpace d p) :
    haarPlusL p n (haarL p a f) = if posPart a = n then haarL p a f else 0 := by
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) := fun j => isSchurKernel_torusLineKernel _
  have hl : ∀ j, IsSchurKernel (haarKernel (a j)) := fun j => isSchurKernel_haarKernel _
  unfold haarPlusL haarL
  rw [tensorL_comp hp hp' hk hl]
  split_ifs with h
  · have : (fun j => kernelComp (torusLineKernel (n j)) (haarKernel (a j))) =
        fun j => haarKernel (a j) := by
      funext j x z
      rw [kernelComp_torusLineKernel_haarKernel]
      have hj : (a j).toNat = n j := congrFun h j
      simp only [hj, ↓reduceIte]
    rw [this]
  · obtain ⟨j, hj⟩ : ∃ j, (a j).toNat ≠ n j := by
      by_contra hcon
      exact h (funext fun j => by_contra fun hj => hcon ⟨j, hj⟩)
    have hs : ∀ j, IsSchurKernel (kernelComp (torusLineKernel (n j)) (haarKernel (a j))) :=
      fun j => (hk j).kernelComp (hl j)
    refine Lp.ext ?_
    refine (coeFn_tensorL hp hp' hs f).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    refine Filter.Eventually.of_forall fun x => ?_
    unfold tensorIntegral
    have : ∀ y : Fin d → ℝ, (∏ j', kernelComp (torusLineKernel (n j')) (haarKernel (a j'))
        (x j') (y j')) * f y = 0 := fun y => by
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      rw [kernelComp_torusLineKernel_haarKernel]
      simp only [hj, ↓reduceIte]
    simp only [this, integral_zero]
    rfl

/-- `U_𝐧 f = ∑_{𝐚⁺ = 𝐧} ΔH_𝐚 f`. -/
theorem hasSum_haarPlusL_fiber (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ) (f : LpSpace d p) :
    HasSum (fun a : Fin d → ℤ => if posPart a = n then haarL p a f else 0)
      (haarPlusL p n f) := by
  have := (haarPlusL p n).hasSum (hasSum_haarL hp hp' f)
  simpa only [haarPlusL_haarL hp hp'] using this

/-- `∑_𝐧 λ(𝐧) U_𝐧 f = ∑_𝐚 λ(𝐚⁺) ΔH_𝐚 f`. -/
theorem hasSum_smul_haarPlusL (hp : 1 < p) (hp' : p < ⊤) (lam : (Fin d → ℕ) → ℂ)
    (f : LpSpace d p) (hs : Summable fun m : Fin d → ℤ => lam (posPart m) • haarL p m f) :
    HasSum (fun n => lam n • haarPlusL p n f)
      (∑' m : Fin d → ℤ, lam (posPart m) • haarL p m f) := by
  have h0 := hs.hasSum
  let e := Equiv.sigmaFiberEquiv (posPart (d := d))
  have h1 : HasSum ((fun m : Fin d → ℤ => lam (posPart m) • haarL p m f) ∘ e)
      (∑' m : Fin d → ℤ, lam (posPart m) • haarL p m f) := (e.hasSum_iff).mpr h0
  refine h1.sigma fun n => ?_
  have h2 := hasSum_haarPlusL_fiber hp hp' n f
  have h3 : HasSum (fun c : {m : Fin d → ℤ // posPart m = n} => haarL p c.1 f)
      (haarPlusL p n f) := by
    have h5 : HasSum ((fun m => haarL p m f) ∘
        ((↑) : {m : Fin d → ℤ | posPart m = n} → _)) (haarPlusL p n f) := by
      rw [hasSum_subtype_iff_indicator]
      convert h2 using 1
      funext a
      by_cases h : posPart a = n <;> simp [Set.indicator, h]
    exact h5
  have h4 := h3.const_smul (lam n)
  convert h4 using 1
  funext c
  have : posPart c.1 = n := c.2
  simp only [Function.comp, e, Equiv.sigmaFiberEquiv_apply, this]


/-- `∑_𝐧 λ(𝐧) U_𝐧 f = ∑_𝐚 λ(𝐚⁺) ΔH_𝐚 f` for `|λ| ≤ 1`. -/
theorem hasSum_smul_haarPlusL_of_norm_le (hp : 1 < p) (hp' : p < ⊤)
    {lam : (Fin d → ℕ) → ℂ} (hlam : ∀ n, ‖lam n‖ ≤ 1) (f : LpSpace d p) :
    HasSum (fun n => lam n • haarPlusL p n f)
      (∑' m : Fin d → ℤ, lam (posPart m) • haarL p m f) := by
  obtain ⟨C, -, hC⟩ := norm_tsum_smul_haarL_le d hp hp'
  exact hasSum_smul_haarPlusL hp hp' lam f (hC (fun m => lam (posPart m)) (fun m => hlam _) f).1

/-- `∑_𝐧 U_𝐧 f = f` for `1 < p < ∞`. -/
theorem hasSum_haarPlusL (hp : 1 < p) (hp' : p < ⊤) (f : LpSpace d p) :
    HasSum (fun n => haarPlusL p n f) f := by
  have h := hasSum_smul_haarPlusL_of_norm_le hp hp' (lam := fun _ => 1) (fun _ => by simp) f
  simp only [one_smul] at h
  rwa [(hasSum_haarL hp hp' f).tsum_eq] at h

/-- `U_𝐦 U_𝐧 = δ_{𝐦𝐧} U_𝐧` on `L^p(ℝ^d)`. -/
theorem haarPlusL_haarPlusL (hp : 1 < p) (hp' : p < ⊤) (m n : Fin d → ℕ) (f : LpSpace d p) :
    haarPlusL p m (haarPlusL p n f) = if m = n then haarPlusL p n f else 0 := by
  have h := (haarPlusL p m).hasSum (hasSum_haarPlusL_fiber hp hp' n f)
  have key : ∀ a : Fin d → ℤ, haarPlusL p m (if posPart a = n then haarL p a f else 0) =
      if posPart a = n then (if posPart a = m then haarL p a f else 0) else 0 := by
    intro a
    by_cases h1 : posPart a = n
    · simp only [h1, ↓reduceIte, haarPlusL_haarL hp hp']
    · simp only [h1, ↓reduceIte, map_zero]
  simp only [key] at h
  split_ifs with hmn
  · subst hmn
    have e : (fun b : Fin d → ℤ => if posPart b = m then
        (if posPart b = m then haarL p b f else 0) else 0) =
        fun a => if posPart a = m then haarL p a f else 0 := by
      funext a
      by_cases h1 : posPart a = m <;> simp [h1]
    rw [e] at h
    exact h.unique (hasSum_haarPlusL_fiber hp hp' m f)
  · have h0 : ∀ a : Fin d → ℤ, (if posPart a = n then
        (if posPart a = m then haarL p a f else 0) else 0) = 0 := by
      intro a
      by_cases h1 : posPart a = n
      · have h3 : n ≠ m := fun h2 => hmn h2.symm
        simp only [h1, h3, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
    simp only [h0] at h
    exact h.unique hasSum_zero

omit [Fact (1 ≤ p)] in
/-- The product integral with real kernels commutes with conjugation. -/
theorem tensorIntegral_torusLineKernel_conj (n : Fin d → ℕ) (g : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    tensorIntegral (fun j => torusLineKernel (n j)) (fun y => conj (g y)) x =
      conj (tensorIntegral (fun j => torusLineKernel (n j)) g x) := by
  unfold tensorIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_mul, map_prod, conj_torusLineKernel]

/-- On `L^p ∩ L^2` the operators of `L^p` and of `L^2` agree. -/
theorem coeFn_haarPlusL_of_memLp_two (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ)
    (f : LpSpace d p) (hf : MemLp f 2 volume) :
    haarPlusL p n f =ᵐ[volume] haarPlusL 2 n (hf.toLp f) := by
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) := fun j => isSchurKernel_torusLineKernel _
  refine (coeFn_tensorL hp hp' hk f).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (coeFn_tensorL ENNReal.one_lt_two (by simp : (2 : ℝ≥0∞) < ⊤) hk _).symm
  rw [tensorIntegral_congr_ae _ (MemLp.coeFn_toLp hf).symm]

/-- `U_𝐧` is self-adjoint for the pairing `∫ f ḡ` on `L^p ∩ L^2`. -/
theorem integral_haarPlusL_mul_conj (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ)
    (f g : LpSpace d p) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, haarPlusL p n f x * conj (g x) = ∫ x, f x * conj (haarPlusL p n g x) := by
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) := fun j => isSchurKernel_torusLineKernel _
  set f₂ : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := hf.toLp f with hf₂
  have hgs : MemLp (fun x => conj (g x)) 2 volume := hg.star
  set g₂ : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := hgs.toLp _ with hg₂
  have e1 : ∫ x, haarPlusL p n f x * conj (g x) = ∫ x, haarPlusL 2 n f₂ x * g₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_haarPlusL_of_memLp_two hp hp' n f hf, MemLp.coeFn_toLp hgs] with x h1 h2
    rw [h1, h2]
  have e2 := integral_tensorL_mul (p := (2 : ℝ≥0∞)) (p' := 2) ENNReal.one_lt_two
    (by simp : (2 : ℝ≥0∞) < ⊤) hk f₂ g₂
  have hT : (fun j (x y : ℝ) => torusLineKernel (n j) y x) = fun j => torusLineKernel (n j) := by
    funext j x y; exact torusLineKernel_comm _ _ _
  rw [hT] at e2
  have e3 : ∀ᵐ x, haarPlusL 2 n g₂ x = conj (haarPlusL p n g x) := by
    filter_upwards [coeFn_tensorL ENNReal.one_lt_two (by simp : (2 : ℝ≥0∞) < ⊤) hk g₂,
      coeFn_tensorL hp hp' hk g] with x h1 h2
    have : tensorIntegral (fun j => torusLineKernel (n j)) g₂ x =
        tensorIntegral (fun j => torusLineKernel (n j)) (fun y => conj (g y)) x := by
      rw [tensorIntegral_congr_ae _ (MemLp.coeFn_toLp hgs)]
    change tensorL 2 _ g₂ x = _
    rw [h1, this, tensorIntegral_torusLineKernel_conj, ← h2]
    rfl
  have e4 : ∫ x, f₂ x * haarPlusL 2 n g₂ x = ∫ x, f x * conj (haarPlusL p n g x) := by
    refine integral_congr_ae ?_
    filter_upwards [e3, MemLp.coeFn_toLp hf] with x h1 h2
    rw [h1, h2]
  rw [e1, ← e4]
  exact e2

end HaarPlus


/-- `I_0(x) = [0,1)` for `x ∈ [0,1)`. -/
theorem dyadicInterval_zero_of_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicInterval 0 x = Set.Ico 0 1 := by
  rw [dyadicInterval_eq, dyadicLeft_eq]
  have : ⌊x⌋ = 0 := by
    rw [Int.floor_eq_iff]; simpa using hx
  simp only [zpow_zero, one_mul, neg_zero, this, Int.cast_zero, mul_zero, zero_add]

/-- `I_m(x) ⊆ [0,1)` for `x ∈ [0,1)`, `m ≥ 0`. -/
theorem dyadicInterval_subset_Ico {m : ℤ} (hm : 0 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicInterval m x ⊆ Set.Ico 0 1 := by
  rw [← dyadicInterval_zero_of_mem hx]
  exact dyadicInterval_subset_of_le hm x

/-- Dyadic intervals of generation `m ≥ 0` are invariant under integer translation. -/
theorem mem_dyadicInterval_add_intCast {m : ℤ} (hm : 0 ≤ m) {x y : ℝ} (a : ℤ) :
    y + a ∈ dyadicInterval m (x + a) ↔ y ∈ dyadicInterval m x := by
  rw [mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
  have h : ∀ t : ℝ, (2 : ℝ) ^ (k : ℤ) * (t + a) =
      (2 : ℝ) ^ (k : ℤ) * t + ((2 ^ k * a : ℤ) : ℝ) := by
    intro t
    simp only [zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  rw [h, h, Int.floor_add_intCast, Int.floor_add_intCast]
  exact add_left_inj _

/-- The dyadic kernels of generation `k ≥ 0` are invariant under integer translation. -/
theorem dyadicKernel_add_intCast {k : ℤ} (hk : 0 ≤ k) (x y : ℝ) (a : ℤ) :
    dyadicKernel k (x + a) (y + a) = dyadicKernel k x y := by
  unfold dyadicKernel
  by_cases h : y ∈ dyadicInterval k x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_dyadicInterval_add_intCast hk a).mpr h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h ((mem_dyadicInterval_add_intCast hk a).mp h'))]

/-- The kernels of `U_n` are invariant under integer translation. -/
theorem torusLineKernel_add_intCast (n : ℕ) (x y : ℝ) (a : ℤ) :
    torusLineKernel n (x + a) (y + a) = torusLineKernel n x y := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero, unitKernel_eq_dyadicKernel]
    exact dyadicKernel_add_intCast le_rfl x y a
  · rw [torusLineKernel_of_ne_zero hn, haarKernel_eq_dyadicKernel, haarKernel_eq_dyadicKernel,
      dyadicKernel_add_intCast (by omega) x y a,
      dyadicKernel_add_intCast (by omega : (0 : ℤ) ≤ (n : ℤ) - 1) x y a]

/-- The kernel of `U_n` is supported in the unit interval when `x ∈ [0,1)`. -/
theorem torusLineKernel_eq_zero_of_notMem (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∉ Set.Ico (0 : ℝ) 1) : torusLineKernel n x y = 0 := by
  by_cases hn : n = 0
  · rw [hn, torusLineKernel_zero]
    unfold unitKernel
    rw [dyadicInterval_zero_of_mem hx, Set.indicator_of_notMem hy]
  · rw [torusLineKernel_of_ne_zero hn, haarKernel_eq_dyadicKernel]
    have h1 : y ∉ dyadicInterval ((n : ℤ) - 1) x := fun h =>
      hy (dyadicInterval_subset_Ico (by omega) hx h)
    have h2 : y ∉ dyadicInterval (n : ℤ) x := fun h => h1 (dyadicInterval_subset _ _ h)
    unfold dyadicKernel
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]

end FourierHaarMultipliers
