# PROPOSAL — Phase 1 freeze batch (2026-12-11)

Proposed first frozen surface for the formalization, per
[docs/ARCHITECTURE.md](ARCHITECTURE.md) Phase 1. Author approval of the
**exact commands below** is requested before any file is placed under
`FourierHaarMultipliers/Frozen/` and pinned in `docs/frozen-anchors.json`.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.

Contents of the batch:

| # | Declaration | Kind | Source pin | Initial state |
|---|---|---|---|---|
| 1 | `dyadicLeft`, `dyadicInterval` | defs | tex:285-290 | frozen definition |
| 2 | `maximalFunction` (`M_q`) | def | tex:381-385 | frozen definition |
| 3 | `IsAdaptedKernelFamily` (K1–K4) | structure (Prop) | tex:265-276 | pinned by signature hash (structure manifest) |
| 4 | `transitionKernel` (`K_{h,n}`) | def | tex:301-309 | frozen definition |
| 5 | `transitionKernel_lintegral_le` (Lemma 2.3 `pointwise`) | theorem | tex:405-414, 460-467 | `DRAFT_SORRY`, quarantined |

Carrier/convention rulings embodied below (flagged for explicit approval;
numbering R1–R5 follows the independent audit):

- **R1** Half-open dyadic intervals `[k·2^{-n}, (k+1)·2^{-n})` on the
  standard grid (forced by "unique … containing x", tex:289).
- **R2** ℂ-valued kernels and functions (enlarges the hypothesis class; the
  source's applications are real and embed).
- **R3** Joint measurability of each kernel `K n` (reading of
  "K_n ∈ L^∞(ℝ²)", tex:266-268) with pointwise-everywhere K1)–K4); the
  intended applications (tex:677-689, tex:767-796) use continuous kernels, so
  this strengthened reading costs nothing there; an a.e.-defined kernel would
  later need a representative lemma.
- **R4** `ℝ≥0∞`-valued maximal function via `lintegral`; the source's "for
  every g ∈ L^q_loc for which the RHS is finite" is stated as an
  unconditional `ℝ≥0∞` inequality, which implies it (non-L^q_loc `g` have
  `M_q g x = ⊤`).
- **R5** `maximalFunction` is defined literally for every real `q` though the
  source restricts to `1 ≤ q < ∞`; no fallback branch, and only `q > 1` is
  ever consumed.
- Explicit decay rate `γ = 2^{-min{δ/2, 1, (q-1)/q}}` from the lemma's final
  sentence; `q'δ ≥ 2` rendered as `2*(q-1) ≤ δ*q`; constant `C` depends only
  on `(μ, δ, q)` and precedes `K`, `g`, `n`, `h`, `x`.
- The secondary conclusion of Lemma 2.3 (`|T_{h,n}g| ≲ γ^{|h|}M_q g`) is not
  part of this freeze; it will be an ordinary corollary once `ΔH_n` and
  `𝒰_n` exist (Phase 2/3).

The commands below are copied verbatim from the elaborated probe
(`lake env lean` reports only the intended `sorry` warning). Independent
statement audit: [docs/AUDIT-PHASE1-2026-12-11.md](AUDIT-PHASE1-2026-12-11.md).

```lean
namespace FourierHaarMultipliers

/-- Left endpoint of the dyadic interval of generation `n` containing `x`. -/
noncomputable def dyadicLeft (n : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-n) * (⌊(2 : ℝ) ^ n * x⌋ : ℝ)

/-- The dyadic interval of generation `n ∈ ℤ` containing `x`: the unique
half-open interval `[k 2^{-n}, (k+1) 2^{-n})`, `k ∈ ℤ`, containing `x`
(tex:285-290). -/
noncomputable def dyadicInterval (n : ℤ) (x : ℝ) : Set ℝ :=
  Set.Ico (dyadicLeft n x) (dyadicLeft n x + (2 : ℝ) ^ (-n))

/-- The maximal function `M_q` (tex:381-385): supremum of `q`-averages of
`‖g‖` over open intervals containing `x`, valued in `ℝ≥0∞`. For `q = 1` this
is the Hardy–Littlewood maximal function `M`. -/
noncomputable def maximalFunction (q : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q)

/-- Conditions K1)–K4) of tex:265-276: a family `K n` of kernels at dyadic
scale `2^n` with size constant `μ` and smoothness exponent `δ`. `norm_le` is
K1); `norm_sub_snd_le` is K2); `integral_snd_eq_zero` is K3); the remaining
two fields are the non-symmetric half of K4) (K1) interchanged is K1)
itself). -/
structure IsAdaptedKernelFamily (μ δ : ℝ) (K : ℤ → ℝ → ℝ → ℂ) : Prop where
  measurable : ∀ n, Measurable (Function.uncurry (K n))
  norm_le : ∀ n (x y : ℝ),
    ‖K n x y‖ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  norm_sub_snd_le : ∀ n (x y y' : ℝ), 2 * |y - y'| < |x - y| →
    ‖K n x y - K n x y'‖ ≤
      μ * 2 ^ n * (2 ^ n * |y - y'|) ^ δ / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  integral_snd_eq_zero : ∀ n (x : ℝ), ∫ y, K n x y = 0
  norm_sub_fst_le : ∀ n (x x' y : ℝ), 2 * |x - x'| < |x - y| →
    ‖K n x y - K n x' y‖ ≤
      μ * 2 ^ n * (2 ^ n * |x - x'|) ^ δ / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  integral_fst_eq_zero : ∀ n (y : ℝ), ∫ x, K n x y = 0

/-- The transition kernel `K_{h,n}(x,t)` of tex:301-309: the kernel of
`ΔH_n ∘ 𝒰_{n+h}`, namely the difference of the averages of `K_{n+h}(·,t)`
over `I_n(x)` and over `I_{n-1}(x)`. -/
noncomputable def transitionKernel (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (x t : ℝ) : ℂ :=
  (2 : ℝ) ^ n • (∫ u in dyadicInterval n x, K (n + h) u t) -
    (2 : ℝ) ^ (n - 1) • (∫ u in dyadicInterval (n - 1) x, K (n + h) u t)

/-- Lemma 2.3 (`pointwise`, tex:405-414), the key lemma of the paper:
`∫ |K_{h,n}(x,t)| |g(t)| dt ≲ γ^{|h|} M_q(g)(x)` with
`γ = 2^{-min{δ/2, 1, 1/q'}}`, uniformly over kernels satisfying K1)–K4) with
constants `(μ, δ)`, over `g`, and over `n, h ∈ ℤ`, `x ∈ ℝ`. The hypothesis
`2(q-1) ≤ δq` is `q'δ ≥ 2` of the source; `(q-1)/q` is `1/q'`. -/
theorem transitionKernel_lintegral_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            (∫⁻ t, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x := by
  sorry

end FourierHaarMultipliers
```
