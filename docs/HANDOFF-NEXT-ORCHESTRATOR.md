> **SUPERSEDED 2026-12-12.** Phase 1 is sealed. Current state:
> [HANDOFF-PHASE3-2026-12-12.md](HANDOFF-PHASE3-2026-12-12.md). Kept for its
> interface notes and seal procedure, which are still valid.

# Handoff — resume point for the next orchestrator (written 2026-12-12)

Campaign: formalize `Fourier_Haar_Multiplers.tex` (Kamont–Karagulyan–Lacey,
*On maximal Fourier multipliers over dyadic blocks*), Phase 1 = Lemma 2.3
("pointwise", tex:405-414, proof tex:415-458). Read AGENTS.md first; its rules
are unchanged. This file tells you exactly where the campaign stands and what
to do next. The previous orchestrator's worker wave was interrupted by an API
rate limit; everything landed on disk is verified, everything missing is
specified below.

## Current state (all verified on disk as of this handoff)

- Toolchain: Lean 4.36.0 + Mathlib v4.36.0, module system. `lake build
  FourierHaarMultipliers` (root) — **builds clean**.
- Frozen anchors (docs/frozen-anchors.json, sha256 recorded in DEPGRAPH.md
  header): 4 SEALED definitions (dyadicLeft, dyadicInterval, maximalFunction,
  transitionKernel) + 1 DRAFT_SORRY theorem anchor
  `FourierHaarMultipliers.transitionKernel_lintegral_le`
  (Frozen/PointwiseLemma.lean, provider
  `FourierHaarMultipliers/Internal/PointwiseLemma.lean`, currently an empty
  stub). Quarantine: the root module imports NEITHER Frozen.PointwiseLemma nor
  Internal.PointwiseLemma; keep it that way until the seal.
- Structure pin: `IsAdaptedKernelFamily` in KernelFamily.lean, pinned in
  docs/frozen-structures.json.
- All five guards GREEN (run them before and after every landing):
  ```
  python3 ~/.claude/skills/lean-orchestrator/scripts/check_frozen_anchors.py --manifest docs/frozen-anchors.json --root .
  python3 scripts/frozen_abi.py --verify docs/frozen-anchors.json
  python3 scripts/frozen_structures.py
  python3 scripts/frozen_seal_integrity.py
  python3 scripts/docstring_xref.py
  ```
- Dependency graph PUBLISHED: DEPGRAPH.md (25 nodes, 64 edges) +
  DEPGRAPH_COVERAGE.md (41 items), slice-reviewed
  (reviewer-slice-s2-2026-12-12) and globally reviewed PASS
  (reviewer-global-2026-12-12, docs/GLOBAL-REVIEW-2026-12-12.md). Lint
  command now that Lean statuses are being updated (note: NO
  `--require-initial-lean-status` anymore):
  ```
  python3 scripts/proof_depgraph.py --db DEPGRAPH.md --manifest DEPGRAPH_COVERAGE.md \
    --source-root . --require-reviewed --require-complete-coverage \
    --require-all-reachable --check
  ```
  (add `--write-dashboard` to regenerate the dashboard after edits).
- Git: repo is initialized but NOTHING is committed. Do not commit unless the
  user asks; attribution line for any commit:
  `Co-Authored-By: Claude Fable 5 <noreply@anthropic.com>`.

## Graph status: 16/25 nodes PROVED, 9 remaining

PROVED (sorry-free, orchestrator-verified builds, axioms =
propext/Classical.choice/Quot.sound only; LEAN_REF on each node in
DEPGRAPH.md):

| Node | Lean |
|---|---|
| d-dyadic-left, d-dyadic-interval, d-maximal-function, d-transition-kernel | sealed frozen defs |
| d-kernel-conditions | `IsAdaptedKernelFamily` (KernelFamily.lean) |
| d-near-field, d-grid-distance, e-farcond | NearField.lean (`nearField`, `gridDist`, `farcond`) |
| e-osc | KernelEstimates.lean `norm_transitionKernel_le_of_osc` (∀-form) |
| e-trivbd | KernelEstimates.lean `norm_transitionKernel_le` (≤ 2μ·2^(n+h)) |
| e-u2 | KernelEstimates.lean `IsAdaptedKernelFamily.norm_sub_snd_le_rpow` / `.norm_sub_fst_le_rpow` (constant (1+2^(1+δ))μ) |
| s-approx-id | ApproxIdentity.lean `lintegral_enorm_mul_decay_le_maximalFunction` |
| s-mq-mono | MaximalFunctionAPI.lean `maximalFunction_one_le` |
| s-annuli | Annuli.lean `lintegral_eq_nearField_add_tsum_annuli` + `nearFieldDilate` API |
| e-y12 | FarFieldBounds.lean `norm_transitionKernel_le_farField_of_nonneg` |
| e-y14 | FarFieldBounds.lean `norm_transitionKernel_le_farField_of_neg` |

NOT_STARTED (the remaining work, in dependency order):

1. **e-y22, s-grid-endpoints, e-y13** → new file
   `FourierHaarMultipliers/KernelGridBound.lean` (worker brief below; a
   previous worker died during Mathlib exploration, NO file was written).
2. **s-dn-count** → new file `FourierHaarMultipliers/GridCounting.lean`
   (same: no file exists).
3. **s-y15a, s-y15, s-y7, s-u56 + root assembly** → the provider
   `FourierHaarMultipliers/Internal/PointwiseLemma.lean` (wave 3 below).
4. **l-pointwise** → seal the frozen anchor (procedure below).

## Key interfaces a resuming agent must know (all public, all landed)

- `dyadicInterval n x = Set.Ico (dyadicLeft n x) (dyadicLeft n x + 2^(-n))`;
  `volume_dyadicInterval = ofReal (2^(-n))`; `exists_int_dyadicLeft : ∃ j:ℤ,
  dyadicLeft n x = j * 2^(-n)`; nesting `dyadicInterval_subset` (parent),
  `mem_dyadicInterval_self`, `abs_sub_lt_of_mem_dyadicInterval`.
- `maximalFunction q g x = ⨆ a b (_ : a < x) (_ : x < b), ((ofReal (b-a))⁻¹ *
  ∫⁻ t in Ioo a b, ‖g t‖ₑ ^ q) ^ (1/q)` (ℝ≥0∞). API
  (MaximalFunctionAPI.lean): `setLIntegral_le_maximalFunction (a<x) (x<b) :
  ∫⁻ t in Ioo a b, ‖g t‖ₑ ≤ ofReal (b-a) * maximalFunction 1 g x`,
  `setLIntegral_le_maximalFunction_of_subset`, `rpow_avg_le_maximalFunction`,
  `maximalFunction_one_le (1 ≤ q) (AEMeasurable g) : maximalFunction 1 g x ≤
  maximalFunction q g x`, `maximalFunction_mono_exponent (0 < p ≤ q)`.
- `transitionKernel K h n x t = (2:ℝ)^n • (∫ u in dyadicInterval n x, K (n+h)
  u t) - (2:ℝ)^(n-1) • ∫ u in dyadicInterval (n-1) x, K (n+h) u t`; rfl lemma
  `transitionKernel_def` in KernelEstimates.lean.
- `nearField n x = Set.Ico (dyadicLeft (n-1) x - 4*(2:ℝ)^(1-n)) (dyadicLeft
  (n-1) x + 5*(2:ℝ)^(1-n))` = J_0; `nearField_eq` normalizes to
  `Ico (L - 8·2^(-n)) (L + 10·2^(-n))`, L = dyadicLeft (n-1) x;
  `volume_nearField = ofReal (18·2^(-n))`; `mem_nearField_self`;
  `exists_Ioo_nearField_subset` (∃ a<x<b, J_0 ⊆ Ioo a b, b−a ≤ 19·2^(-n));
  `farcond (ht : t ∉ nearField n x) (hu hu' : · ∈ dyadicInterval (n-1) x) :
  8*2^(-n) ≤ |u-t| ∧ 2*|u-u'| < |u-t| ∧ |u-t| ≤ 2*|x-t| ∧ |x-t| ≤ 2*|u-t|`.
- `gridDist n t = (2:ℝ)^(-n) * min (Int.fract ((2:ℝ)^n*t)) (1 - Int.fract
  ((2:ℝ)^n*t))` with `gridDist_nonneg`, `gridDist_le (j : ℤ) : gridDist n t ≤
  |t - j*2^(-n)|`, `gridDist_le_half`.
- Annuli (Annuli.lean) — **indexing convention: annulus k is
  `nearFieldDilate (k+1) n x \ nearFieldDilate k n x` for k : ℕ** (no
  ℕ-subtraction): `nearFieldDilate k n x` = concentric 2^k-dilate of J_0
  (Ico around center L + 2^(-n), half-width 9·2^k·2^(-n));
  `nearFieldDilate_zero : nearFieldDilate 0 n x = nearField n x`;
  `nearFieldDilate_mono`; `volume_nearFieldDilate = ofReal (18·2^k·2^(-n))`;
  `mem_nearFieldDilate_self`; distance floor
  `abs_sub_ge_of_mem_annulus : t ∈ dilate(k+1) \ dilate k → 8*2^k*(2:ℝ)^(-n)
  ≤ |x - t|` (also `abs_sub_ge_of_notMem_nearFieldDilate`);
  `exists_Ioo_nearFieldDilate_subset` (b−a ≤ 19·2^k·2^(-n));
  `setLIntegral_nearFieldDilate_le_maximalFunction : ∫⁻ t in nearFieldDilate
  k n x, ‖g t‖ₑ ≤ ofReal (19·2^k·2^(-n)) * maximalFunction 1 g x`;
  `iUnion_nearFieldDilate = univ`; and the main decomposition, exact equality
  for arbitrary f : ℝ → ℝ≥0∞:
  `lintegral_eq_nearField_add_tsum_annuli : ∫⁻ t, f t = (∫⁻ t in nearField n
  x, f t) + ∑' k : ℕ, ∫⁻ t in nearFieldDilate (k+1) n x \ nearFieldDilate k
  n x, f t`.
- Kernel estimates (KernelEstimates.lean): `norm_le_mul_zpow : ‖K m u t‖ ≤
  μ*2^m`; `integrableOn_of_volume_ne_top`, `integrableOn_dyadicInterval`;
  `volume_dyadicInterval_diff` (I_{n-1} \ I_n has volume 2^(-n)); osc in
  ∀-form `norm_transitionKernel_le_of_osc (hosc : ∀ u ∈ I_{n-1}(x), ∀ u' ∈
  I_{n-1}(x), ‖K (n+h) u t - K (n+h) u' t‖ ≤ C) : ‖transitionKernel K h n x
  t‖ ≤ C`; trivbd `norm_transitionKernel_le : ≤ 2*μ*(2:ℝ)^(n+h)`.
- Far field (FarFieldBounds.lean):
  `norm_transitionKernel_le_farField_of_nonneg (0 ≤ h) (t ∉ nearField n x) :
  ‖transitionKernel K h n x t‖ ≤ (1+2^(1+δ))*μ*2^(1+3*δ/2)*(2:ℝ)^(-(n:ℝ)*δ)
  *(2:ℝ)^(-(h:ℝ)*δ/2) / |x-t|^(1+δ)` and
  `norm_transitionKernel_le_farField_of_neg (h < 0) (t ∉ nearField n x) :
  … ≤ (1+2^(1+δ))*μ*2^(1+2*δ)*(2:ℝ)^((h:ℝ)*δ)*(2:ℝ)^(n+h) /
  (1 + (2:ℝ)^(n+h)*|x-t|)^(1+δ)` (all powers Real.rpow except (2:ℝ)^(n+h)
  zpow).
- Approx identity (ApproxIdentity.lean):
  `lintegral_enorm_mul_decay_le_maximalFunction (hδ : 0 < δ) : ∃ C : ℝ≥0∞,
  C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ (m : ℤ) (x : ℝ) (g : ℝ → ℂ), (∫⁻ t, ENNReal.ofReal
  ((2:ℝ)^m / (1 + (2:ℝ)^m * |x - t|) ^ (1 + δ)) * ‖g t‖ₑ) ≤ C *
  maximalFunction 1 g x` (witness ofReal(2^(2+δ))·(1−ofReal(2^(−δ)))⁻¹).

Mathlib-pin renames already hit by workers: `measure_diff → measure_sdiff`,
`Set.union_diff_cancel → Set.union_sdiff_cancel`, `le_or_lt → le_or_gt`,
`Measurable.prod_mk → measurable_prodMk_right`, `Set.mem_diff` deprecated for
`Set.mem_sdiff`, `mul_le_mul_right'` gone (use `mul_le_mul_left : b ≤ c →
b*a ≤ c*a`), `ENNReal.tsum_le_tsum` deprecated for `tsum_le_tsum`,
`norm_setIntegral_le_of_norm_le_const` now yields `C * μ.real s` (bridge via
`measureReal_def` + `ENNReal.toReal_ofReal`).

## Hard rules for every worker (repeat verbatim in briefs)

- Own ONLY the one named new file. Frozen files
  (FourierHaarMultipliers/Frozen/*) are read-only. Never import
  `FourierHaarMultipliers.Frozen.PointwiseLemma`; never import
  `FourierHaarMultipliers.Internal.PointwiseLemma` (quarantined draft) —
  EXCEPTION: the wave-3 provider worker writes Internal/PointwiseLemma.lean
  itself and only that file imports nothing of the frozen anchor.
- One targeted build at a time: `nice -n 5 lake build <Module>`; never bare
  `lake build`, never `lake clean`/`lake update`, never delete .olean files.
- No `sorry`/`admit`/new axioms ever; a target that resists ~6-8 genuinely
  different attempts is dropped and reported, never stubbed.
- File shape: two-line header comment, `module`, imports (`public import`
  for statement-level, plain `import` proof-only), module docstring pinning
  tex lines, `public section`, `namespace FourierHaarMultipliers`.
- Axiom audit via an untracked probe file (scratchpad), deleted after use;
  expected axioms exactly [propext, Classical.choice, Quot.sound].

## Remaining worker briefs

### Brief A — `FourierHaarMultipliers/KernelGridBound.lean` (e-y22, s-grid-endpoints, e-y13)

Source: tex:360-373 (y22), tex:374-375 (grid endpoints), tex:374-379 (y13).
Targets in order:

1. Global integrability: `IsAdaptedKernelFamily.integrable (hμ) (hδ) (m t) :
   Integrable (fun u => K m u t)` from the K1 majorant
   μ·2^m·(1+2^m|u−t|)^{-(1+δ)} (δ > 0). Route: `Integrable.mono'` against the
   majorant; majorant integrable by translation/scaling to ∫(1+|v|)^{-(1+δ)}
   (split |v| ≤ 1 bounded, |v| > 1 by `integrableOn_Ioi_rpow_of_lt`-family).
2. s-grid-endpoints: endpoints of dyadicInterval n x AND dyadicInterval
   (n-1) x lie in 2^(-n)ℤ (note dyadicLeft (n-1) x = j·2^(1-n) = (2j)·2^(-n)),
   hence `gridDist n t ≤ |t − e|` for each endpoint e — four small lemmas via
   `exists_int_dyadicLeft` + `gridDist_le`.
3. e-y22: `norm_setIntegral_le_decay (hK hμ hδ) (m : ℤ) {a b : ℝ} (hab : a ≤
   b) (t : ℝ) : ‖∫ u in Set.Ico a b, K m u t‖ ≤ C / (1 + 2^m * min |t-a|
   |t-b|) ^ δ`, C explicit in (μ,δ). Three cases per the source: t ≤ a and
   t ≥ b by the tail integral of the majorant (prove a reusable tail lemma;
   antiderivative of 2^m(1+2^m(u−t))^{-(1+δ)} is −(1/δ)(1+2^m(u−t))^{-δ};
   `integral_Ioi_of_hasDerivAt_of_tendsto`); a < t < b by cancellation
   `hK.integral_fst_eq_zero` (∫_ℝ K m u t du = 0, needs target 1) splitting
   ℝ = Iio a ∪ Ico a b ∪ Ici b, each tail ≤ (μ/δ)(1+2^m·min)^{-δ}.
4. e-y13: `norm_transitionKernel_le_gridDist (hK hμ hδ) (h n x t) :
   ‖transitionKernel K h n x t‖ ≤ C' * 2^n / (1 + 2^(n+h) * gridDist n t) ^
   δ`, C' explicit in (μ,δ). Triangle on `transitionKernel_def`; apply e-y22
   to each Ico; replace min{endpoint distances} by gridDist via step 2
   (antitone in the distance); 2^n + 2^(n-1) = (3/2)·2^n.

### Brief B — `FourierHaarMultipliers/GridCounting.lean` (s-dn-count)

Source: tex:448-452. Main target:
`setLIntegral_one_add_gridDist_rpow_neg_le (n m : ℤ) (x : ℝ) {ρ : ℝ}
(hρ : 1 < ρ) : (∫⁻ t in nearField n x, ENNReal.ofReal ((1 + (2:ℝ)^m *
gridDist n t) ^ (-ρ))) ≤ ENNReal.ofReal (36 / (ρ - 1)) * ENNReal.ofReal
((2:ℝ)^(-m))` — consumer instantiates m = n+h, ρ = q'δ ≥ 2. Any documented
constant with (ρ−1)^{-1}-type dependence is fine. Route: (i) periodicity
`gridDist n (t + 2^(-n)) = gridDist n t` (Int.fract_add_one); (ii) nearField
= 18 grid-aligned cells of width 2^(-n) (left endpoint (2j−8)·2^(-n) by
`exists_int_dyadicLeft`); write the lintegral as a sum of 18 cell integrals
(finite disjoint Ico decomposition), reduce each by translation invariance
(`Measure.measurePreserving_add_right`/`lintegral_map` family, or
`lintegral_add_right_eq_self`) to the base cell; (iii) on s ∈ [0, 2^(-n)):
gridDist n s = min s (2^(-n) − s); two symmetric branches, each ≤ the tail
∫_0^∞ (1+2^m s)^{-ρ} ds = 2^{-m}/(ρ−1) (FTC as in Brief A, or the unit-cell
comparison Σ_k (1+k)^{-ρ}). Total 18·2·tail = 36·2^{-m}/(ρ−1).

### Brief C (wave 3, after A and B land) — provider
`FourierHaarMultipliers/Internal/PointwiseLemma.lean`

Target export: `FourierHaarMultipliers.Internal.transitionKernel_lintegral_le`
with the EXACT statement of the frozen anchor (copy it from
Frozen/PointwiseLemma.lean; read-only — if it looks wrong, STOP and report):

```
theorem transitionKernel_lintegral_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            (∫⁻ t, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x
```

(Namespace note: the file is module FourierHaarMultipliers.Internal.PointwiseLemma;
declare inside `namespace FourierHaarMultipliers.Internal`.) Internal case
lemmas (ordinary names, may live in the same file or a helper
`FourierHaarMultipliers/CaseBounds.lean` — if a helper file is used it must
NOT be imported by the root module until the seal audit decides; simplest is
one provider file):

- s-y15a (h < 0, near field, tex:423-426): A = ∫⁻ over nearField of
  ‖TK‖ₑ·‖g‖ₑ ≤ (trivbd 2μ2^{n+h}) · ∫⁻_{J_0}‖g‖ₑ ≤ 2μ·2^{n+h} ·
  19·2^{-n}·M₁g(x) = 38μ·2^h·M₁g(x) via
  `setLIntegral_nearFieldDilate_le_maximalFunction` (k = 0 + nearFieldDilate_zero)
  — gain 2^{-|h|}.
- s-y15 (h < 0, far field, tex:429-432): B = Σ'_k ∫⁻ over annulus k; on each,
  t ∉ J_0 (annulus ⊆ complement of dilate k ⊇ … use
  `iUnion_annulus_eq_compl_nearField` membership), apply e-y14, majorize by
  the approx-identity kernel at scale m = n+h: ‖TK‖ₑ ≤ ofReal(C₂·2^{hδ}·…);
  extend the nonneg integrand from ⋃annuli = J_0ᶜ to ℝ (lintegral mono), then
  `lintegral_enorm_mul_decay_le_maximalFunction` — gain 2^{hδ} = 2^{-|h|δ}.
- s-y7 (h ≥ 0, far field, tex:435-443): per annulus k apply e-y12 with
  |x−t| ≥ 8·2^k·2^(-n) (`abs_sub_ge_of_mem_annulus`), so ‖TK‖ ≤
  C₁2^{-nδ}2^{-hδ/2}(8·2^k2^{-n})^{-(1+δ)}; ∫⁻_{annulus}‖g‖ₑ ≤
  ∫⁻_{dilate(k+1)}‖g‖ₑ ≤ 19·2^{k+1}2^{-n}·M₁g(x); sum the geometric series
  Σ_k 2^{k}·2^{-k(1+δ)} = Σ 2^{-kδ} < ∞ (ENNReal.tsum_geometric as in
  ApproxIdentity.lean) — gain 2^{-hδ/2}.
- s-u56 (h ≥ 0, near field, tex:443-456): Hölder on J_0 with exponents
  (q, q'): use `ENNReal.lintegral_mul_le_Lp_mul_Lq` (check exact name;
  holds for AEMeasurable in ℝ≥0∞ — g-factor needs AEMeasurable, kernel factor
  measurable from hK.measurable composition) with 1/q + 1/q' = 1:
  A ≤ (∫⁻_{J_0}‖g‖ₑ^q)^{1/q} · (∫⁻_{J_0}‖TK‖ₑ^{q'})^{1/q'}.
  First factor ≤ (ofReal(19·2^{-n}))^{1/q}·M_q g(x) via
  `rpow_avg_le_maximalFunction`/`setLIntegral_le_maximalFunction_of_subset`
  with `exists_Ioo_nearField_subset`. Second factor: insert e-y13
  (‖TK‖ ≤ C'·2^n/(1+2^{n+h}gridDist n t)^δ), so ∫⁻_{J_0}‖TK‖ₑ^{q'} ≤
  (C'2^n)^{q'}·∫⁻_{J_0}ofReal((1+2^{n+h}gridDist)^{-q'δ}) ≤
  (C'2^n)^{q'}·36/(q'δ−1)·2^{-(n+h)} by GridCounting with ρ = q'δ
  (q'δ ≥ 2 from the hypothesis 2(q−1) ≤ δq ⇒ ρ−1 ≥ 1, so 36/(ρ−1) ≤ 36);
  then bookkeeping (2^n)·2^{-n/q}·2^{-(n+h)/q'} = 2^{-h/q'} — gain 2^{-h/q'}
  with q' = q/(q−1), i.e. exponent (q−1)/q.
- Assembly: fix (μ,δ,q); pick ONE total C as an explicit max/sum of the four
  case constants (each ≠ 0, ≠ ⊤); case split on h < 0 vs 0 ≤ h; apply
  `lintegral_eq_nearField_add_tsum_annuli` with f t = ‖TK‖ₑ·‖g t‖ₑ; bound
  A + B by the case lemmas; upgrade M₁ → M_q via `maximalFunction_one_le`
  (needs 1 ≤ q and AEMeasurable g — both available); compare exponents:
  with c = min(δ/2, min 1 ((q−1)/q)): h < 0 gives 2^{h}·…+2^{hδ}·… ≤
  2·2^{-|h|·min(δ,1)}·… ≤ 2·(2^{-c})^{|h|}; h ≥ 0 gives 2^{-hδ/2}+2^{-h/q'} ≤
  2·(2^{-c})^{|h|}. In ℝ≥0∞: (2:ℝ≥0∞)^(-c·|h|) via ENNReal.rpow; keep the
  ENNReal exponent algebra in small helper lemmas. NOTE: ‖TK‖ₑ·‖g‖ₑ
  measurability in t for the lintegral manipulations: hK.measurable gives
  joint measurability of K m; the two set integrals in transitionKernel are
  measurable in t by `MeasureTheory.measurable_integral`-family
  (StronglyMeasurable.integral_prod_right'); if this fights, note that all
  the bounding steps are pointwise majorations + lintegral monotonicity and
  the decomposition lemma needs NO measurability of f.

### Seal procedure (after the provider builds sorry-free)

1. Edit ONLY the proof body of Frozen/PointwiseLemma.lean between the
   `FROZEN_ANCHOR_PROOF_BEGIN/END` markers: `by sorry` →
   `by exact FourierHaarMultipliers.Internal.transitionKernel_lintegral_le`
   (≤ 3 lines / 240 bytes). Touch nothing else in the file.
2. Update docs/frozen-anchors.json entry pointwise_lemma_v1: state
   DRAFT_SORRY → SEALED, allowed body = the new exact body, and regenerate
   the prefix/suffix hashes the same way docs/freeze-phase1-2026-12-12.py
   did (read that script; it documents the hashing scheme). The manifest
   file's sha256 changes ⇒ update the FROZEN_MANIFEST line in DEPGRAPH.md.
3. Add `public import FourierHaarMultipliers.Frozen.PointwiseLemma` (and the
   provider import it carries) to FourierHaarMultipliers.lean (root);
   rebuild root.
4. Run all five guards + the graph lint; `#print axioms
   FourierHaarMultipliers.transitionKernel_lintegral_le` must be exactly
   [propext, Classical.choice, Quot.sound].
5. Independent seal audit by a FRESH agent (refute-first; per AGENTS.md /
   lean-orchestrator): exact frozen bytes vs manifest, statement vs
   tex:405-414 and rulings R1-R5, provider genuinely consumes the graph
   predecessors, premise discharge, axioms. Only then set l-pointwise
   LEAN_STATUS: PROVED in DEPGRAPH.md and update the AGENTS.md Drafts
   section (remove the draft entry, note the seal date).
6. Update docs/seal-unconsumed.json if the seal-integrity guard asks for a
   consumption waiver (the anchor has no in-repo consumer until Phase 2).
7. Report to the author (user) with the required status fields; offer to
   commit — commit ONLY on the user's explicit yes.

### Phase boundary

Phase 1 ends at the sealed anchor. Phases 2-7 (docs/ARCHITECTURE.md) each
need a NEW author-approved freeze batch (proposal + independent audit +
author approval) before any new frozen statement — do not start Phase 2
without the author's approval. Also remember global-review finding 2: the
"In particular |T_{h,n}g| …" sentence (tex:411-412) is deliberately outside
the Phase-1 ABI; the Phase 2/3 graph must add repn/Thn nodes and a corollary
node before claiming all of Lemma 2.3.

### Bookkeeping after each landing

Orchestrator (not workers) updates DEPGRAPH.md: LEAN_STATUS → PROVED,
LEAN_REF `file:export`, LEAN_NOTE with verification date, then re-runs the
lint (command above) and the five guards; add each landed module to the root
FourierHaarMultipliers.lean as `public import` (EXCEPT Internal/* and
Frozen/PointwiseLemma until sealed) and rebuild the root. Verify every
worker's claim yourself: grep for sorry, targeted build, axioms probe.

### Status-report fields (required in every campaign status report)

```text
DRAFT_ANCHORS: 1 — FourierHaarMultipliers/Frozen/PointwiseLemma.lean (pointwise_lemma_v1), until sealed
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: <count and exports>
```
