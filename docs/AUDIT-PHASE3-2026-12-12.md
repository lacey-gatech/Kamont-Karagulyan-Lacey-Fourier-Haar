PASS WITH FINDINGS

# Independent statement audit, Phase 3 proposal (2026-12-12)

- Object: `docs/PROPOSAL-PHASE3-2026-12-12.md`, sha256
  `342458d4512401eae991962f41bfbba619565a5856b567b838cd1dfa096abc7e`; its one Lean block has sha256
  `da02d34193cfcc50c81759f1e5a7705e155d8066b94ca4b2bf519f162343c3eb`.
- Source: `Fourier_Haar_Multiplers.tex`, sha256 `b09c996f…a0b1f2`, matches the pin. Read: tex:182-232,
  263-467, 470-667, 669-711, 952-1003. The blueprint and its review were read after the statements.
- Method: the block was extracted by script, never retyped. It elaborates against `import Mathlib` plus the
  frozen definitions, and against the whole root module (no name clash); the only diagnostics are the five `sorry`
  warnings. No theorem picks up an extra argument from `variable {d : ℕ}` (`#check`).
- "Lean" below means: checked in scratch files in `…/scratchpad/workers/AUD3/` (A, B, R, D1, Clash, Revised). They are
  evidence for this audit, not repository results. "Hand" means an argument, not a Lean proof.

**Result.** No type or body is false, vacuous or ill-typed. All 15 rows are true as stated, by hand for items 11-15.
One row is incomplete as a rendering of the source: item 15 omits the two norm inequalities, which are the
conclusion of the corollary (F1). The other findings are wording, pins and docstrings. Docstrings become
pinned bytes at the freeze, so F3 and F5 should be settled before it.

## Declarations

**1. `LpSpace`, `LpFamily`: PASS.** `Fact (1 ≤ p)` is typing (norm on `Lp`). Complex-linear operators: R2, R13.

**2. `tensorHaarDifference`: PASS.** Lean: for `d = 0` it is the identity; for `d = 1` it is
`haarDifference (n 0) (fun s => f fun _ => s) (x 0)`; for `d = 2` it is `ΔH_{n_0}` in `s` applied to `ΔH_{n_1}` in `t` of
`f ![s,t]`, so coordinate `0` is outermost, as the docstring says. Lean, every `d`, `f`, `x`:
`ΔH_{𝐧+𝐡}(f∘σ)(𝐱) = (ΔH_𝐧 f)(2^𝐡 𝐱)`, so the Haar family is covariant in the direction and sign of item 8.
Representatives: equal values at every point for a.e. equal `f` (`d = 1` Lean; `d ≥ 2` by Fubini, hand: after
the operators in `x_{d-1},…,x_j` the exceptional set is a null set of the variables `x_0,…,x_{j-1}`). The Bochner junk value
0 occurs only on such null sets when `f ∈ L^p`. The index shift of tex:202 is respected: `ΔH_n` fixes `h_{n-1,k}`.

**3. `haarBlock`: PASS.** The `else` branch is never taken for `1 ≤ p ≤ ∞` (conditional expectations contract
`L^p`); item 11 states this for `1 < p < ∞`.

**4. `tensorKernelOperator`: PASS.** Lean: `d = 1` agrees with the frozen `kernelOperator`; the value does not
depend on the representative. For `f ∈ L^p` and K1) the integral converges at every `𝐱` (Hölder), so no junk values.

**5. `bandOperator`: PASS.** Lean: for `d = 1` it is `∑_{|i| ≤ ν} 𝒰_{n+i}`, the sum used in K5); for `ν = 0` it is `𝒰_𝐧`.

**6. `squareFunction`: PASS.** The sum is in `[0,∞]`. Lean: a.e. strongly measurable for families in `L^p`, so the
convention `eLpNorm = ∞` off a.e. strongly measurable functions is never triggered in (S2).

**7. `IsSubordinate`: PASS; F3, F5.**
- `integral_mul_eq`: for conjugate `p, p'` both integrands are integrable, and the identity determines `S'` (Lean).
- `band_left`: (S1), first half. `band_right`: (S1), second half. Lean: if `V` is the bounded operator on `L^p`
  given by the band sum, `band_right` is exactly `S_𝐧 ∘ V = S_𝐧`. `V` exists for K1) kernels, so it is not vacuous.
- The four bounds are (S2) for `S` and `S*` at `r = p` and `r = p'`, with one constant `B`.
- `B = 0` forces `S = 0` (Lean). (S1) and (S2) are homogeneous: `{a S_𝐧}` has constant `|a| B` (Lean, first bound).
- The structure can be formed for non-conjugate `p, p'` and arbitrary `K`, where it says little. Harmless: items
  12-15 always assume both conditions. Docstring in F5.

**8. `IsDilationCovariant`: PASS.** `S_{𝐧+𝐡} σ_𝐡 = σ_𝐡 S_𝐧` is the source's `σ_𝐡^{-1} S_{𝐧+𝐡} σ_𝐡 = S_𝐧`. Composition with a
dilation respects a.e. classes, and `σ_𝐡 f ∈ L^p`, so the quantified `g` always exists.

**9. `maximalSum`: PASS; F3.** Lean: a.e. strongly measurable; changing the representative for each `k` changes the
supremum only on a null set (`k` is countable). `tsum` junk is excluded by items 11 and 13. A finite range of `k`
(tex:245) is the case `Λ k = 0` for large `k`.

**10. `weakLpNorm`: PASS.** The usual `sup_t t|{F > t}|^{1/p}`. Lean: `weakLpNorm F p ≤ eLpNorm F p` for every `F`,
`0 < p < ∞`. It uses outer measure for non-measurable `F`, but is applied only to item 9.

**11. `hasSum_haarBlock`: PASS; F6.** True: Haar Littlewood-Paley in `d` variables and its dual give a bound for
`∑_F λ ΔH_𝐧 f` by the square function over `F`, whose tails vanish; `∑ = I` because `H_N → I` and `H_{-N} → 0` strongly
(`p > 1` is needed for the second). `d = 0` is trivial.

**12. `exists_haarBlock_sum_decay` (P1): PASS; F2.** `γ` is chosen after `(δ,p)` and before `d, μ, ν`; `C` after these
and before `K, B, S, 𝐡`: tex:215-217 and tex:533-534. (`p'` is determined by `p`.) A negative or zero `C` gives nothing
false, since the left side is `≥ 0`; `C` is existential, so it can be taken positive. `B` enters linearly: `A_𝐡` uses
(S2) of `S` at `p`, `B_𝐡` that of `S*` at `p'`. `B_𝐡`: the adjoint partial sums are those of `A_𝐡` for `S'` and
`K_n(y,x)`, which satisfies K1)-K4) with the same constants. `d = 0`: `A = A' = S`, `C = 2`.

**13. `maximalSum_le_haar` (T2, forward): PASS.** `Λ` precedes `A`, as tex:217-220 requires ("each fixed coefficient array").
Infinite arrays (hand): `∑_𝐧 λ_k(𝐧)S_𝐧 f = ∑_𝐡 ∑_𝐦 λ_k(𝐦+𝐡) ΔH_𝐦 A_𝐡 f`, since both sides agree after applying any
`ΔH_𝐦`, and the `𝐡`-sum converges absolutely in `L^p`, uniformly in `k`. Corners: `A = ∞` is trivial unless `C·B = 0` or
`f = 0`, where the left side is 0 as well; `A = 0` forces `λ_k(𝐧) = 0` (`d ≥ 0`), because every `ΔH_𝐧 ≠ 0`.

**14. `haar_le_maximalSum` (T2, reverse): PASS.** Uses `S_𝐦 B_𝐡 f = S_𝐦 ΔH_{𝐦-𝐡} f`, covariance and P1 for `B_𝐡`. With item
13 it gives the `∼` of tex:583-584. Convergence of `∑ λ S_𝐧 f` comes from item 13. Hypotheses satisfiable: see below.

**15. `exists_isSubordinate_tensorKernelOperator` (C-smooth): true; INCOMPLETE, F1.** True: K1)-K3) give K6) (see R22), the
`ℓ²`-valued kernel `(K_n)` satisfies Calderón-Zygmund conditions in both variables, and the bound iterates over the
coordinates. K5) tensorizes because `‖𝐣‖_∞ ≤ ν` is a product condition. `C` does not depend on `η` (tex:650).

**`δ > 1`.** K2) with `δ > 1` makes `K_n(x,·)` constant on each side of `x`, and K1) makes the constants 0. Then
`𝒰_𝐧 = 0` and `S = 0` for `d ≥ 1`; items 12, 13, 15 are trivially true and the hypotheses of 14 contradictory. Same as the source.

## Non-vacuity

- **Definition (Lean, axioms `propext, Classical.choice, Quot.sound` only).** `v(x) = (1-|x|)_+ - (1-|x-2|)_+`,
  `c = ∫ v²`, `K_0(x,y) = v(x)v(y)/c`, `K_n = 0` for `n ≠ 0`. This family satisfies `IsAdaptedKernelFamily (338/c) 1 K`.
  For `d = 1`, `p = p' = 2`, `ν = 0`, `S_0 f = c^{-1}(∫ v f) v`, `S_n = 0` otherwise, `S' = S`: `IsSubordinate K 0 ‖S_0‖ S S`, `S_0 ≠ 0`.
- **Item 15 (Lean).** The same `K` satisfies the K5) hypothesis for every `ν`, and `𝒰_0 ≠ 0`.
- **Item 14.** `d = 0`: `S = I` is subordinate with `B = 1` (Lean). `d ≥ 1` (hand): `S_𝐧 = 𝒯_𝐧`, the multiplier `1_{D_𝐧}`, with
  `K_n(x,y) = 2^n Φ(2^n(x-y))` of tex:677-689, `δ = 1`, `ν = 0`. K1), K2): `|Φ|+|Φ'| ≲ (1+|x|)^{-2}`; K3): `φ(0) = 0`; K4):
  `Φ` even. (S1): `φ = 1` on `1 ≤ |ξ| ≤ 2`. `S' = 𝒯_𝐧` because `1_{D_𝐧}` is even. (S2): Plancherel for `p = 2` with `B = 1`,
  (sharpLP) otherwise. `𝒯_𝐦𝒯_𝐧 = δ_{𝐦𝐧}𝒯_𝐧` and `∑ 𝒯_𝐧 f = f` since the `D_𝐧` partition `ℝ^d` up to a null set.
  Covariance: `σ_𝐡` multiplies frequencies by `2^𝐡` and `D_{𝐧+𝐡} = 2^𝐡 D_𝐧`.

## Rulings

| Ruling | Judgement |
|---|---|
| R13 | Correct, needed. |
| R14 | Correct. The identification with the projection of tex:201-202 is still owed before T1 is called formalized. |
| R15 | Correct, needed; add existence of `S'` (F4). |
| R16 | Correct, needed, honest: it is the only reading that makes sense on `L^p`, and it is equivalent to an extension to `L^{p'}` by density. The remark in parentheses is right: `A_𝐡` uses `S` at `p`, `B_𝐡` uses `S*` at `p'`. Keeping the two unused bounds follows the source. |
| R17 | Correct, needed. |
| R18, R19 | Correct. Both make the statements stronger than the source's reduction. |
| R20 | Acceptable, but the wording must say that the statement is weaker than the source (F2). |
| R21 | Correct. Self-adjointness is not asked, so item 14 is stronger than the source. |
| R22 | K6): correct, checked by hand. For `m ≤ n` the kernel of `𝒰_m𝒰_n^*` is `∫ (K_m(x,z) - K_m(x,y)) conj K_n(y,z) dz` by K3); K2) where `|z-y| < |x-y|/2` and K1) elsewhere give Schur norms `≲ 2^{-ε(n-m)}`. The missing smoothness at the diagonal costs nothing. K5): see F4. Leaving out the norm inequalities: not acceptable as "Corollary C-smooth" (F1). |

## Findings

**F1 (medium, coverage). Item 15 omits the conclusion of the corollary.** tex:653-656 says "and consequently
`‖𝒰*_Λ‖ ≲ ‖ℋ*_Λ‖`" in both norms. This is the point of the corollary, and no declaration states it; the docstring
"Corollary `C-smooth`" overstates. Phase 2 treated the "In particular" sentence of Lemma 2.3 the same way and gave it an
anchor. Cost: none. Lean: the replacement follows from items 13 and 15 as proposed (constant `max C₁ (C₂C₁)`). Replace by:

```lean
/-- Corollary `C-smooth` (tex:646-657), without hypothesis K6): `{𝒰_𝐧}` is subordinate to
itself, and `𝒰*_Λ` is bounded by `ℋ*_Λ` in the strong and in the weak norm. -/
theorem exists_isSubordinate_tensorKernelOperator :
    ∀ (d : ℕ) {μ δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
      [ENNReal.HolderConjugate p p'] (ν : ℕ), 0 < μ → 0 < δ → 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      (∀ n (f : ℝ → ℂ), MemLp f p volume →
        kernelOperator K n (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) f x)
            =ᵐ[volume] kernelOperator K n f ∧
        (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) (kernelOperator K n f) x)
            =ᵐ[volume] kernelOperator K n f) →
      ∃ (U : LpFamily d p) (U' : LpFamily d p'),
        (∀ n f, U n f =ᵐ[volume] tensorKernelOperator K n f) ∧ IsSubordinate K ν C U U' ∧
        ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => U n f) p volume ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => U n f) p ≤ C * A * eLpNorm f p volume) := by
  sorry
```
In R22 replace the last sentence by: "The two norm inequalities of the corollary (tex:654-656) are part of item 15; they
follow from item 13 applied to the family `U`."

**F2 (low, wording). R20 should say "weaker".** tex:533 says `γ` is the constant of Lemma 2.3. Replace R20 by:
"**R20 — `γ` in P1** is some constant in `(0,1)` depending on `(δ,p)` only. This is weaker than the source, which takes the
constant of Lemma 2.3, i.e. `2^{-1/q'}` for the chosen admissible `q`. Every later use needs only `γ < 1`; the size of `γ` is
mentioned once more, in Remark `sharpconst` (tex:959-960). The planned proof gives `2^{-1/q'}` for admissible `q` with `q'δ ≥ 4`."
If the author prefers the explicit rate, this form elaborates and implies item 12 (Lean):

```lean
/-- Proposition P1 (tex:523-535), with the rate `γ = 2^{-1/q'}` of Lemma 2.3. -/
theorem haarBlock_sum_decay_explicit :
    ∀ {δ q : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p'],
      0 < δ → 1 < q → q < 2 → ENNReal.ofReal q < p → ENNReal.ofReal q < p' →
      4 * (q - 1) ≤ δ * q →
    ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ,
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A A' : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
            (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A' f)) ∧
            ‖A‖ + ‖A'‖ ≤ C * B * (2 : ℝ) ^ (-((q - 1) / q) * ∑ j, |((h j : ℤ) : ℝ)|) := by
  sorry
```
It still has `q'δ ≥ 4` where the source has `q'δ ≥ 2`, so I do not insist on it.

**F3 (low, pins; frozen bytes).** `S*_Λ` is defined at tex:579, not 578. Replace: docstring of `maximalSum`
"(tex:221-226,\n578)" by "(tex:221-226,\n579)"; docstring of item 13 "(tex:571-578)" by "(tex:571-579)"; docstring of item 14
"(tex:579-585)" by "(tex:580-585)"; the same in rows 9, 13, 14 of the table. All other pins are right, except F5.

**F4 (low, prose).** Add to R15: "For `1 < p < ∞` every bounded family `S` has such an `S'` (Riesz representation), so asking for
it restricts nothing; whoever applies the theorems must supply it." Add to R22: "The source names no space for K5).
`𝒰_n𝒰_n^± - 𝒰_n` is an integral operator bounded on every `L^r`, so K5) on one `L^r`, `1 ≤ r < ∞`, gives it on all (not proved here)."

**F5 (low, docstring; frozen bytes).** Pin and scope of `IsSubordinate`. Replace its docstring by:
"/-- Definition `subord` (tex:498-508). The family `S` on `L^p` is subordinate to the kernel family `K` with band `ν`; `S'` is its
family of adjoints on `L^{p'}` for the pairing `∫ f g`, and `B` is the constant of (S2). That `p`, `p'` are conjugate and that `K`
satisfies K1)-K4) is not part of the structure; the theorems assume it. -/"

**F6 (low, prose).** tex:211-212 also says that the `ΔH_𝐧` are mutually orthogonal projections and satisfy Littlewood-Paley
((y21), tex:396-400). Item 11 claims neither. Add to R18: "Item 11 does not state `ΔH_𝐦ΔH_𝐧 = δ_{𝐦𝐧}ΔH_𝐧` or (y21); both
belong to the proof."

The block with F1, F3 and F5 applied elaborates with only the five `sorry` warnings.

## Not checked

Items 11-15 are not proved in Lean; their truth rests on the hand arguments here and on the paper. Not in Lean: representative independence
of `tensorHaarDifference` for `d ≥ 2`, the family `𝒯_𝐧`, `R22`'s K6) and K5) claims. Not checked: the classical facts cited by the
paper, the periodic case, the blueprint's proofs beyond §0 and the points used above, and files being written by other workers.

## Delta confirmation

**PASS.** Proposal now sha256 `beae9e76b249a161c311c2ba101f9b8e8d0b452e1e0d917443991d9553136f2e`; F1-F6 are applied and closed.
- Block (sha256 `a2157d8d…f715a8`): byte for byte the revised block of this audit; against the root module it gives only the five `sorry` warnings.
- Nothing else changed: undoing the F1-F6 edits, the status sentence and the header sentence by script gives back `342458d4…` exactly.
- R15, R18, R20, R22 and rows 9, 13, 14 say what was asked; I found nothing false in them.
- Item 15: the single `C` is right. With `C₁` from the former item 15 and `C₂` from item 13, take `C = max C₁ (C₂C₁)`:
  `IsSubordinate` is monotone in `B`, and item 13 with `B = C₁` gives both norm bounds with `C₂C₁ ≤ C`. Lean derives exactly
  this type from those two statements. `C` is chosen after `d, p, μ, δ, ν` and before `K, Λ, A`.
- Header sentence: the seven modules exist, are imported by the root, have no `sorry`, and their public theorems use only
  `propext, Classical.choice, Quot.sound`. They cover blueprint §§1-4; the one-dimensional step of §7 is not among them, so
  "(blueprint §§1-4)" after "one-dimensional part of the plan" would be more exact. Optional; no Lean text is affected.

*Orchestrator's note, after the confirmation:* the optional rewording of the header sentence
("Sections 1-4 of the plan (dimension one) are proved in the library") was applied. It is the only
change to the proposal since beae9e76…; the Lean block is untouched.
