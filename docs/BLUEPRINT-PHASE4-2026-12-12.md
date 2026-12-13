# Blueprint: Phase 4, Theorem T1 (tex:221-232, proof tex:670-711)

Written 2026-12-12. Nothing here is frozen. The plan uses no external input; the paper cites
the sharp Littlewood-Paley inequality (tex:699-704) from Zygmund and Stein, and the plan
proves it. `d` is fixed, `1 < p < ∞`, `p'` is the conjugate exponent, `L^p = L^p(ℝ^d)`.

Notation: `e(t) = exp(2πi t)`, `g^∨(x) = ∫ e(x·ξ) g(ξ) dξ` for integrable `g`, `O = {ξ : ξ_j > 0
for all j}`, `D_𝐧 = {ξ : 2^{n_j} < |ξ_j| ≤ 2^{n_j+1} for all j}`.

## 0. Symbols

A bounded operator `T` on `L^p` **has symbol** `m` (bounded, measurable) if
`f = g^∨` a.e., `f ∈ L^p`, `g ∈ L^1` imply `T f = (m g)^∨` a.e. The pair `(f, g)` need not
determine `g`; this is never used.

- Compositions, finite sums and scalar multiples of operators with symbols have the product, sum
  and multiple as symbol. A symbol may be changed on a null set.
- *Uniqueness.* Two operators with the same symbol are equal: Schwartz functions are dense in
  `L^p`, and a Schwartz `f` is `(f^)^∨` with `f^` integrable.
- *Pairing.* If `T` on `L^p` has symbol `m` and `T'` on `L^{p'}` has symbol `m(-ξ)`, then
  `∫ T f · g = ∫ f · T' g`. For Schwartz `f`, `g` both sides are `∫ m(ξ) f^(ξ) g^(-ξ) dξ` by
  Fubini; then density.
- *Consistency.* If `m` is even and `T`, `T'` have symbol `m` on `L^p`, `L^{p'}`, they agree on
  `L^p ∩ L^{p'}`: both have the same pairing with every Schwartz function.
- *Integrable functions.* If moreover `m` is integrable, `T f = (m f^)^∨` a.e. for
  every `f ∈ L^1 ∩ L^p`, by the pairing with Schwartz functions and Fubini. Conversely an operator
  with this property for all `f ∈ L^1 ∩ L^p` equals `T`, by density.
- *Modulation.* `M_a f(x) = e(a·x) f(x)` is an isometry, and `M_a T M_{-a}` has symbol `m(ξ - a)`.
- *Series.* If `T_𝐧` has symbol `m_𝐧`, `Q f = ∑ T_𝐧 f` in `L^p` for every `f`, the finite partial
  sums of `∑ m_𝐧` are uniformly bounded and `∑ m_𝐧 = m` a.e., then `Q` has symbol `m`:
  `∑_E (m_𝐧 g)^∨ → (m g)^∨` at every point by dominated convergence, and a subsequence
  converges a.e. to `Q f`.
- *Dilation.* If `m_{𝐧+𝐡}(2^𝐡 ξ) = m_𝐧(ξ)`, the family `T_𝐧` is dilation covariant.

## 1. Kernels (dimension one)

Let `χ ∈ C_c^∞(ℝ)`, `χ(0) = 0`, and `K_n(x,y) = ∫ e((x-y)ξ) χ(2^{-n}ξ) dξ = 2^n Φ(2^n(x-y))`,
`Φ = χ^∨`. `Φ` is a Schwartz function, so `|Φ| + |Φ'| ≤ μ (1+|x|)^{-2}`, and
`∫ Φ = χ(0) = 0`: the family is adapted with `δ = 1` (tex:684-690). By Fourier inversion
`∫ K_n(x,y) e(yξ) dy = χ(2^{-n}ξ) e(xξ)`, so `𝒰_𝐧` has symbol `∏_j χ(2^{-n_j}ξ_j)`.

Two choices. With `s` the smooth step (`0` for `t ≤ 0`, `1` for `t ≥ 1`, increasing):

- `θ(ξ) = s(2ξ-1) - s(ξ-1) ≥ 0`, supported in `[1/2, 2]`. The sum over `n` telescopes:
  `∑_n θ(2^{-n}ξ) = 1` for `ξ > 0`, `0` for `ξ ≤ 0`, and
  `θ(2^{-n}ξ) ∑_{|i|≤1} θ(2^{-n-i}ξ) = θ(2^{-n}ξ)`.
- `φ` equal to `1` on `1 ≤ |ξ| ≤ 2`: for instance `∑_{|i|≤1} (θ(2^{-i}ξ) + θ(-2^{-i}ξ))`.

## 2. The projection to the orthant is bounded on `L^p(ℝ^d)`

Take `χ = θ`. The operators `𝒰_𝐧` have symbols `θ_𝐧 = ∏ θ(2^{-n_j}ξ_j)`, and
`θ_𝐧 ∑_{‖𝐢‖≤1} θ_{𝐧+𝐢} = θ_𝐧`. By uniqueness of symbols (S1) of `subord` holds with `ν = 1`; the
square function bounds are Phase 3 (`eLpNorm_squareFunction_tensorKernelOperator_le`), for
the kernels and their transposes. So `{𝒰_𝐧}` is subordinate to its own kernels, and Theorem T2
(first part) with `λ ≡ 1` applies. Since `∑ ΔH_𝐧 f = f`, its hypothesis holds with
`A = 1`. Hence `P f = ∑_𝐧 𝒰_𝐧 f` converges unconditionally and `‖P f‖_p ≤ C ‖f‖_p`. By section 0
(series) `P` has symbol `∑ θ_𝐧 = 1_O`.

This replaces the Hilbert transform.

## 3. Marcinkiewicz-Zygmund

If `‖T f‖_p ≤ A ‖f‖_p`, then `‖(∑_𝐧 |T g_𝐧|²)^{1/2}‖_p ≤ A ‖(∑_𝐧 |g_𝐧|²)^{1/2}‖_p`, `1 ≤ p < ∞`.
For finitely many `g_1, …, g_N` integrate `‖∑ z_i T g_i‖_p^p ≤ A^p ‖∑ z_i g_i‖_p^p` over
`z` in the unit ball of `ℂ^N`. By rotation invariance `∫ |⟨z, a⟩|^p dz = c |a|^p` with
`0 < c < ∞`, so `c` cancels after Tonelli. Monotone convergence gives the infinite sum.

## 4. The sharp blocks and the upper Littlewood-Paley inequality

For almost every `ξ ∈ ℝ`, with `h = 1_{(0,∞)}`, `1_{2^n<|ξ|≤2^{n+1}} = h(ξ-2^n) - h(ξ-2^{n+1})
+ h(ξ+2^{n+1}) - h(ξ+2^n)`. Multiplying over `j`, `1_{D_𝐧}` is a sum of `4^d` terms `± 1_O(ξ - a)`
with `a = a(s,𝐧)`. So `𝒯_𝐧 := ∑_s ± M_{a(s,𝐧)} P M_{-a(s,𝐧)}` is bounded on `L^p` and has
symbol `1_{D_𝐧}`; it is the only such operator.

Let `𝒰_𝐧` now belong to `χ = φ`. The symbol of `𝒰_𝐧` is `1` on `D_𝐧`, so `𝒯_𝐧 = 𝒯_𝐧 𝒰_𝐧 = 𝒰_𝐧 𝒯_𝐧`
(`reproduce`, tex:693-696). For each `s`, section 3 with `T = P`, `g_𝐧 = M_{-a(s,𝐧)} 𝒰_𝐧 f`
gives
`‖(∑_𝐧 |𝒯_𝐧 f|²)^{1/2}‖_p ≤ 4^d ‖P‖ ‖(∑_𝐧 |𝒰_𝐧 f|²)^{1/2}‖_p ≤ C ‖f‖_p`,
because `|M_a u| = |u|`. No iteration over the coordinates is needed.

The lower inequality follows by duality: `∫ f g = ∑ ∫ 𝒯_𝐧 f · 𝒯_𝐧 g`, then Cauchy-Schwarz,
Hölder, and the upper inequality at `p'`.

## 5. Theorem T1

`{𝒯_𝐧}` is subordinate to the kernels of `φ` with `ν = 0`: adjoints by the pairing (`D_𝐧 = -D_𝐧`),
(S1) by uniqueness of symbols, (S2) by section 4 for `p` and `p'` and by consistency. The operators
are mutually orthogonal projections (`1_{D_𝐦} 1_{D_𝐧} = δ 1_{D_𝐧}`), they are dilation covariant
(`2^𝐡 D_𝐧 = D_{𝐧+𝐡}`), and `∑ 𝒯_𝐧 f = f`: T2 (first part) with `λ ≡ 1` gives convergence and a
bounded sum operator, whose symbol is `∑ 1_{D_𝐧} = 1` a.e. Both parts of T2 give T1.

Differences from the paper: tex:699-704 is proved and not cited; `φ` need not be even, since
K4) is part of section 1.
