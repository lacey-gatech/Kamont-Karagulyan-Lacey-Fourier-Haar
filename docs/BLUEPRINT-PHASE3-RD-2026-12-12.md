# Phase 3 in `ℝ^d`: proofs of P1, T2 and C-smooth (2026-12-12)

Replaces sections 5-7 of BLUEPRINT-PHASE3-2026-12-12.md. Written by the orchestrator
from that plan and its review; not refereed separately, Lean is the check. The
one-dimensional inputs are proved in the library. Notation: `D_𝐧 = ΔH_𝐧`,
`|𝐡| = ∑|h_j|`, `sq(u) = (∑_𝐧|u_𝐧|²)^{1/2}`, `c > 0` a rate depending on `(δ,p)` only.

## 1. Kernel calculus (TensorOperator, TensorHaarKernel)
Every operator used is `f ↦ ∫ ∏_j k_j(x_j,y_j) f(y) dy` with one-variable kernels of
Schur class (`sup_x∫|k|dy`, `sup_y∫|k|dx` finite). Schur's test on the product kernel:
bounded on `L^p`, `1<p<∞`, and `∫∏|k_j||f| < ∞` for a.e. `x`. Fubini, once, gives:
composition = product of the one-variable compositions; adjoint for `∫fg` = transposed
kernels; `∑_{i∈s^d} ∏_j k_{j,i_j} = ∏_j ∑_{a∈s} k_{j,a}`; changing each `k_j` on a null
set changes nothing. In one variable, with `d_n = 2^n1_{I_n(x)}(y) - 2^{n-1}1_{I_{n-1}(x)}(y)`:
`d_n` is symmetric, `d_m∘d_n = δ_{mn}d_n`, `d_n∘K_{n+h} = K_{h,n}`, and
`(K_{n+h}∘d_n)(x,t) = K^T_{h,n}(t,x)`, where `K^T_n(x,y) = K_n(y,x)` is again adapted.
*Separate variables.* Let `A_l(x) = ∫∏_{j∈l}|k_j(x_j,y_j)||f(x←y_l)|dy_l` for a set `l` of
coordinates. By induction on `l`, the iterated operator equals the product integral at
every `x` with `A_l(x) < ∞`: `A_{j,l}(x) = ∫|k_j(x_j,s)|A_l(x←s)ds < ∞` gives
`A_l(x←s) < ∞` for a.e. `s` with `k_j(x_j,s) ≠ 0`. `|d_n| = 2^{n-1}1_{I_{n-1}(x)}(y)`, so
`d_nφ` integrable means `φ` integrable on `I_{n-1}(x)`: no junk values interfere.

## 2. One variable at a time (TensorVectorBound, TensorLittlewoodPaley)
`lintegral_le_of_lmarginal_le`: an inequality between integrals over each line in direction
`j` integrates to `ℝ^d`. State the step for an arbitrary finite index type and one
coordinate, then iterate over the coordinates.
- Positive kernels: the product kernel is the composition of the one-coordinate operators
  (Tonelli), each bounded by `C 2^{-c|h_j|}` on `L^p(ℓ²)` by `TransitionVectorBound`.
- Upper LP: step `∫(∑_i∑_n|D^{(j)}_n g_i|²)^{p/2} ≤ C∫(∑_i|g_i|²)^{p/2}`, from
  `lintegral_haar_square_le` with `H = EuclideanSpace ℂ ι`, `G(s) = (g_i(x←s))_i`.
- Lower LP: step `∫(∑_i|∑_n D^{(j)}_n g_{i,n}|²)^{p/2} ≤ C∫(∑_{i,n}|g_{i,n}|²)^{p/2}`, from
  `lintegral_haar_sum_le`, same `H`; peel off coordinate `0` first with the inner sums as data.
- Choose every `C ≥ 1`. If the right side is `∞` the claim is trivial; otherwise a.e. line
  is in `L^p` and nothing is junk.

## 3. `L^p` level (LpSquareFunction, LpSums, HaarBlockEstimates)
- (i) `‖sq(D_𝐧f)‖_p ≤ C‖f‖_p`. (ii) `D_𝐧u_𝐧 = D_𝐧D_𝐧u_𝐧`, so `‖∑_{𝐧∈E}D_𝐧u_𝐧‖_p ≤ C‖sq_E(D_𝐧u_𝐧)‖_p`;
  tails of a finite `‖sq‖_p` tend to 0, so `∑D_𝐧u_𝐧` converges unconditionally, with the bound.
- (iii) If `u_𝐧 = 𝒰^±_𝐧u_𝐧` then `D_𝐧u_{𝐧+𝐡} = ∑_𝐢 D_𝐧𝒰_{𝐧+𝐡+𝐢}u_{𝐧+𝐡}`, whose terms have the kernel
  `∏K_{h_j+i_j,n_j}`. Section 2, Minkowski over `𝐢` and `2^{-c|𝐡+𝐢|} ≤ 2^{cdν}2^{-c|𝐡|}` give
  `‖sq_𝐧(D_𝐧u_{𝐧+𝐡})‖_p ≤ C2^{-c|𝐡|}‖sq(u)‖_p`.

## 4. `∑D_𝐧 = I` (HaarPartialSums, Internal/HaarResolution)
The box sum over `[-N,N]^d` has the product of the kernels `e_N - e_{-N-1}`,
`e_N = 2^N1_{I_N(x)}(y)`. These operators are bounded on `L^p` uniformly in `N` (Schur, rows and
columns `≤ 2`), so take `f` continuous with support in `[-R,R]^d`, `|f| ≤ m∏1_{[-R,R]}(x_j)`. Expand
the product. The term `∏e_N` tends to `f` pointwise by continuity; a term with some `e_{-N-1}` is
`≤ m∏(averages of 1_{[-R,R]})` and tends to 0 pointwise. All are `≤ m∏_j 4·M1_{[-R,R]}(x_j)`, which is in
`L^p(ℝ^d)` by the maximal theorem. Dominated convergence. With (ii): the full unconditional sum is `f`.

## 5. P1 (Internal/HaarBlockDecay)
`u_𝐧 = S_𝐧f` satisfies (iii) by (S1), and `‖sq(u)‖_p ≤ B‖f‖_p`: (ii), (iii) give `A_𝐡` and its bound.
For `B_𝐡`: from `S_𝐧𝒰^±_𝐧 = S_𝐧` and duality, `S'_𝐧g = (𝒰^±_𝐧)^T S'_𝐧g`, where `(𝒰^±)^T` is the band
operator of `K^T`. For finite `E` and `g ∈ L^{p'}`,
`∫∑_E(S_{𝐧+𝐡}D_𝐧f)g = ∑_E∫(D_𝐧f)(D_𝐧S'_{𝐧+𝐡}g)`, at most `‖sq_E(D_𝐧f)‖_p·CB2^{-c|𝐡|}‖g‖_{p'}` by (iii) for
`(K^T, p')`. By the converse of Hölder this bounds the partial sums by tails: convergence and norm.

## 6. T2 (TransferenceSeries, Internal/TransferenceForward, Internal/TransferenceReverse)
No reduction to finite arrays. Let `|λ| ≤ 1`, `g_𝐡 = A_𝐡f` (P1). By continuity `D_𝐦g_𝐡 = D_𝐦S_{𝐦+𝐡}f`.
For `E ⊂ ℤ^d` finite, `R^E_𝐡 = ∑_𝐦 1_E(𝐦+𝐡)λ(𝐦+𝐡)D_𝐦g_𝐡` has `‖R^E_𝐡‖_p ≤ C‖g_𝐡‖_p ≤ C'B2^{-c|𝐡|}‖f‖_p` by the uniform
Haar multiplier bound, and tends to `R_𝐡` (no `1_E`) as `E ↑`. Since `S_𝐧f = ∑_𝐡D_{𝐧-𝐡}S_𝐧f`,
`∑_{𝐧∈E}λ(𝐧)S_𝐧f = ∑_𝐡R^E_𝐡`. Dominated convergence of series (`tendsto_tsum_of_dominated_convergence`):
`∑_𝐧λ(𝐧)S_𝐧f` converges unconditionally and equals `∑_𝐡R_𝐡`. Hence a.e., for all `k` at once,
`S*_Λf ≤ ∑_𝐡 ℋ*_{Λ_𝐡}(A_𝐡f)`, `Λ_𝐡(k,𝐦) = λ_k(𝐦+𝐡)`. Dilations: `ℋ*_{Λ_𝐡}` satisfies every bound that `ℋ*_Λ`
does. Strong: sum the norms. Weak: `weakLpNorm_tsum_le`.
*Reverse.* Same with `D_𝐦f = ∑_𝐡S_{𝐦+𝐡}D_𝐦f`, `g_𝐡 = B_𝐡f`, `S_𝐧g_𝐡 = S_𝐧D_{𝐧-𝐡}f`, `Λ_{-𝐡}`, and the uniform multiplier
bound for `S`, which the forward argument has just proved.

## 7. C-smooth (KernelSquareFunction, Internal/KernelSubordination)
`𝒰_𝐧f = ∑_𝐡𝒰_𝐧D_{𝐧-𝐡}f` in `L^p`. With `𝐦 = 𝐧-𝐡`, `𝒰_{𝐦+𝐡}D_𝐦D_𝐦f` has the transposed kernels of `K^T`, so
`‖sq‖_p ≤ C2^{-c|𝐡|}‖sq(D_𝐦f)‖_p ≤ C'2^{-c|𝐡|}‖f‖_p` by Section 2; sum over `𝐡` by Minkowski. All four
bounds of `IsSubordinate` are instances: `(K,p)`, `(K,p')`, `(K^T,p)`, `(K^T,p')`.
K5): `(K_n∘∑_iK_{n+i})(x,·) - K_n(x,·)` is integrable and has integral 0 over every rational
interval, for a.e. `x`; so it vanishes a.e. Tensorize with Section 1. The norm inequalities are T2.
