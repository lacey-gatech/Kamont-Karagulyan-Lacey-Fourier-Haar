# On maximal Fourier multipliers over dyadic blocks: a Lean 4 formalization

This repository contains the paper *On maximal Fourier multipliers over dyadic blocks* by Anna Kamont,
Grigori A. Karagulyan and Michael T. Lacey ([PDF](Fourier_Haar_Multiplers.pdf), [TeX](Fourier_Haar_Multiplers.tex)),
and a formalization of its results in Lean 4 with Mathlib.

Every theorem, proposition, lemma and corollary that the paper states and proves is proved in Lean. There is no `sorry`,
no axiom beyond Lean's three standard ones, and no result from the literature is assumed.

## The main results

For $`\mathbf n\in\mathbb Z^d`$ let $`\mathcal T_{\mathbf n}`$ be the Fourier projection onto the dyadic block
$`\{2^{n_j} \lt |\xi_j|\le 2^{n_j+1},\ 1\le j\le d\}`$, and let $`\Delta H_{\mathbf n}`$ be the projection onto the
corresponding block of the $`d`$-dimensional Haar system. For an array $`\Lambda=\{\lambda_k(\mathbf n)\}`$ with
$`|\lambda_k(\mathbf n)|\le 1`$ put

```math
\mathcal T^*_\Lambda f=\sup_k\Big|\sum_{\mathbf n}\lambda_k(\mathbf n)\,\mathcal T_{\mathbf n}f\Big|,
\qquad
\mathcal H^*_\Lambda f=\sup_k\Big|\sum_{\mathbf n}\lambda_k(\mathbf n)\,\Delta H_{\mathbf n}f\Big|.
```

**Theorem 1.1.** For $`1 \lt p \lt \infty`$ and every such $`\Lambda`$, the two maximal operators have comparable norms, with
constants that depend on $`d`$ and $`p`$ only:

```math
\|\mathcal T^*_\Lambda\|_{L^p\to L^p}\sim\|\mathcal H^*_\Lambda\|_{L^p\to L^p},
\qquad
\|\mathcal T^*_\Lambda\|_{L^p\to L^{p,\infty}}\sim\|\mathcal H^*_\Lambda\|_{L^p\to L^{p,\infty}}.
```

**Theorem 1.2.** For arrays with $`N\ge 2`$ rows, the largest of these $`L^p\to L^p`$ norms is comparable to
$`(1+\log N)^{d/2}`$, for both operators.

## Where each result is

The numbers are those printed in the PDF. All Lean names are in the namespace `FourierHaarMultipliers`.

| Paper | Content | Lean theorem |
|---|---|---|
| Theorem 1.1 | Fourier and Haar maximal operators on ℝᵈ are comparable | [`maximalSum_blockMultiplier_equiv_haar`](FourierHaarMultipliers/Frozen/MaximalEquivalence.lean) |
| Theorem 1.2 | the sharp bound (1 + log N)^(d/2) | [`maximalSum_boundedArrays_equiv_log`](FourierHaarMultipliers/Frozen/LogarithmicBound.lean) |
| Lemma 2.1 | pointwise bound for the transition operators | [`transitionKernel_lintegral_le`](FourierHaarMultipliers/Frozen/PointwiseLemma.lean), [`eNorm_transitionOperator_le`](FourierHaarMultipliers/Frozen/TransitionOperatorBound.lean) |
| Proposition 3.2 | geometric decay away from the diagonal | [`exists_haarBlock_sum_decay`](FourierHaarMultipliers/Frozen/HaarBlockDecay.lean) |
| Theorem 3.4 | the transference principle, both directions | [`maximalSum_le_haar`](FourierHaarMultipliers/Frozen/TransferenceForward.lean), [`haar_le_maximalSum`](FourierHaarMultipliers/Frozen/TransferenceReverse.lean) |
| Corollary 3.5 | transference for smooth kernel families | [`exists_isSubordinate_tensorKernelOperator`](FourierHaarMultipliers/Frozen/KernelSubordination.lean) |
| Theorem 5.1 | the periodic version of Theorem 1.1, on 𝕋ᵈ | [`torusMaximalSum_torusBlock_equiv_haar`](FourierHaarMultipliers/Frozen/TorusMaximalEquivalence.lean) |
| Lemmas 5.2, 5.3, 5.4 | shifts of the array | [`torusMaximalSum_haar_shiftArray_le`](FourierHaarMultipliers/Frozen/TorusHaarShift.lean), [`torusMaximalSum_shiftArray_le_add_two`](FourierHaarMultipliers/Frozen/TorusShiftDown.lean), [`torusMaximalSum_shiftArray_neg_le`](FourierHaarMultipliers/Frozen/TorusShiftUp.lean) |
| Theorem 6.1 | maximal inequality for product martingale differences | [`exists_productSystem_maximal_le`](FourierHaarMultipliers/Frozen/ProductSystemMaximal.lean) |
| Lemma 6.3 | ℓ²(X) is as smooth as X | [`isSmoothSpace_lp_two`](FourierHaarMultipliers/Frozen/SmoothSpaceLpTwo.lean) |
| Theorem 6.4 | multiple martingale transforms with coefficients in a smooth Banach space | [`exists_productSystem_smooth_le`](FourierHaarMultipliers/Frozen/ProductSystemSmooth.lean) |
| Corollary 7.2 | log n is a PC-multiplier, hence a Weyl and an RC-multiplier | [`isPCMultiplier_log_of_isShellPolynomialSystem`](FourierHaarMultipliers/Frozen/LogPCMultiplier.lean) |
| Corollary 7.3 | the criterion for UC-multipliers | [`isUCMultiplier_of_isShellPolynomialSystem`](FourierHaarMultipliers/Frozen/ShellUCMultiplier.lean) |

These are 17 of the 25 main Lean theorems. The other eight state facts that the paper uses in its text, such as the existence of the
operators $`\mathcal T_{\mathbf n}`$ on $`L^p`$ and the Littlewood–Paley inequality for them; [AGENTS.md](AGENTS.md)
lists them all.

## Reading the statements

A proof checked by Lean is only as good as the statement it proves. To judge the statements you need only the folder
[`FourierHaarMultipliers/Frozen/`](FourierHaarMultipliers/Frozen): it holds the 25 theorems and the 49 definitions they
are built from, one per file, each with a reference to lines of the TeX file. Some conventions:

- $`\mathbb R^d`$ is `Fin d → ℝ`, functions are complex-valued, and $`\mathbb T^d`$ is Mathlib's `UnitAddTorus (Fin d)`.
- An inequality between operator norms is stated through bounds: every $`A\in[0,\infty]`$ that bounds one operator gives
  the bound $`C\cdot A`$ for the other. The order of the quantifiers shows what $`C`$ depends on.
- Infinite sums of blocks are unconditional sums in $`L^p`$, and their convergence is part of what is proved.
- In Theorem 1.2 the upper bound is proved for every array, and the lower bound for one array with entries 0 and 1. That the
  maximum over all arrays is attained is not claimed.
- Sequences in Section 7 are numbered from 0, so the weight log n appears as `log (n + 1)`.

Each choice of this kind is recorded as a numbered ruling, R1 to R48, in the `docs/PROPOSAL-PHASE*.md` files.

## Differences from the paper

Some Lean proofs take another route than the printed ones:

- **Theorem 5.1** is deduced from Theorem 1.1 by transference between 𝕋ᵈ and ℝᵈ.
- **Theorem 1.2** uses a form of Theorem 6.1 for families that need not be products. Its lower bound comes from a direct
  example with Rademacher functions.
- **Corollaries 7.2 and 7.3** both follow from one maximal inequality, without the multiplier theorems cited there.

Not formalized are the remarks, the results that the paper only quotes from the literature, and the periodic version of
Theorem 1.2, which the paper mentions but does not state.

[docs/SOURCE-FINDINGS.md](docs/SOURCE-FINDINGS.md) lists 29 remarks on the text of the paper, made while formalizing it.
None affects a result proved here. The short ones have been corrected in the TeX file and the PDF; the list says which.

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean (4.36.0) by itself.

```bash
git clone https://github.com/lacey-gatech/Kamont-Karagulyan-Lacey-Fourier-Haar.git
cd Kamont-Karagulyan-Lacey-Fourier-Haar
lake exe cache get   # download the compiled Mathlib
lake build
```

To see which axioms a theorem rests on, save this as `Check.lean` in the main folder and run `lake env lean Check.lean`:

```lean
import FourierHaarMultipliers

#check @FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar
#print axioms FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar
```

The answer should be `[propext, Classical.choice, Quot.sound]`, Lean's standard axioms.

After a build, these scripts check that the frozen statements match their recorded form and that their proofs are complete:

```bash
python3 scripts/frozen_seal_integrity.py
python3 scripts/frozen_abi.py --verify docs/frozen-anchors.json
python3 scripts/frozen_structures.py
```

## What is in the repository

| Path | Content |
|---|---|
| `FourierHaarMultipliers/Frozen/` | the statements: 25 theorems and 49 definitions |
| `FourierHaarMultipliers/Internal/` | the last step of the proof of each of these theorems |
| `FourierHaarMultipliers/*.lean` | the library that the proofs rest on |
| [DEPGRAPH.md](DEPGRAPH.md), [DEPGRAPH_COVERAGE.md](DEPGRAPH_COVERAGE.md) | how the parts of the paper depend on each other, and where each is in Lean |
| [docs/SOURCE.md](docs/SOURCE.md) | list of the paper's statements, with line numbers and Lean modules |
| `docs/` | proposals and rulings, proof plans, audits, reviews and handoffs |
| [AGENTS.md](AGENTS.md) | rules for working on this repository |

## How it was made

The Lean code was written in December 2026 by AI agents (Claude, by Anthropic), with the workflow of
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills). Michael Lacey approved the
formal statements before they were frozen. The audits and reviews in `docs/` were also written by AI agents, separate from those
that wrote the code; they are not reports by human referees.
