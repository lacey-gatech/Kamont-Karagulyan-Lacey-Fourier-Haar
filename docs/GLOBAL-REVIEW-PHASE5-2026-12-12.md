PASS

# Global root-closure topology review, Phases 1-5

- Reviewer: reviewer-global-phase5-2026-12-12. Not the writer, not a slice reviewer. I wrote no line of the graph as it stands.
- Scope: nineteen roots, 163 nodes, 705 edges, 201 coverage items. The records under review are the 44 PROPOSED nodes (19 frozen anchors, 25 intermediate nodes) and the 60 PROPOSED coverage items `cov5-*`.
- Source re-read: tex:700-1015 and tex:218-230.
- Lean read, with proofs: the seventeen Phase 5 modules WeakNorm, TorusCube, DyadicIndex, SchwartzTiles, AveragingOperator, StepSymbols, BandDecomposition, TorusFourier, TorusHaarKernel, TorusHaar, TorusHaarFunction, TransferenceToTorus, TransferenceToLine, TorusSeries, TorusMaximal, TorusShifts, TorusShiftsHaar, and the seven providers `Internal/Torus*.lean`. Statements: the nineteen new files in `Frozen/` and the older frozen definitions they use.
- Linter (`scripts/proof_depgraph.py`, exit code read from the program itself, options `--require-complete-coverage --require-all-reachable`): exit 0 on the files as given; exit 0 (`--write-dashboard`, then `--check`) on the corrected copies; exit 0 with `--require-reviewed` on a further copy in which the 44 nodes and 60 items are marked REVIEWED with this reviewer. With `--require-reviewed` on the corrected copies themselves the exit code is 1, as it must be while the records are PROPOSED.
- Corrected copies, in `<scratch>/workers/GLOB5/`: `DEPGRAPH.corrected.md` (`80c74a7315b355c4a98cd388499cbf0eda609800d0903a193296435fbdaffad1`) and `DEPGRAPH_COVERAGE.corrected.md` (`b5572a151baab6436cd853ba4cd0117dc5efff624376d091cc03d7230cda4bf3`). They contain the replacements below and nothing else. The records in them are still PROPOSED. The marked copies are `DEPGRAPH.marked.md` and `DEPGRAPH_COVERAGE.marked.md` in the same folder.

**Files as read (sha256)**

| File | sha256 |
|---|---|
| DEPGRAPH.md (snapshot, equal to the live file) | `52007981e7bafa240d0e0c51e5e7f76032621eeb5fa0a60b5076907e1bb92abe` |
| DEPGRAPH_COVERAGE.md (snapshot, equal to the live file) | `71ccd4a76a689cf95cab5e24e519c9cd21b8e930b4010eb0cd498f18770e6f38` |
| depcheck.txt | `012581d1d9ba2be58cbf0d298874b01c5593b2649fb2a2cab10595d7142b2f1b` |
| Fourier_Haar_Multiplers.tex | `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` |
| AGENTS.md | `f391b1e4409c7f1099ea818c149ab29dcc27f63420371cf64f2bca63615e6b88` |
| docs/frozen-anchors.json | `be431dd17c5ee5944d5a1738b80a36f49149cf1687ba9cd3bce0393c100a6c6f` |
| docs/GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md | `67862a324a5cdb082abc812169df85729a5a88d1cc7dc6c33237e599afd7c28d` |
| docs/GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md | `3890190614209f3a3aa6bb7675e990a9334cae767cf281664c62700c5845c88a` |
| docs/PROPOSAL-PHASE5-2026-12-12.md (rulings R29-R35) | `56e7cda4bb53e5edaead493a52dc209f6e03995c1c63a49f8d7c0d22368e956f` |
| docs/SOURCE-FINDINGS.md | `8485648ff9f00481f6b726072b4f8e5df3de994c568c543e31cb1952a8d3eed6` |
| scripts/proof_depgraph.py (run, not reviewed) | `9919757b86ada5758c3635b521f73ebf8057fa8ae09762f5cf4b63387b6e20ee` |
| `shasum -a 256 *.lean` in `FourierHaarMultipliers/`, piped to `shasum -a 256` (60 files) | `ad3b0372b04ad090647201f9596883a31d8db768a5b0e91d5d449c39e8eb4c60` |
| the same for `Frozen/*.lean` (58 files) | `1abda50fefd341b000e84faccbf4d941d808ef0cca758816f5b4e75ce4de78ba` |
| the same for `Internal/*.lean` (22 files) | `556ea75dc53510b51b7bf2cd9e98689aa958fb6ae0a8dc50915618e93c0edfa0` |

The last three rows identify the state of the Lean files during the review; I did not read all of them.

**Blocking means:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, or uncovered source. I found none. No field of any node or item needs a change. Findings 1 and 2 are sentences outside the records that go out of date with this review. Finding 3 lists preferences.

## May the PROPOSED records be marked REVIEWED?

**Yes, all 44 nodes and all 60 coverage items, now, with `REVIEWER: reviewer-global-phase5-2026-12-12`.** I change no line in any of them, so for each of them I did not write the final wording.

This includes the records whose present wording comes from someone other than the writer. I checked these word by word against the tex and the Lean:

- by the reviewer of slice A: s-torus-multiplier, s-transfer-to-line, s-line-le-torus-cell, s-torus-series, s-torus-maximal-from-line, s-line-maximal-from-torus;
- by the reviewer of slice B: d-frequency-block, d-torus-block, e-haardil, e-trigdil, s-array-bound, l-up;
- by the director: one clause of s-cell-index (Δ_𝐧 in SOURCE_HYPOTHESES).

Every fenced replacement line of the two slice reviews is in the graph.

**Records whose wording I change:** none.

**Text that I wrote and that another person must read:** the two fields GLOBAL_*, the last sentence of the intro paragraph on Phase 5, and the last sentence of the preamble of the coverage manifest.

## Roots

| Root | Closure | Phase 5 nodes in it | Verdict |
|---|---|---|---|
| l-pointwise | 25 | 0 | PASS, unchanged |
| l-pointwise-op | 32 | 0 | PASS, unchanged |
| e-pointd | 33 | 0 | PASS, unchanged |
| c-haar-resolution | 32 | 0 | PASS, unchanged |
| p-p1 | 65 | 0 | PASS, unchanged |
| t-t2-forward | 75 | 0 | PASS, unchanged |
| t-t2-reverse | 76 | 0 | PASS, unchanged |
| cor-c-smooth | 79 | 0 | PASS, unchanged |
| c-haar-block-expansion | 17 | 0 | PASS, unchanged |
| c-block-multiplier-resolution | 97 | 0 | PASS, unchanged |
| e-sharplp | 97 | 0 | PASS, unchanged |
| t-t1 | 98 | 0 | PASS, unchanged |
| c-torus-block-resolution | 116 | 16 | PASS |
| c-torus-haar-resolution | 48 | 13 | PASS |
| c-torus-haar-expansion | 47 | 12 | PASS |
| t-t3 | 130 | 30 | PASS |
| l-haarshift | 55 | 17 | PASS |
| l-down | 120 | 20 | PASS |
| l-up | 137 | 37 | PASS |

Older part: I compared the 119 older nodes and 141 older items by script with the corrected copies of the Phase 4 review. None is missing or added, and no field differs except the status and reviewer lines. So "No older record was changed" is true, and Phase 5 broke nothing there.

The seven new roots agree with the frozen Lean statements in hypotheses, order of quantifiers, dependence of constants and conclusion. For the 19 new anchors the path, export name, contract, source range, provider and ABI hash in the graph equal those in docs/frozen-anchors.json. The file hashes of all 39 definition anchors and all 242 definition-closure entries in the manifest match the files.

How each proof is assembled from the direct dependencies:

- **c-torus-block-resolution.** (i) and (ii) are the composition rule and the self-adjointness in s-torus-multiplier, for the finite frequency sets Δ_𝐧. (iii) is s-torus-series (a).
- **c-torus-haar-expansion.** s-torus-haar-line writes ΔH_𝐧 f on the unit cube as U_𝐧 applied to the extension of f by 0. s-unit-haar-ops and s-tensor-operator give U_𝐧 as an integral operator with a tensor kernel, and s-torus-haar-kernel writes that kernel as the finite sum of h_{𝐧,𝐤}(x) h_{𝐧,𝐤}(y). s-torus-cube carries the integral back to 𝕋^d. The sum is finite, so it may be taken out of the integral.
- **c-torus-haar-resolution.** (i), (ii) and (iv) are parts of s-torus-haar-line. (iii) for all f, g in L^p uses that ΔH_𝐧 f is bounded, which the expansion gives; then both integrals converge and the kernel is symmetric.
- **t-t3.** Put Λ~(𝐧) = Λ(𝐧^+) and Λ'(𝐧) = Λ((𝐧+𝟏)^+) on ℤ^d. s-torus-haar-norms compares ℋ*_Λ on 𝕋^d with ℋ*_{Λ~} on ℝ^d, with constant 1 in both directions. t-t1 passes to 𝒯*_{Λ~}. The shift by 𝟏 is a dilation on ℝ^d (s-dilation-shift, s-sharp-orthogonal-dilation) and gives 𝒯*_{Λ'}. s-torus-maximal-from-line and s-line-maximal-from-torus pass to 𝒯*_Λ on 𝕋^d. The constants of T1 and of the two transference steps precede Λ and A, so C depends on d and p only. (i) and (ii) are s-torus-series (b) and s-torus-haar-line.
- **l-haarshift.** For h ≥ 0, e-haardil supplies the hypotheses of the abstract shift principle s-torus-dilation (c), with loss 2. For h < 0, s-torus-haar-norms passes to ℝ, s-line-haar-shift-up gives the bound there, and s-torus-haar-norms passes back. Both passages have constant 1, so the factor of A stays 1.
- **l-down.** e-trigdil supplies the hypotheses of s-torus-dilation (c); s-torus-series gives the convergence.
- **l-up.** s-array-bound gives ‖Λ‖ ≤ A. The array Λ/max(A,1) is bounded by 1; t-t3 passes to the Haar side, l-haarshift with -h shifts, t-t3 passes back. Both inequalities of the source follow from the stated one with C_p = max(C,1).

The nodes below them that carry the new argument:

- **s-transfer-to-torus.** f = g · e^{πi(x_1+…+x_d)} · η with η from s-schwartz-tiles. The 𝐣-th term has its frequencies in the open cube 𝐣 + (0,1)^d, where the symbol is constant.
- **s-band-split.** For fixed x the function u(x,·) is the cube projection (s-step-symbols) of a function that s-schwartz-tiles (a) reproduces; Hölder on the lattice sum and the tiling of s-torus-cube give (c).
- **s-transfer-to-line.** W_k f(x) = V_k(x,x) = ∫ ψ(z) V_k(x,x-z) dz; s-averaging, with the L^1 hypothesis from s-schwartz-tiles (c), then the hypothesis on 𝕋^d for each y, then s-band-split (c). The passage from Schwartz functions to L^p is s-weak-norm.
- **s-averaging.** Strong bound: Hölder on each row. Weak bound: S ≤ s + H with the dyadic majorant H, the L^1 hypothesis for H, Markov. It needs p > 1 and only the definition and level-set bound from s-weak-norm.
- **s-torus-le-line-cell, s-line-le-torus-cell.** The two indices ν and c differ by one unit on the negative half-line (s-cell-index (b)), which the 2^d orthant projections of s-step-symbols absorb. The projections act on ℝ^d only.
- **s-line-maximal-from-torus.** The arrays are cut off to {0,…,N}^d; the bound for the cut-off arrays is uniform in N by s-torus-series, and s-weak-norm (f) lets N → ∞.

**Circular arguments.** The graph is acyclic, and I found no cycle in disguise. The order is T1 → transference → T3 → Lemma up.

1. The closure of t-t3 contains none of l-haarshift, l-down, l-up, e-haardil, e-trigdil, s-torus-dilation, d-shift-array. The shift inside the proof of T3 is the one on ℝ^d from Phase 3.
2. The closure of l-haarshift contains neither t-t1, t-t3 nor l-up, so l-up may use both l-haarshift and t-t3.
3. s-torus-series is used in both directions of the transference and in c-torus-block-resolution. It uses c-block-multiplier-resolution and s-torus-le-line-cell, not T3.
4. t-t3 is in the closure of none of the three resolution and expansion roots, nor of l-down.
5. The closure of t-t1 contains no Phase 5 node.

**Junk values.** torusHaarBlock is 0 when ΔH_𝐧 f is not in L^p; c-torus-haar-resolution (i) excludes this for 1 < p < ∞. The default value 0 of `∑'` in the maximal sums is excluded by the summability in t-t3 (i), (ii) and, in the three shift lemmas, by the bound on the array. Lemma up assumes no bound on Λ, but a finite A gives one. Divergent Bochner integrals do not occur, since the measure of 𝕋^d is finite. A = ∞ is allowed in T3 and harmless. d = 0 is allowed in the d-dimensional statements and harmless.

## Nodes

"Lean" answers: do the declarations named in the record, together, state what the node states?

| Node | Verdict | Lean | Remark |
|---|---|---|---|
| d-torus-measure | PASS | yes | R29; normalized Haar measure, also for d = 0 |
| d-torus-lp | PASS | yes | |
| d-frequency-block | PASS | yes | equal to (pblocks), tex:721-725 |
| d-torus-block | PASS | yes | R30; finite sum of f^(𝐣) e_𝐣 over Δ_𝐧 |
| d-torus-haar-average, d-torus-haar-difference, d-torus-tensor-haar-difference | PASS | yes | R31; ΔH_0 is the mean |
| d-torus-haar-block | PASS | yes | R31; default value 0, see "Junk values" |
| d-torus-haar-function | PASS | yes | R31 |
| d-torus-maximal-sum, d-torus-weak-lp-norm | PASS | yes | R33 |
| d-shift-array | PASS | yes | λ_k(𝐦) = 0 off ℕ^d, tex:804-807 |
| s-weak-norm | PASS | yes | (a)-(g); A = ∞ is allowed in (g) |
| s-torus-cube | PASS | yes | (a)-(d) |
| s-cell-index | PASS | yes | (a) with nonempty blocks; (c) also right at the end points of the intervals |
| s-schwartz-tiles | PASS | yes | (a)-(c); three separate theorems |
| s-averaging | PASS | yes | one C for both norms |
| s-step-symbols | PASS | yes | (a)-(d) |
| s-line-operator | PASS | yes | Lean takes the operators with symbols; the NOTE says so |
| s-torus-multiplier | PASS | yes | |
| s-transfer-to-torus | PASS | yes | |
| s-band-split | PASS | yes | (a)-(c); order of the two variables as the NOTE says |
| s-transfer-to-line | PASS | yes | finite support of the symbols is in the hypotheses |
| s-torus-le-line-cell, s-line-le-torus-cell | PASS | yes | one constant for each choice of the norm |
| s-torus-series | PASS | yes | (a), (b) |
| s-torus-maximal-from-line, s-line-maximal-from-torus | PASS | yes | |
| s-unit-haar-ops | PASS | yes | |
| s-torus-haar-line | PASS | yes | |
| s-torus-haar-norms | PASS | yes | equality of the two bounds, strong and weak |
| s-torus-haar-kernel | PASS | yes | private lemmas, as the record says |
| s-torus-dilation | PASS | yes | strong norm only (R34) |
| e-haardil | PASS | yes | (a)-(d); the remark on the generation m - h is right |
| e-trigdil | PASS | yes | (a)-(d) |
| s-line-haar-shift-up | PASS | yes | private lemma, as the record says |
| s-array-bound | PASS | yes | no bound on Λ is assumed |
| c-torus-block-resolution, c-torus-haar-resolution | PASS | yes | frozen; R32 |
| c-torus-haar-expansion | PASS | yes | frozen; R31 |
| t-t3 | PASS | yes | frozen; R33; one constant for the four implications |
| l-haarshift | PASS | yes | frozen; R34; factor 1 on A |
| l-down | PASS | yes | frozen; R34; the additive constant is 2 |
| l-up | PASS | yes | frozen; R35; C does not depend on h |

I settled every hit in `depcheck.txt`; none is a missing or false edge.

- *Used in Lean, no edge:* types and definitions carried between prerequisites, which get no edge by the house rule; helper chains below a node that is cited; three elementary facts on shifted arrays (norm_shiftArray_le, shiftArray_const_nat, torusMaximalSum_eq_nat), which the script counts for l-down and l-haarshift also uses; the character e_𝐣 in s-torus-dilation; the constant of s-haar-lp-bounds in l-haarshift, which s-line-haar-shift-up carries.
- *Edge, not seen in Lean:* t-t3 and s-line-operator use the symbol form of T1 and of the sharp blocks, where the graph cites the frozen statements together with s-block-multiplier-symbol; s-unit-haar-ops uses the bounded operators behind c-haar-resolution; s-torus-haar-kernel proves the one-dimensional kernel identity again; s-weak-norm enters the two maximal transference nodes through the two instances of NormPair. In each case the cited node states what is used.

## Coverage items

Every line of tex:713-1012 that is not blank lies in a `cov5` item, except 834, 873, 885, 894, 954 and 1006, which hold only `\begin{proof}` or `\end{proof}`. Every node named in a disposition exists, every Phase 5 node is named by at least one item, and an item is EXCLUDED exactly when its REASON begins with NOT NEEDED.

| Items | Verdict |
|---|---|
| USED (20): cov5-torus, cov5-pblocks, cov5-torus-projection, cov5-haar-one-variable, cov5-haar-tensor, cov5-haar-projection, cov5-complete-families, cov5-t3, cov5-t3-maximal-operators, cov5-t3-strong, cov5-t3-weak, cov5-shift-definition, cov5-haarshift, cov5-sigma-h, cov5-haardil, cov5-haarshift-down-proof, cov5-down, cov5-trigdil, cov5-down-conclusion, cov5-up | PASS. The named nodes state what the lines state, with the hypotheses that the source fixes elsewhere |
| USED in part (2): cov5-block-partition, cov5-geq1 | PASS. The unused part is named: #Δ_n = 2^n, and the test on the Haar side |
| REPLACED (13): cov5-modifications-intro, cov5-dilations, cov5-finite-arrays, cov5-loc, cov5-haarshift-up-integration, cov5-haarshift-up-last-term, cov5-fwdper, cov5-riesz-projections, cov5-up-conclusion, cov5-up-iteration, cov5-t3-forward, cov5-t3-reverse, cov5-t3-weak-proof | PASS. Each names the nodes that take over the work, and those nodes do |
| NOT NEEDED, EXCLUDED (25): cov5-section-intro, cov5-periodic-kernels, cov5-k3-restriction, cov5-index-convention, cov5-periodic-maximal-functions, cov5-fejer-kernel, cov5-wm-coefficients, cov5-vn, cov5-vn-coefficients, cov5-vn-estimates, cov5-periodic-subordination, cov5-periodic-littlewood-paley, cov5-p1-t2-unchanged, cov5-shift-use-in-t2, cov5-normalization, cov5-one-coordinate, cov5-decimation-idea, cov5-decimation-operators, cov5-decimation-identity, cov5-up-remaining-terms, cov5-remark-sharpconst, cov5-remark-dimd, cov5-needt, cov5-bda-bdb, cov5-final-remark | PASS. None of these is used in a Phase 5 proof; no statement of the paper that is claimed as a theorem or lemma is among them |

The two remarks (tex:956-977) are excluded. The second claims the three shift lemmas for d > 1 without proof; the formalization does not claim them, and ruling R34 says so.

## Header, conventions, external policy

- ROOTS (19), FROZEN_ANCHORS (58), CORPUS, FROZEN_MANIFEST and WRITER are right. The manifest hash equals that of the file. STANDING_ASSUMPTIONS `-` is right.
- EXTERNAL_POLICY is true. No node has KIND external, assumption or route. The 17 leaves are definitions or are proved; the three new ones are d-torus-measure, d-frequency-block and d-shift-array. The two results that the source cites in this range, the periodic Littlewood-Paley inequality (tex:798-800) and the boundedness of the Riesz projections (tex:908-909), are not used anywhere; no record hides them.
- CONVENTIONS R29-R35 agree with the proposal and with the frozen statements.
- Intro of DEPGRAPH.md: the counts (nineteen anchors, of them twelve definitions and seven roots; twenty-five intermediate nodes), the seventeen modules, the seven providers and the description of the proofs are right. Its last sentence goes out of date (finding 1).
- Preamble of DEPGRAPH_COVERAGE.md: right, except that its last sentence goes out of date (finding 2).

## Findings

**1. Intro paragraph on Phase 5 and the fields GLOBAL_* (not blocking; out of date after this review; apply).** The paragraph says that the records are not reviewed. Replacement below.

**2. Preamble of DEPGRAPH_COVERAGE.md (not blocking; out of date after this review; apply).** "The new items are not reviewed." Replacement below.

**3. Preferences (no replacement; not in the corrected copies).**
- CONVENTIONS, R35: "in Lemma up one constant C(A+1) serves all h >= 0" would be clearer as "in Lemma up one constant C, in the bound C(A+1), serves all h >= 0".
- LEAN_NOTE names 38 declarations that are in another file than LEAN_REF, without the file. All exist. Three notes name a private helper without saying so: eLpNorm_torusHaarBlock_zero_le in e-haardil, freqIndex_two_pow_mul in e-trigdil, eLpNorm_torusChar in s-array-bound.
- s-torus-cube does not state that π is continuous, which s-transfer-to-torus uses. It is immediate.
- The NOTE of t-t3 and that of s-torus-series could say, as that of s-line-operator does, that Lean uses the symbol form of T1 and of the sharp blocks.
- The NOTE of e-haardil could cite source-findings 13. The NOTE of l-haarshift could cite source-findings 14: for h ≥ 0 the additive constant is not needed. The frozen statement, with one C for all h, is true and is what the paper states.
- The optional wording in the two slice reviews. I agree with the reviewers that none of it is an error.

## Replacements

No record changes. No edge is added or dropped.

### header of DEPGRAPH.md
```text
GLOBAL_REVIEWER: reviewer-global-phase5-2026-12-12
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE5-2026-12-12.md
```

### intro paragraph of DEPGRAPH.md (Phase 5), its last lines
OLD
```text
haarshift, not conversely. No external leaf occurs. No older record was changed. Every new record is
TOPOLOGY_STATUS PROPOSED and not reviewed, and GLOBAL_REVIEWER / GLOBAL_REVIEW_REF are `-`: the global
reviews of Phases 1-4 (docs/GLOBAL-REVIEW-*.md) cover the older part only.
```
NEW
```text
haarshift, not conversely. No external leaf occurs. No older record was changed. The Phase 5 part was
reviewed in docs/GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md, docs/GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md and
docs/GLOBAL-REVIEW-PHASE5-2026-12-12.md.
```

### preamble of DEPGRAPH_COVERAGE.md, its last line
OLD
```text
was changed. The new items are not reviewed.
```
NEW
```text
was changed. The new items were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md,
docs/GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md and docs/GLOBAL-REVIEW-PHASE5-2026-12-12.md.
```

### the 44 nodes and 60 items, when they are marked
```text
TOPOLOGY_STATUS: REVIEWED
REVIEWER: reviewer-global-phase5-2026-12-12
```
In the coverage items the first field is `COVERAGE_STATUS`. Run `--write-dashboard` afterwards: the dashboard shows the status of each node.

## Not checked

- No Lean or lake was run, no axiom audit, no recomputation of the ABI hashes or of the prefix and suffix hashes of the theorem anchors. LEAN_STATUS and the words "orchestrator-verified" rest on the director's script.
- `depcheck.txt` was taken as given. I did not open `uses.tsv`.
- The 119 older nodes were compared with the final Phase 4 graph, which is a copy in another worker's scratch folder, and not reviewed again. Of them I read those that a Phase 5 node uses, and not the proofs in their modules.
- The blueprint of Phase 5 was not compared with the graph. Of the proposal I read the rulings.
- The works cited in the paper were not consulted.
- No one else has read my replacement lines.
- The brief allowed no git. I ran one `git status` by mistake, with its output discarded. It stages and commits nothing; at most it refreshes the cached file times in `.git/index`.
