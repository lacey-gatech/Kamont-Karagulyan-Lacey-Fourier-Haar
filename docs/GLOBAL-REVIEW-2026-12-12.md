# Global root-closure topology review — Phase 1 (root l-pointwise)

- Reviewer: reviewer-global-2026-12-12 (fresh agent; not the writer
  fable-orchestrator-2026-12-12, not the extractor extractor-s2-2026-12-12,
  not the slice reviewer reviewer-slice-s2-2026-12-12; no earlier role in this
  campaign).
- Date: 2026-12-12. Read-only engagement: no file created or modified by the
  reviewer; no build run.
- Scope: the complete closure of the single root l-pointwise (frozen anchor
  pointwise_lemma_v1, FourierHaarMultipliers.transitionKernel_lintegral_le) —
  all 25 nodes, 63 edges of DEPGRAPH.md and all 41 items of
  DEPGRAPH_COVERAGE.md at the post-slice-review state, against source slice
  Fourier_Haar_Multiplers.tex:263-467.

## Verdict

**PASS** — no blocking findings. Four advisory findings.

## Hash checks

- Corpus: sha256(Fourier_Haar_Multiplers.tex) =
  b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2 — matches
  the CORPUS headers of DEPGRAPH.md and DEPGRAPH_COVERAGE.md and every
  manifest anchor's source.revision.
- Frozen manifest: sha256(docs/frozen-anchors.json) =
  e3d1656468a252ce9d15cef7e6d57004c213fdd1e4cb57688f919f5ee3442ec7 — matches
  the FROZEN_MANIFEST header. All five FROZEN_ABI_SHA256 node fields match
  their manifest entries by anchor id/path/export/contract; the checker bound
  them with --source-root and exited 0.

## Checklist confirmations

1. **Root identity** — CONFIRMED. Frozen transitionKernel_lintegral_le vs
   tex:405-414: premises 0<μ, 0<δ, 1<q, 2(q−1)≤δq all present and sourced;
   quantifier order ∃C after (μ,δ,q) and before K,g,n,h,x; carriers per
   rulings R2/R4; γ explicit as 2^(−min{δ/2,1,(q−1)/q}·|h|) with
   (q−1)/q = 1/q′; q′δ≥2 ↔ 2(q−1)≤δq valid since q−1>0; AEMeasurable g is
   strictly weaker than g ∈ L^q_loc, so the frozen theorem implies the source
   statement; C ≠ 0 makes the finiteness proviso correctly vacuous.
   IsAdaptedKernelFamily fields match K1–K4 verbatim.
2. **Statement strength** — CONFIRMED for all 25 nodes (no hypothesis
   smuggling, no dropped premises, no reordered quantifiers, every implied
   constant re-derived within its declared scope).
3. **Completeness of closure** — CONFIRMED by a line-by-line walk of
   tex:415-458; every fold has a sound NOTE/coverage reason; none of the 14
   excluded items is consumed by the closure.
4. **Edges** — CONFIRMED: every DEPS entry direct with a plausible use-site
   locator; conjunctive DEPS genuinely conjunctive; no routes; no cycles;
   closure reaches exactly the 25 nodes with the 4 declared leaves.
5. **Conditional premises** — CONFIRMED discharged at every application edge
   (u2 regime via farcond; t∉J_0 via the annuli/far-field domains; h-sign
   split folded in the root; q′δ>1 from q′δ≥2; δ>0 from the root).
6. **SOURCE_GAP policy** — CONFIRMED: s-approx-id (tex:427-428) and
   s-mq-mono (tex:457) are genuinely asserted without proof; no third
   unflagged gap exists in the closure.
7. **Cross-conventions** — CONFIRMED consistent (half-open Ico dyadic
   intervals, open Ioo in the maximal function as in the source,
   everywhere-pointwise K1–K4, ℝ≥0∞/lintegral valuation uniform).
8. **Coverage** — CONFIRMED: the 41 items tile tex:263-467; every
   theorem-like unit has exactly one item; only headers, connective prose,
   proof delimiters and blanks are unitemized.

## Findings (all advisory; none blocking)

1. **e-y13 missing direct edge to d-dyadic-interval** — y22 is instantiated
   at the concrete intervals I_n(x), I_{n−1}(x) (tex:374-375).
   *Disposition: APPLIED by the writer (edge added, locator L374-L375).*
2. **The "In particular |T_{h,n}g| …" sentence (tex:411-412)** is inside the
   root's STATEMENT_SOURCE but outside the frozen kernel-level ABI —
   consistently documented and author-approved. *Disposition: no action in
   Phase 1; the Phase 2/3 graph MUST add repn/Thn nodes and a corollary node
   before any claim that Lemma 2.3 is formalized in full.*
3. **e-osc Lean rendering** — the Lean carrier bears no L∞ bound outside the
   K1 field, so the Lean statement of e-osc takes K1 (or explicit
   boundedness) to define the Bochner averages. *Disposition: APPLIED as a
   NOTE on e-osc.*
4. **Manifest/node pin widths** differ (manifest regions contain the node
   pins; binding is by id/path/export/contract/ABI). *Disposition: recorded;
   no action.*

## Specifically hunted and not found

Hypothesis smuggling; constant-scope escapes; reversed, merely-transitive or
missing edges beyond finding 1; alternatives disguised as conjunctions;
cycles; a third source gap.
