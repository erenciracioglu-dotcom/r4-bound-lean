# Four-term progression-free sets: an upper bound N·exp(−c (log N)^(1/10^44)) (Lean 4)

A complete Lean 4 / Mathlib proof that there are `c > 0` and `N₀` such that for every
`N ≥ N₀`, every `A ⊆ {1, …, N}` without a four-term arithmetic progression
`a, a + d, a + 2d, a + 3d` (`d > 0`) satisfies

    |A| ≤ N · exp(−c · (log N)^(1/10^44)),

i.e. `r₄(N) ≤ N · exp(−c (log N)^(10^−44))` for all large `N`.

- **Statement to audit:** [`Challenge.lean`](Challenge.lean) (Mathlib imports only).
- **Proof:** [`Solution.lean`](Solution.lean) and the `FourTermBound/` development
  (2,542 modules, no `sorry`, no custom axioms, no `native_decide`).
- **Metadata:** [`formalization.yaml`](formalization.yaml).

## What this is and is not

- The published record for four-term progressions is Green–Tao's polylogarithmic bound
  `r₄(N) ≪ N (log N)^(−c)`. The bound here is asymptotically stronger, but the gain
  appears only for astronomically large `N`.
- OpenAI's unreviewed manuscript of 23 September 2026 claims a bound of this shape for
  every length without an explicit exponent; its Lean release proves a weaker bound.
- Erdős problem #142 (the true growth of `r_k(N)`) remains open.
- No human expert has reviewed this proof. No priority claim is made.

## Provenance

The written proof and most of the Lean development were produced by GPT-6.3 Astra
(OpenAI) running unattended in December 2026; the formalization found a false step in
the written proof (a claim that certain matrices are always invertible), which was
repaired. The two statements Astra left unproved were proved in Lean by Claude
(Anthropic), which also rebuilt the whole development from source, ported it to Lean's
module system and prepared this repository. The human maintainer is not a
mathematician; he ran the agents and is responsible for this submission.

## Build

    lake exe cache get
    lake build

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Licence

MIT.
