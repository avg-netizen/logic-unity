# R_n correspondence: proper higher pairs supply finite ancestors

2026-12-14. Candidate A. Continues A-R1006 and
[I1-RN-UNIT-WRAPPING.md](I1-RN-UNIT-WRAPPING.md).

Module: `lean/LogicUnity/CrossRepo/RnAncestorSupply.lean`.

## Completed result

The ancestor hypothesis in the finite-unit-wrapping theorem is discharged
from the semantic presentation and the proper row-2 edge itself.

For every presented system admitting rows 1 and 2,

$$
c<b,\qquad c\leq_2 b
\quad\Longrightarrow\quad
\operatorname{AncestorSupply}(R,c,b).
$$

More generally, the same implication holds with any admitted row j at
level j >= 2. The additive flag and the other admitted levels are
unrestricted. No source classification, arithmetic periodicity, or
numerical first-pair bound enters this theorem.

`ancestorSupply_of_second` is the row-2 interface.
`ancestorSupply_of_higher` is the general version.

## Semantic proof

The existing upstream theorem
`Proofs.N61.strict_higher_incoming_rowOne`, in
`logic-lineages/lean/Proofs/N61/HigherIncoming.lean`, proves:

$$
c<b,\quad c\leq_j b,\quad j\geq2
\quad\Longrightarrow\quad
\forall p<c\;\exists x<c\;(p<x\ \wedge\ x\leq_1 c).
$$

Its assumptions are exactly `presents allowed additive rows`,
`allowed 1`, `allowed j`, `2 <= j`, and the displayed proper
higher edge. This is a proved semantic theorem, not a predecessor supplier
introduced as an assumption.

The proof reflects a two-block formula. At b, the source c witnesses
the existence of a point above the parameter p whose row-1 reach contains
every larger point below b. Downward passage from row j to row 1 and
right convexity provide that witness. Reflection moves the witness below
c. A proper positive-row source is a nonzero limit, and row-1 closure at
that limit extends the reflected witness's reach to c.

The new theorem `higher_predecessors_reach_target` composes
x <=_1 c with c <=_1 b by `Proofs.N61.rowOne_transitive`. Thus:

$$
\forall p<c\;\exists x<c\;(p<x\ \wedge\ x\leq_1 b).
$$

`increasing_ancestor_sequence` recursively selects a strictly increasing
sequence from this supply. Every selected point lies below c and reaches
b by row 1. Restricting that sequence to any finite initial segment proves
`ancestorSupply_of_cofinal`, then the higher-pair and row-2 results.

The selected countable sequence is not claimed to be cofinal in c.
Its strictly increasing finite restrictions are all the wrapping law
requires. The construction proves the result uniformly for every finite
length; it uses no enumeration of source terms or target patterns.

## Wrapping laws with the hypothesis removed

The new interface yields these direct corollaries:

| Theorem | Additional assumptions | Conclusion |
| --- | --- | --- |
| `pairWithRoots_attains_of_second` | A proper row-2 pair c <_2 b | Every finite ancestor stack has a positive cover with top b. |
| `pairWithRoots_leastTop_of_second` | Every proper row-2 target is at least b | Every finite ancestor stack has least top b. |
| `exists_exactWrapped_of_second` | Every proper row-2 source is at least c | An exact finite realization has top b. |
| `exactWrapped_isLeast_top_of_second` | Both source and target bounds | b is the least top among exact finite realizations. |

All four also assume a presentation admitting rows 1 and 2.
None assumes `AncestorSupply`.

An exact realization has row 1 precisely on the increasing index order
and row 2 precisely on the diagonal and the designated source-to-top
edge. The lower source bound excludes unwanted proper row-2 edges from
the newly supplied ancestors. The target bound proves minimality of the
top. The conclusion concerns the least attainable maximum; it does not
assert pointwise isominimality.

## Numerical Candidate A specialization

Write e = epsilon_0 and w = e*omega, as in A-R1006.
`unit_wrapping_consistent_of_presents` assumes:

1. a presentation admitting rows 1 and 2;
2. `RnTopPoint.LeastPair rows`: every proper row-2 pair has
   source at least w and target at least w+e;
3. the actual edge w <=_2 w+e.

It proves for every n:

- `wrap n pEp` has unit-forest rank epsilon_0;
- the source has no empty unit limits;
- `pairWithRoots (n+1)` has least top w+e.

`unit_wrapping_exact_top_of_presents` gives the corresponding minimum
among full exact finite realizations.

The numerical first-pair assumptions remain explicit. This module
discharges the independent ancestor premise from the earlier wrapping
memo; it does not establish the numerical classification of the first
pair. A presentation and a proper pair suffice for the ancestor result
at any source and target, so symbolic first-pair minima can also use it.

## Scope of the completion

The earlier sufficient construction using positive finite multiples
of epsilon_0 is no longer needed to establish finite wrapping.
The new witnesses are selected semantic predecessors; they are not
identified with epsilon_0*m. No theorem about those particular multiples'
global row-1 reach is asserted.

This route also requires no global identification between
`ArithmeticR1` and semantic pure R1. The existing arithmetic correctness
theorem uses notation-representable sources below epsilon_0, whereas the
new theorem applies directly to the presented higher relation.

The result strengthens the bounded TP-ord equality test: finite ordinary
wrapping preserves both the epsilon_0 source rank and the first-pair
target without an independent ancestor assumption. It does not define
a general TP-ord calibration or settle arbitrary unit nesting,
normalization, pointwise isominimality, or the numerical first-pair theorem.
The subsequent [wrapping-minima task](I1-RN-WRAPPING-MINIMA.md) now proves
pointwise least exact realizations for this finite-wrapper family, using
this semantic ancestor supply and the [joint first-pair minima](I1-RN-FIRST-PAIR-MINIMA.md).

## Validation

The complete module compiled with Lean 4.32.0-rc1, using the existing
upstream caches and the writable continuation checkout. The six displayed
axiom audits, including the general ancestor theorem and both numerical
wrapping corollaries, report only `propext`, `Classical.choice`, and
`Quot.sound`.

The source contains no `sorry`, custom axiom, or `native_decide`.
The upstream semantic theorem was imported without modifying its source.
