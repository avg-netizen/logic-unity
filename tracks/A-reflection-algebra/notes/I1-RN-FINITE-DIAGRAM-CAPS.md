# I1-RN-FINITE-DIAGRAM-CAPS — uniform signed-diagram and chain reflection

2026-12-14. Candidate A correspondence, following A-R1004 and A-R1006.
Completed task: extend the single-pair cap to every finite diagram and every finite chain length.

## Result and grade

**Lean, checked:** `lean/LogicUnity/CrossRepo/RnFiniteDiagramCap.lean`.
The module was compiled with the repository's pinned Lean 4.32.0-rc1 and existing
local dependency caches. The five exported conclusion audits list only
`propext`, `Classical.choice`, and `Quot.sound`.

Let `rows` present the language selected by `allowed` and `additive`.
Let `r > 0` be an allowed reflection level, and suppose `rows r a b`.
Every finite quantifier-free diagram, including signed relation tests and
addition-graph tests when available, has a realization below `a` exactly when
it has one below `b`, with any named parameters fixed below `a`.

This is `finite_diagram_iff`. The proof encodes the diagram in one existential
block, irrespective of the number of its vertices. A single existential block
is available at every positive reflection level. The number of vertices and
the relation labels in the diagram are separate from that quantifier level.
Unavailable relation atoms retain the masking semantics of `Matrix.eval`;
the theorem does not grant access to a relation absent from the language.

## Threshold law

Suppose every realization of a diagram has designated coordinate at least `T`.
If that diagram is realized strictly below `b`, then `T < a`.
This is `threshold_cap`.

The proof is direct: reflection produces a tuple entirely below `a`, while the
threshold assumption puts `T` at or below its designated coordinate.
The strict endpoint condition is essential. A vertex at `b` does not belong
to the prefix of domain `b` and supplies no witness for this argument.

Parameters may be present, but their values must already lie below `a`.
Thus this theorem includes the parameterized pair reasoning of A-R1006 while
also permitting arbitrary finite configurations and negative requirements.
It is a semantic reflection statement, not an isominimal-realization theorem.

## Arbitrary finite chains

`chainMatrix k n` encodes `n` adjacent strict `k`-edges on `n+1` points.
Its scope and its equivalence to the concrete finite-tuple predicate
`ChainBelow rows k n bound` are proved.

For every available relation label `k` and every natural `n`,

    rows r a b -> (ChainBelow rows k n a <-> ChainBelow rows k n b).

This is `chain_cap_iff`. If every such chain has last point at least `T_n`,
then a chain below `b` implies `T_n < a` (`chain_threshold_cap`).
Consequently a root `a <= T_n` cannot reach past a whole such chain
(`no_reach_across_chain`). The `n=1`, `k=2`, `r=1` instance recovers the
shape of the original pair cap; the theorem applies uniformly to longer
chains and to higher available relations in R_n.

The empty-edge case `n=0` is included intentionally: it asks for one point in
the prefix. No nonempty-chain hypothesis or nonzero threshold is hidden.

## Consequence for correspondence work

A bridge that retains a finite configuration underneath a later point and
makes an earlier root reflect to that later point must satisfy the matching
configuration threshold. Replacing one pair by a longer chain does not
remove the root obstruction; it introduces a new threshold obligation.

This gives a finite-diagram test for proposed higher-order encodings without
assuming that Qi's row index equals the target resemblance level. It also
makes the role of signed data precise: negative constraints can be reflected
when they are explicitly part of a finite matrix. The `Pat2` covering APIs in
A-R1004 remain positive-diagram APIs and do not acquire signed exactness from
this separate theorem.

## Boundaries

No numerical value of a chain threshold is proved here. In particular, this
module does not identify any threshold with Bachmann–Howard, an ID_n ordinal,
or a BO gain. Such identifications need independent realization and lower-bound
theorems in the specified ambient presentation.

No Qi-to-R_n encoder is constructed by this cap theorem. Its contribution is
a reusable necessary condition on one, applicable to all finite signed
configurations. The positive successor law, the least-extent gap, and the
specific first-unit cofinality test are recorded in their own task memos.

## Sources and reproducibility

- `OriginalProblems.Patterns.Matrix`, `sigma`, and `presents`, in the local
  read-only `logic-lineages` dependency, are the semantic definitions used.
- `RnCorrespondenceCap.pair_cap` and `root_form_obstruction` (A-R1004) are the
  earlier single-pair case.
- `RnTopPoint.pair_cap_rel`, `target_cap`, and `root_limit_of_pairs` (A-R1006,
  commit `bfb28824af9024aa48ca6c2cbbedd90f8d1efbc7`) are the contemporaneous
  parameterized pair applications. They remain intact.
- In a configured checkout: `lake build LogicUnity.CrossRepo.RnFiniteDiagramCap`.
  The session's focused verification receipt records the direct compiler
  invocation and all new modules together.
