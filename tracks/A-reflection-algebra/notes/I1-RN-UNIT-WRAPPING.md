# R_n correspondence: finite ordinary wrapping preserves a unit's top

**Completed continuation (2026-12-14, `723af34`):** [Ancestor supply](I1-RN-ANCESTOR-SUPPLY.md)
is now derived from any proper higher pair in a presenting structure.
[Joint first-pair minima](I1-RN-FIRST-PAIR-MINIMA.md) and [wrapping minima](I1-RN-WRAPPING-MINIMA.md)
then give unique pointwise least exact realizations from proper-pair existence,
without numerical or ancestor suppliers. This memo records the earlier,
more general reusable interfaces with those hypotheses explicit.

2026-12-14. Candidate A. Continues A-R1006 and the first R_n law tranche.
Module: `lean/LogicUnity/CrossRepo/RnUnitWrapping.lean`.

## Completed bounded test

Ordinary unary roots can be added above p_ep without changing its unit-forest
rank. The corresponding finite ancestor stack before the first strict
row-2 pair has the same least top as K, under an explicit ancestor supplier.
This family passes the equal-rank consistency test for TP-ord.

The test is a theorem for every finite stack length. No enumeration or search
is used.

## Source law

`wrap n x` adds n ordinary unary roots in the existing U syntax.
`t_wrap_fixed` proves that any omega-power-fixed valuation is unchanged:

$$
\omega^\alpha=\alpha,\quad t(x)=\alpha
\quad\Longrightarrow\quad t(\operatorname{wrap}(n,x))=\alpha.
$$

`wrap_pEp_rank` specializes this to epsilon_0, using the existing
`t_pEp` and `theorem_J`. The proof concerns `HasRankU`; this module
does not establish a new raw-tape translation or validity theorem.

`NoEmptyUnit` hereditarily excludes a unit with an empty limit forest.
The wrapped p_ep family satisfies this property. It is a specific
normalization check, not a complete normal-form characterization.

The empty-limit identity

$$
t(\operatorname{unit}(i,\varnothing))
=t(\operatorname{child}(i,i))
$$

is also proved. It explains why interpreting every unnormalized unit token
as a new row-2 edge would be unsound. This transient artifact is not counted
as a refutation of TP-ord.

## Target law and its exact hypotheses

`pairWithRoots n` has n ordinary ancestors, a row-2 source c, and a target b.
Every ancestor is required to reach b by row 1; c is required to reach b
by row 2. The one-ancestor diagram is exactly A-R1006's K
(`pairWithRoots_one`).

`AncestorSupply rows c b` means that for every n there is a strictly
increasing list of n ordinals below c, each row-1-related to b.
This is an explicit semantic input. A single witness for K does not imply it.

Assume:

1. c<b and rows 2 c b;
2. every strict row-2 pair has target at least b
   (`PairTargetsAbove rows b`);
3. `AncestorSupply rows c b`.

Then `pairWithRoots_leastTop` proves for every n:

$$
\operatorname{leastVal}_R(\operatorname{pairWithRoots}(n),\mathrm{top})=b.
$$

The upper bound uses the supplied ancestors followed by c and b.
The lower bound uses the designated strict row-2 edge. The equality itself
requires no global presentation or isominimality theorem.

`ancestorSupply_of_multiples` proves a concrete sufficient condition.
For positive a, if every positive finite multiple a·m reaches b by row 1,
then the lists a, a·2, ..., a·n provide the supplier below a·omega.
In the intended first-pair instance, a=epsilon_0, c=epsilon_0·omega and
b=epsilon_0·(omega+1). The finite-multiple reach assertion remains a
semantic supplier here, not a newly proved periodicity theorem.

## Exact finite realizations

The extension also checks the full two-relation signature.
`ExactWrapped rows n g` requires:

- strict increase of the ordinal labels;
- row 1 exactly when the source index is at most the target index;
- row 2 exactly on diagonal pairs and on the designated source-to-top edge.

Under `presents`, right convexity fills every intermediate row-1 ancestry
edge from the ancestor-to-top requirements. If every strict row-2 source is
at least c, then ancestors below c cannot generate extra proper row-2 edges.
These facts are `pairWithRoots_first_exact` and
`pairWithRoots_second_exact`.

`exists_exactWrapped` supplies an exact realization with the same top b.
`exactWrapped_isLeast_top` proves that b is also the least attainable
maximum among these exact realizations. This closes the distinction between
positive-cover minima and exact-diagram minima for this family. It does not
prove a pointwise isominimal realization.

The source bound is `PairSourcesAbove rows c`; for the intended first pair,
it is the source half of A-R1006's `LeastPair`.

## Transfer boundary for the supplier

`ancestorSupply_transfer` transports the supplier when row-1 truth
transfers at the single fixed target b for all potential ancestors below c.
It therefore composes with the initial-reduct agreement theorem at b=T.
The transfer lemma assumes the source-side supplier; it does not assert
the pure-R_1 finite-multiple periodicity on its own.

## Combined Candidate A checkpoint

`unit_wrapping_consistent` combines the source and target laws:

- every `wrap n pEp` has rank epsilon_0;
- every such source has no empty unit limits;
- its `pairWithRoots (n+1)` target has least top
  epsilon_0·(omega+1).

The target assertion uses A-R1006's `LeastPair`, the actual first-pair edge,
and `AncestorSupply`. Finite wrapping does not activate the earlier
root-over-pair obstruction: the pair target remains the last point, so there
is no later point above the completed pair.

The result is a bounded positive consistency theorem. It does not construct
a general TP-ord calibration, settle limit-row placement, or transfer WQO,
comparison, categoricity, or core machinery.

## Validation

The complete module, including the exact finite-signature minimum theorem,
compiled with Lean 4.32.0-rc1. The displayed audits for `t_wrap_fixed`,
`wrap_pEp_rank`, `pairWithRoots_leastTop`, `ancestorSupply_of_multiples`,
`unit_wrapping_consistent`, and `exactWrapped_isLeast_top` report only
`propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, custom axiom, or `native_decide` is used.
