# R_n correspondence: pointwise least realizations of finite unit wrappers

Date: 2026-12-14.  
Status: **Lean checked**; the existence of some proper second-row pair remains explicit.  
Implementation: [RnWrappingMinima.lean](../../../lean/LogicUnity/CrossRepo/RnWrappingMinima.lean).

## Completed result

Every finite ordinary ancestor stack around the first strict second-row pair
has a unique pointwise least positive cover. The same map realizes the exact
two-relation signature and is pointwise least among all exact realizations.

This strengthens the earlier least-top results in
[I1-RN-UNIT-WRAPPING.md](I1-RN-UNIT-WRAPPING.md). The new theorem simultaneously
attains the minimum of every coordinate, including all added ancestors.

The signature may contain additional admitted levels and may have its
addition flag enabled. The hypotheses are:

1. `presents allowed additive rows`;
2. `allowed 1` and `allowed 2`;
3. `HasStrictSecond rows`, the existence of some ordinals c<b with
   `rows 2 c b`.

There is no numerical first-pair hypothesis and no independent ancestor
supplier. The preceding first-pair and ancestor theorems discharge both
structural inputs.

The exact-signature claim concerns the two-relation reduct: order, row 1,
and row 2. It does not prescribe additional admitted relations or addition
atoms.

## The precise order and statement

For a finite positive diagram P, define the coordinate-minimum vector by

```text
minimumMap rows P i = leastVal rows P i.
```

The order on maps is the pointwise function order:

```text
f ≤ g  iff  ∀ i, f i ≤ g i.
```

For `P = pairWithRoots n`, the main results are

```text
wrapped_isLeast_positive :
  IsLeast {f | Cov rows (pairWithRoots n) f}
    (minimumMap rows (pairWithRoots n))

wrapped_isLeast_exact :
  IsLeast {f | ExactWrapped rows n f}
    (minimumMap rows (pairWithRoots n)).
```

Thus the minimum map is itself an admissible realization, and each of its
coordinates is at most the corresponding coordinate of every realization
in the stated class. These conclusions compare the whole maps; they are
stronger than minimizing only the last coordinate.

`wrapped_unique_positive` and `wrapped_unique_exact` prove uniqueness of
the least map in the respective classes. Their common least map is the same
coordinate-minimum vector.

## Why independent coordinate minima can be combined here

The proof separates strict order from relation preservation.

For any coverable finite positive diagram, the coordinate-minimum vector
is strictly increasing. Suppose i<j. Choose a cover f attaining the minimum
at j. Then

```text
minimumMap i ≤ f i < f j = minimumMap j.
```

This is `minimumMap_strictMono`. It holds for arbitrary coverable finite
positive diagrams. It supplies no general theorem that their coordinate
minima preserve all relations.

The missing relation-preservation step is proved for `pairWithRoots n`.
Write (c,T) for the simultaneously least strict second-row pair, obtained
from `RnFirstPairMinima.firstPair_minima`.

The actual pair supplies arbitrarily many ordinary ancestors below c.
Consequently there is a cover whose pair source is exactly c and whose top
is exactly T. Global minimality of the two pair coordinates then gives

```text
minimumMap (pairSource n) = c
minimumMap (pairTop n)    = T.
```

These are `wrapped_minimum_source_of_firstPair` and
`wrapped_minimum_top_of_firstPair`. Strict increase now places every
ancestor coordinate below c.

Fix one ancestor index i. Choose a cover g attaining the minimum at i.
The positive diagram gives its row-1 relation to g's top, and every such
top is at least T. Since the minimum ancestor is below T, right convexity
restricts that same row-1 reach to T:

```text
rows 1 (minimumMap i) (g top)
minimumMap i ≤ T ≤ g top
  ⇒ rows 1 (minimumMap i) T.
```

Each ancestor may use a different attaining witness in this argument.
Every resulting relation nevertheless has the same target T. The pair
coordinates already give the designated row-2 edge c<₂T. Hence the whole
coordinate-minimum vector is a positive cover.

This is the substantive joint-attainment theorem
`wrapped_minimum_cov_of_firstPair`.

## Exactness and uniqueness

The minimum map has exactly the following finite relations:

| Relation | Pairs present |
| --- | --- |
| Row 1 | Every forward pair, including the diagonal |
| Row 2 | Every diagonal pair and the designated source-to-top pair |

Right convexity and row-2-to-row-1 weakening fill the first-row chain.
Every ancestor is below the globally least strict row-2 source c, so no
additional proper second-row edge can start there. Strict increase and the
order clause exclude backward edges. This proves
`wrapped_minimum_exact_of_firstPair`.

Every exact realization is also a positive cover, as recorded in
`cov_of_exactWrapped`. The same coordinate-minimum inequalities therefore
prove leastness in both classes. Antisymmetry of the function order gives
uniqueness.

## Correspondence significance and boundary

The theorem holds for every finite n. The case n=0 is the bare strict pair;
n=1 is A-R1006's K. The finite ordinary wrappers of p_ep use the same
family with n+1 ancestors. Their previously proved equality of source
ranks and target least tops can now be supplemented by canonical,
pointwise least target realizations.

This is a pointwise isominimality result for the explicitly specified
two-relation family. It does not construct isominimal realizations for
arbitrary finite diagrams, identify the whole R₂ core, or supply a general
unit-forest encoder. A comparison law, limit-row placement, and compatibility
between different source constructors remain separate tasks.

No numerical values for c, T, or the individual minimum ancestors are
computed here. In particular, the literature's exact first-pair
calibration remains separate from this structural theorem.

## Verification

The 205-line module compiled on its first attempt with the pinned
Lean 4.32.0-rc1 compiler, without warnings or errors. The displayed axiom
checks for coordinate strictness, both pointwise leastness theorems, and
exact uniqueness report only `propext`, `Classical.choice`, and
`Quot.sound`.

The third continuation gate includes the new namespace, its public theorem
interfaces, and explicit typed examples of pointwise leastness. Its
receipt records the final source hashes and combined audit.

The preceding modules and upstream sources were left unchanged.
