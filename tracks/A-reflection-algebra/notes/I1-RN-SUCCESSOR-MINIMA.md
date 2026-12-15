# I1-RN-SUCCESSOR-MINIMA — pointwise minima through finite free tails

2026-12-14. Candidate A / R_n correspondence. Completed task.
Source: [RnSuccessorMinima.lean](../../../lean/LogicUnity/CrossRepo/RnSuccessorMinima.lean).

## 1. Result

For every nonempty finite positive diagram P with a designated greatest
index d, appending a greatest point with no new positive resemblance
requirements preserves and reflects the existence of a pointwise least
positive cover.

This is a statement about the entire realization, extending the earlier
scalar least-maximum successor law. It works in arbitrary ordinal rows;
no presentation, numerical pair, or reflection assumption is needed.

Write μ_P(i) = leastVal rows P i. If P has a cover, then

- every old coordinate satisfies μ_(P+1)(i) = μ_P(i);
- the new greatest coordinate is μ_P(d) + 1;
- the whole map is appendMap μ_P (μ_P(d)+1).

Moreover,

```
Cov rows (appendIsolated P) μ_(P+1)
  ↔ Cov rows P μ_P,
```

and equivalently P has a pointwise least positive cover if and only if
appendIsolated P has one.

## 2. Why the equivalence holds

A pointwise least cover f must equal the vector of coordinate minima:
f lies below every coordinate-attaining cover, while every coordinate
minimum lies below f. Thus existence of a pointwise least cover is
equivalent to the coordinate-minimum vector satisfying the positive diagram.

The prior isolated-top theorem already proves every coordinate formula.
If μ_P is a cover, appending its successor maximum produces a cover of the
extension, and the coordinate formula identifies that cover with μ_(P+1).

Conversely, restrict a minimum cover of the extension to the old coordinates.
Restriction is a positive-diagram covering. The old-coordinate formula
identifies the restriction with μ_P. This direction does not assume that P
was already jointly minimal.

## 3. Arbitrary finite tails

The module defines appendTail P n by iterating the isolated-top operation,
tailTop to follow the maximum, and tailEmbed to follow each original point.

For every n:

```
μ_(appendTail P n)(tailEmbed P n i) = μ_P(i);

μ_(appendTail P n)(tailTop P d n) = μ_P(d) + n;

appendTail P n has a pointwise least positive cover
  ↔ P has a pointwise least positive cover.
```

The first two equations assume coverability, as required for leastVal to
denote an attained coordinate. The least-cover equivalence does not need a
separate coverability hypothesis: its two sides include that existence.

Finite isolated tails therefore cannot repair a failure of joint coordinate
attainment, and cannot destroy existing joint coordinate attainment.

## 4. Application to canonical wrappers

Assume a presentation admits rows 1 and 2 and has some proper second-row
pair. The earlier wrapper theorem supplies pointwise least covers of
pairWithRoots m. Therefore every

```
appendTail (pairWithRoots m) n
```

has a pointwise least positive cover. All original ancestor and pair
coordinates remain unchanged, while its least maximum is

```
firstTarget rows + n.
```

This handles a constructor-closed family with a proper second-row target
followed by arbitrarily many free points. The second-row target need no
longer be the greatest point of the complete diagram.

The same closure theorem applies to any further class for which a
pointwise least positive-cover theorem is established, including the
one-top class developed in the parallel continuation.

## 5. Public interfaces

- `isLeast_eq_minimumMap`, `exists_isLeast_iff_minimum_cov`.
- `minimumMap_append_old`, `minimumMap_append_top`,
  `minimumMap_append_eq`.
- `minimumMap_append_cov_iff`, `exists_isLeast_append_iff`.
- `tailTop_greatest`, `appendTail_has_cover`.
- `minimumMap_tail_old`, `minimumMap_tail_top`.
- `minimumMap_tail_cov_iff`, `exists_isLeast_tail_iff`, `tail_isLeast`.
- `wrapped_tail_isLeast`, `wrapped_tail_top`.

## 6. Scope and remaining constructor obligations

All results concern positive diagrams. A missing edge is not a required
negative relation. An isolated new point may acquire additional actual
row-1 or row-2 relations in its least realization. No exact-signature
extension theorem is asserted here.

The construction preserves the coordinate-minimum map mathematically; it
does not compute an arbitrary seed's ordinal coordinates. It also does not
identify the target operation for a unit, a limit row, or a copy head.

The earlier raw root-append rank theorem gives a successor on the source
side. Together these results supply the pointwise-minimum part of a
successor constructor law. A full correspondence still needs a source
grammar, a uniform encoder and seed calibration, and the relation-introducing
and limit constructor laws.

## 7. Verification

The module was compiled with the pinned Lean 4.32.0-rc1 compiler against
the existing dependency overlay. Compilation completed with no errors or
warnings. The printed axiom checks for the successor equivalence, finite-tail
equivalence, wrapped-tail minimum, and wrapped-tail top use only
`propext`, `Classical.choice`, and `Quot.sound`.

The continuation's combined audit records the frozen source hash and
rebuild commands. This is a focused module rebuild.
