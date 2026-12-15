# R_n least-extent gap from one semantic bound

**Completed continuation (2026-12-14, `723af34`):** The [epsilon lower-bound theorem](I1-RN-EPSILON-LOWER-BOUND.md)
now proves the weaker gap [ε₀, ε₀+ω+1) directly from pure-R₂ semantics.
The sharper gap [ε₀, ε₀·(ω+1)) in this memo still retains its numerical
first-target hypothesis; the ε₀ and ε₀+1 exclusions and ε₀ forest-limit
obstruction no longer need that hypothesis.

Date: 2026-12-14  
Status: **Lean checked**, conditional only on the stated first-target bound.  
Implementation: [RnGapReduction.lean](../../../lean/LogicUnity/CrossRepo/RnGapReduction.lean)

## Completed task

The extra low-realization supplier in the first
[R_n extent-gap theorem](I1-RN-EXTENT-GAP.md) has been discharged.

For any nonadditive pure-R₂ presentation `rows`, assume that every strict
second-row pair has target at least `T`, with `ε₀ ≤ T`:

```
PairTargetsAbove rows T :=
  ∀ p q, p < q → rows 2 p q → T ≤ q.
```

Then every coverable finite positive order-2 diagram, designated at its
greatest point, has least extent either below ε₀ or at least `T`:

```
leastVal rows P d < ε₀ ∨ T ≤ leastVal rows P d.
```

The main general declaration is `leastExtent_gap_of_pairTargets`.
Its hypotheses are the presentation, target bound, numerical inequality,
coverability, and greatest-point designation. There is no independent
pure-R₁ agreement assumption, finite-chain assumption, or low-realization
assumption.

For the literature's first target `T = ε₀·(ω+1)`,
`epsilon_gap_of_pairTargets` gives the first least-maximum gap

```
[ε₀, ε₀·(ω+1)).
```

The numerical first-target bound itself remains explicit. It has not been
replaced by a new axiom or asserted as a formal consequence without proof.

## The discharged dependency

Four completed results compose into this reduction.

| Step | Checked result | Role |
| --- | --- | --- |
| Semantic presentation | [I1-RN-SEMANTIC-PRESENTATION.md](I1-RN-SEMANTIC-PRESENTATION.md) | The first row of every presenting pure-R₁ system is the calculator's semantic `PureR1.R1`. |
| Initial reduct | [I1-RN-INITIAL-REDUCT.md](I1-RN-INITIAL-REDUCT.md) | Before a strict row-2 target is possible, row 2 is equality; the first row agrees with pure R₁ through target `T` itself. |
| Finite chains | [I1-RN-LOW-CHAINS.md](I1-RN-LOW-CHAINS.md) | Actual semantic pure-R₁ chains of every finite length exist below ε₀. |
| Positive realization | `RnExtentGap.lowWithoutSecond_of_chains` | Such chains realize every coverable positive diagram with only diagonal second-row constraints. |

The resulting `lowWithoutSecond_of_pairTargets` is a theorem, rather than
a supplier supplied by the caller. The closed-endpoint agreement is exposed
as `first_iff_pureR1_upto`:

```
b ≤ T → (rows 1 a b ↔ PureR1.R1 a b).
```

It allows arbitrary source coordinates `a`; order preservation handles
backward pairs.

## Sharp endpoint of the first-row reach

When a strict pair actually ends at the threshold, the module also proves
`first_iff_cutoff`. Assume `c < T`, `rows 2 c T`, and `a ≤ T`. Then

```
rows 1 a b ↔ b ≤ T ∧ PureR1.R1 a b.
```

Agreement with pure R₁ includes targets `b ≤ T`, with `b = T` permitted.
A source reaches `T` in the expanded language exactly when it reaches `T`
in pure R₁. Every larger bound contains the completed strict pair. The earlier general pair cap would then
force a smaller strict pair below `a`, contradicting the first-target bound.
Thus the initial agreement and cap together determine the whole first-row
reach of every source at most `T`: it is exactly its pure-R₁ reach cut off
at `T`.

Pair existence is an additional hypothesis for this sharp equality.
The gap theorem needs only the lower bound and does not assume that it is
attained.

## Exact classification of the two sides

The module strengthens the disjunction to two equivalences.

| Diagram property | Least maximum |
| --- | --- |
| Every positive row-2 constraint is diagonal | Strictly below ε₀ |
| Some positive row-2 constraint joins distinct, increasing points | At least `T` |

The declarations are `low_extent_iff_diagonalSecond` and
`high_extent_iff_strictSecond`.

Coverability matters. It forces every positive relation to respect the
diagram's given linear order. Consequently a nondiagonal row-2 constraint
is a forward strict edge, whose target is bounded below by `T`. Conversely,
when all row-2 constraints are diagonal, a sufficiently long pure-R₁ chain
below ε₀ satisfies every positive first-row constraint; reflexivity supplies
the second-row constraints. The designated greatest point bounds all
coordinates and hence determines extent.

These equivalences concern **positive** finite diagrams. A chain would in
general violate prescribed negative first-row relations, so no corresponding
classification of arbitrary signed diagrams is claimed.

## Consequences for the correspondence probes

With `T = ε₀·(ω+1)`, the revised theorem
`epsilon_probe_extents_excluded_of_pairTargets` excludes ε₀+1 and ε₀·ω
as least maxima using only the first-target bound.

The theorem `no_epsilon_extent_limit_of_pairTargets` also removes the
extra supplier from the existing cofinality test. The actual level-one
forest extents along the verified dyadic PhiW approximants have supremum
ε₀. No finite positive pure-R₂ diagram has least maximum equal to that
supremum under the stated first-target bound.

This addresses the unchanged least-extent cofinality requirement. It does
not disprove A-R1006's order-only transformed calibration, identify a
general limit-row constructor, or exclude ε₀ from an internal coordinate
of an isominimal realization.

## Verification

The completed module compiled without warnings with Lean 4.32.0-rc1.
The continuation verification gate checks its exported interfaces and
collects theorem axioms transitively across this module and its four new
dependencies/companions. The gate and source-hash receipt are linked from
the continuation checkpoint.

No upstream files were changed. The argument is uniform over all finite
positive diagrams and all thresholds satisfying the stated hypotheses.
