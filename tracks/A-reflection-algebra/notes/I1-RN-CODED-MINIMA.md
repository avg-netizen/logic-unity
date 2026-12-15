# R_n correspondence: minima for the original finite pattern codes

2026-12-14. Candidate A. Continues
[I1-RN-TOP-TARGET-MINIMA.md](I1-RN-TOP-TARGET-MINIMA.md).

Module: `lean/LogicUnity/CrossRepo/RnCodedMinima.lean`.

## Completed bridge to the actual II-3 objects

The pointwise minimum theorem now applies directly to
`OriginalProblems.Patterns.pattern 2 c`, its bit-coded finite diagrams,
and its original `covers` and `valueIs` definitions.

For every pure-R_2 presentation and every valid order-two code c whose
proper row-2 edges all end at its greatest index, there is a unique
pointwise least positive cover. The greatest ordinal in that cover is
the original unmarked `canonicalValue 2 c`.

There is no separate coverability assumption in this theorem.
The existing `orderTwo_value_actual` theorem supplies a cover for
every valid code; semantic presentation uniqueness transfers the cover
to the chosen pure-R_2 presentation.

The structural restriction has an executable Boolean test proved
primitive recursive. This is recognition of a finite edge condition.
It is not a comparison algorithm for ordinal values.

## 1. Exact adapter for positive covers

`codePat c` has carrier `Fin (size c)` and uses the original
`rel c k i j` relation bits. The theorem `cov_codePat_iff` proves

$$
\operatorname{Cov}(R,\operatorname{codePat}(c),f)
\quad\Longleftrightarrow\quad
\operatorname{covers}(R,2,c,f).
$$

The only semantic assumption needed for this equivalence is the row-zero
presentation `rows 0 a b <-> a <= b`.

The original `covers` checks rows 0, 1, and 2. `Cov` checks rows 1 and 2
and requires strict increase. Row zero in the original code is ordinary
index order, so monotonicity supplies exactly the omitted condition.
No edge requirements are weakened, and no negative edge facts are added.

`codeTop c hc` is the last index when the carrier is nonempty.
`codeTop_greatest` proves that this point is determined by the finite order.
It is not a freely selected root or marked interior point.

## 2. A primitive-recursive structural filter

`TopTargetCode c` states

$$
\forall i,j<\operatorname{size}(c),\qquad
i<j\ \wedge\ \operatorname{rel}(c,2,i,j)
\quad\Longrightarrow\quad
j+1=\operatorname{size}(c).
$$

`topTargetTest c` checks all bounded pairs of indices using the stored
row-two bits. Its public correctness theorem is

$$
\operatorname{topTargetTest}(c)=\mathrm{true}
\quad\Longleftrightarrow\quad
\operatorname{TopTargetCode}(c).
$$

`primrec_topTargetTest` proves that the Boolean function is primitive
recursive. `computable_topTargetTest` exports its computability, and
`decidableTopTargetCode` provides a constructive decision instance.

The filter tests only this structural restriction. It does not certify
`pattern 2 c`; validity remains an explicit hypothesis of the
pointwise-minimum theorem. The condition is vacuously true for the
empty carrier, while valid patterns are nonempty.

`topTargetCode_iff` identifies the code condition exactly with
`SecondTargetsTop (codePat c) (codeTop c hc)`.
There is no discrepancy between the recognized code fragment and the
finite-diagram theorem being applied.

## 3. Removing coverability as an independent premise

The upstream theorem
`Proofs.N61.orderTwo_value_actual` gives

$$
\operatorname{valueIs}
  (\operatorname{canon}(\leq2,\mathrm{false}),2,c,
    \operatorname{canonicalValue}(2,c))
$$

for every `pattern 2 c`. Its attainment component contains an actual
positive cover.

`code_coverable_of_pattern` transfers this cover to any
`rows` satisfying `presents (· <= 2) false rows`, using
`Proofs.N27.presents_unique` on rows 0, 1, and 2.
This step reuses an established covering-existence theorem. It does not
claim a new proof of realizability for all finite patterns.

The new `coded_isLeast` then proves

$$
\operatorname{IsLeast}
  \{f:\operatorname{Fin}(\operatorname{size}(c))\to\mathrm{Ord}
       \mid \operatorname{covers}(R,2,c,f)\}
  (\operatorname{codeMinimum}(R,c)).
$$

The order is the pointwise function order.
`coded_isLeast_of_test` accepts the Boolean filter result directly.
`coded_unique` proves equality of any other pointwise least labeling
with `codeMinimum`.

For other admitted signatures or the additive variant,
`coded_isLeast_of_coverable` preserves the presentation's generality
while retaining coverability as an explicit input.

## 4. The original unmarked value

`codeMinimum rows c` is the coordinate-minimum vector of `codePat c`.
`codeValue rows c` reads its greatest coordinate when the carrier is
nonempty; the value for an empty code is an unused convention.

`codeValue_valueIs_of_coverable` proves the original unmarked
`valueIs rows 2 c (codeValue rows c)` whenever the code is nonempty
and coverable. This scalar statement needs no top-target restriction:
separate coordinate attainment already supplies a least maximum.

For every valid code in every pure-R_2 presentation,

$$
\operatorname{codeValue}(R,c)=\operatorname{canonicalValue}(2,c).
$$

This is `codeValue_eq_canonical`, using the upstream
`orderTwo_value_eq_any`. The unfiltered theorem
`codeValue_valueIs` provides the original value specification as well.

On the recognized fragment,
`coded_minimum_attains_canonical` proves that the same pointwise
minimum vector is an original cover and has
`canonicalValue 2 c` as its greatest image. Thus the coordinatewise
theorem and the unmarked scalar convention meet in one actual realization.

## 5. Positive values, internal coordinates, and the core boundary

All these statements concern positive coverings. Unspecified relation
bits are not asserted to be false in the ordinal realization.
The adapter does not turn positive isominimality into an exact signed
embedding theorem.

The unmarked value is the greatest image, not an interior coordinate.
Consequently the previously proved positive least-maximum gap applies
to these original code values through the cover adapter. It does not
classify the positions of interior nodes or the ordinal positions of
the full core.

A gap in the actual ordinal range also does not by itself refute an
order-isomorphism calibration of that range. The original II-3 endpoint
requires effective value comparison and an order-type calibration;
neither follows merely from the existence of semantic minima.

## 6. Remaining obligations

The fragment still excludes diagrams with proper row-two targets at
several internal positions. Pointwise minimality for arbitrary valid
order-two codes remains open in this development.

`codeMinimum` and `codeValue` are semantic, noncomputable definitions.
The primitive-recursive recognition theorem supplies no algorithm for
their ordinal values or their comparison.

No general unit-forest encoder, effective comparator, full II-3 result,
WQO theorem, exact core description, or numerical first-pair
classification is asserted.

## Validation

The module contains 15 theorem declarations, six definitions, and one
decision instance. It compiled without warnings with Lean 4.32.0-rc1.

The six displayed axiom audits include the primitive-recursive filter,
the exact covering adapter, elimination of coverability, pointwise
minimality through the Boolean test, canonical-value agreement, and
joint attainment. All report only `propext`, `Classical.choice`,
and `Quot.sound`.

No `sorry`, custom axiom, or `native_decide` is used.
No upstream source was changed.
