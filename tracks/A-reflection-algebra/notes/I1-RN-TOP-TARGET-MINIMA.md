# R_n correspondence: pointwise minima when higher edges end at the greatest point

2026-12-14. Candidate A. Continues
[I1-RN-WRAPPING-MINIMA.md](I1-RN-WRAPPING-MINIMA.md) and
[I1-RN-FINITE-DIAGRAM-CAPS.md](I1-RN-FINITE-DIAGRAM-CAPS.md).

Module: `lean/LogicUnity/CrossRepo/RnTopTargetMinima.lean`.

## Completed general law

Let P be any finite positive `Pat2` diagram that has a cover in a
presentation admitting rows 1 and 2. Let d be its greatest index.
Assume every proper forward row-2 constraint of P ends at d:

$$
i<j\ \wedge\ P_2(i,j)\quad\Longrightarrow\quad j=d.
$$

Then all coordinate minima are simultaneously attained by one cover.
Writing

$$
\mu_P(i)=\inf\{f(i):f\text{ is a positive cover of }P\},
$$

the vector mu_P is itself a cover and is the unique pointwise least cover.

The row-1 constraints of P are arbitrary. No full row-1 chain, forest
shape, first-pair bound, prescribed source or target ordinal, or
ancestor supplier is assumed. The additive flag and extra admitted
relation symbols are unrestricted.

The public statements are
`minimumMap_cov_of_secondTargetsTop`,
`isLeast_of_secondTargetsTop`, and
`unique_of_secondTargetsTop`.
The syntactic condition is `SecondTargetsTop P d`.
Coverability separately rules out backward relation requirements.

This extends pointwise minimality beyond the finite-wrapper family.
It allows any number of required row-2 sources at the greatest point
and any compatible positive row-1 requirements throughout the diagram.
It does not assert that every syntactic member of this class is coverable.

## 1. Reflecting a positive cover

`cover_reflect_below` gives the reusable semantic bridge:

$$
a\leq_k b,\quad k>0,\quad
g\text{ covers }P,\quad
\forall i\;g(i)<b
\quad\Longrightarrow\quad
\exists f\;[f\text{ covers }P\ \wedge\ \forall i\;f(i)<a].
$$

The presenting signature must admit k as well as rows 1 and 2.
The result does not require k to be 1 or 2.

The proof forms a finite signed description of the given tuple using
the existing `atomList`, `signedLit`, and `andMatrix` interfaces.
`RnFiniteDiagramCap.finite_diagram_iff` reflects that description.
Agreement on order atoms preserves strict increase; agreement on
the admitted row-1 and row-2 atoms preserves every positive requirement
of P. The empty diagram is handled directly.

The selected description may preserve more facts than P requires.
No assumption that P already specifies a complete signed diagram is made.
The construction is semantic and uses classical choice; it supplies no
effective comparison procedure.

## 2. Every first-row requirement survives coordinate minimization

For any coverable positive P, the earlier
`RnWrappingMinima.minimumMap_strictMono` makes mu_P strictly increasing.

Suppose P requires i <=_1 j. Take a cover f attaining the minimum at i.
Then

$$
f(i)=\mu_P(i),\qquad
\mu_P(i)\leq\mu_P(j)\leq f(j),\qquad
f(i)\leq_1 f(j).
$$

Right convexity yields mu_P(i) <=_1 mu_P(j).
This is `minimumMap_preserves_first`.

This theorem has no restriction on P's row-2 constraints. It requires
only that row 1 be admitted and that P have a cover. Coverability and the
presentation force every required first-row edge to be forward.

## 3. An intrinsic cap at every coordinate minimum

`minimumMap_row_cap` proves a stronger fact valid for every coverable P:

$$
\mu_P(i)\leq_k b,\quad k>0
\quad\Longrightarrow\quad
b\leq\mu_P(d),
$$

where d is greatest and k is admitted.

If b were larger than the minimum top, choose a cover g attaining
mu_P(d). Every label of g is then strictly below b. The reflection
bridge moves all of g below mu_P(i), producing a cover f with
f(i)<mu_P(i). This contradicts the coordinate's defining lower bound.

Thus no coordinate minimum can reach past its own diagram's least
maximum by any positive admitted row. `minimumMap_first_cap` is the
row-1 instance.

Consequently, if a cover f minimizes coordinate i and f(i) reaches f(d)
by row 1, that same cover must also minimize d. This joint-attainment
lemma is `minimizing_source_attains_top`.

## 4. Why the higher edges survive

Consider a proper required row-2 edge i -> d.
Choose a cover f attaining mu_P(i). Its required edge gives

$$
\mu_P(i)=f(i)\leq_2 f(d),
$$

and downward passage gives f(i) <=_1 f(d). The intrinsic cap forces

$$
f(d)\leq\mu_P(d).
$$

The opposite inequality holds by definition of the minimum.
Hence f(d)=mu_P(d), and the original edge becomes

$$
\mu_P(i)\leq_2\mu_P(d).
$$

Diagonal row-2 requirements hold by reflexivity.
Together with strict increase and the first-row preservation law,
this proves that the whole minimum vector is a cover.

Every cover is pointwise at least its coordinate minima. Therefore this
one cover is `IsLeast` in the function order, and every other least cover
is equal to it. This establishes simultaneous coordinate minimality,
not just minimality of the maximum.

## 5. First-row fragments

The module also proves the two natural first-row corollaries.

`isLeast_of_diagonalSecond` permits arbitrary row-1 constraints and
only diagonal row-2 requirements. It assumes a presentation admitting
rows 1 and 2. It applies to the empty diagram as well as nonempty ones,
without choosing a greatest index.

`FirstOnly P` excludes all row-2 requirements.
`minimumMap_cov_of_firstOnly` and `isLeast_of_firstOnly` then require
only that row 1 be admitted. They therefore apply directly to a pure-R_1
presentation, without artificially assuming row 2 is available.

## 6. Relation to the existing unit family

`pairWithRoots_secondTargetsTop` proves that every earlier
`pairWithRoots n` belongs to the new class.

The wrapper-specific theorem remains stronger in its exactness conclusion:
it proves that the minimum vector has exactly the intended two-relation
signature. The present general law preserves required positive edges.
Absent row-1 or row-2 constraints are not interpreted as negative facts.

The result also isolates the remaining compositional issue. An isolated
greatest point after the higher target takes the diagram outside this
particular syntactic class. The completed
[successor-minima law](I1-RN-SUCCESSOR-MINIMA.md) propagates the new
pointwise minimum through every finite free tail. A root reaching across
a completed higher pair adds a different constraint and requires the
existing pair-cap analysis.

## 7. Remaining correspondence obligations

The theorem does not establish joint minima for diagrams having proper
row-2 targets at several internal positions. It does not infer exact
absence of unspecified edges, a computable comparison, WQO, or a general
Qi unit-forest translation.

The numerical values of the minimum coordinates remain symbolic.
No first-pair arithmetic classification is used or proved here.
The advance is a general semantic existence-and-uniqueness law for
positive isominimal covers on a substantially larger finite fragment.

## Validation

The module contains 15 theorem declarations and two definitions.
It compiled without warnings with Lean 4.32.0-rc1. The six displayed
axiom audits include cover reflection, the cap at arbitrary admitted
levels, the common-target theorem, and both first-row fragments.
They report only `propext`, `Classical.choice`, and `Quot.sound`.

No `sorry`, custom axiom, or `native_decide` is used. The proof reuses
the existing checked finite-diagram reflection and coordinate-attainment
interfaces; no upstream source was modified.
