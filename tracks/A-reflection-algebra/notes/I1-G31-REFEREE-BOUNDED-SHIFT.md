# G31 referee pass: the bounded shift and the exact ordinal interface

This note audits the new set-theoretic step in
[the powerset-free supplier](I1-G31-POWERSET-FREE-SUPPLIER.md) and
the alternative [flat-rank proof](I1-G31-FLAT-RANK-CUTS.md).
The conditional conclusions are unchanged. The new Lean file verifies
the bounded-formula elimination used below, not iterability, forcing,
set models of Collection, or the full theorem in set theory.

## 1. Use one actual trace for all bounded subformulas

Let M be a transitive ZFC-minus model, with Collection, all of whose
sets have hereditary size at most its infinite cardinal k. Let U
be an external weakly amenable M-ultrafilter on k. Fix finitely many
M-functions f_i on k. Within M form a transitive set B containing
every value of every f_i. Its size in M is at most k. The set
C = U intersect B belongs to M: if the weak-amenability convention
only promises intersections at size exactly k, first pad B by the
ordinals below k, take that trace, then restrict it to B.

In a bounded formula evaluated on the f_i(s), every newly quantified
value is a member of an already assigned value and stays in B. Replace
each oracle atom U(x) in the formula by x in C. Induction on syntax
gives equivalence for the whole formula, including negation, and
therefore equality of the actual truth sets of s in k. The pure truth
set is a set in M by ordinary Separation with parameter C. There is
no invocation of Separation for formulas in the external predicate U.

This is checked abstractly as `BoundedOracle.erase_holds` and
`BoundedOracle.truthSet_eq` in `ReflectionBoundedOracle.lean`. The
parameter C itself need not be a member of B, and a bound-variable
assignment cannot overwrite the distinguished parameter.

## 2. Prove the shift with bounded elementarity, not full expanded Łoś

Suppose M,N are reducts of such expanded models, with predicates U,V,
and h from M to N is elementary for membership and bounded elementary
in the expanded language, with h(k) = l. Write U',V' for the iterated
predicates on their ultrapowers, defined on each representative by
membership of its predicate truth set in U,V, respectively. The truth
set exists by Section 1. This is defined on equivalence classes: changing
a representative on a measure-zero set changes the truth set only on a
measure-zero set.

The ordinary ultrapower arrow j preserves bounded formulas in the
expanded language. For a cone B in M with trace C, there is an exact
trace identity

    j(C) = U' intersect j(B).

Indeed [f] in j(B) means f(s) in B for U-almost every s. On that
set, U(f(s)) iff f(s) in C. Thus [f] is in U' iff [f] is in j(C).
For bounded formulas on the representatives, replace U,U' by
membership in C,j(C) on the two cones, use ordinary Łoś for the
pure formula, and use equality of the lower truth sets. This proves
the needed expanded bounded elementarity of the ordinary first
arrow, without a separation scheme for the expanded language.

For a lifted arrow use [f]_U ↦ [h(f)]_V. Membership elementarity
of h transports the pure formula defining the equality, membership,
or general truth set of representatives. Its preservation of the
predicate on that set makes the lift well-defined and elementary
in the pure language, by ordinary Łoś. For bounded expanded formulas,
the assertion that C is the correct trace *on B* has bounded
quantifiers, so h(C) is the correct V-trace on h(B). Pure elementarity
takes the cone and the erased formula's truth set to their target
counterparts. Apply Section 1 and the trace identity to both
ultrapowers. This proves preservation of bounded expanded formulas
by the lift and closes the induction on the number of shifts.
`BoundedOracle.transfer` checks the corresponding semantic step
when the pure transported formula and both local traces are supplied.

The ordinary iterated ultrapowers are assumed well-founded, as in
finite iterability. Work with their transitive collapses. For the
finite critical orbit the lift commutes with the ordinary arrow on
constant representatives and takes the identity representative on
k_i to the identity representative on k_(i+1). Normality identifies
these classes with the previous critical ordinal in each respective
ultrapower. Thus from L+1 well-founded ordinary ultrapowers the final
shifted arrow h_L has source points k_0,…,k_L, sends each to the next,
and fixes every ordinal below k_0. Its source need not contain k_(L+1).
See [Gitman–Schindler §4 and Theorem 4.14][GS] for the hereditary-size
model convention and the finite shift diagrams. Collection is the
version of ZFC-minus used here; the weaker replacement-only version
does not license ordinary Łoś in this generality ([GHJ][GHJ]).

## 3. Separate the two diagram arguments

* **Finite iterates.** Use the true ground diagram through k_L+2 and
  through k_(L+1)+2. A transitive reduct contains every finite ordinal
  string at those cuts because it contains the ordinal caps and has
  finite products and Separation. For each game verdict, either a
  support or an ordinal trap in that reduct is already externally
  correct on this same arena. This uses both signs: a trap labels
  legal replies by strictly descending actual ordinals, and the
  existential support alternative is closed under every source
  request. Collection merges the traps for a set of replies; one
  uses the least available label at an overlap, not the label from
  an arbitrarily selected trap. Separation then gives the live
  complement. Induction through low then high phase establishes
  canonical agreement, not merely preservation of positive rows.
* **Virtual rank cuts.** This has a different justification for
  exactness. At a limit q all individual finite codes lie strictly
  below rank q; the diagram, each satisfaction table and each
  support are separately subsets of those codes and have rank
  at most q. Thus V_(q+1) has the actual supports and can directly
  decide the positive test. It need not contain *any* rejecting
  ordinal trap, nor a set bundling all the truth tables or supports.
  Whole first-order elementarity transports that bounded-height
  assertion. Treating it as a positive Sigma-1 assertion at that
  height without separate rank anchors would not be justified.

In either route, distinguish the last mapped odd point k_L+1
(the ordinal successor of k_L) from the next critical point
k_(L+1). The high view masks higher-step facts at the cap itself,
so the odd point must be interior; cap at k_L+2, with the
corresponding spare point in the target. In the rank-cut proof
these two successors are tags, not presumed members of the
domain of the membership map. The Lean adapter requires the
indices through 2L+1 on the source and through 2L+3 on the chart;
its suffix induction certifies raw rows with names through L+1.
Use `TwoStrideOrbit.ranked`, then
`QiEvaluator.eval_total_of_general_i1` with the all-finite
scheme (or the local rank-to-computation implication for this tape).
None of these consumes an infinitely iterable witness or computes
Laver F.

## Verification boundary

Replayed `ReflectionDiagramGame` and `ReflectionGameCertificateMerge`
with the pinned Lean 4.32.0-rc1 and mathlib revision. Their project
audit declarations used only the standard axioms. The new bounded
logic theorems elaborate independently: locality and transfer have
no axioms, and truth-set extensionality uses only `propext` and
`Quot.sound`. This is a targeted replay, not a clean full Unity build.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf#page=7
[GHJ]: https://arxiv.org/abs/1110.2430
