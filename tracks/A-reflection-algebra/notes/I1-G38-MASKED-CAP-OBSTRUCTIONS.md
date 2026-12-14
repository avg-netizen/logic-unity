# G38: two exact obstructions to finding the canonical witnesses by local tests

Both reductions are Lean-checked with standard axioms. They do not
assert that an infinite clique or a suitable row exists in ZFC.

## Suitable-at-cap cannot be recovered from the masked pointed theory

Define SuitableAt(c) as existence of a canonical width-five step-two
fact whose top is c. Compare the **complete first-order theory**
of the high view through c, with its maximum named. The view sees
the lower tops and the step-one facts at c, but the higher phase
at its own cap is masked.

If a suitable fact exists, take its least top c and its actual
canonical high-view elementary map from the proper source cap e<c.
It sends e to c, so the two pointed theories agree on every
formula. SuitableAt is false at e and true at c. In particular
no formula at the named maximum can uniformly recover the omitted
bit, and no test that is only a function of the full pointed
first-order theory can recover it either. Conversely, if there
are no suitable facts, the identically false formula is a
definition. This gives the exact equivalences
`suitable_capTheory_invariant_iff_empty` and
`suitable_firstOrder_detectable_iff_empty`.

This rules out replacing the high mask by an internal first-order
test in a positive construction. It is stronger than merely
pointing out that the atomic test is masked, but does not rule
out an infinitary or external certificate.

## Finite ternary cliques accumulate below every pair at a first infinite roof

If there is an infinite increasing canonical T-clique, take the
least roof d below which one exists. Such a clique is cofinal in
d; otherwise it would already lie below an earlier roof. For
two of its points a<b, the earlier-top continuity of T gives
T(a,b,d). Take any n later points of the clique and insert b
into their finite test. The actual T reflector pins b to a,
preserves every triple of the n points, and places all their
images below b. Their images thus form an n-clique entirely in
(a,b).

There is no infinite clique below b, by leastness of d.
Consequently even arbitrarily large finite cliques **in that
single bounded interval** do not force an infinite clique in the
same interval. This is a specific failure of the naive finite
compactness step, conditional on an ambient infinite witness.
A successful bootstrap needs coherence of the reflections, not
just a new finite clique of each size.
