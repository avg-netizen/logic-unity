# G34/G35(b): exact full-diagram condensation is now Lean-checked

This closes the core paper-only condensation step and the
disjoint-tail application. It applies to the entire canonical all-row
diagram, not just the ternary reduct, and preserves both truth and
failure. The two-cardinal alignment needed to obtain a genuinely
overlapping row is not supplied.

* `DiagramElementaryGame`: legality checks every first-order
  formula at the tuple of retained pairs. An actual pinned map
  yields a support. On a countable source a support yields an actual
  map: enumerate the source, play all requests, and use one sufficiently
  late position for each finite parameter tuple. No assumption that
  the target is countable is needed.
* `DiagramVirtual`: use a live game, rather than an actual
  elementary map, in the low/high recursion on any well-order.
  The two-phase rule uniquely specifies the complete relation.
  On a countable carrier the virtual diagram equals the original
  canonical `DiagramRecursion.Fact`.
* `DiagramVirtualHull`: for a retained cap, Tarski–Vaught witness
  closure makes the induced cap view elementary. This makes the
  exact legal-position test commute with restriction. Retain a response
  for every live request, and a decreasing challenge for every
  legal losing position. The rank comparison is simply restricted
  from the ambient game, so it remains well-founded without adding
  a rank sort or preserving the rank ordinals in the hull. Both
  results transfer to the same closed suborder. Uniqueness of the
  low/high recursion then proves that the virtual predicate inherited
  by the hull is its own canonical virtual diagram.
* `DiagramVirtualHullExists`: the one-move operations and
  Tarski–Vaught witnesses are a countable family of finitary choices.
  The typed-arity adapter turns them into inputs to the existing
  small-hull engine. This proves `exists_closed_hull` directly and
  `exists_countable_exact`: any countable set of points in an
  ambient virtual diagram can be retained in a countable suborder
  with **exactly** the original ordinary canonical diagram on it.

In particular, if an arbitrary-width suitable odd row exists
anywhere in the virtual ordinal diagram, then its entire finite
chart lies in a countable ordinary canonical diagram where
the very same step and positive/negative row tests agree.
Countable restriction is now checked and no longer a point
at which the odd and even cases can diverge.

## The disjoint-tail construction and its live ribbons

`ReflectionDiagramEvenHull` now checks the entire unconditional
even construction. At the first uncountable ordinal b, take a
countable closed hull A containing the natural ordinals and
b+k for every finite k. Let u<b be its first omitted ordinal.
The hull's downward closure below b gives A∩b=[0,u).
For a prescribed finite width n+1, choose a second countable
closed hull B containing A and u,u+1,...,u+n. Each of those
points is still below b. Nothing is assumed about the first
omitted point of B.

Within B, rename the capped prefix through u+n by the order
isomorphism that fixes points below u and sends u+i to b+i.
Its target is the capped suborder of A through b+n: exactly
the fixed prefix and the named right block. Closed downward
cuts and order isomorphisms preserve the full canonical
diagram. The elementary inclusion of this capped A into B
therefore gives the pinned high map of the two blocks. Lean
checks `exists_even_fact` for every width ≥2. Including both
the initial natural points and the entire right ω-tail
allows the same construction to certify the literal live
ribbons, including every required shorter row:
`ranked_evenRibbon` gives `Ranked (EvenRibbon.ribbon (n+1))`
for n≥2, with no map, countability, or cardinal hypotheses.

This bypasses any need to synchronize two *first gaps* for
the disjoint case; only the smaller hull's first gap matters.
It deliberately leaves a real gap between the source cap
u+n and the first moved image b. Obtaining an overlapping
suitable odd fact, the canonical ternary clique, and general
I-1 in ZFC remain open.
