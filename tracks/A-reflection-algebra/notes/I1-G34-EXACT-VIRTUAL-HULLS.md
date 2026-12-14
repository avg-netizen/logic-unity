# G34/G35(b): exact full-diagram condensation is now Lean-checked

This closes the core paper-only condensation step behind the
disjoint-tail proof. It applies to the entire canonical all-row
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
at which the odd and even cases can diverge. To discharge the
rest of the disjoint-tail theorem wholly in Lean, the remaining
task is the elementary inclusion of the two explicit ordinal
cut-plus-tail hulls and its arithmetic chart. To settle the odd
case one must instead make the cap overlap; the countable
hull theorem does not force that alignment.
