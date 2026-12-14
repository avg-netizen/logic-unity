# Exact finite search for literal pure reachability

A path between ranked complete tapes does not have to be searched
through unbounded-length expansions. If the proposed target has L
rows, clip every state to its first L rows.

* A call at length above L keeps the first L rows, since a complete
  call keeps the entire frame before its last row. Its clipped image
  is a stutter.
* At length at most L, its image is a literal child followed by a
  cut to at most L rows. Conversely from a ranked complete tape,
  such a cut is a genuine raw descendant: the child is ranked and
  all its valid prefixes can be reached.

Lean's `cap_reaches_exact` makes these directions exact. Forward
projection requires only validity and completeness, not rank.
This is distinct from claiming that a cut of an unranked child is
a literal descendant.

## One child per node, unconditional termination

For unary calls the finite graph examines index zero. At E with
target budget L it examines index floor(log₂ L), which yields at
least L rows. Literal E children are nested, so that one
representative has every prefix of length at most L that appears in
any E child. The returned list of successors is executable.

Even when raw rank is not known, the cap-cut graph has no infinite
path. In fact every infinite cut path grows beyond every finite
length, without needing the first-bad restriction. If a smallest
bounded length recurs, use its last addressed row. Beyond the last
visit to a shorter tape, the boundary budget never rises and
strictly decreases at each visit to the recurring length. The
argument survives cropping because a prefix cut cannot alter the
retained boundary row of the true child.

This supplies an unconditional termination proof for
`rankFreeReachQuery` (with validity and completeness as erased
arguments). A **negative** result excludes literal reachability
unconditionally. A positive result is exact on a ranked source, in
particular on all pure shadow tapes. The query is a depth-first
search; no small bound on its overall runtime is asserted.

The Lean verification file executes four true/false controls:
the forcing probe with its correct and incorrect cut, and the
rebinding probe with the unreachable old pointer and a reachable
new pointer. These exercise the actual compiled query. This
makes finite-window tests between candidate adaptive lifts exact
for arbitrary finite pure computations, not just their first
expanding step.
