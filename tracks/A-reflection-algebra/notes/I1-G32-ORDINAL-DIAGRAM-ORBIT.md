# G32 / general I-1: a finite orbit target in the canonical ordinal language

This is a Lean-checked sufficient criterion on the pure-ZFC diagram
system, not an existence theorem for the required maps. The public
results are cert_of_finite_orbit, full_twoLeaf_of_finite_orbit, and
general_i1_of_diagram_orbits in ReflectionDiagramOrbit. It replaces membership
structures by the concrete ordinal language of the checked full
system. It does not assume that order elementarity alone preserves
the row predicates.

Use the canonical Fact and its low and high views from
I1-G32-ELEMENTARY-DIAGRAM-FULL-SYS. The map between high views
can be clipped to either high or low views at lesser caps. In
the syntactic restriction proof, for the low target add the
strict new-cap mask to every relation symbol, not just the
higher-step symbols. The old high view already has all fact
data strictly below its cap. Thus this change uses the same
relativization proof as the high-to-high clip. Clipping.restrictView
checks both modes, including the change from high to low at the
very same caps.

## A finite orbit is enough for each input

For a valid tape P of length L let B=L+1. Suppose a high-view
elementary map J between canonical ordinal diagrams at caps
e<c fixes the ordinals below κ₀ and has a strictly increasing
finite orbit κ₀,…,κ_(B+1) with κ₀,…,κ_B strictly below e and
J(κᵢ)=κ_(i+1) for 0≤i≤B. The extra ceiling κ_(B+1) need only lie
below the target cap c, not in the source. This is a hypothesis about a
first-order relational language with order and the actual
canonical fact predicates, not the language of membership.

1. A consecutive row of length at least three and step l is
   a fact: restrict J at its source orbit cap and the successive
   image caps and compose l such restrictions. Use the low
   view for l=1 and high for l≥2. The restriction still fixes
   points below the first source point for a row starting at
   κ₀. Translate a row with this starting point to any higher
   starting index by applying J to the whole finite row
   repeatedly. At every transfer the row lies strictly below
   both original caps, so its relation symbol is fully visible.
2. To shift the suffix starting at index p upward by d>0 in a
   row whose current largest index is R≥p, start with a
   consecutive step-d fact rooted at κ₀, with source cap index
   R+1−p and target cap index R+d+1−p, and transport it upward
   p times as in (1). This seed list has at least three entries.
   The resulting fact, by the definition of the canonical
   relation, supplies its own pinned elementary map. Its caps
   are κ_(R+1) and κ_(R+d+1), and its critical pin is κₚ.
   All points strictly inside the row lie in its source
   interior; no fact at a clipped endpoint is needed. The
   map fixes the part before p and transports the suffix as
   desired, again preserving the actual row relation.
3. Stretch the gaps one at a time, never overshooting the
   desired indices. Throughout, the row length stays fixed,
   hence at least three (the raw nontrivial-row condition).
   Both caps in (2) are within the given orbit since R+d≤B.
   This realizes every row of P in the same system. The Lean
   rank theorem then applies to all subsequent calls, with no
   bound on the lengths of those calls.

The upward transport in (1) is easier in this formulation than
in the membership-universe argument: Fact is a relation symbol
of J, so there is no bounded forcing code to transmit. Pulling the
new pinned map out of the transported fact uses the definition,
not an assertion that J acts on the graph of another embedding.

## Remaining existence question

A single ordinary elementary self-embedding of a set-sized
canonical ordinal diagram with an infinite critical sequence below
its cap would meet all these finite targets at once. A different
finite witness per tape length also suffices. No such map is
obtained here. In particular the bare-order jump producing the
first nonempty high fact is not a map preserving arbitrary
later row predicates. The five facts for the FullStars two-edge
seed require only a small finite instance, not an infinite
canonical orbit. In the checked small instance the orbit indices
are 0 through 7, with the map acting on the first seven points.
This remains an honest construction target. See also
I1-G32-VIRTUAL-ORDINAL-DIAGRAMS for collapsing the carrier
without losing the ground reflection system.
