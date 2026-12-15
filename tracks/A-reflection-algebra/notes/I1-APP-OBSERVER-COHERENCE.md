# Application observers: finite detection is not a limit certificate

Candidate A / components 4 and 12. The rank-ω example in
I1-APP-TOP-LIMIT-CUT.md leaves open how to guard application within
a limit stratum. Do not use just increasingly deep finite observation.

For a chain of genuine applications, each nonzero coordinate strictly
increases from parent to child so long as both terms are active there.
A segment with d edges at coordinate n needs d+1 < 2^n. It follows that
any infinite application chain has a zero at each fixed coordinate in
every tail. By persistence the same zero defeats all lower coordinates.

This gives a useful sufficient interface for a new guard: after any
potential bad chain, one needs a tail on which each node has a nonzero
coordinate at or below a common finite bound. The bound can depend on
the tail; no single bound for the whole calculus is needed. A proof
of this property must come from the literal row roles or semantic frame,
not from pointwise leveledness.

There is a sharp negative control. In the generator orbit, the prefix
through g applied on the right d times has a common nonzero coordinate
n exactly when d+1 < 2^n. Every finite fragment is observable at
arbitrarily high finite coordinates, but no coordinate works along the
infinite orbit. Even explicitly requiring arbitrarily high observations
of both endpoints of each application does not restore well-foundedness.

This isolates coherence of the observer, not existence or depth of
finite evidence, as the issue. Next check whether literal copying or
a semantic last-cardinal frame supplies a transferable bound or another
genuinely decreasing certificate; the unrestricted bridge remains open.

AppObserver.lean checks all five public claims above with standard
axioms under Lean 4.32.0-rc1. No stronger hypothesis such as totality
of Laver's F is used.
