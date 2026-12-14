# G32: a cofinal canonical triangle chart supplies its own marks

No elementary-cut club is required once a cofinal chart of
canonical triples has been found. Suppose U is cofinal in a and
every ordered triple of members of U is a fact T. For x<y in U,
all intermediate tops z with y<z<a are also facts: take a
later chart top and clip down.

Fix u in U. To prove the marked fact T(u,a,a+1), take an arbitrary
finite test in [0,a], and choose v>u from U above every tested
point strictly below a. Pick w>v in U. Replace a in the test
by v, leaving the old points alone. Every tested triple topped
at a remains a fact because its top can be clipped to v;
triples with smaller tops have not changed. Now reflect the
modified finite test using T(u,v,w). This pins v to u, fixes
points below u, moves all the tested facts, and has all images
strictly below v<a. The composite is the defining finite
reflector for T(u,a,a+1), including the original pin a → u.

Lean checks the argument as markedCuts_of_longPairs and obtains
the full two-row base from just the cofinal triangle chart
(canonical_base_of_triangles). The marked facts are not a second
independent existence problem in this canonical system. For
the stationary-reflection construction this removes all use
of the elementary-cut club E and the cap condensation argument
after building the clique. The revised pure ZFC target is
simply an infinite increasing clique of actual canonical
triples: its supremum supplies the cut a. An unconditional
infinite clique, the higher rows of full twoLeaf, and general
I-1 remain unproved.
