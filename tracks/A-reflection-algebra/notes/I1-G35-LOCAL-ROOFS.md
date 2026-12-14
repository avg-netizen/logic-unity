# G35(a): the four-point test has two edges, and the search is countable

Both reductions below are checked in Lean. Neither asserts that the
two edges can actually be obtained at a common roof in ZFC.

## Boundary edges, not global ports

Two finite reflectors compose at their shared roof:
`T(a,b,c) ∧ T(b,c,d)` implies `T(a,c,d)`. Reflect any finite
test first into b's target cut (strictly below c). The second
reflector, the one at (a,b,c), acts on that whole image. It fixes
the required lower points, pins c through b to a, and preserves
all earlier positives. Neither pair has to reach beyond d.

For a fixed roof d, the edges `R_d(a,b) := T(a,b,d)` are
therefore transitive: lower the first given edge to the intermediate
c and compose. Consequently the entire four-point clique a<b<c<d
is equivalent to just **T(a,b,d) and T(b,c,d)**. More generally a
chain of consecutive edges at the same roof implies every longer
edge, and every internal triple follows by lowering its roof.
For an increasing infinite clique, take its supremum d: the
consecutive edges extend to d by top continuity. Conversely an
infinite consecutive chain at d is an infinite clique below d.
This eliminates the stronger requirement of global ports from
the exact formulation of the G35(a) bottleneck.

In particular, to get a four-clique it is enough to find **one**
later T fact with first point equal to a previously constructed
middle of a global port. Any uncountable regular initial ordinal
is an available middle, by the checked long-pair theorem. This
test does not require an overlapping elementary map or a second
global port. The existing long-pair theorem does not show its
regular middle is itself a first point of an active triple.

Lean: `fuse_at_roof`, `adjacent_trans_at_roof`,
`four_clique_iff`, and `clique_at_roof_iff`; the step using the
supremum is the existing `top_cofinal`.

## Countable diagrams, both signs, and lower parameters retained

Given a protected point q and a countable tuple anywhere in an
ambient canonical ternary diagram, compress that tuple below
the initial ordinal of succ(max(ℵ₀, |q|)). The compressed tuple
has exactly the same order, equalities, positive **and negative**
T facts, and keeps each of its points ≤q unchanged. Unlike a
one-step positive sample, this is simultaneous for the entire
countable tuple. Use an exactly condensed hull of the tuple
together with all points through q. Its cardinal is below the
successor bound, as is its order type. The collapse fixes the
protected interval pointwise; exact condensation and initial
segment coherence give the result. Lean checks
`CleanTwoLeafZFC.countable_signed_diagram_below`.

With q=0, all finite clique tests and the infinite clique
(including its common roof) can thus be restricted to countable
ordinals, if they have any witness at all. Comparing the result
in L and V: their canonical T agrees on ordinals. If a clique
below some set ordinal exists in V, the tree of finite cliques
on that ordinal in L has an infinite branch in V. It cannot
have a well-founded rank in L, since that rank would still be
valid in V. Thus L has an infinite clique as well, and the
same compression within L moves it below its own ω₁. This is
an absoluteness criterion, not a proof that such a branch exists
or a lower bound on its consistency strength.

[First sources and absoluteness](I1-G35-FIRST-SOURCE-AND-ABSOLUTENESS.md)
records the exact simultaneous test for a regular middle to
start a new row, and why set forcing cannot change either
canonical G35 existence statement.
