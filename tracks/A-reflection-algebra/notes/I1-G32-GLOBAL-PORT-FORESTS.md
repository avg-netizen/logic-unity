# G32: a conditional all-forest route via global ports

This strengthens the shape of the positive hull supply and identifies
a weaker clean-forest target. The stationary-set argument here is
on paper. It does not make the arbitrary-forest conclusion
unconditional and says nothing about full all-row certificates.

## Club many global ports below a regular terminal middle

Canonical T on ordinals is a definable class relation: define
its initial pieces by set recursion and use coherence on initial
segments. Let P(x,y) mean x<y and T(x,y,t) for every t>y.
Top-down says this is equivalent to unboundedly many tops.

For every regular uncountable cardinal y, the P-predecessors of
y contain a club in y. For each x<y for which P(x,y) fails, choose
the least bad top >y. Their collection is a set. Take an ordinal
α>y above all these bad tops and apply the elementary-hull proof
to ([0,α],<,T), now with y held as the named middle. For a club of
x<y the hull of x∪{y} intersects y in exactly x. Indeed for each
strictly smaller initial seed its hull has size <y, so its
intersection with y is bounded there; the closure points of the
resulting bound function form a club, and at its limit points
the finitary hull operation commutes with the union of the
smaller seeds. The hull proof gives T(x,y,α+1) on this club.
Top-down and the choice of α now force P(x,y).

This can also supply the already-proved pure-ZFC two-leaf
construction: use regular cardinals cofinal in ℵ_ω, and then
restrict the global ports to the lower world. No stationary
hypothesis is used for that application.

**Fusion.** P is transitive. In fact, T(a,b,c) together with
P(b,c) already implies P(a,c). Given a finite test below a top
t>c, use the outer reflector for T(b,c,t). Its image is below c,
so apply the inner reflector for T(a,b,c) to that finite image.
The composite pins c through b to a and preserves the whole
finite positive diagram. It fixes the points below a and has
outputs below b, hence below c. ReflectionPortFusion checks this
argument for arbitrary well-orders and all later tops in the carrier.

## Finite global-port chains from a stationary hierarchy

Define D₀ to be the regular uncountable cardinals and Dₙ₊₁ to
consist of regular uncountable y for which Dₙ∩y is stationary in
y. These are explicit hypotheses, not an assertion that ZFC alone
provides these cardinals. If y belongs to Dₘ₋₂ for an integer
m≥2, there is a chain x₀<⋯<xₘ₋₁=y with P(xᵢ,xⱼ) for all i<j.
In fact all the lower points can be taken in any prescribed club
E of y.

Induct on m. Intersect E with a club of P-predecessors of y.
For m=2 choose any point in that intersection. For m>2 choose
y′∈Dₘ₋₃ in the intersection and also in its set of limit points,
using stationarity. Its restriction below y′ is a club of y′,
so use the induction hypothesis there and append y. This proves
the stronger assertion with E and all the required pair edges.

All triples of the resulting chain are T facts. Take m to be at
least the number of chart points of a literal forest tape
(including its padded base); its active facts are among these
triples. ReflectionForestOrbit.cert_of_triangles checks this
last deduction directly, without converting the chart to
equal-index jumps. Thus a sufficiently long finite stationary
hierarchy gives a well-ordered Clean certificate for each
specified finite forest, and arbitrarily many finite levels
suffice for all forests individually. As before, a countable
elementary collapse of the final ternary structure gives a
countable carrier. None of this supplies the full padded row
facts or interpolation.

The unconditional next target is a finite positive-diagram
construction that yields the required joint samples without
asking for stationary many regular middles.
