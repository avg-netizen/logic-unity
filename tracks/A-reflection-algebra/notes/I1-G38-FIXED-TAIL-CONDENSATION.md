# Canonical marks through any prescribed bounded tail, in Lean

`canonical_fixed_tail` gives the ZFC result for **every** nonzero
ordinal δ smaller than an uncountable regular initial ordinal κ,
and above any prescribed lower bound q<κ. There are a<b<κ with
a+δ≤b, b+δ<κ, and

    T(a,b,b+δ).

This subsumes the arbitrary-bounded-tail paper argument in
[I1-G38-CANONICAL-BOUNDARY-MARKS.md](I1-G38-CANONICAL-BOUNDARY-MARKS.md)
using a different, shorter proof. The earlier chart still supplies
many pairs concurrently at its two-successor roofs and the native
terminal-ternary rank theorem.

## Two exact hulls with the entire same tail

In the ambient ordinal κ+u, where u<κ is a nonzero limit, include
the entire tail [κ,κ+u) as the seed of the exact ternary Skolem hull.
This is small enough by regularity. Close downward below κ and choose
the first missing a. The hull is **exactly** [0,a) ∪ [κ,κ+u):
it contains the entire tail by construction and is initial below κ.
Its ordinal collapse fixes points below a, sends κ to a, and is the
explicit translation κ+s ↦ a+s on the tail. Independently choose a
second such hull with cut b above a+u; its collapse translates the
same labels to b+s.

`top_between_hulls` pulls a finite test below b+u backwards through
the second collapse, pins κ and points below a, samples the resulting
test inside the first hull, then collapses that hull. The two exact
signed condensation results, not an assumption of general T
absoluteness on arbitrary suborders, preserve each actual positive
T-tuple. All images lie below b because the first collapse ends at
a+u≤b. The finite sample is joint. For a nonzero δ use u=δ+ω to have
room above any finite test in the original carrier, then clip the
roof to b+δ.

## The common-roof issue is now a precise height issue

This is not a global pair result for the chosen a,b, and not an
infinite canonical triangle clique. The prescribed δ may influence
both cuts. In particular, the sufficient bound for deciding a
global pair depends on the **actual** middle b and cannot be
substituted for δ after the hulls have been chosen.

A possible upgrade is to find a single tall exact ternary hull
whose collapse still reaches the original named boundary. The
ordinary small-hull construction used here has collapse height
below that boundary. Simply taking longer small tails will not
make these two heights meet.
