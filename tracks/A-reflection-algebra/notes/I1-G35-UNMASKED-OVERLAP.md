# G35(b): the least suitable overlap cannot be extended by even one point

This is a sharp phase/extension obstruction, not a consistency lower
bound. It separates an exact overlap at the source cap from overlap
with a readable source point above it.

Suppose a high diagram map fixes below a and sends a to e and e to z,
with a < e < z. If the map has any source point past e, then z is
strictly interior in its target. The exact clipped five-entry suitable
fact [a,a+1,e,e+1,z]/2 is now readable there as an atomic formula.
For each q<a pull the entire row back with its tail z and the lower
bound q pinned. This gives a suitable fact ending at e with head above
q. The latter row is in turn readable in the original target, since
e<z, so the same map pulls it back again to a suitable fact ending at
a, with head still above q. The intermediate points are existential,
not purported inverse images of points outside the range.

In particular **if z is the least suitable top, no elementary map
with those fixed points and the same a→e→z pins extends the source
past e**, even into a larger target than z. One cannot get the spare
overlap by adjoining a successor to a least witness. The
formal theorem `no_extension_of_first_suitable` does not require
agreement on the old map's other values, so the obstruction applies
to every alternative map with the same two pins as well.

If e+1 is strictly inside the source, z+1 is strictly inside the
target. This time [a,a+1,e,e+1,z,z+1]/2 is itself readable. The two
pullbacks give actual six-entry excess rows at the earlier tops
e+1 and a+1, again with first entries cofinal below a. This is
`longer_spare_at_earlier_successors`. In particular the least
normalized six-entry roof cannot have a high successor extension
with the same critical pins. For e+1 **equal** to the source cap, its
image z+1 only sees the step-one facts at that cap, so this argument
cannot see the six-entry row; it can still see the earlier suitable
row at z. The distinction is the phase mask, not an unspecified
large ordinal gap.

The transport lemma `pullback_unmasked_row` is uniform in the
number of pins; it simultaneously transports their inequalities
and the genuine row of the full diagram. All these theorems are
checked in Lean. They do not construct a first suitable overlap in
ZFC, and do not constrain the unconditional raw rank of the
rank-5 excess probe.
