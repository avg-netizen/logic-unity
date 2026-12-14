# General I-1: recurring M must repeatedly defeat a decidable shadow

This strengthens the [first-bad frame reduction](I1-FIRST-BAD-PERMANENT-FRAMES.md).
It does not assert that the remaining sequence is impossible.

Project each row above the base to a pure pointer row. A canonical
limit row keeps its source. Every other row points to its lower copy
cut if that cut is above the base, and is a root otherwise. The
projection is syntactic; it does not test whether the row has become
active in its current archive. It commutes with every affine suffix
placement, so literal E becomes literal pure E.

For an affine M (the definition in RawAffineTransient), the actual
materialization adds the copied *interval*, starting at the lower
cut, over the old frame, with no new completion. Its shadow is a
prefix of the result of duplicating the entire suffix starting at
that cut. This is the smallest pure E child of the shadow of the
parent. A raw E index and a pure E index are not conflated here:
the simulated M always uses pure index zero. An earlier-prefix
cut may follow the simulated child, and such cut moves are
well-founded on ranked complete tails.

More generally `shadowFits` tests the exact finite condition: is the
shadow of the actual child a prefix of *some* pure child? This does
not require all literal body addresses to move affinely. At a pure
limit, index floor(log₂(length of the proposed child)) produces
enough rows. The pure children are nested, so checking one child is
equivalent to the existential test. At a unary row check index zero.
The resulting work is polynomial in the two literal tape lengths,
not exponential in the proposed child's length.

Lean checks a paired actual M control. Both terminal rows are
[1,3,5,6]/1. Both copy a row whose reference 1 becomes 3.

* Donor [1,3,4,5]/1: the old reference is not a projected cut. The
  genuinely nonaffine M passes the shadow test.
* Donor [1,4,5]/1: the old reference is the projected cut and becomes
  an actual pointer. The shadow test fails.

These controls distinguish shadow compatibility from literal
affinity, not rank existence from failure. The first control is
valid, complete and nonaffine. Both outputs are computed by the
actual raw M, not by a mock copier.

**Global conclusion.** If general I-1 fails, its deterministic
first-bad path has growing, nested, ranked permanent frames and
cofinally many literal M calls whose *retained first-bad prefixes* already fail this
check. A mismatch confined to the abandoned suffix does not count. Otherwise a tail of the sliced path would project to an
infinite chain of cut moves in a pure ranked word. In particular
there must be infinitely many genuinely nonaffine materializations,
not just one. The exact equivalence
`failure_iff_shadow_obstruction` allows the remaining research to
focus on projected changes of dependencies or on new completion
rows, rather than mere coordinate shifts or hidden reference moves.
