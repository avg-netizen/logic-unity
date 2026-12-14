# G32: a pure-ZFC well-ordered Clean certificate for twoLeaf

**Result.** ZFC proves that the literal two-leaf tape has a certificate
in a well-ordered CleanRows.Sys, and the carrier can be made countable.
This is a positive result for the active triples of the Clean
interface. It is **not** yet a certificate in the full
ReflectionCertificates.Sys with all row facts, pointer, and singleton
interpolation, nor a certificate for every forest. The elementary-hull
argument is on paper; the port extension and the extraction of the
literal twoLeaf chart are formalized in ReflectionPortConstruction.
ReflectionCondensation checks the canonical relation on the collapse
from its finite closure properties and checks the top-fact pullback
from joint finite-diagram sampling. Existence of the hull with these
properties and the countable collapse are still set-theoretic proofs.

## 1. A lower supply from ordinary elementary hulls

Use the canonical ternary relation T of ReflectionRecursiveTriples:
T(a,b,c) holds when a<b<c and every finite test below c can be mapped
strictly increasingly into b, fixing points below a, pinning b to a
when it occurs, and preserving positive T facts. This is a set recursion
on c. Work, for example, up to λ+2 for λ=ℵ_ω, and let
A=([0,λ],<,T) be the structure with the canonical relation restricted
to the indicated segment.

**Condensation at this complexity.** The defining scheme for T is a
list of first-order conditions, one for each possible finite test
size, with parameters a,b,c. Represent a test by an enumerated tuple,
and represent its witness by another tuple of the same size. Preservation
means a finite conjunction of implications for its indexed triples.
The strictly smaller top cuts in the recursion are enforced by the input
bound c and output bound b; the clauses ask for no truth predicate.
If M is elementary in A, every defining clause about a tuple in M
is still true or false in M as in A. A failure of the recursive
equivalence at a correctly ordered triple is witnessed by one
finite clause. The collapse of M therefore satisfies the defining
equivalence in both directions, and by well-founded uniqueness it
is the canonical T on its ordinal order type. This is ordinary
downward Löwenheim–Skolem in a finite language. It does not give, or
use, an elementary map of membership structures.

**One long pair.** Fix an uncountable initial ordinal y<λ of regular
cofinality and any threshold q<y. Choose an elementary submodel
M≺A with y∈M and M∩y=x an ordinal satisfying q<x<y, with |M|<y.
For clarity, fix Skolem functions for A. Start from q+1 together
with y. Iterate closure under the Skolem functions and enlargement
to include every ordinal below the next strict upper bound of the
intersection with y. At every finite stage the hull has size <y,
so the next upper bound is <y; the countable union has size <y and
its intersection with y is an ordinal x<y containing q. The order
type τ of M is <y because y is an initial ordinal. Let
j:([0,τ),<,T)→A be the inverse collapse. Then j fixes every
ordinal below x and sends x to y.

Now test T(x,y,λ+1). Given any finite set F below λ+1, its
increasing list is in A as a tuple of individual points. State
that there are points in this order realizing every positive
T fact on F, with the points below x fixed and y, if present,
pinned to the parameter y. In A the list F is a witness. The
fixed parameters are images under j of themselves, and y is
the image of x. Pull the existential assertion back through j.
The witnesses lie below τ<y; the fixed and pinned points are
correct, and the canonical relation on τ makes the transported
facts genuine. These are exactly the required finite images,
so T(x,y,λ+1). The top-down theorem consequently gives T(x,y,t)
for every y<t<λ.

Since the uncountable regular cardinals below λ are cofinal in λ,
this yields pairs (x,y) with x arbitrarily high below λ and with
tops arbitrarily high below λ. No single hull or global choice of
an elementary map is required.

## 2. Append the four upper endpoints without importing mixed facts

Let the lower world be [0,λ), carrying its canonical triples. Call
a pair (x,y) a port if its T tops are cofinal in λ. Since tops for
a fixed pair are downward-closed above y, a port has T(x,y,t)
for every y<t<λ. Two properties follow:

1. Each port reflects any finite lower test: choose one of its
   original tops beyond all test points and use the corresponding
   reflector. All images remain in the lower world.
2. Given any finite lower set F, choose a port (u,v) with u above
   all of F, using §1. Every other port pair (x,y) in F has
   T(x,y,u). Thus one choice of u meets all the named constraints.

Append four points A<B<C<D above the lower world. Keep its old
triples; add [x,y,A] for ports (x,y); and add exactly [A,B,C]
and [A,C,D]. No fact involving another mixed upper endpoint is
declared. Lower facts reflect inside the lower world. At a port
fact use property (1). At [A,B,C], fix the finite lower test,
send A to u and B to A. At [A,C,D], fix the lower test and send
A to u, B to v, and C to A. Property (2) preserves every tested
port fact; in the second case the first upper fact becomes
[u,v,A], which is a port. These exhaust the facts on each
finite domain. Both upper maps are strictly increasing there and
satisfy the required pin. The second pair has just its one terminal
top, as required by the least-head obstruction; the extension does
not acquire unwanted mixed tails.

Three lower points followed by A,B,C,D form the chart for the
literal Clean twoLeaf tape, with its two active step-one triples.
The well-ordered carrier is λ+4. It need not satisfy pointer or
interpolation for unasserted full rows.

## 3. Countable witnesses and the next target

Take a countable elementary substructure of the entire final
ordered ternary structure containing the seven marked chart points.
Existence of a finite reflector is the same first-order scheme
used in §1, so every true triple again reflects in the collapse.
The collapse has countable ordinal order type, and still
certifies the same tape. This is a countable well-order existence
proof, not a recursive ordinal notation or an exact least carrier.

The unresolved productive steps are to extend the port construction
to arbitrary forests and to handle full rows, pointer, and
interpolation. In particular [A,B,C] and [A,C,D] alone are not the
two six-entry facts of an all-row certificate. The hull argument
above lives in the enriched ternary language, so it bypasses rather
than contradicts the earlier successor-membership and pure-order
obstructions.
