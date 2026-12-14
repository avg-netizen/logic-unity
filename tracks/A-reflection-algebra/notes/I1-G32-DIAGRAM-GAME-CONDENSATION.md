# G32: condensation of the virtual full diagram via a finite-map game

This is a ZFC condensation theorem for a relational expansion of the
canonical **all-row** virtual diagram. It removes the use of transitive
membership models from the condensation step. It does not yet build
the desired overlapping off-diagonal pins in ZFC.

## 1. A ground game decides virtual elementary existence

Fix two set-sized structures in a countable language and a pinned
elementary-map request. A position is a finite list of pairs
(source point, target point), and is legal when it is a partial
elementary map agreeing with all pins on the points it mentions.
The pins may include the whole initial cut to be fixed, as well
as finitely many explicit moves. Legality is checked against
first-order formulas with assignments from that finite list;
there is no finite bound on quantifier depth.

At each move the challenger names a source point u, and the
responder names a target point v. Append (u,v). Consider the
greatest subclass W of the **set** of positions with the property
that each member is legal and every request from it admits an
answer still in W. Equivalently, start with all positions, remove
illegal positions and positions with a request all of whose
answers have already been eliminated, and intersect at limits
until stabilization. The process stabilizes by the Hartogs bound
for the set of positions. Rank a losing position by its first
elimination stage. In particular for a legal loser there is a
request such that all legal answers have strictly smaller rank.
Choosing an arbitrary request whose answers happen to be losing
would not justify this rank decrease.

The empty position is in W iff the pinned elementary map exists
virtually. If it is in W, collapse the source to be countable and
request its points successively, always staying in W. The union
is a total elementary map and observes all pins. Conversely, a
map in any extension gives a responsive strategy in that
extension. A ground losing rank would still allow the challenger
to defeat it, which is impossible. All finite positions, legality
of elementary partial maps between the ground set structures,
and the well-foundedness of the ground ordinal rank remain
unchanged by forcing. No Boolean algebra of a collapse or
comparisons of forcing names are needed for this test.

ReflectionDiagramGame formalizes the corresponding game
dichotomy, constructs a least-stage obstruction, and proves that
a cut preserving the two one-move schemes preserves the exact
outcome. Forcing, first-order submodels and the following
condensation argument are on paper.

## 2. Expand the ordinal diagram by the outcome data

Fix a set ordinal δ and its canonical virtual diagram D on [0,δ],
with low and high views as in the existing two-phase recursion.
There are only countably many request and position arities. Add
relational predicates over the ordinal points for the following:

* For each request shape, whether a finite list of pairs is legal.
* For the same request, whether that position is live.
* For each pair of list lengths, the strict order of the two
  losing ranks for positions of the same request.

The request includes the named row and the prescribed step;
these determine its two caps, mode (low or high) and pins.
Use no sort of ranks in the structure: the final item is only a
relation on two *finite tuples of ordinal points*. Its restriction
to any substructure is still well-founded. There is no uniform
truth predicate for this whole expanded structure.

Let H be an elementary suborder of the expansion. For every
request with entries in H, restrict its two views to their
points in H. A capped low or high view is first-order definable
in the ordinal diagram using the cap as a parameter: restrict
the domain to points at most that cap and restrict each row
predicate by the last-point condition (with the step-one
exception in the high view). Relativizing each formula shows that
the restricted views are elementary substructures of the
original views. Therefore an assignment made of points in H is
legal in the restricted game iff it was legal in the original.

The two one-move schemes now transfer by ordinary elementarity
of H in the expansion. For a live position and any specified
request point in H, there is an answer **in H** with live
extension. For a legal losing position in H, there is a
challenge **in H** all of whose answers in H are illegal or
strictly decrease its losing rank. For each request and list
length these are just first-order sentences using the added
predicates. By the game characterization, the virtual map test
on the inherited views of H has **exactly** its original truth
value. The negative direction uses the restricted well-founded
rank comparison, not an attempted upward extension of a map
whose domain is missing points.

## 3. Exact condensation and a ZFC supply of capped maps

Collapse H as a well-order onto its order type. The inherited
row predicates on the collapse are exactly the canonical virtual
diagram of that order type. Induct on the ordinal top of the
collapse, with the low phase before the high phase. Earlier
rows agree by induction, so the inherited low views agree with
the recursive views of the collapse. The preserved game test
gives exactly the low facts. Those low facts at the current top
then also agree, so the same test in the high views gives
exactly the high facts. This proves both directions, not merely
positivity of transferred rows.

Consequently if H₀⊆H₁ are elementary suborders of the same
expansion, their inclusions induce elementary maps of their
collapsed canonical diagrams, with elementary restrictions
to any capped view whose cap belongs to H₀. This statement
also applies to elementary inclusions between diagrams over
arbitrarily large set ordinals; no large-cardinal axiom is used.

For example take an uncountable regular λ and use the enlarged
structure on [0,λ] with λ distinguished. A club of u<λ has
[0,u)∪{λ} elementary, by the Skolem-closure construction.
For u<v on that club the induced map between the collapsed
high views on [0,u] and [0,v] fixes every point below u and
sends the cap u to v. If several tail points are retained
in every elementary suborder instead, the corresponding
collapsed tail points are sent together. These are elementary
maps in the **full** diagram, not just finite positive
reflections of the ternary reduct.

The maps of the one-cap example move only one named point.
They do not provide a map whose source contains its own first
new image, which is needed for the overlapping base pins.
Adding a common tail can move more named points, but its
order type must reach the gap to the next cut before those
points overlap. The theorem therefore gives an unconditional
Skolem-hull method for the full system and identifies the
remaining gap/overlap problem. It is not an unconditional
full forest certificate or a general I-1 rank theorem.

## 4. Unbounded balanced even facts unconditionally

There is already an unconditional high-row application. Fix
an integer m≥2 and an uncountable regular λ, take the expansion
on [0,λ+m−1], and keep all tail points λ,…,λ+m−1 in every
Skolem hull. Since this tail is finite, a club of u<λ has

    H_u = [0,u) ∪ {λ,…,λ+m−1}

elementary. Indeed the countable-language Skolem hull of the
finite tail plus any proper initial segment of λ has size <λ;
limit closure points of its lower bound function give exactly
the displayed initial intersections. Choose u<v from the
club with u+m−1<v, and include H_u into H_v. The collapsed
cap map on the canonical high views is

    [0,u+m−1] → [0,v+m−1],
    x ↦ x for x<u,   u+i ↦ v+i for 0≤i<m.

The two disjoint ordered tails of length m form the actual fact
[u,…,u+m−1,v,…,v+m−1]/m. Lean checks the disjoint-tail
certificate directly from the map and its pins. Since m is
arbitrary, **ZFC supplies actual balanced even facts with
arbitrarily many source pins in the full virtual diagram**.
This is not interpolation from an already conditional base.
It does not give the overlapping cap of an odd suitable row,
or place any of these rows in a full certificate for a valid
tape. In particular the unconditional width result is distinct
from the earlier conditional wide literal calls.

## Exact remaining common-tail condition

There is an explicit sufficient inequality rather than a
requirement to guess individual wide rows. Let the retained
tail have order type τ with a last point high enough for
the intended cutoff, and take two elementary cuts u<v
for that same tail. Write v=u+ξ with ξ>0. Their induced map
fixes below u and sends u+η to v+η whenever η is in the
retained tail. Hence on the chart X_i=u+ξ·i it sends X_i
to X_(i+1). For the finite-orbit interface through index B,
it suffices that the retained tail contain ξ·B and a
strictly later offset as the source cap; the final image
is available at the corresponding target offset. A pattern
of length L uses B=L+1.

In particular, retaining a tail of additively indecomposable
length τ with an extra endpoint, and finding two elementary
cuts with 0<ξ<τ, would supply all the finite orbits at once:
ξ·n<τ for every finite n. The full rank result would then
follow by the existing checked orbit construction and
forcing descent. This is a concrete ZFC construction target,
not a proved consequence of the club of Skolem cuts.
The club property alone gives no upper bound on the gap
between its members; the unconditional disjoint-tail
construction deliberately does not require such a bound.

Lean checks this reduction as finiteOrbit_of_translated_tail and
general_i1_of_translated_principal_tail. There is a useful control
on attempts to choose close cuts by an argument about arbitrary
countable-language structures: adding the single unary function
x ↦ x+τ on the lower regular cardinal forces v>u+τ for any two
closed cuts u<v, since u belongs to the larger cut and so must its
image. Thus the overlap cannot follow from the club or Skolem-hull
argument for arbitrary expansions alone. The specific ordinal
diagram expansion would have to supply more, or one must choose
different elementary suborders with a controlled common tail.

The exact game closure, canonical recursion, and existence of a
countable closed hull are now Lean-checked in
[Exact virtual hulls](I1-G34-EXACT-VIRTUAL-HULLS.md).
