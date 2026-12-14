# G35(b): recursively nested singleton tops force an ω^(ω²) gap

For the exact canonical high overlap a<e<c with a↦e↦c, all
three anchors have left Gap(_, ω^(ω·ω)). In particular
e≥a+ω^(ω·ω) and c≥e+ω^(ω·ω). This strictly strengthens the
previous ω^(ω+ω) necessary width for an overlapping suitable
fact. It is an ordinal obstruction, not a consistency lower
bound or a proof that no suitable fact exists.

Define the unary downward-local properties P₀(z)=true and
Pₙ₊₁(z) iff some actual singleton-source fact [x,y,z]/2 has
Pₙ(x). Both Pₙ and each finite lower derivative of Pₙ have the
same truth in every capped high view where the evaluated point
is strictly below the cap.

If Pₙ₊₁(z), the singleton map has critical point x and sends x
to z. The omitted point x satisfies Pₙ in the target, so the
finite-type lemma makes all finite derivatives of Pₙ cofinal
below x. Only the **root-free cofinality formula** transfers
to the source with its cap at x: it tests the derivative at
points strictly below x and never asks about a masked fact
at x. Apply the map to that formula to get cofinally many
derivative points below z. By induction, the kth derivative
gives gap ω^(ω·n)·ω^k. Taking the supremum of k proves that
Pₙ₊₁(z) implies Gap(z,ω^(ω·(n+1))).

For an exact overlap, clip at a to get the singleton
[a,a+1,e]/2. If Pₙ(a), this shows Pₙ₊₁(e) in the target of
the original map, where e is strictly below c. Pull it back
to a, where a is strictly below e. Thus a and e satisfy
every Pₙ. Finally the cofinality of Pₙ points below e follows
from the original overlap and Pₙ(a). Transfer that cofinality,
not the predicate at the source cap itself, from e to c.
This treats all three anchors with the right top guards.

Lean checks the downward-local tests, root-free transfer,
gap amplification, and the endpoint
`DiagramRecursion.exact_overlap_iterated_gaps`. An arbitrary
suitable row has exactly the required cap map by the earlier
five-core theorem. No separate membership-model assumption
enters this ordinal theorem.

Any first image v inside the source can be made the exact source
cap by clipping at v. Strict monotonicity then gives f(v)>v, so
the iterated bound applies even if the original caps coincide.
Lean `translated_overlap_iterated_cutoff` therefore strengthens
the common-tail requirement to ξ≥ω^(ω·ω) and τ>ω^(ω·ω).
