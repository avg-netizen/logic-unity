# G31: suffix transport realizes all valid BLPs under virtually I3

**Set-theoretic proof on paper** in the two-pad virtual system of
I1-G31-VIRTUAL-CERTIFICATES. This is a conditional all-pattern rank
result, not a ZFC proof of general I-1, a Lean formalization of virtual
forcing, or an assertion about Carlson's full programme or Laver F.
The earlier no-affine-ancestor theorem is not contradicted: the new
operation is **upward transport of a ground fact by a bounded virtual
embedding**, not a raw call, a prefix cut, or a single common shift
for the row being realized.

## 1. A virtual higher-critical shift, with room on both sides

Fix one virtual j:V_λ^V→V_λ^V in a forcing extension of V, and put
κ_i=j^i(crit j). These ordinals are in the spaced carrier Ω of the
previous note. Finite tuples of them belong to V. Given natural a,
d>0, and R>a, there is a virtual elementary map whose critical point
is κ_a and which sends every κ_i for a≤i≤R to κ_(i+d). It fixes all
κ_i with i<a. Moreover its source ceiling can be taken arbitrarily
far above κ_R on the sequence.

Indeed choose N≥R−a+d with N−d>R−a. Restrict the ordinary composition
j^d to give the step-d virtual fact on [κ_0,…,κ_N], with source ceiling
κ_(N−d) and target ceiling κ_N, using the pad for that step. Evaluate
the bounded ground formula for this fact in V_λ^V: all its codes fit
below a later critical point. Applying j^a to that first-order
formula gives the fact on [κ_a,…,κ_(a+N)]. Read it back as a virtual
existence statement in V. This uses no application of j to a graph
from the forcing extension. In a forcing extension witnessing the
new fact, the pinned images of this map are exactly the stated
successive shifts. The forcing extensions for different finite
requests need not be the same, since the facts themselves are in V.

## 2. Transport any previously established ground fact

For a finite row with points among the κ_i and highest index ≤R,
choose the map above with source ceiling strictly above its top.
The defining formula for this row is absolute inside that source
rank segment, regardless of its step: its own target rank and all
Boolean matrix codes lie below the ceiling by the spacing condition.
The corresponding bound holds at the image inside the target rank
segment. By elementarity the ground fact is true of the image list.
On indices this acts as the map which fixes i<a and replaces i by
i+d for i≥a. In particular it can stretch an individual internal
gap without shifting any point to the left of that gap. The outer
virtual map may have step 1: padding of an inner higher-step fact
still fits because the inner top is strictly below the outer
ceiling. We never transfer a formula with a high-padded top equal to
the outer ceiling.

## 3. All rows, on the original critical sequence

Let r_0<…<r_n be any finite list of index positions, and let
0<l≤n. The consecutive fact [κ_(r_0),…,κ_(r_0+n)] of step l holds
by restricting j^l and transporting the bounded formula by j^r_0.
Keep its first index. At position i≥1, the current index s_i is at
most r_i: the tail is still consecutive and its previous point
already matches r_(i−1). If s_i<r_i, use the higher-critical shift
at a=s_i of size d=r_i−s_i, above a ceiling covering the whole
current tuple. It fixes the earlier entries and shifts the entire
suffix, leaves that suffix consecutive, and establishes the image
fact of the same step in V. At equality no shift is needed.
After finitely many such transports the exact requested list is a
ground fact.

For **any valid raw BLP** of length L, take θ(j)=κ_j for j≤L+1
and use the constant κ_0 beyond L+1. This chart belongs to V:
only the displayed finite tuple is taken from the extension, and all
its entries are ground ordinals. The strictly increasing entries
and positive step of each row satisfy the preceding claim.
This is a full all-row certificate in the **same** ground system,
including the named p_BO and p_init. The carrier is the full spaced
well-order Ω, not just the orbit; downward reflection can and does
leave the orbit. The completion and pointer axioms are exactly
those of the two-pad construction. Apply the all-row certificate
rank theorem. Thus virtually I3 implies general_i1, with neither
ground Laver self-application nor Dougherty's realization required.
The ZFC strength of general_i1 itself remains open.

## Checks separating scope

The prior Lean no-affine-ancestor theorem rules out obtaining the
seven-row prefix by literal evolution of affine seeds. The mechanism
here builds its nonuniform row facts **before** any literal
evolution, by transporting a ground formula while holding the
earlier points fixed. This is why that obstruction does not apply.
Nothing here proves the totality of the critical-point function F:
Qi's lined witnesses and equal-cap embedding-application order
are stronger data than the rank certificate used here.
