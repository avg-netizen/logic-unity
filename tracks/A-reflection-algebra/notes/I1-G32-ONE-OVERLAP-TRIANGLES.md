# G35(a): a fixed cutoff for ports, and a single ternary overlap gives a clique

Neither result below proves a ZFC infinite clique. The cutoff and
the map-to-clique and clique-to-base reductions are Lean-checked.

## A ZFC cutoff for the long-pair test

For a fixed pair a<b, let λ be the initial ordinal of
succ(max(ℵ₀, |b|)). If there is any top t>b at which the
canonical ternary T(a,b,t) fails, then there is such a top
**strictly below λ**. In particular a pair is global (true
at every higher top) exactly when the one test T(a,b,λ)
succeeds. This excludes the need to search arbitrarily high
tops to distinguish a port from a very long but terminal pair.

Proof: if the given failure already lies below λ, use it.
Otherwise take a small hull in an ambient ordinal containing
t, with seed **all** points through b and the point t. Its
size is less than the regular successor cardinal λ. The
positive and negative finite witness operations in
`ReflectionTernaryHull` ensure exact condensation.
Its own order type is below λ, and the collapse fixes every
point through b. The image t' of t stays above b and the
negative ternary fact is preserved in both directions. Then
use top-down closure to get the single cutoff test.

Lean: `CleanTwoLeafZFC.bounded_countertop` and
`CleanTwoLeafZFC.port_test_at_cardinal_cut`. They are stated
inside an arbitrary ambient ordinal carrier holding the points;
initial-segment absoluteness gives the class version (or apply
the theorem to a cap including the proposed later failure).
The relevant successor is that of the **middle's** cardinality,
not the top's cardinality. This does not ensure that a hull
whose middle collapses to b' reaches the successor cardinal
of |b'|. That is the remaining obstruction to upgrading local
condensed pairs into a jointly sampled global port chain.

## One ternary map, not a succession of hulls

Let f:[0,e]→[0,c] be elementary for the canonical **ternary**
T, including the ternary facts at the caps. Suppose a<e<c,
f fixes every point below a, sends a to e, and sends e to c.
No higher-step full diagram is assumed. For any finite positive
ternary test below c, add c as a pin and pull back: the output
points below c now lie strictly below e, and e itself maps
back to a. This proves T(a,e,c).

Now maintain finite K⊂a whose elements x satisfy T(x,a,e)
and whose increasing pairs x<y satisfy T(x,y,a). In the same
target structure test K, any prescribed q<a, and a,e,c. Fix
K and q, pin e to a and c to e, and pull the whole positive
configuration back. The image u of a lies above K and q
and below a. In the same test, T(a,e,c) becomes T(u,a,e);
each old mark T(x,a,e) becomes T(x,u,a); and each boundary
pair T(x,y,a) becomes T(x,y,u). Thus one fixed map runs the
entire recursion of the marked ladder. Taking the supremum
of the actual strict chart gives a cofinal clique there, and
its successor supplies the cut marks. No assumption of
cofinality of the chart at a itself is needed.

Lean: `TernaryOverlap.first_triangle`,
`TernaryOverlap.clique_of_overlap`, and
`TernaryOverlap.full_base_of_clique`. The map is elementary
for the **recursive T**; an elementary map for the different
full-diagram predicate is not silently substituted for it.

## Conditional application at virtual height one

For the same virtually 1-huge* membership map used for the
five-entry core, put q=κ₁ and q'=κ₂. The ternary table
through q (including its cap facts) has the same flat finite-code
rank bound as in [Flat rank cuts](I1-G31-FLAT-RANK-CUTS.md).
Its recursive correctness condition is simpler: each finite
test and finite response is itself a code of rank <q, and
the verifier reads earlier triples directly from the flat
table. Thus truth at the exact rank cut is absolute on both
sides, and membership elementarity yields the T-elementary
map with a=κ₀→q→q'. The preceding Lean bridge gives a
canonical infinite T-clique, the full two-row base, and
hence Clean certificates for every finite forest. A single
pair-Chang hull also gives this map via the already proved
collapse profile and ordinary absoluteness of the ternary
recursion. These rank/Chang instantiations remain paper set
theory. They use **no second nested hull**. Neither supplies
all-row certificates for the forests, unconditional general
I-1, or a consistency lower bound for the clique.

## The full diagram has its own clique from the same overlap shape

Independently of the canonical ternary predicate T, a high map
of the **full** canonical diagram with the same a→e→c shape
first gives the actual step-one triple [a,e,c]/1 by restriction
to the low views. Step-one facts at the cap are visible in
the high view. Pull back the same finite ladder test, now
using only actual full-diagram step-one triples, and obtain
an infinite clique of those triples. Consequently **any genuine
canonical suitable odd fact, of any width, already yields every
Clean forest certificate in the same full canonical diagram**.
This does not identify the two ternary relations, claim the
padded full base inside that diagram, or give certificates
for arbitrary Clean non-forest tapes. Lean checks
`DiagramRecursion.all_clean_forests_of_suitable`.

The newer [powerset-free supplier](I1-G31-POWERSET-FREE-SUPPLIER.md)
gives both overlap hypotheses from a 2-iterable cardinal by
using the shifted second ultrapower directly (paper set theory,
with the same checked ordinal adapters).
