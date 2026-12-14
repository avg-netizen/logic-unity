# G31: anchored bounded maps and finite pads for the virtual route

**Set-theoretic argument on paper.** This is a second way to
referee the forcing and rank cuts. It uses the finite-map game,
not an ill-founded tree with an unenumerated domain. It reduces
the local membership requirement to virtual bounded-elementary
maps with specified rank anchors; ordinary virtual
Σ₁-elementary maps give those anchors. No strict consistency
separation from the older rank-into-rank assumptions is claimed,
and no such shift is constructed in ZFC.

## 1. The virtual test is bounded relative to a full rank set

Fix a natural number N sufficiently large for the following
uniform finite-rank overhead. Finite assignments are functions
on finite subsets of ω, not nested pairs of depth depending on
the arity. For membership structures A=V_α and B=V_β with
α≤β, the set of finite positions between A and B, the
first-order satisfaction tables for A and B, and any subset of
positions used as a game support all have ranks below β+N.
The whole rank table of any transitive rank set V_ξ has rank
below ξ+N as well. Increase N to cover the fixed finite
products and arithmetic syntax witnesses. None of the bounds
uses a rank of the losing-position relation as a parameter.

In a full rank set C sufficiently above the objects being
tested, all tests below are **bounded formulas in membership**
with C and its ordinal cutoff as parameters:

* A proposed table of actual ranks on a transitive set is
  checked by bounded quantification: its value at x is the
  least ordinal strictly above each of its values at members
  of x (with value 0 at the empty set). Uniqueness follows by
  well-founded recursion. One can thus select V_ξ from C
  given a rank table on a bounded part of C containing V_ξ.
  When testing structures below V_ξ choose V_ξ as a separate
  parameter, with its rank table lying in the higher named C.
* The satisfaction tables of the set structures are checked
  by recursion on natural-number syntax, with finite
  assignments. All quantifiers over structure points and
  finite assignments range over sets inside C. This is not
  satisfaction for the ambient V-level.
* Existence of a support W containing the empty position
  for the game in the previous note is bounded by C.
  Check legality of every position in W using the satisfaction
  tables and the pins, and require that for every position in
  W and every domain request there is an answer whose extension
  is still in W. The extension is a finite sequence in C.
  Use either all formula codes or only the stipulated syntactic
  class in the legality test. Virtual existence of the
  corresponding map is exactly support existence.

In particular, even when the outer map is only Δ₀-elementary,
it transfers these definitions if it transports the named
rank-set anchors. It does not need to act on a generic map or
on a forcing name for one.

## 2. Transporting the rank anchors using Σ₁-elementarity

For a limit or successor ordinal ξ sufficiently far below the
ambient rank height (a fixed finite margin suffices), the
assertion rank(x)<ξ has a Σ₁ test. A witness consists of a
transitive set containing x and an ordinal rank assignment
to its elements, all values less than ξ. For each element its
value is the supremum of the successor ranks of its members.
This is an entirely bounded verification. For x∈V_ξ one
may take its transitive closure with x adjoined, so the
witness rank is uniformly below ξ+N. Conversely any witness
gives the true rank by uniqueness.

Suppose K is Σ₁-elementary between two ground rank segments,
moves ξ to ζ, and the required finite margins are present on
both sides. The set V_ξ is an element of the source.
One Σ₁ assertion says there is a single rank assignment,
bounded by ξ, on this entire named set. Moving its witness
shows K(V_ξ)⊆V_ζ. A second Σ₁ assertion says there is an x
outside the named set with a witness of rank less than ξ.
It is false in the source, so false in the target. Every
actual member of V_ζ would have such a witness in the target
by the margin. Thus K(V_ξ)=V_ζ. No claim that arbitrary
Σ₁-elementary maps preserve every powerset is needed.

It follows also that restriction to a smaller rank set with
these margins is **fully elementary between the two smaller
rank sets**: relativize any set formula to these named sets.
After relativization its quantifiers are bounded, and the
ambient map is at least Δ₀-elementary. This observation is
valid whether a map is actual or appears after a collapse,
since the evaluated structures and rank witnesses are ground
sets.

## 3. Define the certificate system with finite margins

Take the carrier to be nonzero limits of limits, as before;
any two distinct carrier points are separated by room for
every fixed finite pad. Use finite positive integers L, H and
B with, for example, L > 3N, B > L+3N, H > B+3N. Enlarge
N first to include the auxiliary table operations of §1.
For a row ending at c whose source cap is e, let a fact
mean virtual existence of a pinned Σ₁-elementary map

    V_(e+L) → V_(c+L)       at step one,
    V_(e+H) → V_(c+H)       at higher steps.

In both modes K(e)=c, with the same initial fixed cut and the
same row pins as in the earlier virtual system. A step-one
witness knows the anchors V_e,V_(e+N) (mapping to the two
corresponding rank sets at c). A high witness also knows
V_(e+L+N) and V_(e+B), mapping to the corresponding ranks at c. These are consequences of §2
and can instead be built explicitly into a Δ₀ variant.

* For **reflection**, test a finite tuple below c. Every row
  fact about it ends at d<c. Its *both* pad choices, the
  data for its support test, and the relevant rank segments
  are below V_c. The formula verifying the test and asserting
  the existence of the tuple is bounded by the named
  ordinal c, V_c, and its higher rank/table bound V_(c+N).
  The order of the tuple, membership in the spaced carrier,
  all old fixed values, and all requested pins are also
  bounded. Reflect the bounded formula through K. The
  witnesses in the source full rank sets have their ground
  meaning, giving the finite reflector.
* For **interpolation**, a high witness sends the left gap
  point t to a ground carrier point y in the right gap.
  The unchanged odd row uses the original witness. The
  even row restricts the witness to V_(t+H) with target
  V_(y+H). The finite rank margins fit because t<e and
  y<c. Section 2 supplies the rank-set image and elementarity
  of the restriction.
* For **pointer**, a low fact at c may require data extending
  beyond V_c. The **high** witness has the named rank
  anchor V_(c+B), and the step-one test ending at c,
  including V_(c+L), fits below it. The same bounded
  formula at the old cap is transported by the high map.
  Both formulas thus refer to the actual ground low facts.
  There is no use of a low witness to ask about its own
  ambient satisfaction or about its own collapse graph.

In this description, computing the ranks of elements of
V_c uses its rank table, witnessed in V_(c+N). It is not
necessary (and would be wrong) to assume that the rank table
of V_c belongs to V_c itself. On the high pointer path the
rank table is for the smaller named anchor V_(c+L+N),
which holds V_(c+L) and the support test. Its own table fits
within V_(c+B). The finite margins can all be increased
without changing the argument.

## 4. Bounded shift transport and remaining scope

If an enclosing virtual Σ₁ map provides a sufficiently long
finite critical orbit, all clipped ordinary iterates used for
the seed are available by §2. The higher-critical and
suffix-transport formulas from the previous G31 proof now
use the support test relative to a named sufficiently large
rank set and its table bound below the outer ceiling. Both
anchors are transported by §2; at a transported row's own
smaller top all witness data fit. Interleaving ordinal
ceilings again avoids evaluating a high row at its outer
top. The same finite combinatorial construction gives the
ground rank certificate for that tape.

This proof only requires the relevant anchored **bounded**
elementarity, not that an embedding in a forcing extension
be applied to other forcing graphs. The distinction from the
older proof is local: a Σ₁ witness suffices, with a finite
double pad and explicit anchors. It does not imply that an
adequate finite orbit exists in ZFC, or establish that every
virtual Σ₁ shift is a genuinely weaker large cardinal than
its fully elementary counterpart.
