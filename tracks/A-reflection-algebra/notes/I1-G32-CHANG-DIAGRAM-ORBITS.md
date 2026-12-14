# G32 / I-1: finite Chang transfers give canonical virtual diagram orbits

**Set-theoretic proofs on paper.** Unlike the marked-reservoir route,
this places the two base facts in the canonical **full** virtual
diagram system, with actual compatible higher-step facts. The
transfer is conditional. A finite nesting of ordinary triple Chang
hulls gives full twoLeaf and every full forest certificate, without
using the open quadruple transfer. General I-1 in ZFC does not follow.

## 1. An absoluteness lemma for virtual diagram recursion

Let N be a transitive set model of a sufficiently large finite
fragment of ZFC, and let c be an ordinal in N. Let D be the canonical
two-phase virtual diagram of the earlier note: at each top use
virtual elementary maps of the low views for step one, then maps
of the high views for later steps. The diagram computed in N on
[0,c] agrees with the ambient virtual diagram. There is no claim
that N contains every elementary map, or every subset of c.

Here is the needed absoluteness of a **single** virtual map test.
Suppose the two structures and finite pins belong to N and are
literally the same structures in N and V. Use the same set poset
of finite partial functions from ω to the domain to collapse
that domain to countable (the singleton or finite case can use a
repeating enumeration). Work temporarily with a V-generic G.
This is also N-generic. In N[G] and V[G] the collapsed domain has
the same enumeration, and the tree of finite partial elementary
maps on successive finite parts of that enumeration is the
same tree. All points of the range structure already belong to
N by transitivity; all relevant finite assignments and satisfaction
tests of set structures are absolute. Pin every designated value
as its domain point enters, including the entire fixed initial cut
as those members are enumerated. A branch is exactly a total
elementary map. If the inner model saw no branch, its ordinal
rank of this tree would survive in the outer universe, which
would then also see no branch. Existence of an inner branch is
upward absolute. The argument works below every condition of
the collapse, so the two models agree on virtual existence.
Equivalently, use [Gitman–Schindler's collapse characterization,
Lemma 3.1](https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf).

The fixed formulas here concern set forcing, satisfaction of a
set structure, well-founded set recursion and the two-phase
ordinal recursion. A finite fragment of ZFC suffices for these
standard proofs, including the forcing assertion that the
extension has the tree rank when there is no branch. In the
application choose the target V_Θ satisfying that fragment by
Lévy reflection, then take an elementary submodel and collapse
it. This does not require Θ to be inaccessible or use a blanket
forcing theorem for arbitrary models of a weak theory.

Induct on the ordinal top, with the low phase before the high
phase at each top. In each test the previous tables are already
the same, so the two views are identical and the single-test
lemma applies. This proves agreement of D. Consequently any
elementary uncollapse j:N → V_Θ restricts on [0,e] to an actual
elementary map of the high virtual views on [0,e] and [0,j(e)].
For each formula the membership language can express satisfaction
in that set structure with parameters e and the finite assignment.
Use elementarity of j, then the preceding absoluteness in the
source and target. Low or high clipped views at smaller caps are
available by the same argument. Nothing is asserted about j
acting on forcing names for another embedding.

## 2. The cardinal profile gives exact ordinals, not just sizes

For m≥2 let CC_m be the finite transfer
[
 (omega_m,ldots,omega_1)
 	woheadrightarrow (omega_{m-1},ldots,omega).
]
Apply it to an expanded elementary submodel X of V_Θ of size
ω_m containing every ordinal through ω_m, with a distinguished
constant for ω_m, predicates for its lower cardinal cuts, and
an added bijection of X onto its ω_m many ordinals below ω_m.
To use the convention in which the domain is ω_m and the
predicates are exactly its initial segments, re-enumerate X
so that its nested proper cuts match those segments. The added
bijection ensures that any substructure M has
|M∩ω_m|=|M|. Membership is still among the relations, so
M ≺ V_Θ in the membership language after removing the extra
symbols. The cardinal constants ω_1,…,ω_m can all be named.
The transfer gives |M∩ω_i|=ω_{i-1} for i≤m.

Now M∩ω_1 is an initial segment γ, since each countable ordinal
in M has a surjection from ω in M and all natural numbers are
in M. For 1≤i<m, every α∈M∩ω_{i+1} has in M a surjection
or enumeration from ω_i (the empty ordinal is harmless).
Its restriction covers M∩α by elementarity, so this proper
segment has size at most |M∩ω_i|=ω_{i-1}. Since M∩ω_{i+1}
itself has size ω_i, its order type is **exactly ω_i**:
it is not smaller by cardinality, and it cannot be larger
because all of its proper segments have smaller cardinality.

Write π for the transitive collapse and j for its inverse.
We get
[
 pi(omega_1)=gamma,qquad
 pi(omega_{i+1})=omega_i quad (1le i<m).
]
The first uncollapse movement is γ→ω_1; j fixes every ordinal
below γ. Thus the *actual* ordinal orbit is
[
 X_0=gamma,quad X_i=omega_i (1le ile m),
 qquad j(X_i)=X_{i+1} (i<m).
]
Use source cap e=ω_{m-1}+1, which is present in N, and target
cap j(e)=ω_m+1. The extra successor is needed for transporting
a fact topped at the last source chart point, not for another
critical point. The map is elementary on the canonical virtual
diagrams by §1. Collapse the common whole carrier in one forcing
extension to identify virtual and ordinary diagrams, if applying
the checked Lean orbit theorem as stated. The ground descent of
the finite tuple, row facts and ranks is exactly the earlier
virtual-ordinal-diagram argument.

## 3. What one hull supplies

* CC_2 gives a genuine nonempty low fact [γ,ω_1,ω_2]/1 in D.
* CC_3 gives the two full base rows on γ,ω_1,ω_2,ω_3 in D,
  **and** the compatible higher-step fact on those four points
  at step 2: use j twice on [0,ω_1] into [0,ω_3], in the high
  views. This is not the missing five-entry step-two row of
  full twoLeaf. Nesting finitely many such hulls below supplies
  the missing rows without a single longer critical orbit.
* For an arbitrary valid pattern of length L, CC_(L+2) gives
  the finite orbit required by ReflectionDiagramOrbit with
  B=L+1, including the successor source cap. If the respective
  transfers are available for every finite L, they imply
  general I-1 by that theorem; one only needs the appropriate
  transfer for each fixed length, not an infinite elementary
  self-map. If some hypotheses yield the requisite transfers
  in possibly different set-forcing extensions, the
  well-foundedness of each fixed ground countable call tree
  descends to V by the same rank argument.

[Eskew–Shioya, *Chang's Conjectures and Easton collapses*](https://arxiv.org/abs/2402.09917)
document a construction for triples and the difficulties for
quadruples. Thus a single transfer with an arbitrary prescribed long profile
is not currently a source of general I-1. No strict consistency
comparison with its virtual rank-into-rank assumptions is claimed.


## 4. Nest CC₃ finitely often: no quadruple transfer for forests

It is not necessary to get every shift from the same map. Fix
a finite number n of hull applications in advance. In a universe
satisfying CC₃, iterated Lévy reflection provides the finite
amount of reflection needed for these n applications. More
explicitly, start with one finite fragment A including CC₃ and
the fixed absoluteness, forcing, and recursion proofs of §1.
At each of the next n stages add the assertion that arbitrarily
high rank segments satisfy the preceding **finite** list of
sentences. Each finite list is true in the ambient universe by
successive uses of the ordinary reflection theorem. Take the
first target rank to satisfy the top finite list. After taking
the first hull and collapsing, its transitive source still
satisfies that list by elementarity. In this source choose a
rank containing its three first uncountable cardinals and
satisfying the next list, and use its own CC₃ there. Repeat
with one fewer layer each time. The selected rank shares those
first cardinals with the current source, since it contains the
relevant lower rank segments and cardinal witnesses.

This is a finite construction for each specified n. It does
not require an infinitely iterable transitive model. Indeed
the first uncountable ordinal strictly decreases with each
successive collapse and such collapses must not be strung into
an infinite descending chain.

If the previous hull collapsed (ω₃,ω₂,ω₁) to (ω₂,ω₁,γ),
the next internal hull collapses (ω₂,ω₁,γ) to (ω₁,γ,γ').
These are equalities of actual ordinals in transitive models,
not just external cardinalities. Read the final finite chart
in increasing order, starting at the last collapsed critical
ordinal, and write it as X. For each needed index i there is
a **separate** map from the high view at X_(i+2) to the high
view at X_(i+3), fixing below X_i and sending X_i,X_(i+1),X_(i+2)
to the next three points. These are genuine ordinary maps
of the common ground virtual diagram, even for maps found in
nested models: satisfaction of their set structures is absolute,
and the diagrams in those models agree with D by §1.

Here is the elementary-map construction with those windows.
First compose overlapping maps (clipping caps when needed) to
move a consecutive source triple X_a,X_(a+1),X_(a+2) to
X_p,X_(p+1),X_(p+2). To move its second pin to X_q and third
pin at least to X_(q+1), advance the remaining two pins one
step at a time using windows with their critical point at the
current second pin. Each such step fixes the first image.
Then move the third pin alone to X_r, fixing both earlier
images. The process works for every a<p<q<r and a
sufficiently long finite chart (the source last pin need not
be below p). The resulting map fixes below X_a, takes the
source cap X_(a+2) exactly to X_r, and has all three intended
pins. Remasking supplies a low map when the step equals 1.

Every full forest row after the two base rows has exactly
three source pins, at the initial names 0,1,2. A root has
targets (2,j,j+1) at step 2, and a nonroot has targets
(p,j,j+1) at step 3. The first base row only needs the
two-pin restriction of the first window; the second uses
its three pins. Thus **CC₃ gives full all-row certificates
for every finite depth-first forest, including full twoLeaf**.
They are in the actual virtual full diagram, so pointer and
interpolation are available, not vacuous in the whole model.
The finite chart construction does not need a common shift of
every full row or a single map of the entire chart. It also
works for rows with a consecutive source triple and any
increasing target triple. It does not handle a row with
arbitrarily many source pins or a nonconsecutive source
support, and it is not an unconditional G32 result.
