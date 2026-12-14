# G32: a nonempty full reflection system from ordinary ordinal diagrams

**Status: Lean-checked closure, with the pure-order calculation on paper.** This constructs a nonempty
instance of the full Sys and its singleton interpolation axiom,
on a countable well-order. It does **not** exhibit a seed with all
rows certified. In particular it does not lift the separate ZFC
Clean twoLeaf certificate to an all-row certificate. The point is
that the full closure laws themselves can be obtained without a
rank-into-rank or virtual membership embedding.

The Lean modules ReflectionDiagramLanguage, ReflectionDiagramRecursion,
ReflectionDiagramClipping and ReflectionDiagramInterpolation check the
finite pullback, the recursion, reflection, pointer, clipping and the
singleton axiom, and produce an ImageSys. ReflectionDiagramFirstFact
checks the first nonempty fact from the two pure-order premises
used in §3; the ordinal elementary-equivalence calculation actually
providing those premises remains on paper.

## 1. Two views of one ordinal diagram

Use the countable relational language with order, a distinguished
last point, and one relation symbol for every pair of finite
list length and step. Fix a carrier ordinal. Facts have increasing
lists of length at least three, with a positive step smaller
than the length. No other facts are declared.

Define facts by recursion on their top c. At each c first
compute the step-one facts, then compute all higher-step facts
simultaneously. For a cap d, the **low view** on [0,d] interprets
all the facts with top strictly below d and suppresses every
fact ending exactly at d. The **high view** interprets the
same earlier facts and also the step-one facts ending exactly
at d, but suppresses all higher steps at d. Suppression concerns
the cap itself only, not earlier rows.

For a list x₀<⋯<xₙ=c of the stated shape and step l let
e=x_(n−l). The fact holds when there is an ordinary first-order
elementary map K from the view on [0,e] to the corresponding
view on [0,c], with K(xᵢ)=x_(i+l) for 0≤i≤n−l and K fixing
every ordinal below x₀. Use the low view if l=1 and the high
view if l≥2. In particular K(e)=c. These are embeddings of set
structures in a fixed relational language, not embeddings of
rank segments or L levels. Their existence is an ordinary ZFC
predicate on the previously constructed sets. The step-one
test does not ask what holds at c, and the higher-step tests
only read the already decided step-one data there. This gives
a legitimate two-phase set recursion.

## 2. Full closure laws

**Reflection.** Take a finite test F strictly below c. In the target
view, ask for a tuple of points below the cap with the order of F,
with its points below x₀ and its pinned entries held as named
parameters, and with every positive fact supported by F. This is
one first-order existential statement: a list is increasing and
its step is bounded by its length, so only finitely many relation
instances need be included. The tuple F itself witnesses it,
the fixed parameters are images of themselves, and the pinned
parameters are images of their designated earlier entries. Pull
the statement back through K. All images lie below e, so both
views in the source display all the genuine facts on those
images. Extend this finite assignment arbitrarily to a total
map. It satisfies the exact full reflection axiom.

**Pointer.** The six-entry step-three witness maps its first triple
(x₀,x₁,x₂) to its second triple (a,b,c). The caps of the high views
are x₂ and c. The high views display the step-one facts at
their caps. Elementarity therefore transfers the input triple
fact to the output triple fact. A single low view at every
step would not justify this. A high view at step one would
make the recursion circular.

**Singleton interpolation.** Write an incoming odd interpolation
fact as [A,B,c] with each of A and B of size l≥2; its source
cap e is the first entry of B. A new source point t lies
strictly between A and B. Its image y=K(t) lies strictly
between B and c. The old K witnesses the final odd fact at
step l+1 because both steps use the high view and the original
caps are unchanged. For the intermediate even fact with last
point y and step l+1, restrict K to [0,t]→[0,y]. The high
views on these two lesser caps are definable restrictions of
the original structures, using t and y as parameters. Restrict
first to the indicated initial interval. For each relation
symbol retain instances below the new cap, and retain instances
at the new cap only for step one; this is a first-order
definition separately for each symbol. The constant for the
new cap is supplied by the parameter. Relativizing formulas
shows that the restricted map is elementary in these views.
It pins exactly the entries in the intermediate even row.
No ambient satisfaction predicate or self-application of an
embedding is used.

These checks give the full Sys and SingleInterp, not merely
the Clean subinterface.

## 3. An explicit first high fact

Let ρ=ω^ω and use the carrier [0,ρ·2]. In any prospective fact,
the strict initial orders below its first moved point a and
its image K(a) must be elementarily equivalent: relativize pure
order sentences to below the respective parameter. The first
distinct elementarily equivalent ordinal order types are ρ and
ρ·2. More generally the classical classification says that
orders below ρ are distinguished, and orders at least ρ are
classified by remainder modulo ρ. See the congruence-modulo-ω^k
theorem recalled in [A note on the theory of well orders](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EA1F8A78970F078310180D2559CDC71E/S1079898624000532a.pdf/note_on_the_theory_of_well_orders.pdf#page=2)
and the corresponding elementary-equivalence classification in
[Monk, Chapter 26](https://euclid.colorado.edu/~monkd/monk29.pdf#page=422).

It follows that no fact has top below ρ·2. Also no step-one fact
can end at ρ·2: it would have first image x₁=ρ·2, but its list
has at least three entries, so x₁ is strictly below its top.
Thus the high views on [0,ρ] and [0,ρ·2] have all their fact
predicates empty.

The order map j fixing all points below ρ and sending ρ to ρ·2
is elementary between these pointed views. To see the parameter
condition, name any finite tuple of source ordinals and the cap.
All intervals cut out by the named points agree exactly except
the final open gap below the cap. That gap has order type ρ in
the source and ρ·2 in the target, also when the tuple has no
point below the cap. They are elementarily equivalent by the
same classification; the finite interval sums with the named
singletons therefore agree on every formula.

Consequently the list [ρ,ρ+1,ρ·2] is a genuine step-two fact.
Its source cap is ρ, the pin sends its first point to its last,
and the extra middle point imposes no further pin. This gives
an explicit nonempty countable **full** system with all the
closure axioms. This first carrier has no step-one facts at all,
so it cannot certify any tape requiring the standard base. In a
larger carrier the next exact obstacle is to realize the five
compatible facts of the small
two-edge chain (the existing Lean FullStars construction then
gives the full twoLeaf chart). Nonemptiness by itself does not
supply that shared chart.
