# G31 / G32: flat ordinal coding saves another virtual critical point

**Theorem (set theory on paper; ordinal adapter checked in Lean).**
For a valid basic Laver pattern P of length L, a virtually L-huge*
cardinal suffices for `Ranked P` and termination of Qi's f(P,m)
for all m>0. Earlier arguments required height L+1. Separately,
a virtually 1-huge* cardinal suffices for a genuine overlapping
canonical suitable fact. The latter is still a conditional result,
not a ZFC construction. The all-length hypothesis remains the
scheme “virtually n-huge* for every finite n”; this improves its
per-input bound, not its consistency strength.

Use “virtually n-huge*” as in
[Gitman–Schindler, Definition 2.3](https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf#page=4):
in some set-forcing extension there is an elementary map
j:V_α^V→V_β^V between **ground** rank segments, with
κ_n=j^n(κ_0)<α and κ_0 its critical point.

## 1. Full canonical diagrams at the last source rank

Let q>ω be a limit ordinal of V. To represent the closed interval
[0,q+2], replace every ordinal ξ<q by the pair (0,ξ), and use three
sentinels (1,0),(1,1),(1,2) for q,q+1,q+2, respectively. Order
the first block by ordinal order, then the sentinels in their
given order. The same parameter q defines all three smaller
capped intervals through these sentinels. We use ordinary
Kuratowski pairs and code finite words by functions on finite
natural-number domains. Syntax is integer-coded. Each point,
finite row, finite assignment, and finite-map game position,
with any fixed finite number of tags, has rank **strictly less**
than q: finitely many ordinal entries have a maximum below q,
and adding any finite amount to it stays below q.

The canonical two-phase ordinal diagram D on this represented
interval has a flat code: it is a subset of the set of pairs
(step, finite row), recording the true facts. Thus D is a set
of rank at most q, not a function whose successive values are
whole lower structures of rank q. This is also the format of
each auxiliary code used below. The following verification is
a uniform first-order membership formula `Diag(q,D)`:

1. Check that every entry encodes a strictly increasing row
   of the permitted shape. For each candidate row, identify
   its top c, step l, and source cap e from its list of pins.
   The low view reads only rows strictly below its cap. The
   high view additionally reads step-one facts at its own cap.
   These are queries of the same D, masked with those explicit
   tests. For each candidate only earlier facts are read; at
   equal top the high phase reads the low phase, never itself.
2. Test virtual elementarity between the masked source and
   target structures using the finite-map game. Positive
   legality uses complete first-order satisfaction data for
   the two set structures. A table records (formula code,
   finite assignment) with truth encoded by membership.
   Quantify over each table **separately**. Check its recursive
   clauses on all formulas and finite assignments. Each
   possible entry and each update of an assignment is among
   the finite codes of rank <q, so these checks ask about
   the same objects at any full rank height ≥q+1.
3. Test whether there is a ground support of legal finite
   positions containing the empty position, with an answer to
   every source request on every supported position. Pins
   below the first point and at the row positions are checked
   on each finite position; the universally fixed initial
   cut is not truncated to finitely many constants. Support
   membership and all one-move checks are expressed directly
   with the finite codes. The support is a subset of finite
   positions and so has rank ≤q. By the finite-map game
   lemma, this test is equivalent to virtual existence.
   Require membership of the candidate in D iff this test
   succeeds. No collection of the supports for *all*
   candidates is passed as a parameter or quantified as a
   single set of sets.

The formula can therefore be evaluated already in V_(q+1).
All genuine finite codes are present. Every real satisfaction
table and every potential ground support has rank ≤q and is
present, and correctness of any tested table or support is
absolute. In particular failure of the positive-support test
is also absolute at this height: a ground positive witness
could not have escaped the rank cut. We do **not** need the
losing-position ranks to fit. By induction on the two ordered
phases of the row top, the unique table that passes is the
genuine canonical virtual diagram. The same proof works in
every ground V_α with q<α. It does not rely on Replacement
holding in V_(q+1), on coding the successor rank's truth
predicate, or on a uniform small losing-rank witness.

If j is fully elementary between these ground rank segments
and sends q to q', then j(D) satisfies `Diag(q',j(D))` in
the target. Since q' is again a limit >ω, its table is the
actual canonical virtual diagram through q'+2. In particular
j gives an elementary map of the high clipped ordinal views
with caps q+2, q'+2, using **coded** points. For each fixed
formula of the ordinal-diagram language, its interpretation
in the coded set structure translates into a membership
formula using D, the coded carrier, and the cap sentinel.
Apply j to that formula. On ordinary points it takes (0,ξ)
to (0,j(ξ)); on the three sentinels it gives the corresponding
sentinels. This constructs a diagram map on three points
even if the last two corresponding ordinals do not themselves
belong to the original domain of j. It does not extend j to
an elementary membership map on additional rank levels.
The use of full first-order elementarity here is deliberate;
the two-sided `Diag` assertion is not being treated as Σ₁
at this small height.

All this takes place with the ground sets and their
first-order satisfaction, even when the map lives in a set
extension. The finite-map characterization is absolute by
ground supports and the persistent ordinal ranks of losers.
To invoke the ordinary Lean canonical diagram, one may
further collapse the entire set-sized ordinal carrier to
countable. In the collapse extension its ordinary and
ground-virtual diagram agree by induction over each top and
phase: live supports yield actual maps of the now-countable
views, and a ground losing rank excludes any actual map.
Rank existence for the ground raw pattern descends by
absoluteness of the well-foundedness of the raw call tree.

## 2. The final chart point can be target-only

From virtually L-huge*, put q=κ_L, and q'=κ_(L+1) in the
target (not required in the source). Each critical-sequence
point is a limit >ω: the first moved ordinal is not zero, a
successor, or ω, and the limit predicate on an ordinal is
absolute and propagates. Thus κ_i+1<κ_(i+1). The source and
target caps are q+2 and q'+2 as in §1. Use the interleaving

    Z_(2i) = κ_i,        Z_(2i+1) = κ_i+1,      0≤i≤L+1.

The last source interleave is κ_L+1, **strictly** below its
coded cap q+2. The diagram map fixes all ordinals below the
first entry and sends Z_i to Z_(i+2) for i≤2L+1. The result
is precisely `TwoStrideOrbit Z L`.

Here is why the odd (spare) chart points matter. Ordinary
clipping and composition obtain interval facts on the even
chart through 2L+2. For suffix transport with source name
maximum R, threshold a≤R, and displacement d>0 with R+d≤L+1,
take the interval of the interleaved chart from 2a through
2(R+d)+1 at step 2d. Its source cap is 2R+1, beyond the
highest old even pin 2R, so **every** step of the old inner
fact is visible. Construct the interval fact by ordinary
clipped composition on an initial interval and transport it
2 places at a time. The highest odd pin on the final input
is at most 2L+1; even higher-step interval facts there remain
visible inside the spare outer cap q+2. No application is
made to the last image κ_(L+1)+1 as a *source* point. The
usual bounded suffix induction makes all rows of the seed
into facts. Lean checks this interleaving and the rank
conclusion (`TwoStrideOrbit.suffix`, `TwoStrideOrbit.cert`,
`TwoStrideOrbit.ranked` in ReflectionDiagramOrbit).
The rank recursion then uses the full ambient diagram, not
only the seed's chart. The already checked `QiEvaluator`
implication gives termination of the numeric f.

For G32, use a virtually 1-huge* map in §1 with q=κ_1 and
q'=κ_2, and clip to [0,q] and [0,q']. The first move is
κ_0→q and the cap goes q→q', precisely
`suitable_five_of_one_overlap`. This proves the existence
of a single genuine canonical suitable fact under that
hypothesis, without a Chang transfer. It does not prove
full twoLeaf from that hypothesis, nor place all the
suitable facts needed by an arbitrary tape. General I-1 in
ZFC, a ZFC overlapping map, and Laver F remain open.
