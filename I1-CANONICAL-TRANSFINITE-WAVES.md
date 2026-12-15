# Exact terminal waves through ω^(ω·3)

**Status.** Native classification is now checked at every finite scale and
joined below C=ω^(ω²), with no row at C. The original two-scale
classification through ω^(ω·3) is
checked in Lean, as is the strict bound ω^(ω·3)+θ·2 on nonterminal
roofs, where θ=ω^(ω+ω). See `ReflectionTwoScaleExact.exact_two_scale`
and `nonterminal_above_two_scale`. The signed two-scale pointwise least-chart algorithm is now checked.
The native WQO and exact executable induced-cover comparison of least charts are also checked in the full two-scale region.

This begins with the [finite first waves](tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md)
from the cutoff ρ·ω to ρ·ρ, where ρ = ω^ω. It concerns the actual
masked full diagram, not a predicate chosen to enforce a desired
row layout.

## Statement

Put d(ξ) = ρ·(2·ξ) and s(ξ) = d(ξ)+ρ, with ordinal
multiplication in precisely this order. Then d(0)=0,
d(ξ+1)=d(ξ)+ρ+ρ, and d is continuous at nonzero limits.
In particular d(ρ)=ρ·ρ=ω^(ω+ω).

Through d(ρ), the only facts are increasing lists of length l+1
with step l≥2 and endpoints s(ξ), d(ξ+1) for ξ<ρ. Every choice of
the l−1 intervening entries gives a fact. There is no fact ending
at a limit boundary d(λ), including λ=ρ. The theorem does not
classify terminal rows above d(ρ), nor does it move the preexisting
strict lower bound on nonterminal roofs.

## Reading ordinal indices by finite instructions

In a capped view call z a visible roof when an atom [x,y,z]/2
is true for some x,y. This is precisely the actual step-two roof
predicate restricted to z strictly below the cap; the step-two
atom is masked at the cap in either mode. Define the closed
boundary order on the domain by taking the visible roofs together
with their strict left accumulation points. A left accumulation
point z satisfies: every q<z has a visible roof strictly between
q and z. The predicate includes 0 by convention (vacuity). Its
tests strictly below the cap see the same underlying ordinal
in all views that contain it strictly.

For a closed boundary of index β in this induced well-order,
mark level zero everywhere. A point marked at level k is marked
at level k+1 iff the level-k points strictly below it are
cofinal in the **boundary order** below it. In particular the
lower quantified challenge is itself a boundary, not an arbitrary
point of the ambient ordinal. The level-k markers are exactly
the indices divisible on the left by ω^k. To see the induction
step, a nonzero multiple ω^k·γ is a strict accumulation point of
the preceding multiples exactly when γ is a nonzero limit;
0 remains a marker. This argument holds in every initial segment
of the boundary order, since it only uses points up to the tested
one.

Any index β<ρ has finite Cantor normal form. Starting at 0,
for each term ω^k·n in descending exponent order take n steps
to the next level-k marker. Before each such step the current
index is a multiple of ω^k, so it advances by exactly ω^k.
This finite instruction list names β in every containing
initial segment, independently of its right extension. No
formula naming the index ρ is assumed.

Here is why the instructions give pointwise fixation, not
just preservation of a name. A witness map fixes 0 and takes
its source cap to the target cap. Suppose it fixes x and y
is the next level-k point above x in the target, strictly below
the target cap. Elementarity supplies such a marked point
strictly between x and the *source* cap. Take the least such
source point q. Its image is exactly y: elementarity would
pull any intervening marked target point back below q. Both
masks have the same level-k predicate below the source cap.
Thus q is itself a marked target point, so y≤q; consequently
y lies below the source cap, where it is also marked in the
source. Source minimality gives q≤y. This proves fixation
of y and shows it was strictly inside the source. Lean checks
this argument as `next_level_fixed` and iterates it as
`reachable_fixed`.

## Necessity: transfinite induction over target caps

At any candidate cap c, all facts with older roofs are known by
induction. Suppose first that d(ξ)<c≤d(ξ+1). The visible roofs
at or below d(ξ) are exactly the positive successor boundaries
d(η+1)≤d(ξ). Closing under accumulation and adding zero gives
exactly d(η) for η≤ξ, with no other boundaries between them.
The formulas may see additional boundaries above d(ξ), but
cannot change these initial indices. All the displayed d(η)
are therefore reachable by finite instructions and fixed in
any candidate map. At c=0 there is no admissible source cap.

If the candidate's critical head a is at one of those boundaries,
it cannot move. If it is below d(ξ) but not a boundary, there
is a unique interval d(η)<a<d(η+1) at or below d(ξ). Continuity
of d at limits is why these intervals exhaust the nonboundary
points. The two-gap lemma gives first image at least
d(η)+ρ+ρ=d(η+1), contradicting order preservation and fixation
of d(η+1). Hence a>d(ξ). A further application of the same lemma
forces the first image to be c=d(ξ+1), so only one source pin
is active and l≥2. The head satisfies a≥s(ξ). If a>s(ξ), using
s(ξ) as lower bound in the source-gap lemma forces a≥s(ξ)+ρ=c,
contradicting its strict move. Thus a=s(ξ). Lean checks the
protected-head and forced-terminal arguments.

If c=d(λ) for nonzero limit λ≤ρ, the earlier boundaries are
cofinal in c. For each proposed source cap e<c choose a
positive successor boundary d(η+1) strictly between e and c.
Its index η+1 is less than ρ; the instruction argument would
force it inside the source cap. Contradiction. In particular
no claim about defining d(ρ) itself is needed.

## Sufficiency at each successor boundary

After necessity, the high views at s(ξ) and d(ξ+1) contain no
row tuples outside [0,d(ξ)]. In particular the new terminal
facts are masked at the target cap, and no step-one fact can
have that cap. Fix every point below s(ξ), and send s(ξ) to
d(ξ+1). To verify elementarity on any finite tuple, include
d(ξ) and the caps as cuts. Between named points the structures
are literally the same except for the final open pure-order
interval: its two order types are ρ and ρ·2. Deleting a bounded
initial segment of ρ does not alter its order type. The
[finite-rank well-order equivalence and ordered-sum composition](https://doi.org/10.1017/bsl.2024.53)
give equivalence at every finite quantifier rank. In the
expanded language the common prefix uses the identity and
every relation tuple touching the pure-order tail is false;
the same sum-game strategy therefore preserves the row atoms.
The caps themselves are paired. This map supplies the sole
active pin for every proposed row with the required endpoints,
regardless of its passive entries, which closes the induction.

## Finite age and least charts

The larger fragment has the same signed finite age as the
first finite waves. In any finite diagram require all the
positive endpoint pairs; they are disjoint ordered intervals.
A finite chart with k such pairs has a greedy realization
in the first k waves, placing passive points at 0 or the
successor of the preceding point. No new row atom is introduced:
only marked endpoint pairs can make an atom true, and the
other row requirements are just the length, order, and step.
For coordinatewise leastness, the ordinal index of the i-th
selected pair is at least its finite index, so the same anchor
lower bounds and successor argument hold throughout the larger
fragment. The two initial regions thus have the same finite
normal forms and pointwise least charts even though the larger
one has transfinite boundary order. This does not give
categoricity for general Candidate A, G35, or the full programme.

## Beyond the finite names: the second block and the first limit-to-limit row

Write θ = d(ρ), so d(ρ·2)=θ·2. The checked strict lower bound
on a nonterminal roof is θ·2, meaning that *every candidate
up to and including θ·2 is terminal*. In particular its
head is its source cap and its map fixes every point strictly
below that cap. We can therefore extend the preceding
classification as follows:

* For every ξ<ρ·2 retain the same singleton-source waves
  with endpoints s(ξ),d(ξ+1).
* There is no row at d(λ) for a nonzero limit λ<ρ·2.
* At c=d(ρ·2) the new rows are exactly the terminal rows
  whose head is θ, with arbitrary passive entries in (θ,c).

### Successor waves past θ

At a cap d(ξ)<c≤d(ξ+1), the visible closed boundary order
has a greatest point d(ξ), strictly below c, by the induction
hypothesis. Being greatest in this definable predicate is
a first-order property and does not require the index ξ
to be nameable. Its source realization lies strictly below
the source cap: pull the greatest-boundary test back in the
interval between 0 and the cap (the zero case is immediate).
The terminal map fixes that source realization, so it is the
same point d(ξ). Thus a>d(ξ). The two-gap necessity and
pure-tail sufficiency from above still apply without change.
`last_boundary_fixed` checks the new source-transport argument.

### Limit boundary exclusions below θ·2

If c=d(λ) is a nonzero limit boundary, its cap satisfies the
closed boundary test because the earlier roofs are cofinal.
The source cap a satisfies the same test but cannot be an
isolated roof: its step-two roof atoms are masked. The critical
head cannot be 0, so a=d(μ) for a nonzero limit μ<λ.

If μ<ρ, the finitely named boundary d(μ+1) in the target
already lies above the source cap and strictly below c,
a contradiction. If μ=ρ and ρ<λ<ρ·2, the source cap has
every finite boundary level (its index is ρ); the target
cap does not (its index has a nonzero finite Cantor normal
form remainder after ρ). Those cap tests are evaluated in
the closed boundary order, where both cap points are included
via accumulation. For μ>ρ, d(ρ) is strictly below a and
therefore fixed as a parameter. Starting from that boundary,
the finite Cantor normal form of the remainder names
d(μ+1) by successive next-marker operations, just as before:
ρ is divisible on the left by every ω^k of finite exponent.
Again d(μ+1) would have to be below a. This also excludes
all μ>ρ when λ=ρ·2. Thus the only candidate at θ·2 has
a=θ.

### Existence at θ·2

There is a genuine elementary map fixing all points below θ
and sending the cap θ to θ·2. Its existence is not a
consequence of pure-order equivalence alone: the tail
contains earlier row waves. For a finite tuple of parameters
choose a nonzero limit index η<ρ with d(η) above all its
noncap entries. Split off the common initial segment
strictly below d(η) and pair the caps separately. No row
tuple crosses this cut: a wave has both endpoints within
one interval between successive d's, and no wave ends
at a limit boundary.

On the two remaining half-open tails, index the intervals
by ξ in [η,ρ) and [η,ρ·2), respectively. Each index gives
the same expanded block (d(ξ),d(ξ+1)], with its entire
terminal row relation. If ξ is a limit or the initial
index, prepend one isolated point d(ξ). For successor
ξ that point already occurs at the end of the preceding
block and must not be duplicated. This is a first-order
tag on the index order: least point or nonzero left limit.
The two index order types are ρ and ρ·2, which are
elementarily equivalent in the pure order, hence also
with this definable tag. The ordered sums of the two
fixed block types are elementarily equivalent in the
expanded relational language: in a finite game, pair
touched indices by a strategy respecting the tag, then
use the actual block isomorphisms within each paired
index. Cross-block row atoms are false. Adding the common
prefix and the two paired cap points preserves this
argument. All row atoms at the target cap are masked, and
no row tuple at the source cap occurs in its own view.

This proves the claimed elementary map and therefore each
terminal fact at θ·2. It remains an existence argument on
paper, using finite-game composition, not a Lean assertion.

### Correction: endpoints are disjoint but intervals can nest

The long wave's two endpoints are unused by earlier waves, but
its **interval contains** the ordinary waves after θ. For example,
consider the two step-two atoms with endpoint pairs
`(θ, θ·2)` and `(θ+ρ, θ+ρ+ρ)`, choosing one passive point
for each. The pairs are strictly nested. No chart in the old
finite waves realizes them. Thus the signed finite age agrees
only through θ, not through θ·2. The resulting larger age and
its genuine least charts are described below.

## Iteration: exact second-scale waves through θ·ρ

Set D(ξ)=θ·(2·ξ). For each ξ<ρ, the block from D(ξ) through
D(ξ+1) has the translated two-scale classification:

* Ordinary waves have endpoints
  `D(ξ)+d(β)+ρ` and `D(ξ)+d(β+1)` for β<ρ·2.
* One long wave has endpoints `D(ξ)+θ` and `D(ξ+1)`.
* Either type allows exactly the increasing rows of length l+1
  and step l≥2, with arbitrary intervening points.
* There are no other facts through D(ρ)=θ·ρ=ω^(ω·3).

In particular the first nonterminal roof, if there is one, is
strictly above ω^(ω·3)+θ·2. The classification gives at most one
head at each roof up through D(ρ), so the cofinal-head condition
forces a future nonterminal head strictly above D(ρ). The two
strong gaps then force its roof above D(ρ)+θ+θ. Lean checks
this last implication from the unique-head cut hypothesis as
`nonterminal_beyond_unique_cut`; the numerical specialization is now checked in `nonterminal_above_two_scale`.

### Why the induction does not assume a global terminal cutoff

The earlier-interior-image lemma works for either mask: any
nonterminal candidate with head a and roof c has cofinally many
distinct heads x below a with facts [x,y,a]/2. Here a<c. Thus,
if all earlier roofs have at most one head, the first nonterminal
candidate is impossible, independently of any preassigned
ordinal bound. Lean checks this step as
`not_nonterminal_of_unique_earlier_heads`. Every roof in the
proposed two-scale layout has a unique head, so this principle
applies at each successor or limit stage of the present induction,
including D(ρ). This is essential: the original bound θ·2
alone does not justify ignoring nonterminal candidates later.

### How a macro boundary protects the next entire block

Mark a **macro roof** when the roof predicate holds and earlier
roofs are cofinal in it. This marks exactly the older long roofs:
ordinary roofs have a final nonempty gap below their cap free
of older roofs, while the ordinary roofs in each half of a
long block are cofinal in its long roof. Close the macro roof
predicate under left accumulation, including zero. In the
initial part of a capped view this closed order is precisely
the older D(ξ)'s, plus a limit D(ξ) when it is the endpoint of
cofinal earlier D's. The macro roof predicate at the cap is
masked, as its ordinary roof conjunct is masked.

Now use the same finite Cantor instructions, but take derivatives
relative to the closed **macro** order. At a candidate cap
D(ξ)<c≤D(ξ+1), the boundary D(ξ) is strictly below c and has
macro index ξ<ρ. It must therefore be fixed and strictly below
the source cap. The new row is terminal by the preceding
induction step, so its head lies strictly above D(ξ).
All lower-index arguments from the first block now apply
relativized to points at or above the fixed anchor D(ξ).
On that tail use the ordinary roofs strictly above the anchor,
and include the anchor as the zero boundary of the restarted
ordinary boundary order. This relativization uses the anchor
as a fixed first-order parameter and does not identify the
whole initial segment with the first block. It gives the
ordinary-wave necessities, excludes local limit roofs except
at the final right endpoint, and forces precisely the long
head D(ξ)+θ at that endpoint. The existence proofs reuse the
same splits into a **common** fixed prefix and the identical
pure or tagged-index tail types; no row from the common
prefix crosses the split. At a macro limit cap D(λ), for
nonzero limit λ≤ρ, a strictly earlier finitely named macro
boundary can be found above every proposed source cap.
Therefore no candidate exists there.

## The larger signed finite age: a two-level normal form

The positive endpoint pairs now form a laminar family of depth
at most two: ordinary pairs are disjoint, long pairs in
different blocks are disjoint, and the ordinary pairs in the
second half of one block sit strictly inside its long pair.
No two pairs share just one endpoint. Conversely, any such
finite arrangement of required positive pairs is realized
provided every positive row has the right increasing shape
and the signed constraints below pass. An outer pair with at
least one required pair strictly inside is *forced* to be long.
An isolated required pair need not be long, so minimize it as
an ordinary pair. This identifies the exact reason the older
age misses nested examples.

The greedy construction for partial signed inputs is:

1. Match the forced long pairs, in order, to the first finitely
   many macro blocks. Within each, place its required children
   in the first ordinary waves starting at that long head.
2. Place the other required pairs between the long pairs in
   the first ordinary waves after the preceding long roof,
   starting from zero before the first long pair. A finite run
   fits before the next long head.
3. At each still passive variable, use zero when first and
   otherwise take the successor of the preceding point.
   Reject if any prescribed sign disagrees with evaluation.

All endpoints are multiples of ρ and each belongs to exactly
one listed endpoint pair. A passive greedy coordinate cannot
be an endpoint (zero is not a row endpoint and a finite
positive offset has nonzero remainder). Thus any row made
true by the greedy chart uses one of the required exact
endpoint pairs and a correctly shaped increasing list.
Its truth was already forced in any realization of the
positive constraints. So rejection for a negative constraint
is sound; the algorithm does not require that all tuples
in a chart be named as input.

For pointwise leastness, the j-th forced long pair has
ordinal block index at least its finite index j. For an
ordinary run, each actual endpoint is a multiple of ρ
strictly after the previous greedy bound, also a multiple
of ρ; hence it lies at least one ρ block later. This
applies even if an alternative realizes an unforced pair
as a long one. The initial bound for a run inside a forced
long pair is its least head; between forced pairs it is
the preceding least roof. The passive-step bound is
successor monotonicity as in the original finite waves.
Thus all minimum coordinates are attained together.
The finite algorithm uses only decidable list checks and
finite coefficients in Cantor terms below ω^(ω·3).

Neither the two-scale age nor the first nonterminal lower
bound is a global categoricity or a consistency lower bound.
The shape of the first possible nonterminal row at higher
caps remains open.

## Checked interval geometry and a sufficient covering WQO

`ReflectionWaveGeometry` checks the endpoint arithmetic in
compressed coordinates before multiplying on the left by ρ.
Any two listed intervals coincide, are strictly separated, or
are strictly nested; strict containment requires an ordinary
wave inside the long wave of its own block. Three strict levels
are impossible. Lean checks an actual nested pair in the
formula, the physical cutoff identity, the next-multiple lower
bound, and the fact that a nonzero finite passive offset cannot
hit any multiple of ρ. The link from these endpoints to the
canonical full diagram is still the paper classification.

A finite induced diagram in this region has a two-level word
code. Its outer tokens are free points and maximal active
blocks. The payload of a block, between its two endpoints,
is the original first-wave word of free points and ordinary
active intervals. An interval counts as active in a finite
diagram only when its two endpoints and at least one interior
point are selected, so its complete ternary row relation is
visible. Selected points from an incomplete interval cause
no extra active token.

`ReflectionTwoScaleCoverings` checks a decidable sufficient
relation and proves it is a WQO. Match an order-preserving
subsequence of outer tokens, matching free points only to
free points. Match active blocks only to active blocks, and
within each block use the existing first-wave sublist cover.
To see this gives induced covers of the paper layout, map the
two outer endpoints and map the payload by the chosen inner
cover. A source active pair maps to one target active pair;
an unchosen target block cannot produce an extra row on the
selected points because its endpoints were not both chosen.
The same holds for unchosen inner intervals. Therefore the
true row atoms on the image are exactly those of the source,
including all lengths and steps. This proves WQO for the
induced-cover relation in this fragment, via the sufficient
checked subrelation and the paper representation.

The sufficient relation is not an exact semantic comparator.
Two free points, for example, embed into two of the three
points of a single active triple and create no row atom;
the block matcher forbids that mapping. No claim about
coverings beyond the two-scale region follows.

## Exact induced-cover algorithm

The sufficient block matcher above can be replaced by an exact
comparison without enumerating every order injection. Work with
two complete finite diagrams of the terminal fragment. An
active pair is an endpoint pair witnessing at least one
step-two triple in the selected finite diagram.

1. Choose an injective assignment of active source pairs to active
   target pairs such that the induced assignment of their
   endpoints preserves the entire endpoint order. These finitely
   many matched endpoints are now pinned.
2. For each **unmatched** target pair, choose one blocking
   condition: omit its head, omit its roof, or omit every point
   in its open interval. Combine these into one forbidden set of
   target points. Discard any choice forbidding a pinned endpoint.
3. In each gap between consecutive source pins (including the
   initial and final gaps), count the unpinned source points.
   Compare with the number of nonforbidden target points in its
   corresponding open target gap. If all counts fit, put the
   points in those gaps in increasing order, using the earliest
   available ones. If no choices pass, no induced cover exists.

Necessity: every induced cover gives the pair assignment.
An unmatched target pair cannot have both endpoints and
even one interior point selected, since that would make an
extra step-two triple on the image. Its avoidance therefore
gives exactly one or more of the listed blocking choices.
All actual source gap points are allowed by those choices.

Sufficiency: the gap assignments extend the endpoint pins
to an increasing injection. It preserves all source active
pairs and creates none from unmatched target pairs. For any
matched target pair, the image of a point is strictly between
its endpoints exactly when that point lies between the
corresponding source endpoints. The terminal formula therefore
preserves and reflects every row atom, not just the ternary
ones. This also handles the case of no pins, when there is
one global gap. For fixed choices the construction gives the
pointwise least injection in those gaps. It does not establish
a joint pointwise least injection across different choices.

This algorithm applies to the complete finite induced diagrams
of the two-scale region, no matter where a realizing chart
was found. It is separate from the sufficient matcher. `ReflectionExactTerminalCover`
implements this exact test for finite terminal layouts. It enumerates
endpoint assignments and blockers, then matches points by one greedy
ordered scan instead of independently counting each gap. Lean proves
that this scan succeeds exactly when an allowed order injection
exists, proves the blocker construction in both directions, and lifts
ternary exactness to preservation and reflection of every row arity
(`coverExact_all_rows`). The theorem concerns the finite terminal
language; the canonical interpretation still uses the paper
classification. Four executable controls include two free points
embedding in a triple without turning a row on, and a nested layout
failing to embed into an equally sized crossing layout.

## Checked finite games for the tagged sums

`ReflectionTaggedSumGame` checks the model-theoretic passage
from pure-order games on the moving tail indices to games
in the expanded ordered sum with the common prefix and cap
fixed. The first-or-left-limit tag costs two spare rounds
of the pure-order game. A move at a tagged index then uses
the responding index with the same fiber coordinate, so all
row atoms, including arbitrary arities, are preserved.
`fenced_sum_game_from_pure` gives the game in the expanded
structure; `game_pullback` permits different charts for
different parameter tuples, and `elementaryOfGames` closes
a proposed map once every finite tuple has those games.

Eight standard-axiom prints in Lean 4.32.0-rc1. This proves
the **composition step**, not the actual ordinal-world
existence theorem. It still needs the pure-order games for
the actual index tails and the chart isomorphisms for the
actual masked views. The induction on canonical roofs remains
graded paper.

`ReflectionPureGameTypes` also checks the game supply from
sentence equivalence in the pure order reduct. At each finite
depth and tuple length, a finite colour records the order and
equality atoms and then the set of possible one-point extension
colours. Lean checks that each colour is definable and that
same colours give a game. The complete adapter
`elementary_of_local_charts` now takes just a row/order
isomorphism to the fenced sum in each of the two views
for every named tuple, with sentence-equivalent pure orders
on the index tails. In particular it does not leave a separate
winning-strategy hypothesis on the caller. Four standard-axiom
checks. The actual ordinal chart construction and pure ordinal
sentence equivalence are still not formalized here.

## Concrete charts for the ordinary successor wave

`ReflectionPureTailChart` constructs the order/row chart on the
actual capped ordinal views when all visible tuples lie in a
common prefix. The map splits them into that full prefix, a
pure-order open tail, and the paired cap. It proves its support
criterion from bounds on earlier roofs plus exclusion of step
one at the cap. Ordinal subtraction supplies actual order
isomorphisms of the tails with initial segments of lengths
ρ and ρ·2, even after choosing a larger cut to include any
finite tuple. `ordinary_wave` now yields a native canonical
fact for every proposed terminal row in the ordinary wave,
from the earlier-roof bounds, exclusion of step one, and
the pure sentence equivalence ρ ≡ ρ·2. Eight axioms printed,
all standard. This does not supply that pure sentence
equivalence in Lean, nor the actual charts for the long-wave
tails with nonempty row data. The full ordinal classification
is still a paper proof.

## Pure well-order equivalence and the ordinary wave

`ReflectionOrdinalSplitGame.rho_equiv` checks ρ ≡ ρ·2 outright.
The depth-d invariant allows equal ordinals, or two nonzero
bulk multiples of ω^d with the same short remainder. When
a point lies in the common short suffix, the other order
uses the corresponding point and the right gaps are exactly
equal. In the long bulk, take the same short left remainder
well inside the other bulk. The ordinal subtraction lemma
checks that both right gaps again share a remainder; it
uses absorption of a short initial piece by the remaining
positive bulk. The checked two-sided split feeds the two
smaller games around the fixed selected point. No use of a
bare assertion that the expanded ordinal orders are
elementarily equivalent.

`ordinary_wave_checked` therefore gives a native canonical
ordinary fact from the older-roof bound and absence of a
step-one fact at the cap, without a remaining pure-order game
hypothesis. Five printed declarations checked with standard
axioms only. The transfinite induction of the classification,
and in particular the concrete charts for long-wave tails
with nonempty rows, are separate.

## First complete canonical induction (Lean)

`ReflectionCanonicalWaveInduction.exact_first_waves` now checks the
actual full-diagram classification through ρ·ω. Every ordinary
finite band is exact, with no nonterminal rows; the proof uses
unique earlier heads, greatest-boundary protection, and checked
ordinary-wave existence. The limit cap ρ·ω has no row: any
proposed smaller source misses a finitely reachable boundary.
Two printed declarations use standard axioms only. This closes
the first finite-index classification, not the later
transfinite or two-scale inductions.

## Checked transfinite induction and unconditional exclusion

`ReflectionTransfiniteNames` verifies that the kth finite
boundary derivative corresponds to divisibility of the index
by ω^k. Its finite navigation proof visits every index below
ω^ω, by division into the highest power, a finite quotient,
and a smaller remainder. `ReflectionTransfiniteWaveInduction`
checks the actual closed-boundary enumeration, exact ordinary
waves throughout [0, θ], and exclusion at every limit
boundary in that interval. In particular the first part of
this note supersedes the earlier paper-only status: it is
kernel-checked, with no premise about an external model.

There is an unconditional checked consequence even beyond
that classified region: a nonterminal first head cannot lie
at or below θ, since it would need cofinally many singleton
heads at an earlier roof which has at most one. The two
strong gaps give `nonterminal_after_three_blocks`:
every nonterminal roof is strictly above θ+θ+θ, including
step-one roofs. The stronger two-scale bound in the paper
section is not yet checked.

Five new printed declarations across the two modules use
only the standard Lean axioms.

## Checked infrastructure for the remaining long-wave step

* `ReflectionRightClosedCells` gives a bijection preserving and reflecting
  strict order between right-closed tagged cells and the actual ordinal
  segment below w·α, for w>0 and limit α. A successor boundary belongs
  to the preceding cell; an initial or limit index includes its own left
  point. A point between two points in the same cell stays in that cell.
  This is the order side of the chart, not a proof that the native row
  predicates are transported.
* `ReflectionIteratedRoofScales` defines the n-th roof derivative by
  intersecting the preceding class with the points below which that class
  is strictly cofinal. The derivative is absolute strictly below either
  masked cap, and its cofinality at the cap transfers by every elementary
  cap map. Consequently a target with cofinality at every finite derivative
  cannot be a roof if each shorter positive source cap misses some
  derivative. This implication is kernel-checked; its premises on any new
  ordinal limit above θ are not claimed here.

### Native row transport on the moving tail

`ReflectionTranslatedCells` checks the shift to an arbitrary ordinal
base and provides a chart criterion. `ReflectionOrdinaryWaveTail`
checks the actual row chart on [D(η), D(η+α)) for limit α whenever the
ordinary classification is true strictly inside that interval. The
unique coordinates of the head and the roof force all intervening
entries into the same cell; conversely every allowed passive tuple in
a cell gives the native Fact. Thus absence as well as presence is
preserved. `ordinaryTailIso_below_cutoff` gives the chart without a new
assumption as long as the interval lies below θ. The common
prefix and paired cap are attached in the checked completion below.

## Checked completion through the first long roof

`ReflectionTransfiniteNames.relative_index_run` lets finite
next-marker instructions start from a fixed aligned boundary rather
than zero. `ReflectionFirstLongExact` uses this at θ: smaller source
caps are excluded by names from zero, larger ones at a middle limit
by names relative to θ, and the source θ itself is excluded at every
intermediate limit because some finite boundary-level test fails.
This checks the exact ordinary strip strictly below θ·2.

`ReflectionOrdinaryWaveFence.localChart` attaches the common prefix
and masked cap to the actual moving tail. `ReflectionFirstLongWave`
then builds the elementary cap map from θ to θ·2 using the checked
pure-order equivalence ρ ≡ ρ·2 on the cell indices. In the full native
diagram, all and only the new rows ending at θ·2 are terminal rows
with head θ and legal passive entries. `canonical_first_nesting`
exhibits a genuine ordinary row strictly inside that long interval.
`nonterminal_after_four_blocks` gives the strict lower bound θ·4 for
every nonterminal roof, including step one. Neither the full upper
two-scale extension nor the general I-1 programme is settled by this
first long interval.

## Executable induced covering through the first long roof

`ReflectionFirstLongCover` checks the compiler from exact endpoint tests
to a finite layout, preserving all native positive and negative rows.
`ReflectionFirstLongCodes` computes those tests without being handed a row
table. A normalized code represents ρ·(ω·b+n)+r, where b and r are
normal ordinal notations, n is a natural number and r<ρ. Below the first
long roof the ordinary relation checks same b, odd source n, next
destination n, and zero residuals; at the first long roof it checks the
specific θ→θ·2 pair. The admission test checks order and the upper cap.
On admitted charts, `checkedCover_correct` proves correctness for the
entire signed language. The checked fixtures include an accepted nested
self-cover and a rejected flat-to-nested comparison of the same size.
This is a comparator of two represented charts, not a least-chart
constructor through θ·2 or a WQO proof for the larger native class.

## Restart above the first long wave

`ReflectionPostLongBand` checks all finite successor bands above θ·2,
with exact ordinary rows at their successor endpoints and no rows in
their gaps. It also proves an elementary barrier that applies even to
nonterminal maps: a cap strictly above θ·2 sees an actual roof with
earlier roofs cofinal below it. No cap at or below θ·2 sees such a point,
because θ·2 itself is masked in its own view. Therefore any canonical
elementary cap map into the region above θ·2 must have source strictly
above θ·2. The transfinite continuation is checked below.

## Exact next strip, through θ·3

`ReflectionAfterFirstLong` checks the full boundary grid through the
next macro boundary without treating the long roof at θ·2 as an ordinary
successor roof. Every cap map to a later cap has source above θ·2 by the
visible accumulated roof test. For a terminal cap map this fixes θ·2;
finite relative marker runs from index ρ·2 then find a fixed boundary
above any shorter proposed source at every limit in this next strip.
The result classifies all ordinary bands through θ·3, leaves θ·2 as the
only long roof in scope, and excludes every row at θ·3 itself. Unique
heads through θ·3 force all nonterminal roofs strictly above θ·5.
The computed signed cover comparator still stops at θ·2.

## Second long wave, at θ·4

`ReflectionRelocatedLong` allows arbitrary older rows in the frozen
prefix. It needs ordinary classification only in the current moving
strip. `ReflectionSecondLong` checks the strip strictly below θ·4,
and exactly the second long wave from θ·3 to θ·4 at the new cap.
In particular the earlier long wave does not have to be erased or
reinterpreted. The cap map is elementary for the full native row
language. `ReflectionIndexedRoofGrid` and the macro variant of the
finite-name theorem prepare the uniform two-scale induction; the
classification above θ·4 is not claimed by this checkpoint.

## Kernel-checked uniform two-scale induction

`ReflectionTwoScaleCore` proves that the macro predicate marks exactly
the long roofs in the older diagram, and identifies both the ordinary
and macro boundary grids. `ReflectionTwoScaleExact` protects each
macro anchor by finite macro names, then uses aligned relative ordinary
names and finite boundary derivatives at individual limits. The
relocated long-wave map provides actual existence with all earlier
blocks still in its prefix. At the final macro limit a finitely named
boundary overtakes any proposed shorter source. Earlier unique heads
eliminate nonterminal candidates throughout the induction; there is no
fixed prior terminal cutoff premise. The resulting theorem concerns the
actual full native diagram, including missing rows. It is not a proof
of the all-scale classification, the general core, or general I-1.

## Checked ingredients of the two-scale least signed solver

`ReflectionTwoScaleLeast.least_nested` checks the pointwise least
five-pin nested chart, comparing against every realization in the full
two-scale cutoff. The outer interval must be long and its inner
interval ordinary. `ReflectionLeastSelectors` proves the next odd
multiple selector minimizes both coordinates at either scale, even
when a short required pair could be realized as a long one.
`ReflectionLeastFiniteCoords` reduces those selectors to effective
natural-number operations on finite macro, micro and offset
coefficients. `ReflectionLeastSignedSupport` shows why the negative
test is sound: if all other pins are zero or not multiples of ρ, every
true row comes from a required pair, hence holds in every positive
realization. The minimum theorem for the full scan and the parser from arbitrary
signed input remain to be checked.

## Executable ordered forest allocator

`ReflectionTwoScaleAllocator.pack` performs the ordered scan after
a specified preceding pin. Its inputs distinguish free pins,
ordinary pairs with passive interiors, and long pairs with flat
forests inside. There is no semantic search or external row table.
`pack_valid` checks order and every marked endpoint pair.
`pack_signed` checks the exact entire native signed language of the
output: only the marked pairs can supply row endpoints, because all
other pins have finite positive offsets. The input is still an
already structured forest, and the verified algorithm does not yet
state global pointwise leastness or find the structure from arbitrary
signed rows.

### Pointwise minimum for the structured scan

`ReflectionTwoScaleMinimum.pack_le` checks the entire-list lower bound,
not just the two endpoints of an isolated pair. The alternative chart
may use arbitrary ordinal coordinates. The least selectors bound
both endpoints, strict order bounds each successive passive pin,
and a required inner pair forces an alternative outer wave to be
long. List induction composes these comparisons in the original pin
order. This is the structured theorem after a specified preceding
pin, with long blocks chosen only when genuinely forced. The
zero-start wrapper and parser from arbitrary signed rows are separate.

## Checked signed-input parser interface

`ReflectionTwoScaleInitial` permits the first free pin to be placed
at zero. `ReflectionTwoScaleTransfer` turns the matching endpoint
footprint of any other ordered realization into an alternative
placement, so the structured minimum theorem applies. The executable
interval parser in `ReflectionSignedForestSolver` takes signed rows
on finitely enumerated pins, computes a forest, and independently
checks that its endpoint pairs equal those required and every
requested sign holds. If it returns a chart, that chart satisfies
all signs and is pointwise least among actual two-scale realizations.
The rejection theorem is checked in the subsequent section. The checked nested
fixture places a genuine fifth pin at the long roof.

`ReflectionTwoScaleNativeAge` also checks that actual native
endpoint pairs have the laminar geometry, with at most two levels of
strict nesting. The native WQO is checked in the subsequent section.

## Complete signed least-chart solver

`ReflectionForestFootprint` ties every allocated edge to exact pin
indices. `ReflectionForestParseProof.blocks_exact` proves the
deterministic interval parser preserves every well-shaped, laminar
depth-two endpoint graph, with no dropped or extra required pair.
`ReflectionSignedForestComplete` derives those preconditions from
any actual positive realization, checks negative-sign completeness,
and proves `solve_none_iff`: rejection is equivalent to absence of a
realization in the full native two-scale region. Together with the
prior successful-output theorem, the executable solver either
returns a valid pointwise least chart or certifies no chart exists
in scope. Crossing positives and contradictory signs are checked
negative controls. This does not assert a least chart or
impossibility beyond the classified cut.

## Actual induced-cover WQO and executable comparison

`ReflectionForestEmbedding` preserves and reflects interval endpoints
under concatenation, omission of whole blocks, and enclosing brackets.
`ReflectionForestWQO` lifts the existing two-level Higman relation
through these exact footprint embeddings. Every finite native chart
can be normalized using its signed increasing triples; those triples
determine every row in the checked fragment. Transporting the
embeddings back along this signed equivalence proves
`ReflectionNativeTwoScaleWQO.native_wqo` for the actual finite native
diagrams through ω^(ω·3), not just symbolic forests.

`ReflectionTwoScaleCompare.compare_signed` computes exact induced
covering between the least charts returned by the signed solver. If
the input consists of complete triple tables, this decides the
corresponding original diagrams' exact covering. Partial inputs are
compared by their specified least charts, not by an existential
choice among other realizations. No covering WQO beyond the
two-scale cutoff is claimed.

## Uniform arithmetic and first-order tests for further scales

For widths ρ^(h+1), Lean checks strict separation within a scale,
and strict separation or nesting across distinct scales. The
placement at an allowed smaller scale is pointwise no later than
any placement at a larger scale. In the geometric model the roof
derivative removes exactly the lowest allowed scale, and the closed
derivative grid is the expected even-multiple grid. Finite names in
that grid detect ordinal divisibility. The actual first-order
next-marker transport is checked for arbitrary finite roof and
marker levels, including visibility at a genuinely accumulating
masked cap. In the full checked two-scale diagram this identifies
the second-scale roofs and excludes visible third-scale roofs.
No higher-scale native row existence is concluded from the abstract
arithmetic; the full row chart has now been checked below.

### Uniform scaled long-wave construction

`ReflectionScaledCellChart` proves that all entries of a native
row lie in its single right-closed lower-scale cell when the earlier
strip has the asserted exact layout. `ReflectionScaledFence` attaches
an arbitrary older prefix and a masked cap; no legal row crosses a
limit-index cut in that chart. `ReflectionRelocatedScaled` assembles
these local charts into a native elementary cap map at the next
long-wave location and realizes every legal terminal tuple. The
hypothesis is the exact earlier strip (and absence of unmasked
step-one rows at the caps), rather than an assumed map or a model of
the row predicate. The first third-scale wave has subsequently been checked, as described below.

## First native third-scale wave

`ReflectionFirstThirdScale` extends the exact two-scale formula as
far as, but not including, ω^(ω·3)·2. Relative macro names aligned
at ω^(ω·3) exclude shorter or longer moving sources at intervening
macro limits, and a finite macro-level test excludes that remaining
source except at the final roof. At the roof the scaled local row
charts supply a native elementary map from ω^(ω·3). All and only the
legal terminal tuples with that head occur there. The result adds
one complete third-scale interval. The finite two-scale solver and
WQO remain bounded by their original cutoff.

## Uniform native classification up to ω^(ω²)

`ReflectionUniformScaleExact.exact_finite_scales` checks the native
layout uniformly through ρ^(n+2), for every natural n. The proof
uses strong induction on the target cap and inward induction on the
scale of the containing cell. At each scale, actual earlier roofs
give the correct closed-grid markers. Relative fixed names exclude
smaller limit candidates; the full scaled local charts give the
unconditional affirmative long rows at the proper cell ends.
Unique earlier heads exclude nonterminal candidates during the
induction rather than assuming a terminal cutoff.

`ReflectionAllFiniteScales.exact_below_limit` gives the full literal
row classification at every c<C, where C=ρ^ω=ω^(ω²): the head and roof
are successor pairs on one finite scale grid, with exactly the legal
terminal tuples in between. At C each finite roof derivative is
cofinal. Every shorter source misses some such level, so there is
no native row at C. Unique heads through C force every nonterminal
roof strictly above C+θ+θ. The first infinite-scale wave remains
open. The fully checked signed solver and WQO in this note still
concern the two-scale initial fragment.

### Cofinal self-translation at the first limit

Let `C = ρ^ω = ω^(ω²)` and `d_h = B_h · ω`, for finite `h`.
The cuts `d_h` are cofinal in `C`. In Lean,
`ReflectionLimitTailShift.tailIso h` proves that `x ↦ d_h + x` is an
order and signed-row isomorphism from `[0,C)` onto `[d_h,C)`.
For scales at most `h`, `d_h` is on a limit-index grid, so translation
preserves and reflects the literal endpoint pairs. Any higher-scale
endpoint absorbs `d_h` on the left. No native row crosses the cut
(`no_cross_cut` and the native classification). The prefix below each
such cut can therefore be separated without dropping a signed fact.

This is an exact decomposition and isomorphism **inside** the open
cutoff. It neither identifies the native diagram on `[C,C·2)` nor
gives an elementary cap map from `C` to `C·2`. In particular, the
cofinal-tail isomorphisms alone do not prove that duplicating the whole
cutoff preserves finite-depth first-order types.

### First native rows beyond C

`ReflectionLimitFirstBand.exact_first_band` classifies the actual
diagram for `C < c ≤ C + ρ + ρ`. The only rows have roof
`C + ρ + ρ`, head `C + ρ`, are strictly increasing, and have
length `l+1` with `l ≥ 2`. This is a genuine ordinary restart
from a closed but unoccupied boundary; it is not an infinite-scale
wave. The proof uses exact nonterminal exclusion and the roof-free
open band by strong induction on the actual cap.

Separately, `ReflectionLimitSource.source_at_least_limit` excludes
every elementary cap map into `c ≥ C` from a source below `C`, for
either mask and without hypotheses on the diagram above `C`. A
finite roof-scale existence sentence suffices against any concrete
shorter source. If a scale is not cofinal at the target, the source
must be strictly above `C`. If some scale has no visible marker
in `[C,c)`, `fixes_limit_of_gap` fixes `C` for every such map,
because its image cannot move left and cofinality rules out moving
right into the gap.

### The full strip before the first double limit

`ReflectionPostLimitUniform.exact_below_double` extends the complete
native classification to **every cap c < C+C**. There are no extra
rows: the literal pairs are exactly the finite-scale intervals with
heads `B_h(2i+1)` and roofs `B_h(2i+2)`, with arbitrary increasing
interior pins and the exact terminal length condition. This is not
merely classification of a proposed model.

The proof uses the full unbounded suffix of older finite heights to
define and enumerate each closed boundary grid. Above C, a chosen
local cutoff `C+B_(n+1)` bounds only the **new** roofs; a derivative
with no new marker pins C as an elementary anchor. Since
`grid_h(C+r)=C+grid_h(r)` at every finite height, relative names start
at C and the checked inner-cell arguments apply without a bound on
older heights. Limit-index stops inside this strip give empty caps
by cofinal relative names. This argument intentionally excludes
`C+C`, where all finite scales can again be cofinal.

### Exact double-limit obstruction and the existential test

`ReflectionFirstDoubleLimit.exact_at_target` classifies the remaining
question at `C+C`: any row there must be terminal, have head exactly
C, and be witnessed by the unique possible function, which fixes
every point below C and sends C to C+C. Conversely if that function
is elementary, it realizes every legal such row. The three-pin
`[C,C+1,C+C]/2` alone is equivalent to this map. A shorter source
misses a finite scale; any source strictly between C and C+C misses
cofinality of a sufficiently high scale. The target has them all
cofinal, and earlier one-head geometry excludes step one and every
nonterminal row.

`ReflectionDoubleLimitFold.existential_atomic` discharges the whole
existential fragment of this candidate map over arbitrary source
parameters. Take an aligned cut beyond the old pins, translate the
second-copy witnesses from the C-cut down to that cut, and move the
target cap back to C. No row crosses either cut, and translation
preserves and reflects all finite-scale endpoint pairs. The checked
certificate handles arbitrary finite tuples, repeated coordinates,
and the complete signed row signature. `atomic_push` proves atomic
preservation in the forward direction, and `game_one` gives the
one-round game on every named source tuple. A failure of elementarity
cannot be detected by a single existential or universal block with
quantifier-free matrix. These folds depend on the witnesses and
do not yet provide a coherent strategy through alternating
quantifiers.

### The first infinite-scale row, Lean checked

The [powered-cut argument](I1-FIRST-INFINITE-WAVE-PROOF.md) completes
the classification **at** C+C. The unique possible cap push is
elementary: it fixes every ordinal below C and sends C to C+C.
Thus `[C,C+1,C+C]/2` is native. Every native row at C+C is a
strictly increasing tuple with head C, step l≥2, and exactly l+1
entries; every such tuple is realized.

The kernel proof transports a depth-dependent finite game through
cofinally many powered cuts, then restores the common named prefix
and the masked last point. See `PumpConcatenation.pump_to_chart`,
`PumpDouble.double_game`, `PointedPump.retained_game`, and
`AdjoinNativeCap.exact_first_double_limit`. This is a terminal
wave, not an ordinal-moving interior overlap of the kind needed
for G35. Nothing here extends the signed solver or WQO past its
separately checked two-scale scope.
