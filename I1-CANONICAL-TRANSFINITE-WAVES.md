# Exact terminal waves through twice ω^(ω+ω)

**Status.** The classification and finite-age consequences below are
a paper proof. The first part classifies through θ; the last section
extends it to 2θ in the ordinal sense θ+θ. Lean checks the local semantics of the roof and
boundary tests, finite instruction transport, protection of the
earlier intervals, the greatest-boundary test, and the forced shape
and endpoints in the next interval (`ReflectionWaveBoundary.lean`). The ordinal indexing and
elementary-sum existence argument have not been kernel-checked.

This extends the [finite first waves](tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md)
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

### Consequence for the finite core

The one new long wave is disjoint from all earlier wave
intervals: its head is θ, a limit boundary never used as
an endpoint of an earlier row, and its roof is θ·2. Thus
the same signed finite normal form applies even through
θ·2. The transfinite geometry includes one new kind of
jump, but finite signed realizability and the pointwise
least chart still compress to the finite early waves.
No suitable nonterminal overlap or step-one row is supplied.
