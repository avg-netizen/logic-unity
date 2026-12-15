# The next limit repeats the head, and the repetition is visible

Status: **Lean checked**, including the whole elementary cap map
C→3C and the obstruction to any map from a source at or below 3C
into a cap strictly above 3C. See `AdjoinTripleCap.first_repeated_head`,
`exact_first_triple_limit`, and `no_old_source_past_repetition`. This is a shared-head phenomenon, not a
G35 overlapping move.

Let C=ω^(ω²), B_h=ρ^(h+1), ρ=ω^ω, and let A be the actual signed
open structure on [0,C). Write A° for the structure after removing
its least point. Every finite-scale pair below the first wave
has distinct, nonshared endpoints: equal-scale intervals are
separated, and different scales are either strictly nested or
disjoint.

## The actual diagram below 3C

The only exceptional endpoint pair strictly below 3C is (C,2C).
Every other pair is the finite geometry (B_h(2i+1),B_h(2i+2)).
Beyond 2C, the exceptional roof lies on every finite boundary
grid and belongs to every finite roof derivative; it creates
no new geometric boundary between those grids. A finite
derivative detects the absence of new high-scale roofs above
2C in each bounded local strip. This forces any terminal
source in such a strip strictly above C. A terminal source e>C
fixes the named point C. The target sees the positive row from C
with roof 2C, so a source e≤2C, where that row is masked or absent,
cannot reach any cap beyond 2C. With 2C thus fixed, the finite-cell
descent and relative names restart from 2C. Earlier roofs have
one head each, including the exceptional roof, so no
nonterminal row intervenes.

At 3C, all finite derivatives are cofinal once again. The very
same tests exclude sources strictly between 2C and 3C, while
the named-head witness excludes sources in (C,2C]. The old
first-cutoff exclusion rules out e<C. Thus C is again the
only possible terminal source; there are no nonterminal rows
at 3C.

## Matching a completed bracket at finite depth

A bracket around X has a new marked left endpoint, then X,
then a new marked right endpoint. Besides the rows of X, it
has exactly all increasing tuples through both endpoints with
step l≥2 and with l+1 entries. This operation respects games
of any fixed depth between interiors: respond at the same
endpoint if named, otherwise play the given interior game.
An across-endpoints row depends only on the endpoint markers,
order, and exact length.

At each finite h, A splits *exactly* into:
  [0,B_h) + Bracket((0,B_h)) + A°.
Here the bracket is the actual interval [B_h,2B_h]. No other
finite-scale pair crosses its cuts. For k<h, B_h and 2B_h
are aligned limit-grid boundaries. At scale h the only
crossing pair is the bracket itself. Every higher scale
starts beyond 2B_h. The interior is isomorphic to (0,B_h)
by translation by B_h, and (2B_h,C) is isomorphic to A°
under translation by 2B_h: the offset is on every k≤h
grid, and higher endpoints absorb it on the left.

For each prescribed depth d, there exists a sufficiently high
h with [0,B_h) equivalent to A through depth d+2. Use the
verified powered-cut pump at depth d+2 to compare A with
P_k=[0,B_k·ω^m). The same tagged h-cell argument compares
P_k with [0,B_(k+1)): the two pure index orders are ω^m and
ρ, both nonzero multiples of the required power with remainder
zero. The first-or-left-limit tag costs the same two rounds.
Set h=k+1. The punctured open intervals (0,B_h) and A°
then have the same depth-d game: name the least point first
and reserve one extra round to ensure the reply is least
(a reply above a smaller point would lose immediately).
Restrict subsequent moves to strictly larger points.

The actual open diagram below 3C is
  A + Bracket(A°) + A°,
with its sole exceptional bracket [C,2C]. Comparing the three
components with the displayed finite-h decomposition of A gives
a depth-d game between A and [0,3C) for every d. This uses the
bracket as a marked operation, not as a disjoint row sum.

## From the open game to the actual cap

Given arbitrary old pins below C, choose an aligned cofinal cut
D beyond them from the powered-cut family. The source tail is
A, and the target tail is [0,3C), both by translation by D.
The extra pair (C,2C) is preserved and reflected by this
translation because D+C=C and D+2C=2C and left addition is
strictly increasing in its right input. Nothing crosses D.
Keep the earlier pinned prefix and the singleton cap fixed
as separate game pieces; the target cap has no visible row
incidence. This yields the elementary map fixing below C and
sending C to 3C. Consequently [C,C+1,3C]/2 is actual, and all
rows at 3C have this same head with the usual terminal shape.

## The cutoff this creates

The two rows [C,C+1,2C]/2 and [C,C+1,3C]/2 yield a single
existential sentence for a common head and middle point with
two different roofs. It is true in every masked cap strictly
above 3C, and false at every cap at or below 3C (where the
second exceptional roof is masked at equality). This is the
first such native shared head. Hence no elementary cap map
from e≤3C can reach any cap strictly above 3C, with either
mask. In particular the source C cannot continue to 4C by
repeating this exact same pumping. New source geometry is now
forced. The shared-head pattern is not a moving-tail overlap
and does not resolve G35 or the general programme.
