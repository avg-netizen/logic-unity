# The first canonical row waves

**Status.** Lean checks the exact first-cap criterion and the relative
two-gap bound in `ReflectionDiagramFirstCore.lean`. The induction over
successive ordinal roofs below is a paper proof, not a Lean assertion.
It concerns the actual masked **full** diagram, not a separately
chosen subrelation of an ordinal order. It gives an explicit initial
fragment of Carlson's realized-pattern problem, not a suitable
overlap, an all-row two-leaf witness, or a solution of the programme.

Let ρ = ω^ω, d₀ = 0, and for positive finite n put
sₙ = ρ·(2n−1), dₙ = ρ·(2n). Through ρ·ω, the exact nonempty rows
are the strictly increasing lists

    [sₙ, x₁, …, x_(l−1), dₙ],   step l ≥ 2.

The middle entries are arbitrary in (sₙ,dₙ). There are no facts with
roof ρ·ω and no step-one facts anywhere in this segment. The formula
gives a decision procedure on finite tuples of ordinal terms in the
segment (using their finite Cantor normal forms). It is not yet a
decision procedure for realizability of an arbitrary finite
configuration somewhere in the full diagram.

## Necessity

Induct on n, assuming the assertion through d_(n−1). For a candidate
fact with d_(n−1) < c ≤ dₙ, let e<c be its prescribed source cap and a
its head. The witness fixes everything below a and sends a to the
entry at index l, strictly above a. Consider the definable unary
predicate “there is a three-entry, step-two row with this point as
roof.” Both masks retain the facts strictly below their caps and
hide step-two facts at their own cap. The target visibly has the
first n−1 such roofs d₁,…,d_(n−1). If n>1 and e≤d_(n−1), the source
has fewer than n−1, contradicted by the first-order finite counting
sentence. If n=1, e=0 cannot support the move: the least point is
fixed. In every actual candidate the first n−1 visible roofs are
therefore the same in both views; each is fixed by its finite
position in that unary predicate. This does not assume anything
about new facts between these roofs and c.

Let f be the witness. The point d₀=0 is fixed by order alone.
If a is an earlier dⱼ, it cannot move. If it lies strictly between
d_(j−1) and dⱼ for j<n, order preservation and the fixed dⱼ put
f(a)<dⱼ, but the source and image left gaps give
d_(j−1)+ρ+ρ≤f(a). This is a contradiction. So a>d_(n−1),
and the same two gap lemmas give sₙ≤a and dₙ≤f(a)≤c. Hence c=dₙ
and f(a)=dₙ. If a>sₙ the source gap forces sₙ+ρ=dₙ≤a, impossible.
Thus a=sₙ. Since the first image is the last entry, the list has
length l+1 and its prescribed source cap is its head. The minimum
allowed list length is three, so l≥2. This simultaneous necessity
argument excludes a step-one fact at dₙ before the sufficiency
argument uses that exclusion.

## Sufficiency

The map [0,sₙ]→[0,dₙ] fixing ordinals strictly below sₙ and taking
the cap to dₙ is elementary for the high views. Both views display
exactly the earlier relational structure, carried by [0,d_(n−1)]
(and no facts at all for n=1). No relation tuple touches their
final open intervals or caps: the new rows at dₙ are hidden and
there is no step-one fact there. Given a finite tuple of named
parameters, include d_(n−1) and the cap among the cuts. All parts
agree, except the final pure-order part, of order types ρ and ρ·2.
These are elementarily equivalent by congruence modulo ω^k at every
finite k; see [Jeřábek, p. 539](https://doi.org/10.1017/bsl.2024.53)
and the argument in [the first-fact note](I1-G32-ELEMENTARY-DIAGRAM-FULL-SYS.md).
Finite sum composition applies to the relational language too:
use identity on the common earlier part and the pure-order game
on the last interval. Every row atom involving a point outside
the common part is false in both structures. The caps are
paired. This is the required elementary map with the only pin,
from the first entry to the last. All other entries are passive.

Finally, at cap ρ·ω the target has arbitrarily many visible
three-entry step-two roofs, but every e<ρ·ω has only finitely many.
The same finite counting sentences exclude each proposed map.
This is a local ordinal obstruction, not a consistency lower bound.

## A stronger checked exclusion for nonterminal rows

A row with length greater than `step+1` has its critical source a
strictly below the source cap and its first image b strictly below
the target cap. In particular **every step-one row** has this
property. Interior clipping works in both modes; a low view can be
clipped to the high view at the first pin because the pin is
strictly interior. The resulting singleton-source step-two row is
visible in the original target, and its finite pullback produces
singleton-source roofs at a with heads cofinal below a. Iterating
the finite order derivatives of the definable singleton-roof
predicate forces full left gaps of θ = ω^(ω+ω) at both a and b.
Thus θ≤a, a+θ≤b, and b<c, giving **θ+θ<c**. This larger bound
does not classify the intervening terminal-only waves.
`nonterminal_first_slots`, `nonterminal_roof_bound`, and
`step_one_roof_bound` check the statements in Lean.
