# First realized waves over an ordinal-addition base

This compares two actual base languages, rather than adding
another condition to raw completion. The arithmetic variant
keeps the same capped-row recursion and the same masks on row
predicates, but uses the **unmasked** ternary graph
`Add(x,y,z) ↔ x+y=z` in both views. Use a relation rather than
a total function: the sum can lie beyond a cap. In Lean the
unused step-zero ternary symbol carries this graph. All ordinary
candidate rows still have positive step.

**Result on paper.** Put ρ=ω^ω, and for positive finite n set

    Aₙ = ω^(ρ·(2n−1)),     Bₙ = ω^(ρ·(2n)).

Through ω^(ρ·ω), the arithmetic variant has exactly the
strictly increasing rows [Aₙ, x₁, …, x_(l−1), Bₙ] at step
l≥2. There is no step-one row there, and the limit cap itself
is empty. Intermediate entries are entirely passive. The exact
first target rises from ρ·2 in the pure-order diagram to
ω^(ρ·2) in the arithmetic variant. This is **not** a
categoricity counterexample: equality of the ordinal heights of
realizations is not Carlson's categorical invariant.

**Lean scope.** `ReflectionArithmeticBase.lean` defines the
arithmetic expansion of either capped structure, proves
preservation of principal points with arbitrary other row
predicates, proves both pins of a first move are principal, and
excludes the first pure-order jump over the arithmetic base.
The recursively enriched system, the weak monadic transfer,
and the exact arithmetic wave calculation below are paper
arguments. In particular no claim of a Lean arithmetic
all-row certificate or canonical suitable overlap is made.

## Arithmetic necessity: move the exponents

The nonzero additively principal ordinals are exactly the
powers ω^α. The predicate is first-order, since a nonprincipal
point can be written as a sum of two strictly smaller ordinals.
With a designated first move a ↦ b, nothing below a is moved.
If a were decomposable its summands, and hence the sum, would
be fixed. Thus a=ω^α and b=ω^β are principal, and α<β.
The point zero is definable and cannot move.

The interpretation of the positive principal points, with the
order, carries [0,α) to [0,β) as far as all pure-order formulas
relativized below the indicated point are concerned. Thus
α and β are elementarily equivalent as pure orders. The
Mostowski–Tarski classification distinguishes all ordinals
below ρ, and above that only the remainder modulo ρ matters
([Doner–Mostowski–Tarski](https://www.sciencedirect.com/science/article/pii/S0049237X08719888);
see also [Monk, Chapter 26](https://euclid.colorado.edu/~monkd/monk29.pdf)).
In particular α≥ρ, β≥2ρ. For any q<α, the parameter ω^q is
fixed. Restrict the same formulas to the open intervals
of positive principal points `(ω^q,a)` and `(ω^q,b)`. Their
exponent order types are ξ<ζ with q+1+ξ=α and q+1+ζ=β.
The same argument gives ξ≥ρ, ζ≥2ρ, so

    q+ρ ≤ α,      q+2ρ ≤ β.

This works regardless of other row predicates, without any
assumption of existence of arithmetic witnesses.

## Arithmetic sufficiency: finite support, with parameters

For a well-order I, interpret ordinals below ω^ord(I) as
finitely supported coefficient functions I→ℕ, i.e. Cantor
normal forms. Comparison takes the largest coordinate at
which coefficients differ. Addition x+y has the following
local description: if y=0 it is x. Otherwise at t=max supp(y)
its coefficient is x(t)+y(t); above t take x, below t
take y. Equality is coefficientwise.

Here is the transfer fact needed with **named ordinal
parameters**, not just for unpointed theories. Every arithmetic
first-order formula on a finite tuple of coefficient functions
is expressible by a weak monadic formula over I using finitely
many labels. Each label is given by a predicate of the tuple
of natural coefficients at one index. Record the finite
exception set where the predicate differs from its value at
the all-zero tuple. Atomic formulas follow from the local
descriptions of order and addition. Boolean combinations just
collect the labels. For an existentially quantified additional
coefficient function, list the finitely many truth profiles of
the subformula's local predicates. Use finitely many disjoint
finite sets to mark the indices where the new coefficient is
positive, one set per possible profile. In each such set
require that some positive natural coefficient yields that
profile at the current free coefficients; this is again a
local predicate on the remaining coefficients. Outside the
union require the profile at coefficient zero. Substitute
these expressions into the subformula's monadic translation.
Conversely choose the least admissible positive coefficient
at each marked index. This reconstructs a genuinely finite
support witness. The external monadic quantifiers therefore
range only over finite sets.

For the exponent cuts αₙ=ρ·(2n−1), βₙ=ρ·(2n), fix any
finite tuple of ordinal parameters below Aₙ. The union of their
exponent supports is finite and lies below αₙ. Take the cut
just after the maximum of its support and ρ·(2n−2), interpreting
the maximum as ρ·(2n−2) if the support is empty. The pointed
common earlier part is identical; on the final interval all
nonzero coefficient labels are empty. Its order types are
ρ and ρ·2, since the cut lies within the last ρ-block below
αₙ and deleting a bounded initial part of that block leaves
order type ρ. These two final types are weak-monadically
equivalent by the well-order congruence result summarized
in [Wachs, p. 155](https://doi.org/10.1017/S0004972700023121).
Finite sum composition holds for weak monadic formulas:
split each finite chosen set into the finitely many intervals,
and play the games componentwise. Hence the identity
on [0,Aₙ) is elementary into [0,Bₙ) for the arithmetic
language. Adjoining the named caps preserves this:
sums strictly below a principal cap stay below it;
x+cap=cap for x<cap; cap+0=cap; and cap+y has no value
inside the capped domain for y>0. This accounts for all
order, equality and addition relations involving the cap.
It proves the required endpoint map with every earlier
point fixed.

## Put the masks back

Induct through Bₙ. The first n−1 visible three-entry step-two
roofs are fixed by their finite positions, exactly as in
[the pure-order calculation](I1-CANONICAL-FINITE-WAVES.md).
An old cap cannot see its own step-two roof, so the source
has to extend beyond the previous roof. If a first move
is below B₁, the absolute exponent bound precludes its image
from being below B₁. If it is between two consecutive fixed
old roofs, apply the relative exponent bound with the
exponent of the lower roof; its image would reach the
upper one, contrary to order preservation. The old roofs
themselves cannot move. A first move beyond the last old
roof thus has exponent at least αₙ, and its image has
exponent at least βₙ. At target cap ≤Bₙ this forces the
first image to be Bₙ. If the source exponent were strictly
above αₙ, use q=αₙ in the relative bound: its exponent
would be at least βₙ, another contradiction. Consequently
the head is Aₙ. Since its first image is last, the length is
step+1 and step is at least two. Necessity has excluded
premature rows and same-cap step one.

The arithmetic map just constructed fixes the earlier
relational predicates: their instances are definable by the
finitely many old head and roof constants and the
increasing-row shape, and the masked new predicates are
absent. In particular their preservation follows from
elementarity with those fixed constants. It witnesses all
the asserted rows at Bₙ. At the limit cap there are infinitely
many visible step-two roofs, versus only finitely many
below any potential source cap; the finite counting sentence
again rules out that map.

The signed finite-diagram solver from the pure-order waves
therefore applies verbatim at the level of occurrence:
it orders the required disjoint head/roof pairs, checks the
negative atoms, and uses consecutive least coordinates in
the passive slots. Interpret the kth positive-degree anchor
now as ω^(ρ·k), not ρ·k. Pointwise leastness follows by the
same successor induction. Thus the two finite-wave fragments
agree about **which** signed finite diagrams occur, but can
require very different **least** coordinates. Extending that
controlled agreement beyond the first waves, or replacing it
by a covering or full categoricity theorem, remains open.
