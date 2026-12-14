# G32 follow-up: two-cardinal Chang is enough for a canonical triangle clique

This is a separate conditional construction for the **full two-row
base** using ordinary two-cardinal Chang (CC₂), not the source of the
full forest rows in the triple-Chang argument. It is a hand proof.

Use an outer CC₂ hull as in the ordinal-window construction, with its
transitive collapse N. Choose the target rank by finite reflection so
that N inherits CC₂ and the fixed reflection assertion needed for one
more hull application in N. In N write γ and λ for its first and
second uncountable cardinals. These are actual ordinals in V, even
if they are different from the cardinals with those names in V.
There is a single transitive target rank inside N above λ with the
needed finite fragment. Use it for all the *independent* inner hulls.

At any stage take the finite list of points already chosen below γ.
Invoke CC₂ **inside N**, naming these points in the countable
language of the hull (or naming their maximum). The uncollapse j
for this inner hull has critical point x<γ and sends x→γ→λ.
It fixes all the previous points: the hull's intersection with its
ω₁ is an initial segment containing them, and hence strictly above
each of them. This is not an iteration of j; the next hull is chosen
afresh in the same target rank of N.

The canonical ternary T is absolute for transitive models containing
the relevant ordinal and the fixed fragment for its recursion. This
uses only finite-test formulas and induction on the top. Consequently
j restricts to an elementary map of the capped ternary diagrams on
[0,γ] and [0,λ]. Inverse finite-diagram reflection, including the
pin γ→x and the cap λ→γ, gives the genuine fact T(x,γ,λ). For the
strict image bound, include the target cap in the finite existential
formula as a parameter so that all the tested points are required
to be strictly below it.

Maintain two invariants in the common ambient diagram:

* Each already chosen u satisfies T(u,γ,λ).
* Each earlier pair u<v satisfies T(u,v,γ).

To add x, the new mark T(x,γ,λ) comes from the map just chosen.
Pull back T(u,γ,λ) along that map, fixing u, to obtain T(u,x,γ);
pull back T(u,v,γ), fixing u,v, to obtain T(u,v,x).
Thus every old pair acquires the new top and the invariants recur.
After countably many independent choices, the sequence is a canonical
triangle clique. It is not a descending sequence of critical points
from trying to iterate nested models indefinitely. Its supremum
and immediate successor give the checked full base via
canonical_base_of_triangles.

The proof needs only the CC₂ model inside N reflected from the
original CC₂ assumption. It does not yield the three-pin elementary
windows needed for the sharper construction of full higher-step
forest rows in the separate CC₃ argument.

## A separate high-row consequence of the CC₃ construction

Lean also checks that the full suitable root [a,b,c,d,e]/2
can generate actual odd rows of unbounded width if its left
gap admits arbitrarily long increasing finite lists.
Given n+1 interpolants `us` between b and c, the image axiom
produces a matching list `ys` and the actual odd row
`[a,b] ++ us ++ [c,d] ++ ys ++ [e]` at step n+3, along
with every intermediate even row. The odd row has length
2(n+3)+1. No simultaneous choice of all possible images is
needed.

In the CC₃ windows one may choose a root with b,c at two
successive external chart points known to be internal uncountable
cardinals; in particular b+ω ≤ c. Hence the gap has the required
finite lists. This shows the three-pin construction is not a
width cutoff on the resulting system. It realizes unbounded
actual rows by interpolation. It does **not** arrange the
new names as required by an arbitrary input BLP, or identify
the standalone interpolation rows as literal descendants of
a specified tape.
