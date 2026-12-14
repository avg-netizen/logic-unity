# G32: no pure-order first-order triple predicate certifies twoLeaf

**Hand proof.** Uses the stack/gap calculation proved in Lean in
ReflectionForestHeight. The finite model-theoretic comparison below
is not Lean-formalized. This is a restriction on one class of proposed
reflectors, not a negative answer to the pure-ZFC construction problem.

Let Ω be a well-order, identified with an ordinal. Suppose the step-one
triple predicate of a CleanRows.Sys is defined by a single first-order
formula in the language of **order only**, allowing finitely many
parameters. Then this Sys cannot certify twoLeaf. There is no restriction
on how its nontriple facts might be defined.

From twoLeaf, let a be its root. The two actual reflector applications
in ReflectionForestHeight give, for arbitrarily large x<a, a pair
x<y<a whose tops t<a are cofinal in a. Stacks of all finite lengths at
this pair force Gap(x,ω^ω). Also Gap(a,ω^(ω+1)) holds. Here Gap(z,g)
says b+g≤z for every b<z.

Let q be the formula's quantifier rank and choose an integer n≥1
with 2n≥q. Put θ=ω^n. The [Mostowski–Tarski finite-game lemma][MT]
says positive multiples of θ cannot be distinguished in 2n
rounds. Hence two ordinals with positive θ-quotient and identical
θ-remainder are q-equivalent: match the large block by the lemma
and the common remainder by identity. The same finite-game
argument plays independently in the intervals cut by marked points
(including all parameters).

Take u to be the successor of the largest parameter below a, or
zero if none. Since a is a limit, choose the cofinal pair x,y with
u<x. Put x'=u+θ. The order type δ of [u,x) is a **positive** multiple
of θ. Indeed Gap at x gives u+ω^ω≤x. If
δ=θ·η+ρ with 0<ρ<θ, the point s=u+θ·η is below x and
s+ω^ω>x, a contradiction. Thus [u,x) and [u,x') are q-equivalent
and x'<x. Write y=x+σ with σ>0 and put y'=x'+σ≤y. The open
intervals (x,y) and (x',y') are isomorphic, by deleting the first
point from the same half-open order type σ.

For any of the cofinal tops t large enough that
t>(y+1)+θ, both (y,t) and (y',t) have positive θ-quotient. They
have the same θ-remainder: for either u'=y+1 or u'=y'+1, write
t=u'+θ·ζ+ρ with ζ>0. Division of u' by θ and additive
indecomposability of θ show that u'+θ·ζ is a multiple of θ,
so ρ is precisely the θ-remainder of t in either decomposition.
There are cofinally many such tops, since Gap at a implies
(y+1)+θ<a. No parameter lies between u and a. The other marked
intervals, including everything strictly above t, stay identical.

Therefore (x,y,t) and (x',y',t) satisfy the same defining formula
for every such t. The pair x',y' now has infinite stacks of tops
and forces Gap(x',ω^ω). But u<x'=u+θ<u+ω^ω. Contradiction.

**Consequence.** Enlarging the pure well-order from ω^ω to ε₀ or
beyond does not fix this class of definitions. A successful pure-ZFC
route must go beyond one finite-parameter pure-order formula, e.g.,
use a richer arithmetic or recursive predicate or a different
certificate system. This does not exclude first-order formulas in
a richer language and is not an obstruction to virtual certificates.

[MT]: https://eprints.whiterose.ac.uk/id/eprint/128407/1/feres3.pdf
