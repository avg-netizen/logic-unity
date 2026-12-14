# G32: a canonical recursive reflector, with a checked nonempty seed

`ReflectionRecursiveTriples.lean` constructs a **pure-ZFC, ordinal
recursive CleanRows.Sys** on any well-order and exhibits its first
fact on the ordinal initial segment ω+3. Only standard Lean axioms
occur. This does not yet certify twoLeaf or all forests.

For a<b<c, declare T(a,b,c) exactly when each finite F below c admits
an increasing assignment h that fixes F below a, sends b to a if b
is in F, maps all images below b, and preserves all T facts on F.
The recursion uses only facts already decided at top below c, both
for source and image triples. Nontriples and other steps are false.
`system` checks the reflection axiom; `unique` certifies that the
two-sided finite rule identifies a unique relation, not an arbitrary
postfixed choice. The middle-point upper bound on images keeps the recursion earlier-stage and
gives a usable cutoff law. `top_down` says the tops of a fixed pair form
an initial interval above b. `top_cofinal` says cofinally many earlier
tops suffice to certify a limit top, since each test uses only finitely many
points. No executability of the unbounded
finite-witness tests is claimed.

**Bootstrap.** Any active first point has ω space below it, and the
third point is at least two successors above that first point. Thus
no facts occur below top ω+2. At [ω,ω+1,ω+2] there are no earlier
facts to preserve. For F below the top, fix its finite ordinals,
send ω to a finite ordinal above all of those, and send ω+1 to ω.
`first_fact` checks the least possible nonempty stage. This is a
proof about the recursive predicate itself, not a brute-force search
or a claim that it already yields two leaves.

## Condensation of the recursion (hand proof)

Use the language with < and the ternary T. For each finite F size n,
the witness requirement is an ordinary first-order formula with
parameters a,b,c: enumerate distinct F points, quantify the n
images, and impose all finite order, fixed point, pinned point,
bounded image and positive T constraints. Input and output bounds
are strict (below c and below b, respectively), so all the T tests in this formula are exactly earlier
tests of the recursion. An elementary substructure preserves each
such clause. If a triple is false, either its order is wrong or a
particular finite clause fails; elementarity also preserves that
failure. Consequently the order-type collapse of an elementary
substructure satisfies the **two-sided** recursive rule, and
uniqueness identifies it with the same canonical T on the collapsed
well-order. This gives a concrete next alternative to arithmetic
templates: obtain staggered hull embeddings with the necessary
ordinal pins, using their structural elementarity in this expanded
language. The required nontrivial hulls have not been obtained.

For twoLeaf, the remaining exact positive requirement is T(a,b,c)
and T(a,c,d) at four increasing points in one copy of this
recursive structure. The earlier carrier and pure-order bounds still
apply. This recursively defined T need not be first-order definable
in the language of order alone, so the negative result about such
formulas does not reject the construction.
