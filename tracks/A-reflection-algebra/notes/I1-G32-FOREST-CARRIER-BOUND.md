# G32: twoLeaf needs a larger well-ordered carrier than its raw rank

Verified in `LogicUnity/CrossRepo/ReflectionForestHeight.lean` against the
actual Clean reflection interface (standard axioms only).

For any ordinal κ, let Ω be its ordered initial segment. In any
`CleanRows.Sys Ω`, a certificate of `twoLeaf` forces
`∀ b < θ 3, b + ω^(ω+1) ≤ θ 3`. In particular, no κ at most
ω^(ω+1) can carry such a certificate. This rules out the suggested
construction below ω^ω even if Act is completely non-computable and
defined without any CNF or Carlson relation. The actual rank of
`twoLeaf` is still ω². This is a necessary size of the *certificate
carrier*, not a stronger rank lower bound.

1. If a pair [a,b] has n distinct ordered tops, reflect all of the
   smaller tops using the largest top's fact. The new first point is
   arbitrarily close below a, the new second point is exactly a,
   and the n−1 surviving top images stay distinct. A single fact
   already forces ω space at its first point. Induction and ordinal
   addition show n tops force ω^n space above every smaller base.
2. In the two-leaf certificate, the second leaf's reflector puts a
   fact [x,y,a] below the original pair, with x arbitrarily close
   below a. Use the *first* leaf's reflector to keep x and y fixed
   while cloning the top a to arbitrarily large points below a.
   Hence that same pair has stacks of every finite size. Each such
   x has ω^ω space above any smaller ordinal.
3. There are cofinally many such x below a. Iterating the last gap
   and taking the supremum gives ω^ω·ω = ω^(ω+1).

This strengthens the one-fact and cofinal-cone obstructions of G27.
It leaves the ε₀/admissible construction open. In particular any
forest-shaped model with just a unique parent per middle point is
insufficient: reflect two of the cofinally many tops at a lower pair
to force cofinally many choices of the new first point with the same
middle. A positive construction must account for compatibility among
these overlapping facts, not just individually embed the original
forest. No search over distance/CNF templates was used.
