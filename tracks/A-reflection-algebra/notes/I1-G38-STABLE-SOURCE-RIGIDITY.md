# G38(a): the least stable level cannot itself supply a moving membership source

Let σ be the least ordinal with L_σ Sigma-1 elementary in L. The
existing [small absolute search bound](I1-G31-ADMISSIBLE-DIAGRAMS.md)
puts any canonical suitable overlap or infinite ternary clique below
σ if it exists. That does **not** make L_σ the source of a membership
embedding that could produce the witness.

**Obstruction (ZFC, on paper).** Let M be any transitive set containing
L_σ as a subset, and let N be transitive. Any map from M to N preserving
positive Sigma-1 membership formulas fixes every point of L_σ. The
same is true in any set-forcing extension. No model theory of M or N
beyond transitivity and the stated preservation is used.

Here is the proof. Every element x of L_σ has a parameter-free Sigma-1
definition unique in L (in particular, see the proof of Theorem 10 in
[Carl–Schlicht][CS], and [Carl–Schlicht–Welch][CSW], §3.1, for the
same least stable ordinal). If this formula is written ∃w θ(x,w)
with θ bounded, replace it by

    x is constructible, and some constructible w satisfies θ(x,w).

This is still Sigma-1. Constructibility has a positive certificate:
exhibit one constructible stage containing the object, with its
hierarchy recursion and set-satisfaction tables. One can verify
that the supplied levels and tables satisfy the conditions using
set-bounded quantifiers on the stages, finite assignments, and formula
codes. Bounded θ is absolute to L; the modified formula therefore
has x as its unique solution in the ambient universe, not just in L.
The additional constructibility clauses are important if the target is
not a subset of L.

Since the modified formula is Sigma-1 and holds of x in L, its
witnesses already occur in L_σ by stability. M sees the same positive
name by upward absoluteness. N must see it of the image of x, and its
witness also verifies in the ambient universe by transitivity of N.
Global uniqueness fixes x. In a forcing extension L is the same
and the same bounded certificates are valid, so the argument there
does not change.

In Lean, `ReflectionPositiveRigidity.lean` proves the abstract
bounded-quantifier absoluteness, existential upward transfer, and
`fixes_named` construction on transitive substructures of a membership
relation. It does not formalize the quoted fine-structure theorem or
the constructibility predicate.

## A second quantitative restriction on smaller membership sources

For a < σ let ν(a) be the first constructible stage at which a has
an ambient-absolute positive name of the form above. Such a stage
exists strictly below σ: the bounded matrix uses a finite tuple of
witnesses in L_σ, and σ is a limit. A moving membership map from
L_α with critical point a must satisfy α < ν(a), since otherwise
the positive name is present before the shift. In particular, a
putative spare-point source containing e+2 for a→e→z must satisfy

    e+2 < α < ν(a),

in addition to separation of a and e from the already known diagram
gap test. This gives a precise failure mode for trying to add more
constructible structure to a small candidate source: as soon as the
true witness for a's name becomes available, the map must fix a.

Neither objection proves that a canonical high diagram map cannot
move these points. Such a map need not interpret the positive
membership names. In particular, collapsing a large conditional
ordinal-diagram witness below σ cannot be assumed to retain an
accompanying membership embedding on a source that contains L_σ.
This rules out that construction, including its virtual form; it is
not a consistency lower bound on G35 and leaves the ZFC question
for the weaker ordinal languages open.

[CS]: https://www.math.uni-bonn.de/people/schlicht/CiE2017CarlSchlicht1.pdf#page=5
[CSW]: https://arxiv.org/pdf/1512.06101#page=6
