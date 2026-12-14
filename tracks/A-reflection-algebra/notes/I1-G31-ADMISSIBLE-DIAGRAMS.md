# G31/G35: how much admissibility the canonical diagrams need

This note separates the two ordinal languages. It weakens the theory
needed to interpret the diagram inside a transitive source; it does
not produce a moving membership map of such sources.

## The ternary table uses ordinary admissibility

Work in KP with Infinity. Given an ordinal cap e, form the set
of all finite tuples from e+1. The finite-type levels exist by
finite products and Σ-recursion on ω. Every test and response of
T is a list of this kind: a response specifies just the images of
its finite input, not a function on the whole ordinal carrier.

At a fixed top use bounded Separation on the coded triples:
the order, all finite tests and assignments, and all oracle
queries to earlier T facts are bounded by the supplied sets.
This is a Δ₁ stage operator. Iterate it over e+1 by the
Σ-recursion theorem for KP with Infinity
([Barwise I.6.4, as stated in Lemma 2.13 here][Rec]).
The stages are uniquely determined by their earlier-top clauses.
In a transitive admissible set containing e the same finite inputs
and witnesses are present, so the internally computed table agrees
with the external one. This is stronger than assuming the transitive
sources satisfy ZFC-minus.

## For the full diagram, Σ₁ Separation suffices

Let M be transitive and satisfy KP with Infinity and Σ₁ Separation.
For the set game in the full diagram, provide the finite tuples
and syntax tables as before, and compute the ordinary first-order
satisfaction tables by recursion on formula complexity. An ordinal
trap with a marked root has bounded verification once the actual
arena and the proposed label function are given; its existence is
Σ₁. Membership in the live-support certificate is likewise bounded
when that support is supplied.

Use the certificate merger from
[the powerset-free argument](I1-G31-POWERSET-FREE-SUPPLIER.md)
in this weaker theory. If every answer to some challenge has a
losing certificate, collect certificates on the *set* of legal
answers using Σ₁ Collection, derived from bounded Collection by
including the existential witnesses in the collected tuples.
All operations in the merger are bounded: take the union, add
one root with label greater than the union's labels, and keep
the least available label at each marked position. There is no
Power Set, Hartogs, global Choice, or unrestricted Separation
in this step.

The needed non-bounded Separation is now explicit. Separate the
losing positions by their Σ₁ certificate predicate; the complement
is the live support, since a failed request there would trigger
the preceding merger. The two certificates remain incompatible
externally by actual ordinal descent. The canonical diagram stage
collects positive supports or negative traps on a bounded set of
candidate rows. Correctness of that certificate table is bounded,
and exactness of each verdict gives uniqueness. Thus the stage
operator has a Σ₁ graph and can again be iterated by Σ-recursion.
The ordinary two-phase masking rules are unchanged.

Both capped diagram languages can therefore be moved by Σ₁-elementary
membership maps of the indicated transitive theories: the canonical
table and the satisfaction certificate of any fixed formula in its
capped relational view have uniform Σ₁ definitions, as do their
negative tests by uniqueness. This gives only the logical interface.
It gives no ZFC source with an overlapping critical orbit.

## Why ordinary KP does not suffice for the generic game argument

In the first admissible level above ω, the Church–Kleene level of L, take a recursive
Kleene tree on finite sequences of **natural numbers** with an
external infinite branch and no hyperarithmetic branch
([Kleene, 1955][Kleene]). Code positions by finite sequences,
legality by membership in the tree, give the challenger just one
request, and append the responder's natural number.

* A live support in the admissible set would give a branch there:
  at each step choose the least natural-number response in the
  support, and use bounded recursion on ω. Reals of this admissible
  set are hyperarithmetic, contradicting the choice of tree.
* A losing ordinal trap in the admissible set would remain valid
  on the actual arena. Following the external branch would produce
  a strictly descending sequence of actual ordinals from its labels.

Hence plain admissibility alone gives neither certificate at the
root of some set game. This obstruction is for the **generic**
game kernel, not a counterexample to the canonical ordinal game
inside a specific admissible set. A KP-only proof for that more
special game would need to use additional information about its
arena. In particular one cannot drop the Separation argument merely
because the moves themselves are finite or the arena is countable.

[Rec]: https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/generalized-ordinal-analysis-and-reflection-principles-in-set-theory/7C012132D8C6F5E85A58209ADD52BC10
[Kleene]: https://doi.org/10.2307/2372632

## A smaller absolute search bound for both G35 questions

A certified finite-cap table has a Σ₁ description: existentially
supply the recursion and, for the full diagram, the two kinds of
game certificates, then check the bounded clauses. Existence of
one suitable row, or of an ω-sequence with all its T triples, is
therefore Σ₁ in set theory. Restrict the verification of the
sequence to a supplied cap containing its range.

In L, let σ be its least ordinal with Lσ Σ₁-elementary in L.
Such an ordinal exists below the first uncountable ordinal of L: inside L,
H at the first uncountable cardinal (which equals that level of L) is Σ₁ elementary in L by countable
collapse fixing the hereditary parameters, and condensation of
a countable elementary suborder of that level yields a
countable earlier Σ₁ elementary level. If either G35 witness
exists, its whole certificate thus already exists in Lσ.
Transitivity verifies the certificate in L, so the least
ordinal bounds are strictly below σ. This refines the countable
upper bound without deciding either question or representing σ
by an effective ordinal notation.
