# G31 / G32: existential codes for both outcomes of the full diagram

This is a set-theoretic strengthening of the finite-map game and
the hull argument. It gives a `Σ₁` interface for passing to
canonical orbital diagrams, not an unconditional orbital shift.
The corresponding game certificates and their soundness were
checked in ReflectionDiagramGame; the Lévy-complexity argument
is on paper.

## 1. Two existential certificates, without another forcing model

For fixed set structures, syntax, pins and finite positions,
virtual elementary embeddability has **two** kinds of existential
ground certificates:

* For a live position, name a set of supported positions.
  Each member is legal and each source request has an answer
  whose extension is still in that set.
* For a losing position, name a set of marked positions and
  a function assigning each marked position an ordinal.
  Every marked legal position has a source request for which
  each legal answer is marked with strictly smaller ordinal.
  Marked illegal positions are terminal.

The two certificates are incompatible, by following the trap
and the support together, which would give an infinite
decrease of ordinals. They are exhaustive by the
least-elimination-stage argument. If a transitive model
containing the actual input structures supplies either
certificate, correctness of that verdict in the universe
follows by the same argument. There is no reliance on the
model recognizing every subset of a tree or computing the
forcing relation of the universe.

All verification of a proposed certificate is bounded
set-theoretic quantification with the appropriate data tables
supplied. For the negative witness use a rank **function with
ordinal values**, not just a relation asserted to be
well-founded: compare its values by ordinal membership. The
set of all finite tuples, valuations, and positions can be
certified by finite products indexed by ω, with a proposed
sequence of levels and bounded local equations that ensure
exhaustiveness. Verify the set-structure satisfaction tables
by their compositional clauses over the syntax and finite
valuations. Thus legality checks the entire specified
first-order theory, not only any fixed finite part of it.

## 2. A Δ₁ characterization of the whole ordinal table

For a set ordinal cap e, let D_e be the virtual full diagram on
[0,e]. A proposed D_e can be accompanied by one set of
witnesses for the recursion: the low and high tables at every
top, the local view and satisfaction data, and for **each**
candidate request a certificate of the appropriate outcome.
Positive requests get live supports; false requests of legal
shape get ordinal-ranked losing certificates; malformed
requests are rejected by the finite shape check. The outer
quantification over all tops and finite requests is bounded by
the ordinal carrier and its certified finite tuple tables.
Each test only uses earlier data and, at the high phase, the
step-one data at the current top.

The verification after the existential tuple of tables and
certificates is bounded. Existence in ZFC uses transfinite
recursion and Collection on the set of requests; uniqueness
of D_e uses induction on the two phases and incompatibility
of the game outcomes. Consequently “S is D_e” has a uniform
Σ₁ certificate and its negation does too, via the unique
different table. This is Δ₁ over a sufficiently large fixed
fragment of ZFC. This statement by itself asserts **no uniform
finite-rank bound** for ordinal-valued losing certificates;
the bounded-rank support interface in the companion note uses
a different proof of the limited overhead it needs.

For transitive models of that fragment containing e, both
compute the same table by upward absoluteness of the
certificate and ambient uniqueness. This provides an
alternative proof of the transitive-model absoluteness used in
the Chang argument, without comparing two forcing extensions
of those models. It is separate from the elementary-suborder
condensation argument: a nontransitive suborder need not
contain all of a cap, which is why the latter uses the extra
game predicates and the restricted play.

## 3. Σ₁ maps suffice to move the full diagram language

Let N and M be transitive models of the above fragment
and j:N→M be Σ₁-elementary. If e∈N, the witnesses of
“D_e is the canonical virtual ordinal table” transfer, so
j(D_e)=D_(j(e)). The clipped high/low view is a bounded
definition from this table and its cap. For each actual
first-order formula of the diagram language, satisfaction
in the set structure has a uniform existential table
certificate (and likewise for its negation), so j transports
it in both directions. Hence j restricted to [0,e] is a
fully elementary map of the **ordinal diagram views**,
even though j on the membership structures was only asked
to be Σ₁-elementary.

The same reasoning applies in a forcing extension to a virtual
Σ₁ map of ground transitive models: the ground tables agree
with the ambient virtual-diagram computation, and satisfaction
of the ground set structures is absolute. Any finite shift
and spare caps supplied by such a map are therefore usable
in the checked diagram-window/orbit theorems, and the finite
certificate descends as before. This neither constructs the
needed Σ₁ orbit in ZFC nor compares its consistency strength
with the earlier hypotheses. In a rank segment which does not
satisfy the fixed fragment, one must separately verify that
the actual witness tables lie below the cap; Δ₁ definability
does not license ignoring that height check.
