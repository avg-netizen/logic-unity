# G36 / G35: direct finite iterates, without the powerset axiom

**Set-theoretic proof on paper.** A length-L valid tape is ranked
already from an (L+1)-iterable cardinal, and Qi's f for that tape
is total. A 2-iterable cardinal already supplies a genuine
canonical suitable row and the canonical ternary clique. This
avoids the extra ultrapower stage normally used to obtain a
virtual rank-initial-segment map. The Lean-checked endpoints
are the same ordinal adapters, not a formalization of the
ultrapower construction.

Here ZFC-minus includes full Collection and Separation and the
well-ordering principle, but no Powerset. Collection really
matters; Replacement alone is not the same assertion. See
[Gitman–Hamkins–Johnstone][GHJ] for the distinction.

## 1. The two-sided finite-map test is available in ZFC-minus

For set structures with a countable coded language, finite
valuations and positions are sets by finite products and
omega-recursion. The satisfaction tables are defined by
recursion on formula complexity, using the set of
all finite assignments at each depth; form the union of the
resulting tables. This uses no powerset.

There is a powerset-free proof that either a position is
supported by a closed family of legal positions or it has an
ordinal-labelled losing certificate. Use the latter as the
definition of being a loser; a certificate is a set of marked
states, each labelled by an ordinal, with a request at every
legal marked state whose every legal answer is marked at a
strictly lower ordinal. Illegal marked states are terminal.

* An illegal state has a one-state certificate.
* If all legal answers to a fixed request at s have such
  certificates, use **Collection** on the set of answers to
  gather enough of them. Take the union of their labelled
  domains and include s with a label strictly above the
  supremum of the collected labels. For each state in this
  union take the **least** of its available labels, including
  the new label for s. This is a set function by Separation
  and Replacement. A marked legal state can use the trap
  from a certificate that attained its least label; its legal
  responses still have strictly smaller least labels. If the
  new label at s is minimal, use the original request at s.
  No power set or Hartogs bound is needed.
* Separate from the set of all positions the positions with
  no losing certificate. Every such position is legal. If a
  challenge had no response in that set, the preceding
  collection-and-merge argument would give a losing certificate
  for the starting position. Thus the complement is a support.

Support and losing certificates are incompatible, and remain
so in any transitive outer universe sharing the arena:
interleave the two choices to descend through actual ordinals.
Every set involved in checking a given certificate is bounded
by the arena, finite positions, labels, and supplied data.
Consequently a transitive ZFC-minus model containing the two
actual structures decides the exact virtual test. Its ordinal
labelled obstruction, if supplied, remains valid outside; its
positive support likewise remains valid. For the interpretation
as virtual elementary existence in V, collapse the domain to
countable outside the model and traverse a support, as usual.

Lean checks the abstract merger and complement support as
`ordinalTrap_merge` and `support_of_no_ordinalTrap` in
ReflectionGameCertificateMerge. This is not a Lean formalization of
which sets exist internally in a model of ZFC-minus.

The full canonical low/high diagram at an ordinal cap is
formed in ZFC-minus by transfinite recursion over the cap,
with the same bounded shape and view rules as before. The
preceding dichotomy is available at every stage. Induction
on the two phases proves that the table computed by a
transitive model of this theory is the true virtual ordinal
diagram, not its own under-approximation. The recursive
ternary T requires only its finite positive tests and is
absolute by the simpler finite-witness induction. In
particular elementary embeddings of these transitive models
move capped ordinal diagrams by the same direct first-order
satisfaction argument. There is no assertion that the
models agree on their internal rank *sets*.

## 2. The shifted finite ultrapower diagram

Adopt the finite iterability and weak κ-model conventions of
[Gitman–Schindler, §4 and Theorem 4.14][GS]. For clarity write
M₀,...,M_m for the transitive finite iterates,
j_i:M_i→M_(i+1) for their ordinary arrows, and κ_i for
the successive critical points. Choose the hereditary-size
version, so each M_i sees each of its sets of size ≤κ_i.
In the shifted diagram there is an elementary
h_i:M_i→M_(i+1) with first critical point κ₀, satisfying
h_i(κ_k)=κ_(k+1) for k≤i. For i=0 take h₀=j₀. The next
h_i is the shift-lemma lift of h_(i−1) across the two
successive ultrapowers by U_(i−1) and U_i; on representatives
it sends [g] to [h_(i−1)(g)]. In particular
h_i ∘ j_(i−1) = j_i ∘ h_(i−1).
The class of the identity on κ_(i−1) represents κ_(i−1)
in M_i and moves to the identity class κ_i in M_(i+1).
The commutative square moves κ_i to κ_(i+1), fixes all
ordinals below κ₀, and preserves the remaining earlier
moves. This is the shift diagram already used by
Gitman–Schindler; we use its last **transitive-model**
arrow, not a restriction whose domain must be a full rank
segment of a further iterate.

For the shift lemma one only needs the ordinary elementary
arrows and bounded preservation of the ultrafilter predicate
in the expansions. If using the representative proof,
bounded formulas with that predicate are evaluated by
intersecting U_i with a set containing the transitive
closures of the parameter ranges. This intersection lies
in M_i by weak amenability and the hereditary-size choice.
The truth set of a bounded formula on representatives is
therefore in M_i, and its image is the corresponding truth
set by bounded elementarity in the expansion. Łoś and the
definition of the iterated predicate give the inductive
bound alongside ordinary elementarity. No full Separation
for formulas in the external ultrafilter predicate is
assumed. Keep the Collection and usual well-ordering
conventions of ZFC-minus in the ordinary membership reduct.

For a tape of length L, take m=L+1 and h_L. Its source includes
κ_L, its target includes κ_(L+1), and the source and target
ordinal diagrams can be capped at κ_L+2 and κ_(L+1)+2
because both transitive models are closed under successor.
The interleaved points κ_i, κ_i+1 supply exactly the Lean
`TwoStrideOrbit`. Section 1 identifies the two model
diagrams with the ground virtual diagrams; after the usual
countable-carrier collapse the same Lean ordinal argument
gives the rank. The ordinal rank/well-founded raw call tree
descends to V, and `QiEvaluator.eval_total_of_general_i1`
(or the local `computes_of_rank`) gives f-termination.

For one suitable root, take m=2 and h₁, and clip at
κ₁→κ₂. It gives a→e→c with a=κ₀, in the full
diagram and also separately in the canonical ternary
structure. Lean's five-core and ternary-clique adapters
give the two conditional endpoints. This is a unified source for the two
overlap mechanisms, not the weakest known upper bound for the
ternary clique alone (the reflection-ideal proof is separate).

## 3. What is genuinely weaker

The original all-length virtual hypothesis and the theory
“for each finite n there exists an n-iterable cardinal”
are already equivalent as all-finite schemes over ZFC,
with possibly different cardinals each time: [GS] 4.13
gives (n+1)-iterability from virtual n-huge*, and 4.14
gives virtual n-huge* inside V_κ from (n+2)-iterability
(upward-absolute from that transitive model on its inputs
by the ground game). The direct proof above removes a
stage **for a prescribed length** and for the small
overlap target; it does not distinguish those two whole
schemes. Both are below asking for one ω-iterable
cardinal: such a κ gives a set model V_κ of the whole
finite-virtual scheme by 4.14. In particular it proves its
consistency; if the finite theory is consistent, it cannot
prove existence of an ω-iterable cardinal, by the second
incompleteness theorem. No corresponding lower bound on
general I-1 itself is claimed.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf
[GHJ]: https://arxiv.org/abs/1110.2430

## 4. Why the ordinary first ultrapower cannot give the overlap directly

Here is a limitation of the unshifted weak-model argument, not a
consistency lower bound on G35. Let `j:M→N` be an elementary
embedding of the transitive powerset-free models used above, with
critical point κ, an infinite cardinal in M. Suppose M sees every ordinal it contains as
of size at most κ, and M and N have the same subsets of κ (the
powerset preservation supplied by a weakly amenable measure).
Then `j(κ) ≥ Ord(M)`.

Indeed, for each ordinal α of M, choose in M a well-order on
a subset of κ of type α. Code it as a subset of κ by the absolute
ordinal pairing on κ (order pairs by maximum coordinate, then
lexicographically, and use positions in this order). With κ an
infinite cardinal in M, all these positions are below κ. The
same well-order code belongs to N, where decoding and the
well-order collapse are absolute by transitivity. Thus N
has a bijection from a subset of κ onto α. But `j(κ)>κ` is a
cardinal of N, so α is strictly below `j(κ)`. This holds
for every α of M.

For the ordinary first ultrapower in the hereditary-size weak
κ-model presentation, the conclusion means the first image
`j(κ)` cannot be a point of the domain. Moving more bounded
ordinal diagrams with this very same first arrow cannot produce
an exact cap overlap. The two-stage supplier uses the shifted
arrow `h₁`, whose critical point is still κ but whose
source already contains κ₁. This argument neither rules out
another use of 1-iterability nor shows that the canonical
overlap itself requires any large cardinal.
