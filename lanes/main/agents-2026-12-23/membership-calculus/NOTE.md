# membership-calculus: what a finite calculus with membership can be, for one measure

Structures: the iterates M_I = `SIter hE H I` of (L_δ[V], ∈, V) along a linear order I, with the points κ_i = `SIter.pt i`. Hypotheses
everywhere: `Ample δ`, `NormalAt V κ δ`. "κ_I" is the image of κ (`SIter.kap`).

## Weak points first

1. **The undecidable language is not quantifier-free.** Its three facts are "x = ∅", "y = x ∪ {x}" and one fixed bounded formula χ(x, d, y)
   that comes out of the proof (computable functions in bounded formulas) and is not written down. For the language
   "x ∈ y, z = (x, y), x = ω" *without* quantifiers nothing is proved here, in either direction.
2. **Occurrence for coloured words is decidable without a uniform program.** The proof is Higman's lemma: for every world there is a
   program, but the theorem does not give it from the world.
3. **"No comparison" is for a chosen bad set X** (a halting set inside ω, an element of L_δ[V]). For good sets, such as the limit
   ordinals below κ, comparison is computable, but that is only [hand].
4. Recovery for coloured words is nearly the definition: the maps are all increasing maps that keep the colours, not only the maps
   that come from maps of the index orders. This part is of little weight.
5. With points as a colour, agreement of different iterates is only [hand], and comparison is not proved for any example.
6. The decision procedure for patterns without quantifiers is [hand]: the criterion (`qf_iff`, `Dia`) is [Lean] and finite, but a
   `ComputablePred` for coded patterns was not written.
7. The exact complexity of occurrence with bounded facts was not determined. Only "not computable" is proved.
8. `add_occ` is about all ordinals, not about the ordinals of M_I; the transfer to κ_I (numbers below κ) is [hand].

## The answer

* **All bounded facts: no.** Occurrence and comparison of names are undecidable in every M_I, already for three facts. The points and the
  predicate V are not used; the reason is ω inside L_δ[V].
* **Only x ∈ y, x = y, "x is a point", "x is in V", signed: decidable, but without content.** Everything occurs that is not excluded by
  the obvious rules, and of I only the number of elements matters. Not every pattern has a least copy: x ≠ y has none, in any linear
  order of the sets (because that pattern is symmetric).
* **In between: ordinals with order and membership in finitely many fixed sets** (coloured words). Which patterns occur is always
  decidable, least copies exist, but names can be compared only if the sets are computable on the numbers n < ω (proved for one set; not sufficient). Without points
  the calculus is one of (κ, <, X) and does not see the iteration.
* **With addition** even occurrence computes the sets (if 1 can be named).

Corrected after audit 32. What makes the difference is the constants, not the quantifiers: order with fixed sets has no quantifiers either,
its facts are x ∈ y and x ∈ q for named sets q. Without quantifiers, constants and operations the facts say nothing on the structure
(`free_iff`); for *some* list of three bounded formulas everything is undecidable (`undecidable`); without quantifiers but with constants or
operations such as pairs nothing is proved. Ordinals with fixed sets are a choice for the next step, not forced by these theorems. For sets
of ordinals "computable" has no meaning beyond ω: what is needed is a computable rule for names. That the set is computable below ω is
necessary (`words_compare`) and not sufficient (`late_compare` in audit 32; `points_matter` and `compare_iff_rule` in `coloured-points`).

## Definitions

* `Holds S R p x`, `OccF S R p`: p is a list of facts (r, i, j, k), "the bounded formula R_r holds of x_i, x_j, x_k".
* `Shows E Pn Bn S pt x`: x is a tuple of different sets that shows exactly the membership E, the points Pn, the sets in V Bn.
* `Od`: the forced ordinals of a diagram: points, and nodes below forced ordinals or below nodes with Bn.
* `Dia E Pn Bn I`: no cycles; on `Od` membership is linear and transitive; nodes with Bn are not in `Od`; not more points than indices.
* `words C`: the `Level` of words over a set C of colours, in all linear orders coloured by C.
* `iterC hE H I q`: the elements of κ_I in M_I, coloured by sets q₁, …, q_k of M_I and by "is a point". `iterX hE H I X`: by one X in L_δ[V].
  `baseX c X`: κ coloured by X.

## Theorems (all [Lean], axioms propext, Classical.choice, Quot.sound at most)

| Name | Statement |
|---|---|
| `exists_fm` | For each r.e. set K of numbers there is one bounded formula φ(x, d) with n ∈ K iff φ(n, d) for some set d; d can be hereditarily finite. |
| `occ_iter` | A pattern of bounded facts (without named points) occurs in M_I iff it occurs in L_δ[V]. |
| `undecidable` | There are three bounded formulas such that in every M_I: occurrence is not computable, not even for the patterns q(n); point n+2 of q(n) has the same value, 0 or 1, in all copies; and no program finds the value for all q(n) that occur. |
| `no_occ`, `no_compare` | The same for every `Level` into which such patterns translate by a program. |
| `siter_rich`, `free_iff` | A diagram occurs in M_I iff `Dia` holds. |
| `free_transfer`, `free_plain` | Only the number of indices matters. Without points and V: a diagram occurs iff it has no cycle. |
| `qf_iff` | Any condition without quantifiers on n sets can be satisfied in M_I iff it holds in a diagram with at most n nodes and `Dia`. |
| `no_least` | In a linear order with two elements "x ≠ y" has no pointwise least copy. |
| `words_occ`, `iter_occ` | Which words occur is decidable, for every coloured linear order; so along every I, for all finite lists of sets of M_I, with the points. |
| `words_least`, `iter_least` | Least copies in well-orders; so in well-founded M_I. |
| `words_recover` | The maps that carry copies are the increasing maps that keep the colours. |
| `words_compare` | Two colours, an order that begins with 0, 1, 2, …: if names can be compared, the colouring of the numbers is computable. |
| `const_occ`, `const_least`, `const_agree`, `const_compare` | One X in L_δ[V], all I (also if M_I is not well-founded): the same words as in κ; the least copies are the images of those in κ; all iterates agree; names can be compared iff they can in κ. |
| `one_set` | There is X in L_δ[V] with parts 1 and 2 for every I, and part 3 for no I. |
| `add_occ` | x₀ ∈ {1}, x_{k+1} = x_k + x₀ (k < n), x_n ∈ X occurs in the ordinals iff n+1 ∈ X. |

By hand:

* [hand] Patterns without quantifiers are decidable along each I: by `qf_iff` search the diagrams with at most n nodes; the only thing to know
  about I is how many elements it has, up to n.
* [hand] X = the limit ordinals below κ, no points: the next non-limit above α is α+1 and the next limit is ω(a+1) for α = ωa + b, so
  names have values ωa + b that a program computes. With `const_*` parts 1 to 4 hold.
* [hand] The same X with the points as a colour, well-ordered I with M_I well-founded: the least copies use the first points and values
  κ_i + ωa + b; so comparison is computable and the iterates agree on patterns that occur in both.

## The first candidate with content

`words` with the colours "x ∈ X₁, …, x ∈ X_k, x is a point", for a fixed list of sets X_j in L_δ[V], in the ordinals below κ_I. Parts 1, 2,
5 hold (5 is weak). Part 3 is a real condition on the list: it can fail (`one_set`, without points). Part 4 is open in Lean when points
are a colour. A possible next step is order, addition and one set with a computable rule for names, on top of the calculus with order and addition; there part 1 is
also a condition on the set (`add_occ`).

## Files

`lean/LogicUnity/CrossRepo/RoadCrossRootMainMeasMem{Rep,Undec,Free,Iter,Word,Set}.lean`; axioms: `scratch/Ax.lean`.

## Proposed text for ROADMAP.md, ONE MEASURE (b)

> Membership (`membership-calculus`): with bounded formulas as facts, occurrence and comparison are undecidable in every iterate, already for
> three facts (`undecidable`). Without quantifiers (x ∈ y, x = y, "is a point", "is in V") everything occurs that the obvious rules allow, and
> x ≠ y has no least copy (`free_iff`, `no_least`). Ordinals with order and finitely many fixed sets: occurrence is decidable in each world
> and least copies exist in well-founded iterates, but comparison fails for some set of L_δ[V] (`one_set`); without points the
> iteration is not seen (`const_agree`). Next: order, addition and one set with a computable rule for names, with the points.
