# patterns-add-occur (lane F, 25 December 2026)

Does every abstract pattern of order 3 with addition occur as a finite closed set of ordinals? **Yes** [Lean, no hypotheses], and for order 2 by the same proof. No law beyond the usual ones is needed; there is no counterexample pattern.

Lean: `lean/LogicUnity/CrossRepo/RoadWallsAdd{Pat,PatOccurs}.lean` (new, namespace `RoadWallsAddPat`). Built, axioms propext, Classical.choice, Quot.sound, no name clashes. Rows 33, 35, 36, 37 not touched; no safeguard stop.

## 1. The notion

A pattern of order n with addition, `Pattern n tm P`: a finite linear order ι, for each point i a list `tm i` of its terms, and rows P. A point is indecomposable if `tm i = [i]`.

| Laws for sums (`Arith tm`) | |
|---|---|
| `ent` | the terms are indecomposable |
| `srt` | each list does not increase |
| `lex` | i < j implies that the list of i is lexicographically before that of j |
| `cl` | a point with two or more terms is the sum of two smaller points: its list is that of l, with those terms of j in front of it that are at least as large as every term of l |

| Laws for rows, 1 ≤ k ≤ n | |
|---|---|
| `refl`, `tr` | each row is reflexive and transitive |
| `dn` | row k + 1 is contained in row k |
| `le`, `bet` | row one is contained in the order; x ≤ y ≤ z and x ≤₁ z give x ≤₁ y |
| `resp` | x ≤ y, x ≤ₖ₊₁ z and y ≤ₖ z give x ≤ₖ₊₁ y |
| `src` | if x ≤₁ y and x < y, then x is indecomposable |
| `trg` | if x ≤₂ y and x < y, then y is indecomposable |

So a relation to a sum is one of row one. The rows to sums are *not* determined by those between indecomposable points: they are data, bound only by `tr` and `bet`.

**Compared with Carlson 2009.** The laws for rows are his Definition 5.6 (conditions 2 to 7), there for order 2; for order 3 one row is added in the same way. His arithmetic structures (Definition 4.1) are, in the finite case, those isomorphic to a finite closed set (remark after Lemma 4.6); `Arith` says the same by lists, for + alone (`frame_iff`). Zero need not belong to a pattern here. **Compared with the repository.** `OriginalProblems.Patterns.pattern n c` has no sums. `signedDiagram … (additive := true)` is always read off from given ordinals, so it had no laws of its own.

## 2. Theorems

| Theorem | Content (n = 2 or 3 where not said otherwise) |
|---|---|
| `frame_iff` | the lists `tm` satisfy `Arith` if and only if they are the term lists of a finite closed set of ordinals (no n) |
| `min_exact` | a pointwise minimal covering of a pattern adds no relation |
| `exists_cov` | every pattern has a covering (every n ≥ 2) |
| `occurs` | every pattern is the pattern of a finite closed set of ordinals; there is one inside the core (`sourceCore n true`) that lies pointwise below all coverings of the pattern |
| `occurs_iff` | `Pattern n tm P` if and only if some finite closed set has this order, these sums and exactly these rows |

By `occurs_iff` the laws are needed and enough together. Whether a single law follows from the others was not examined.

## 3. Proofs

- *Exactness.* The proof of `minimal_exact_add` (`RoadWallsAddTwo`, `RoadWallsAddThree`) uses of the rows of the given set only the laws above. It is stated again with `P k i j` in place of `R k (η i) (η j)`; the text was made from the two files by a script and needed no new step. The set of ordinals stays, but only for order and sums.
- *Covering.* As in Carlson 2009, Lemma 15.11: the indecomposable points go to a chain of ordinals that are ≤ₙ each other. Row one to a sum holds by betweenness, since the sum lies below the next member of the chain.
- *Least, and in the core.* A minimal covering f exists below that one and is exact, so its values are a finite closed set with the given pattern, and coverings of the pattern are coverings of this set. For sets this is `isoCopy_add` (N:isominimal-three-add).
- *Sums.* The point i goes to the sum of ω^(number of points below t) over its terms t.

For order 2 the result is Carlson's (2009, Lemma 15.11 with Theorem 14.10), for his definition of the relations. For order 3 no search of the literature of its own was made for this step.

## 4. The state for order 3

In both languages, pure and with addition: the finite (closed) sets of ordinals are given by the same laws; minimal coverings are exact and unique; the least copy lies in the core. Different is that hard walls are exactly the values only in the pure case.

Open: which ordinals below the core bound are missing in the core; rows k ≥ 4 (not taken up, row 37).

`texts.py` (not applied): five replacements, two of them in `walls3-text/TEXT.md`, and the log paragraph.
