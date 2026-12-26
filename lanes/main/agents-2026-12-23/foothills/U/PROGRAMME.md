# Region U: a list for order 1

26 December 2026, lane F. Claim `foothills-u`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Proofs in `NOTE.md`; Lean: `RoadFoothillsMinimal`, `RoadFoothillsPowers`.

| Question | Answer | Grade |
|---|---|---|
| Universal statements, order and ≤₁ | linear order and four laws; copying adds nothing | Lean |
| The same with 0, +, ω^x | the list of region S and five laws; sound and complete | Lean |
| The same with 0, + | the same with "x is not 0 and no sum of two smaller points" | hand |
| What replaces `picture` | the least covering is exact, over every base of terms in generators | Lean |
| Copying of n points at a time | exactly right for pictures with n + 1 points | Lean / hand |
| Place for copying of n points, order alone | ω^{s(n)}, s(n) = rooted trees with at most n nodes; all below ω^ω | hand, computed to n = 9 |
| All quantifiers, order alone below ω^ω | decidable, even monadic second order | hand |

## Outposts, ranked

1. **The theory of (ε₀, <, ≤₁) with all quantifiers** (near). Decidable? The single steps ω^ω, ω^(ω^ω), … seem to be (the first by hand, the others as a sketch). First test: are the types of the steps periodic?
2. **Copying of n points over 0, +** (middle). Is the place for each fixed n small, and what is the supremum over n? Over the order alone the supremum is ω^ω and not ε₀. If the same gap appears here, the strength of order 1 is not the limit of bounded copying. First test: n = 2, where the place seems to be an ε-number with small index (not proved).
3. **∀∃ for order 1** (middle). Copying is a ∀∃ law. Over the order alone: do the list and copying for all n, with least points for definable classes, prove every true ∀∃-statement? Over 0, +, ω^x this is impossible for every computable list already without ≤₁ (region S, section 1).
4. **Other bases** (near). `exact` for a base given by a dilator: the list is then the theory of the terms, the four laws, and "points that reach further are generators".

Dead end: Catalan numbers for s(n) (ordered forests); only an upper bound.
