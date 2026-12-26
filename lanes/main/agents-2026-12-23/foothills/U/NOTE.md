# Region U: a list for order 1 (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean] = library module; [hand]; [computed]; [sketch]; [literature]. No second reader for the hand proofs.

α ≤₁ β: every finite set of points below β has a copy below α that keeps the points below α, the order, the relations of the base, and ≤₁ itself.

## 1. The answer to questions 1 and 2

**Theorem** [Lean: `order_alone`, `complete1_iff`]. The true universal statements about ≤₁ follow from a short finite list. Copying is not in the list and adds nothing to it.

| Base | List | Grade |
|---|---|---|
| order alone | linear order and four laws: **x ≤₁ x**; **x ≤₁ y → x ≤ y**; **transitive**; **x ≤₁ z and x ≤ y ≤ z → x ≤₁ y** | Lean, for finite pictures |
| 0, +, ω^x | the list of region S for ordinals with fixed points (x ≤ ω^x), the four laws, and **x ≤₁ y and x < y → ω^x = x** | Lean, for statements |
| 0, + | a complete list for order and sums, the four laws, and "x ≤₁ y and x < y → x is not 0 and no sum of two smaller points" | hand, same proof |

So there is a finite readable list; no schemes are needed. A statement without quantifiers in 0, +, ω^x, <, ≤₁ is true for all ordinals iff it holds in every structure with the list (`complete1_iff`). The relation ≤₁ exists over every base (`exists_resP`), so the theorems are not empty.

*The laws are independent* [hand]. Fixed points g₀ < g₁ < g₂. Without the first law: the empty relation. In the other cases "=" together with: (1, 0) for the second law; all (g₀, y), g₀ ≤ y ≤ g₁, and all (g₁, y), g₁ ≤ y ≤ g₂, for transitivity; (g₀, g₁) alone for the fourth law; (0, 1) for the fifth.

*In print* [literature, two searches and two papers]. For the order alone and for 0, + the statement about pictures is close to known results of Carlson: finite structures with the first laws are called respecting forests, and pure patterns are characterized by them (Wilken, arXiv 1608.08421, introduction; there also for order 2). That least coverings are exact copies is his notion of isominimal realization. A formulation as a complete list of axioms, and the base with ω^x, were not found. Carlson's papers of 1999 and 2001 were not read; the repo has parts of them in Lean (`RnCarlson2001*`), with different statements.

## 2. What replaces `picture`: the least covering [Lean: `exact`, `closed_exact`]

A covering keeps ≤₁ in one direction only. It always exists: send the fixed points of the picture to points that reach everything (`universal`: over every base such points lie beyond every ordinal).

**Lemma.** A least covering is exact.

*Proof.* Let f be a covering, f(p) ≤₁ f(y), but not p ≤₁ y in the picture; take the first such y. Copy the piece [f(p), f(y)) below f(p), and leave the fixed points from y on where they are. This is a smaller covering. The only danger is a point a of the piece with a ≤₁ b, b ≥ y. But p ≤₁ a, as y was the first; so p ≤₁ b, and so p ≤₁ y by the fourth law. Contradiction. ∎

The lemma is stated for a set 𝓕 of allowed maps with one property (a copy of a piece can be put in). It therefore applies to every base where points are terms in "generators" and the order of terms depends only on the order of the generators. For ω^x these are normal forms (`Good`); a picture with points of infinite depth in a nonstandard structure is first moved among the ordinals with `picture` of region S.

## 3. Where copying is needed: how many points

Copying says which pictures *exist*. The list alone has the model "≤₁ is =", so it proves no picture with a proper pair.

Let ≤ⁿ be defined as ≤₁, but only sets with at most n points above the cut must be copied (any number of points below it).

**Theorem.** Over the order alone, all pictures with at most n + 1 points occur exactly for ≤ⁿ [Lean: `order_few`], and not all with n + 2 points do [hand]. So **copying n points is what pictures with n + 1 points need, no more and no less.**

**Theorem** [hand; numbers computed for n ≤ 9, `few.py`]. The least α that reaches everything for ≤ⁿ is ω^{s(n)}, where s(n) is the number of unordered rooted trees with at most n nodes:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| s(n) | 1 | 2 | 4 | 8 | 17 | 37 | 85 | 200 | 486 |

*Proof.* Put ω^k for the first point with last exponent k and ρ(k) for its reach: ω^k reaches ω^k + ρ(k). For a forest F let o(F) be the least last point of a copy of F in the points > 0. A point θ + ω^k sees in its reach the pictures "root and F" with |F| < n; they are available below it iff o(F) ≤ ρ(j) for some j < k. So ρ(0) = 0, and ρ(k + 1) is the next value o(F), |F| < n, after ρ(k). When there is none, the point reaches everything. So s(n) is 1 + the number of values o(F), F not empty, |F| < n.
Count of values. A tree with child forest G needs a root with last exponent k(G), where ρ(k(G)) = o(G). It has ρ(k) < ω^k. If a tree is followed by one with a greater exponent, it can be left out without a change of o(F). So the exponents may be taken as falling, in F and in all child forests. For two such forests o compares the sequences of exponents lexicographically: after a common beginning z, a tree with greater exponent k ends beyond (z cut at k) + ω^k, and trees with smaller exponents stay below it. By induction different falling forests have different values. Falling forests with less than n points are the unordered forests, which are the unordered rooted trees with at most n nodes, the empty forest counted. ∎

*Sharpness.* Among forests with m points the chain has the greatest value (induction). In a chain x₁ < … < x_{n+1} of ≤ⁿ the point x₁ has to reach the value of the chain with n points. This is greater than all finite ρ, so x₁ reaches everything. Hence the picture "chain of n + 1 points, then a point that x₁ does not reach" does not occur; it has n + 2 points. ∎

**What this says.** All s(n) are finite, so the places for ≤ⁿ grow only to **ω^ω**, while full copying puts the place at **ε₀**. No fixed number of points gives anything near ε₀. The strength is not in one bound after another, but in the fact that ≤₁ copies the full relation, for all numbers of points at once.

For bases with sums: every closed picture with k points needs copies of at most k − 1 points (`exactN`, any base) [Lean]. Whether fixed n already reaches large ordinals there is open (outpost 2).

## 4. A correction: how far θ + ω^a reaches

The rule in the brief and in `foothills/L` (`NOTE-4.md`, section 1; `NOTE-5.md`, 4.1), "θ + ω^a reaches θ + ω^a + a and no further", holds only for a < ω. The formula in print is

  lh(α) = α + lh(ρ₁) + … + lh(ρ_m), where ρ₁ + … + ρ_m is the last exponent of α, in falling powers of ω

(Carlson, quoted as Prop. 1.1 in Wilken, arXiv 1710.01870). Example: ω^ω reaches ω^ω + ω + 1, not only ω^ω + ω. This also follows from transitivity: ω^ω ≤₁ ω^ω + ω ≤₁ ω^ω + ω + 1; and the repo has it (`r1calc_endpoint_omegaPowOmega`). As far as I can see region L uses only that the reach is a rule by recursion on a, with reach below ω^a, so its results should stand with the right formula; the places should be corrected by lane E. `reach.py` compares the least-covering construction with the formula: 11,510 pairs in forests with at most 7 points, no difference.

## 5. The next step up: more quantifiers

- *∃* [hand]. The true ∃-statements over the order alone, or with 0, +, ω^x, follow from the list and one scheme: every finite picture that satisfies the list occurs. This scheme is where all strength of order 1 sits: over 0, + it says that all pictures are realized.
- *Decidable* [hand]. By section 1 a universal statement over the order alone with k variables is checked on the finite pictures with k points.
- *All quantifiers, a first case* [hand]. **The monadic second-order theory of (ω^ω, <, ≤₁) is decidable.** Proof: below ω^ω only limits reach further, λ = θ + ω^k reaches λ + k. So ≤₁ is given by < and the set Q of points λ + m, 1 ≤ m ≤ k. Let b_k be the type (for a fixed quantifier rank) of [λ, λ + ω^k) with Q, and s_k that of the points of [λ + ω, λ + ω^k). Then b_k is the type of 0 1^k 0^ω followed by s_k, and s_{k+1} = s_k · b_k^ω. The pair (type of 1^k, s_k) runs through a finite set by a fixed rule, so it is periodic from some place on, and the sum of all b_k^ω can be computed. ∎ (Composition of types for ordinals is Büchi's and Shelah's.)
- *Further steps of the tower* [sketch]. The same seems to work below ω^(ω^ω), ω^(ω^(ω^ω)) and so on. The type b(a) of a block [λ, λ + ω^a) is fixed by the type of the points up to ρ(a) and by the sum of b(d)^ω for d < a. Both are read off while one runs through the ordinals up to a, with a finite memory; for one more ω in the tower the memory has to hold one more function on the memory before it. So each step is decidable, but the memory grows.
- *ε₀ itself is open.* The types for the steps of the tower do not become constant: a chain x₁ <₁ x₂ <₁ … has a greatest length in each step, and "this length is even" is a monadic statement. They could be periodic. Compare region S, section 7: "a point holds a map" is the known reason for undecidability; here a point ω^a holds only a copy of what stands before it.

## For the log
- 07:36–08:10. No safeguard stop. The two modules were built with lake on the T14, because the main machine was full. Row "Fixed" of region S, `independent.py`: the fixed point is now always in the sample; the row fails `lt_e` and nothing else, with 3,000 and with 20,000 rounds.
- Dead end: a count of ordered forests (Catalan numbers) for s(n); it is only an upper bound, s(4) = 8 and not 9.
