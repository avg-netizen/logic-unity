# Foothills E, fourth climb: how much must be tested for S = K

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-e4`. Lean: `RoadFoothillTest`, `RoadFoothillBlocks`, `RoadFoothillCuts` (axioms propext, Classical.choice, Quot.sound). [hand] parts have no second reader. General structures only: E and I are not treated and none of the tests was tried on them. No literature search.

S is the first stage, K the stage with parameters, as in `NOTE.md`; the ladder as in `NOTE-3.md`. Let r bound the arities.

## Overview

| Copies are closed under | Parameters to test at once | Size of the tuples to test | Ladder |
|---|---|---|---|
| nothing | – | – | may be infinite (`Tower.main`) |
| minimum, finitely many relations | a number N from relations and arities (`par_iff_few`); not from the arities alone (`Ex.main`) | **no bound**, even for one fixed language (`Blocks.main`) | bounded (`bound`) |
| medians | r (one is enough by `par_iff_one`, but then in tuples of any size) | **2r+1** (`par_iff_small`), for any number of relations | bounded for finitely many relations (`bound_median`) |

All entries are in Lean.

## 1. Medians: a test of bounded size

> **Theorem** (`par_iff_small`) [Lean]. Let copies be closed under pointwise medians, and let S exist. Then S = K iff every tuple of **2r+1** points has a copy below S that fixes its points below S.

*Proof.* Let X lie below S and Y at or above S. By the test, for r-tuples x from X and y from Y, x sees the picture of (x,y) again and again below S: at some y₁, and also at points y₂ above any given bound below S. (Here one parameter besides x is used, to go up.) Copy (X,Y) to (X′,Y′) with Y′ above all the y₁; this is possible since S is the first stage. For the parts x′, y′ of this copy choose y₂ above y′. The median of (x,y₁), (x′,y′), (x,y₂) is (x,y′). So x sees y′ as it saw y. This holds for all x and y, so Y′ is right for X. ∎

For binary relations the test has 5 points: two parameters, two points at or above S, and one parameter to go up.

## 2. Minimum: no test of bounded size

> **Theorem** (`Blocks.main`) [Lean]. There is one language, with one colour and two binary relations, such that for every k there is a well-order M_k in this language with: copies are closed under minimum; S exists; every tuple with at most k points at or above S, and **any number** of points below S, has a copy below S that fixes all its points below S; but S is not a stage with parameters.

*Construction.* First points x with places 0, 1, …, ω. Then blocks of k+1 points, with places 0, 1, …, ω. Relations: "is an x"; "in the same block"; "y is green for x", which means: the block of y comes before the place of x, and y is the green point of its block. Block n has its green point at place n mod (k+1); the last block has none. S is the first point of the last block. The last point x sees the whole last block without green, but in each block below S it sees a green point. If one point of the last block is left out, there are blocks whose green point is the one left out.

**No test of another kind, either** [hand]. Let M′_k be the same, but with infinitely many further blocks without a green point. There S is a stage with parameters (`Blocks.par` [Lean]). Yet M_k and M′_k have the same pictures of tuples with at most k points, also if the points below S are marked. For a tuple uses only finitely many places, and one can move them upwards in their order, to blocks whose green point is the same, or, for a block without green, is a point that the tuple does not use. So no property of the pictures of at most k points decides S = K among structures closed under minimum.

> **What remains true with minimum** (`par_iff_few`) [Lean]. For given finitely many relations there is N such that, whenever copies are closed under minimum, a point σ is a stage with parameters iff each tuple has a copy below σ that fixes any N chosen points of it below σ. Here σ need not be the first stage.

*Proof.* As in `bound`: if two r-tuples below σ show the same set of pictures again and again, both see every far point as their minimum does, and so in the same way. There are finitely many such sets. So finitely many parameters, one r-tuple for each set and one bound, speak for all. ∎

So with minimum the number of parameters is not the difficulty, but the size of what lies above. The size needed for a given M is finite for each failure, but nothing in the language tells it.

## 3. Medians bound the ladder (outpost 13)

> **Theorem** (`bound_median`) [Lean]. As `bound` in `NOTE-3.md`, with medians in place of the minimum.

*Proof.* As there, take steps a < c < d with the same set of pictures, such that in each place X_c lies between X_a and X_d, and X_d is either a parameter for step c or higher than that step (Ramsey). Copy X_d down to step c; X_c still lies between X_a and the copy. By medians, X_c sees each of its pictures also somewhere below T_{c+1}. Now let y be far. X_a sees y with some picture v; X_c sees v lower down, X_d sees v higher up. By medians X_c sees y with v, too. So X_a replaces X_c. ∎

Lane F's result that for whole maps closure under medians gives minima (`up_of_median`, `inf_of_up`) is not used. For finite tuples I did not find a reduction of one case to the other; section 2 shows that the two hypotheses have different consequences: M_k is closed under minimum and, for k ≥ 5, not under medians, by section 1.

## 4. Higher levels with functions (outpost 12)

> **Theorem** (`par_of_cuts`) [Lean]. Suppose that at certain clean points t the structure falls into two parts that are glued in one way only, such that the views from t to the points above are finitely many, and views from different clean points are connected by the action of a finite semigroup; and that copies respect this. **If S is clean, S = K.**

> **Corollary** [Lean and a known method]. Take a linear order with finitely many colours and finitely many total monotone functions with x ≤ f(x), given by f(x) ≤ y. For each n, let copies keep all formulas of quantifier rank ≤ n. If the first stage Sₙ exists, then Sₙ = Kₙ.

*From theorem to corollary* [hand]. For n = 0 this is `par_of_threshold`. Let n ≥ 1. Call t clean if f(u) ≤ t for all u < t and all f. This has rank 1, so copies keep it. Sₙ is clean: if x < Sₙ, take a tuple P below Sₙ whose copies all reach x, and copy P with f(max P); by monotony f(x) < Sₙ. At a clean t, the relation f(u) ≤ v holds for all u < t ≤ v, and f(v) ≤ u never does. So M is an ordered sum of its two parts, glued in a fixed way. Now let E(t,t′) be the theory of rank n of [t,t′), and V(t,y) that of [t,∞) with y named. By the composition method these are finitely many, and they compose as the theorem requires. The composition method is taken as known [memory] and is not in Lean. ∎

This confirms the expectation in `NOTE-3.md`, 4. More generally: whenever it can be said with rank ≤ n that a point is a clean cut, and Sₙ is one, then Sₙ = Kₙ. So where S < K, as for collapsing functions that still grow at S or for M_k, S is not a clean cut in this sense.

## 5. For somebody who works on a summit

- *Is the median of three copies a copy?* If so, S = K is decided by tuples with 2r+1 points, whatever the number of relations.
- *If only the minimum is:* no finite list of small pictures can suffice by itself. A proof of S = K has to say something about arbitrarily large tuples above S; a proof of S < K may need a large one. A bounded number of parameters is enough.
- *Is the structure cut cleanly at S?* Then S = K without any further look.

## 6. Left open

- Outpost 15: other closure properties of copies (near-unanimity functions with m places): size of the test and length of the ladder as functions of m.
- Outpost 16: can Sₙ = Kₙ hold for one n and fail for a larger one, and conversely?
- Whether 2r+1 is best possible was not looked at.

## For the log

26 December 2026, foothills E, fourth climb (lane E): general structures, E and I not treated. If copies are closed under medians, S = K is decided by tuples with 2r+1 points, r the greatest arity (`par_iff_small`) [Lean]. If they are closed only under minimum, no bounded size is enough, even in one fixed language (`Blocks.main`) [Lean], though a bounded number of parameters is (`par_iff_few`) [Lean]. Medians bound the ladder, too (`bound_median`) [Lean]. If S is a clean cut, S = K (`par_of_cuts`) [Lean]; with the composition method S = K at every quantifier rank for colours and total monotone functions x ≤ f(x) [that step by hand].
