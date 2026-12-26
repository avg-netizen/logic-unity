# pattern-order: do sound rules decide the order of the values of patterns?

**Result.** For N = 1 and N = 2 yes: the rules decide the order of any two values (C₁, C₂, section 6) [hand, on Lean and a complete check by program]. For every N ≥ 3 **no, not with these rules**: for N = 3 and one pair with 5 and 3 points
they prove e(A) ≤ e(P), and neither e(A) < e(P) nor equality can be derived (section 8) [hand, on a complete check by program; now also Lean, by Gemini, N:integrate-gemini-9]. The values are in fact equal, and for every N ≥ 3 there is such a pair [Lean, by Gemini, N:integrate-gemini-9; section 9]. So C_N is false for all N ≥ 3. The order of the values
itself, and row II-3 for order 3, are not touched by this. All 16,471 pairs of values of patterns with at most 4 points are decided strictly for N = 3. Nothing here is about `HardWallConverseN 3` (section 5).

e(P) = largest value of a least covering of P. P⊕• = P with an isolated point on top; e(P⊕•) = e(P) + 1.

## 1. The rules

"P ⊢ Q" means: a covering of P with largest value γ gives a covering of Q with largest value ≤ γ. So P ⊢ Q gives e(Q) ≤ e(P), P ⊢ Q⊕• gives e(Q) < e(P).
"Copy Y" means: new points in the order of Y, with the relations of Y inside and those from the points x < a to Y. After each rule
the relations are closed under the laws of patterns, which true relations satisfy.

| Rule | From P | Q | Grade |
|---|---|---|---|
| D | any | leave out a point | trivial |
| W | any | drop relations | trivial |
| R | a ≤ₖ c, Y ⊆ [a, c) | copy Y directly below a; y′ ≤ₘ a if y ≤ₘ c and m < k | [Lean] `reflect` |
| T | also a ≤ₕ d, h ≥ 2 (d may be before or after c) | copy Y directly below d; y″ ≤ₘ d if y ≤ₘ c, m < k, m ≤ h−2 | [Lean] `transfer_up` |
| T⁺ | as T | also z ≤ₘ y″ for each z < d with z ≤ₘ d, m ≤ h−1, a ≤ₘ y. In particular a ≤ₘ y″ for m ≤ h−1 if a ≤ₘ y | [Lean] `transfer_up` |
| E | last column with a parent | P[n], and P[n]⊕• | [Lean] `cov_expand` |
| S | P, Q standard matrices, Q < P | Q⊕• | [Lean] `val_lt`, `std_lt_iff` |

- **Idea of T, T⁺.** "Above all z there is a copy" is true in a, by R. As a sentence it has h blocks, so a ≤ₕ d carries it to d. For T⁺ the
  sentence speaks of all z with z ≤ₘ a at once; in d it then also applies to z = a. This is in
  `lean/LogicUnity/CrossRepo/RoadPatOrdTrans.lean` (axioms propext, Classical.choice, Quot.sound), for all N, pure or additive.
- E and S are there to save size: E follows by repeated R, and S for given matrices by E.
- The old program had D, W, R and T only for c = d.

## 2. The program

`scratch/po.cpp N K L [3]`: all patterns with at most K points, all rule steps that stay within K points, then all pairs of patterns with at most L points.
"Class" = patterns that the rules prove equal. A pair is strict if P ⊢ Q⊕•. An answer is a proof by the rules; "not compared" can mean that K is too small.
A contradiction (a class above itself, two standard matrices in one class) would show an error; none occurred.

| N, L | K | classes | pairs | strict | only ≤ | not compared | log |
|---|---|---|---|---|---|---|---|
| 1, 6 | 8 | 84 | 3,486 | 3,486 | 0 | 0 | run4 |
| 2, 4 | 6 | 58 | 1,653 | 1,653 | 0 | 0 | run2 |
| 2, 5 | 7 | 272 | 36,856 | 36,851 | 5 | 0 | run4 |
| 3, 4 | 6 | 182 | 16,471 | 16,471 | 0 | 0 | run3 |
| 4, 3 | 5 | 41 | 820 | 820 | 0 | 0 | run4 |
| 4, 4 | 5 | 496 | 122,760 | 121,629 | 782 | 349 | run4 |

- The 5 pairs "only ≤" for N = 2 are strict too [hand]. They are B(0,0)(1,1) and (0,0)B⁺(1,0), with B⁺ = B one step higher, so that a ≤₁ everything in B⁺ and a ≤₁ the last point. Two uses of R below a give B, then (0,0)(1,1), and a on top. The program would need more than 7 points.
- For N = 4, K = 5 is only one more than L = 4; the same margin left 49 pairs for N = 3 before T⁺ and 42 after it, and K = 6 left none.

**Controls** (as of stage 2; for N = 2 see section 7). N = 1: the exact values by Carlson's recurrence (`scratch/c1.py`, with `r1.py` of `patterns-matrices`) are 84 different ones for the 196 patterns with at most 6
points, as many as classes. N = 2: the arithmetic of Carlson and Wilken was **not** used. It was not needed to settle a pair, but there is no independent check of the numbers for N ≥ 2 other than that no contradiction occurred and
that the rules are proved.

## 3. The unsettled pairs, by reason

**N = 2, 4 points (5 pairs):** all have (0,0)(1,0)(2,1)(1,1), a ≤₁ b ≤₂ c, a ≤₂ d, on one side and A = (0,0)(1,1)(1,0) or an extension of it on the other. Missing was T with c after d: in A, x ≤₁ z copies the pair x, y below x; x ≤₂ y carries this to y. So A gives the
first pattern below z, and it is smaller.

**N = 3, 4 points (231 pairs at K = 5):**

| Reason | pairs |
|---|---|
| only the size: settled by the old rules at K = 6 | 145 |
| T with c ≠ d was missing (E and S were added in the same step) | 79 |
| T⁺ was missing | 7 |
| open | 0 |

The 7 have (0,0,0)(1,1,0)(2,2,1)(1,1,1), a ≤₂ b ≤₃ c, a ≤₃ d, on one side; on the other (0,0,0)(1,1,1)(1,0,0), its extensions, or (0,0,0)(1,1,0)(2,2,1)(2,1,0).
Between x ≤₃ y, T finds pairs ≤₃, but only T⁺ says that x ≤₂ holds to them.

## 4. The conjecture (N = 1, 2 proved in section 6; refuted for these rules for N = 3 in section 8, for all N ≥ 3 in section 9)

**C_N.** Let ⊢ be generated by D, W, R, T⁺ for patterns of order N. For all patterns P, Q of order N exactly one holds: P ⊢ Q⊕•; Q ⊢ P⊕•; P ⊢ Q and Q ⊢ P.

- "At most one" is proved: the rules are sound.
- **Consequence [hand].** Search for all three derivations at once; under C_N one is found. So the comparison of the values is computable. For N = 3 this is `effectiveMinimaCompare 3`, and by
  `ii3_canonical_iff` (Lean) it is the same as `ii3 3` for `canonicalAnswer 3`. It gives the order by a program, not a name for its type. For N = 2 `effectiveMinimaCompare_two` is already in Lean, by another way.
- Termination is C_N itself; no bound for the size of the search is known. In the tests K = L + 2 was enough, with the 5 exceptions above.
- Normal forms: none are known for N ≥ 2. The standard matrices are not enough (`../walls3-matrices/NOTE.md`). The classes without a standard matrix met so far contain a point a with a ≤ₘ b directly before a source b with more relations.

**State.** C₁ and C₂ are proved by hand (section 6), without normal forms. Not in Lean, read by nobody else. C_N is false as stated for every N ≥ 3 (sections 8 and 9).

## 5. What this gives for `HardWallConverseN 3`

(`HardWallConverseN 3` is proved since 25 December, without these rules: N:walls3-cover-row.) Nothing directly. The rules carry only positive information (coverings), and C₃ would decide the order of the code values. `HardWallConverseN 3` says that there are no other hard walls, and a hard wall is
defined by relations that fail. By A-R1602 the missing step is that reflection of coverings gives ≤₁; no rule here says that. A list of all values with explicit sequences below each would only name
the places where a counterexample could lie: between the supremum of the values below a value β and β itself.

## 6. Proof of C₁ and C₂ [hand]

A *step* is R or T⁺ applied to a pattern P with chosen a, c (d), Y; the old points stay. "Place" = the point directly below which the copies go (a for R, d for T⁺). "Relation" = a relation that is
written in the pattern, "true" = by the recursion for ≤₁, …, ≤_N (α ≤ₘ β iff the structure on α is a Σₘ-elementary part of the one on β). *Respect*: x < y < z, x ≤ₘ z, y ≤ₘ₋₁ z give x ≤ₘ y.

**6.1 Steps are exact.** After a step: (1) old points keep exactly their relations; (2) the copies have among themselves exactly the relations of the originals; (3) for z below the source point a: z ≤ₘ y′ iff z ≤ₘ y;
(4) T⁺, a ≤ z < d: z ≤ₘ y″ iff z ≤ₘ d, m ≤ h−1 and a ≤ₘ y; (5) for an old w from the place p on: y′ ≤ₘ w iff p ≤ₘ w (or w = p), y ≤ₘ c, m < k, and for T⁺ also m ≤ h−2.
These relations satisfy the laws, so nothing is added by closing. A law speaks of three points; with originals and a, c, d these are at most 6 points, and a step restricts to subsets. So a check of all patterns
with at most 6 points proves it for all patterns of that order (`scratch/exact.py`; N = 1: 5,187 steps, N = 2: 995,732 steps, none fails).

**6.2 The limit.** Steps commute, since they never change what is there. Let M(P) be the union of a sequence of stages from P in which every possible step is done again and again. Then:
(a) P ⊢ Q iff Q has a covering in M(P); P ⊢ Q⊕• iff it has one strictly below the last point t. (D and W can be done last.)
(b) A covering f of a stage in the ordinals extends to a covering F of all of M(P): that is soundness, one step at a time, with the old values kept. So M(P) is well-ordered. Let θ + 1 be its order type, t ↦ θ.
(c) If a ≤ₖ c, X ⊂ a and Y ⊂ [a, c) are finite, there is Y′ with X < Y′ < a and X ∪ Y′ ≅ X ∪ Y in all rows, both signs.

**6.3 Main claim.** The relations of M(P) are exactly the true ones on θ + 1. Proved below for N = 1, 2.
*It gives C_N.* P has a covering with top θ, so e(P) ≤ θ; the least covering extends to M(P) with t ↦ e(P), so θ ≤ e(P). Hence e(P) = θ. If e(Q) < e(P), the least covering of Q lies in θ and its relations are true, so they are
relations of M(P), and P ⊢ Q⊕•. If e(Q) = e(P), then P ⊢ Q in the same way, and Q ⊢ P.

The claim is proved by induction on the upper point c: below c all relations are exactly the true ones.

**6.4 No relation, then not true, row 1 (all N).** Let a ≤₁ c not be a relation. Take a stage S with a, c; by true respect c may be taken least in S. Let f be the lexicographically least covering of S in the ordinals, F its extension
to M. Suppose a ≤₁ c is true. Let X = S ∩ a, Y = S ∩ [a, c). There is a copy Y′ with X < Y′ < a and the relations of X ∪ Y. Replace Y by F(Y′) in f and keep the rest. This is a covering: if y ∈ Y had a relation to some w ≥ c, then a ≤₁ y (c is least) and y ≤₁ w
give a ≤₁ w, so a ≤₁ c by respect, a contradiction; so Y has no relations to the rest. It is lexicographically smaller. Contradiction.

**6.5 No relation, then not true, row 2 (N = 2).** Let a ≤₂ c be true and no relation. By 6.4 a ≤₁ c is a relation. S, f, F, X, Y as before. No y ∈ (a, c) has y ≤₂ c: a ≤₂ y would be true by respect, so a relation, and a ≤₂ c by transitivity.
- *Case A: some y ∈ Y has y ≤₂ w with w > c, w in S.* Then c ≤₁ w is false (respect would give y ≤₂ c). Let D = c with all d ∈ S, c ≤₁ d; D is an interval of S, D < w, and a ≤₁ y ≤₁ w. By (c) there are copies D′ of D over X above each x < a. "Above each x there is one" is Π₂ in M↾a with parameters X, so it is
  true in M↾c. Take a copy D* there with Y < D* < c. Relations from X are kept. If y ∈ Y and y ≤₁ d, then y ≤₁ c, so y ≤₁ D*; y ≤₂ d does not occur (respect, y ≤₂ c). D has no relations to points above D. So D* in place of D gives a smaller covering of S.
- *Case B: no such w.* "There is Y′ ≅ Y over X such that y′ ≤₁ u for all u > y′, for those y with y ≤₁ c" is Σ₂ and true in M↾c, so in M↾a. Then y′ ≤₁ a is true (a is a limit) and a relation. Put Y′ in place of Y. If y ≤₁ w with w ≥ c, then y ≤₁ c by respect and a ≤₁ y ≤₁ w, so y′ ≤₁ a ≤₁ w; y ≤₂ w does not occur. Again a smaller covering.

**6.6 A relation, then true, row 1.** That is (c). With 6.4 this proves the main claim for N = 1, so **C₁**.

**6.7 A relation, then true, row 2 (N = 2).** Let a ≤₂ c. As a ≤₁ c is true, it is enough: for each stage S with a, c there is a copy Y′ of Y = S ∩ [a, c) below a such that for each finite Z ⊂ a there is Z* ⊂ c with (S∩a) ∪ Y′ ∪ Z ≅ (S∩a) ∪ Y ∪ Z*
(S∩a fixed, Y′ ↦ Y). Take for Y′ the copy by R with k = 2, so y′ ≤₁ a iff y ≤₁ c. Let S′ be a later stage with Z ⊂ S′, W = S′ ∩ a, and Low = the points of W up to max(S∩a). Low is fixed; also points that were put in there later.

*Facts for b ∈ W above Low.* (i) b ≤₂ a never holds, since by (5) copies get only relations of row 1 to old points above. (ii) If b ≤₁ a and w > a, then b ≤₁ w iff a ≤₁ w. From right to left: transitivity. From left to right by induction on the steps: if b is new with place p, then p ≤₁ w, and p = a or (ii) holds for p.
If w is a copy of w₀ from a source that starts at a₀, with place d: for a₀ > b, b ≤₁ w₀ gives b ≤₁ a₀ ≤₁ d, so a ≤₁ d; the rest is (3), (4) and the claim for w₀.

*Steps that add points of W above Low.* Those with place a ("batches") and those with place p < a. For p < a with source [b, c₁):
- if b ∈ Low, then b ≤₂ p;
- if b is above Low and c₁ > a, then b ≤₁ a, so a ≤₁ c₁ by (ii). First add a batch: H = copy by R of the part of the source in [a, c₁). Then use H instead, with a instead of c₁. This gives the same pattern. So we may assume c₁ ≤ a here.

*Batches first.* Let V₁ < … < V_q be the batches in the order of their steps, with the sources Y_i as finite sets in S′. By exactness W ∪ {a} arises from W₀ = Low ∪ Y′ ∪ V₁ ∪ … ∪ V_q ∪ {a} by the steps with place p < a. (For v in a later batch and u put in at p, u ≤₁ v iff u ≤₁ a in both orders.)

*Image of W₀.* Build finite sets from the end, by T⁺ with a ≤₂ c, in stages after S′:
- E_{q+1} = {a}.
- If V_i came by R with a ≤₂ c_i: E_i = Y_i ∪ (copy of E_{i+1} directly below c_i, by a ≤₂ c_i). By (4) y ≤₁ the copy iff y ≤₁ c_i, which is v ≤₁ a for the point v of V_i.
- If V_i came by R with a ≤₁ c_i only, or by T⁺ with b ≤₂ a (then b ∈ Low): E_i = (copy of Y_i directly below c, by a ≤₂ c or b ≤₂ c) ∪ (copy of E_{i+1} directly below c, above it). There are no relations between the two parts, as between V_i and the later batches.

Copy E₁ directly below c. This gives sets V̂₁ < … < V̂_q < ĝ in (a, c), ĝ from the last a. The map φ₀: Low fixed, Y′ ↦ Y, V_i ↦ V̂_i, a ↦ ĝ keeps all relations in both directions:
z ∈ Low has the same relations to a copy as to the original, by (3) and (4); y ≤₁ V̂_j, ĝ iff y ≤₁ c iff y′ ≤₁ a iff y′ ≤₁ V_j, a; between V̂_i and V̂_j, ĝ by construction; row 2 does not occur except from Low, by (i) and because T⁺ gives only row m ≤ 1.

*The other steps.* Do them in their order below the images. A step with b above Low and c₁ ≤ a has source and c₁ in W ∪ {a}; the image of c₁ is ≤ ĝ, and the step below φ(p) with the image source is possible and has the same result, by exactness.
A step with b ∈ Low has b ≤₂ p, so b ≤₂ φ(p); use the same source. So φ₀ extends to W, with values below c. This is the Z* wanted. With 6.4, 6.5 and 6.6 the main claim holds for N = 2, so **C₂**. ∎

**What is used.** Soundness of R and T⁺ [Lean], 6.1 [computation, complete for N = 1, 2], the rest [hand]. T⁺ is needed exactly in 6.7. **Consequences:** the comparison of values for N = 2 by search with D, W, R, T⁺ always ends;
the order type of M(P) below its last point is e(P). C₂ contains H₂ (the values below e(P) that the rules reach are cofinal), as a part of the statement.

**6.8 C₁ also by normal forms, short.** For N = 1 a pattern is a forest in preorder. If T₁ < T₂ are neighbouring trees under the same point and both are standard, then T₂ ⊢ T₁T₂: there is n with T₁ ≤ T₂[n]; copying by R inside T₂ and then below its root puts T₂[n] in front of the whole T₂.
So T₁T₂ and T₂ prove each other, in every context, and each forest is equivalent to one with non-increasing trees at each point, a standard sequence. Two of those are equal or strictly ordered by S.

For N = 3 see section 8.

## 7. Tests of stage 3 [computation]

`scratch/pq.cpp` is `po.cpp` with weakenings generated locally and reachability by bit sets; it reproduces all earlier numbers. Logs `scratch/pq1.log`, `pq2.log`.

| N, L | K | classes | pairs | strict | only ≤ | not compared |
|---|---|---|---|---|---|---|
| 1, 8 | 11 | 485 | 117,370 | 117,370 | 0 | 0 |
| 2, 5 | 8 | 272 | 36,856 | 36,856 | 0 | 0 |
| 2, 6 | 9 | 1,481 | 1,095,940 | 1,095,939 | 1 | 0 |
| 3, 5 | 7 | 1,734 | 1,502,511 | 1,502,298 | 22 | 191 |
| 3, 5 | 8 | 1,734 | 1,502,511 | 1,502,431 | 4 | 76 |
| 4, 4 | 6 | 496 | 122,760 | 122,749 | 10 | 1 |

These are all patterns up to L points, not samples. No contradiction occurred.
- N = 2, 5 points: the 5 pairs done by hand in section 2 are now strict by program.
- N = 2, 6 points: the one pair left is again B(0,0)(1,1) and (0,0)B⁺(1,0), with B = (0,0)(1,0)(2,1)(1,1). Two copies are needed at once, more than 9 points. By C₂ it is decided.
- **N = 3, 5 points: 80 pairs are open.** They all contain one of four patterns, each with 20 pairs: (0,0,0)(1,1,0)(2,2,1)(3,1,1) followed by (3,3,0), (3,2,0) or (3,2,1), and (0,0,0)(1,1,0)(2,1,1)(2,2,1)(3,0,0).
  Only P ⊢ A is found for them, with A = (0,0,0)(1,1,1) followed by (2,2,0), (2,1,0), (2,1,1), (2,0,0) in this order; the other 19 pairs of each are with patterns near A. K is not the reason: section 8.

**Control for N = 2 by the arithmetic of Carlson and Wilken** (`scratch/cw.py`, `cmp.py`). Source: G. Wilken, *Pure Σ₂-elementarity beyond the core* (arXiv 1710.01870), Definitions 3.61, 3.62, 3.69, 3.82 and Theorem 4.2 (statements used, proofs not checked).
Each ordinal is coded by its tracking chain; order, ≤₁ and ≤₂ are read off the chains. No covering rule is used. What had to be transferred:
- only ordinals below Γ₀. There the index sequences have length at most 2, the function χ is 0 on all indices, and the operators are μ_ε = ω^ξ and λ_ε = ε·ξ + ζ for ε = φ(ξ, η) in Veblen form (own computation from their Definitions 2.42, 2.45, 3.6);
- only patterns with one root, since such a covering lies in one ≤₁-component; and none with a ≤₂ b ≤₁ c, a ≤₂ c, whose values start at Γ₀;
- their recursion is the one here with rows ≤₁, ≤₂ (`RnWilken313.presents_rows`).

The program lists all chains up to a size and takes the least covering in this list. So its values are upper bounds, exact only if the list is long enough. It reproduces the values named in the paper: ε₀·ω <₂ ε₀·(ω+1), the reach of ε_ω, φ(2,0)·ω² with two successors.
- **Up to 4 points: 38 patterns, 22 different values, 22 classes; all 703 pairs agree** (659 strict, 44 equal). Patterns for which the list holds no covering are left out.
- **Up to 5 points: 151 patterns, 55 different values, 55 classes; all 11,325 pairs agree** (`cw5.log`, lists up to cost 8, then `cw_all.py`, log `cw_all.log`). For four patterns the list was too short and gave a value that was too high, so pairs with them differed at first:
  (0,0)(1,0)(2,1)(2,0)(1,1), (0,0)(1,1)(2,0)(2,0), (0,0)(1,0)(1,1)(2,0)(2,0), (0,0)(1,0)(2,1)(3,0)(1,0). For these a lower covering, by a chain of cost 10, was found by hand and is checked by the program. I looked for longer chains only where the first comparison differed, so for these four the control is weaker:
  it shows that a covering exists where the rules put the value, not that there is none below. 32 further patterns were not reached and are not compared.

## 8. N = 3: the rules are not complete [hand, with a complete check by program]

P = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0): p₀ ≤₂ p₁ ≤₃ p₂ ≤₂ p₄, p₀ ≤₃ p₃, p₂ ≤₁ p₃, order p₀ < … < p₄. A = (0,0,0)(1,1,1)(2,2,0): a₀ ≤₃ a₁ ≤₂ a₂.

**Theorem.** P ⊢ A (by p₁, p₂, p₄). Neither P ⊢ A⊕• nor A ⊢ P can be derived with D, W, R, T⁺, with any number of points. So C₃ is false for these rules.

Steps are exact for N = 3 too (6.1; `scratch/exact3.cpp`, all 89,433 patterns with at most 6 points, 27,549,868 steps, complete). So 6.2(a) holds, and it is enough to look at stages. Facts from 6.1 for row 3:
a new point is never ≤₃ an old one; an old z is ≤₃ a copy y′ only if z is below the source and z ≤₃ y. A new y′ is ≤₂ an old w only by R with a ≤₃ c, y ≤₂ c and a ≤₂ w or a = w.

*(T) Triples.* Let the top t of a pattern be no ≤₃-target, and let there be no u ≤₃ v ≤₂ w with w < t. This stays so after each step. Take a new triple with w < t. If w is a copy of y: u ≤₃ v (or their originals) with v ≤₂ y is an old triple with y < c ≤ t; or, by (4), v ≤₂ d with a ≤₃ d, then d is a target, d < t, and u ≤₃ v ≤₂ d is old.
If v is a copy and w is old: the original of v is ≤₂ c with a ≤₃ c, so c < t, and there is an old triple with c. Targets: a new point is never ≤₃ t.
P satisfies (T): its only ≤₃ are p₁ ≤₃ p₂ and p₀ ≤₃ p₃, and only p₂ ≤₂ p₄. A⊕• covered would be a triple below the top. **So P ⊬ A⊕•.**

*A ⊬ P.* A satisfies (T). Let M be a stage from A.
1. *If u ≤₃ v ≤₂ t = a₂, then u = a₀, v = a₁.* A new v ≤₂ t would come by a ≤₃ c, y ≤₂ c from a triple below t; a new u is never ≤₃ an old v.
2. *a₀ ≤₁ every point above it.* True in A; a copy above a₀ from a source point a ≥ a₀ gets it from (3), (4), and one from a < a₀ is put at some d > a₀ by T⁺ and gets it from (4).
3. *(G) No q with a < q < c, a ≤₃ c, q ≤₂ c.* True in A. For a step from a source point s: if q is new and c old, then s ≤₂ c, a < s, an old case, or s = c, and then a ≤₃ c is a triple with the target of s. If c is a copy of y (a < s, a ≤₃ y): q new or q < s gives an old case; s ≤ q < d gives s ≤₃ d, s ≤₂ y by (4), so (a, y, s) is an old case, or s = y and a ≤₃ s ≤₃ d is a triple.
4. *(J) If q = a₀, or q < a₀ and q ≤₂ a₀, there are no z < q ≤ y with z ≤₃ y.* True in A. Let it fail first after a step from s.
   - q old. Then y is a copy of y₀, z < s, z ≤₃ y₀. If q ≤ y₀, it failed before. If not, s ≤ y₀ < q < d and s ≤₂ d. If d ≤ a₀, then q ≤₁ d and respect gives s ≤₂ q, so s ≤₂ a₀; if d > a₀, then a₀ ≤₁ d by 2 and respect gives s ≤₂ a₀. So z < s ≤ y₀ was a failure before.
   - q new, a copy of q₀. Then s ≤₃ c, q₀ ≤₂ c, and s = a₀ or s ≤₂ a₀. If z is old, z < s and s ≤ y or s ≤ y₀, a failure before with s. If z is a copy of z₀, then s ≤ z₀ < q₀ < c with s ≤₃ c, q₀ ≤₂ c, against (G).
5. A covering of P in M: p₁ ≤₃ p₂ ≤₂ p₄ and (T) give p₄ = t, so p₁ = a₀, p₂ = a₁ by 1. Then p₀ < a₀ < p₃ and p₀ ≤₃ p₃, against (J). ∎

**The other three open pairs** of section 7 (P ending in (3,2,0), (3,2,1), and (0,0,0)(1,1,0)(2,1,1)(2,2,1)(3,0,0)) behave the same way in the test `scratch/stage.cpp`: random stages up to 150 points, 2,340 for each direction and pair, no derivation in either direction. No proof written for them.

**What fails in the proof for N = 2, and what would replace it.** By the theorem the main claim 6.3 cannot hold for both M(P) and M(A). The place is p₁. It is ≤₂ p₄, so p₃ has copies cofinal below p₁: p₁ is a limit of points δ with p₀ ≤₃ δ. The rules do not say that p₀ ≤₃ p₁.
- *If p₀ ≤₃ p₁ is true*, then p₀ ≤₃ p₁ ≤₂ p₂ is an A strictly below p₄, so e(A) < e(P). Then a true relation is missing in M(P) (step 6.5 for row 3), and a new rule "limit of ≤₃-successors" would settle this pair.
- *If e(P) = e(A)*, then p₀ ≤₃ p₁ is false in the least covering of P, for the same reason, although p₁ is a limit of ≤₃-successors of p₀.

For rows 1 and 2 the set of ≤ₘ-successors of a point is closed under limits. For row 3 I have no proof and no counterexample: if z ≤₃ δᵢ and the δᵢ tend to δ, a Π₂ statement true in δ need not hold in the δᵢ, unless δᵢ ≤₁ δ. In P the copies of p₃ have no ≤₁ to p₁, since p₃ has none to p₄.
So the next question is: **are limits of ≤₃-successors that have a ≤₂-successor themselves ≤₃-successors?** Yes gives a new sound rule. No would need a rule that produces P from A. This says nothing on row 33.

**Answer (25 December, N:check-limit-three): no.** There are a < β < γ with β a limit of ≤₃-successors of a, β ≤₃ γ (so β ≤₂ γ), and not a ≤₃ β, in the pure structure and in the one with addition
(`rowThree_limit_with_rowThree_succ_false_all` [Lean, by Gemini, second reader N:check-limit-three]). So the relation p₀ ≤₃ p₁ may not be added at the same points as a law. The pair (A, P) was not decided by this.

## 9. All N ≥ 3: refuted, and the pairs of section 8 are equal [Lean, by Gemini, statements compared, N:integrate-gemini-9]

- **The four pairs of section 7 have equal values:** e(P) = e(A) for each, in every presentation, pure or with addition (`GeminiPatOrdPairPA.canonicalValue_three_all_four_pairs`, `hasCoverTop_P1_iff_A1` and so on). So the second case of section 8 holds: p₀ ≤₃ p₁ is false in the least covering of P.
- **None of the four can be decided by D, W, R, T⁺** (`GeminiPatOrdFourPairs.all_four_pairs_undecided_by_DWRT`). This contains the theorem of section 8 and the three pairs that had only a random test. The same file proves (T) and (Re) for the relations after a step, for all N and all sizes (`stepRel_trans`, `stepRel_respect`).
- **For every N ≥ 3** there are patterns Q_N with t+5 and B_N with t+3 points, t = ⌊(N−3)/2⌋, with equal values, Q_N ⊢ B_N, and neither Q_N ⊢ B_N⊕• nor B_N ⊢ Q_N (`GeminiPatOrdRefuteAllCN`: `canonicalValue_QN_eq_BN`, `QN_covers_BN`, `QN_not_strict_BN`, `BN_not_covers_QN`).
- **The new sound rule** (`limit_source_reflection`; for higher rows `limit_source_reflection_tower`): if a₀ ≤ₘ a₁ ≤₁ a₂, m ≥ 3, there is, above any bound below a₀, a point p₀ < a₀ with p₀ ≤₂ a₀, such that a₀ and every d with a₀ ≤₂ d are limits of ≤ₘ-successors of p₀. This is what was missing in P.
- **Derivations in any order:** the theorems above speak of stages by R and T⁺ and one covering at the end. That D and W can be done last (6.2(a)) is now in Lean, with the rules as in section 1 and closure under the laws (`RoadPatOrdNotCN.derives_iff_covered`), and with it the full statement that C_N is false for N ≥ 3 (`not_CN`; N:walls3-cover-row).
- **Open:** whether the rules with the new one are complete, for N = 3 or any N ≥ 3. (Later on 25 December: for N = 3 a pair with equal values, P\* with 7 and B\* with 4 points, P\* ⊢ B\*; if B\* ⊢ P\* fails, which is not proved, the rules are incomplete also with the new one; N:integrate-gemini-12, section 1. Evening: this is proved, `GeminiPatOrdLSRRefute.BStar_not_derivesLSR_PStar`, so for N = 3 the rules with the new one are incomplete [Lean, by Gemini, statements compared, N:integrate-evening].) So a program that compares the values for N ≥ 3 is not given. H_N (blocked row 33) is neither proved nor refuted; that C_N implies it helps for N ≤ 2 only.
- **The threshold** (`limit_closure_threshold_iff`): a limit β of ≤ₘ-successors δ of a with δ ≤ᵣ β is always a ≤ₘ-successor of a if and only if m ≤ r + 2 (r ≤ m, m ≥ 2; r = 0 means no condition). So for ≤₃ the condition δ ≤₁ β is enough, as guessed above, and for ≤₄ it is not.
