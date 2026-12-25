# Chains for order 2 with addition: Π¹₂-CA₀ is enough

25 December 2026, Claude Opus 5.6 (subagent, lane B), claim `chains-two`. Goes on from `../compensation/NOTE.md` (lane A). No program was run. No safeguard stopped this work. Rows 33, 35, 36, 37, 38 were not touched.

C_k is the pattern of k indecomposable points in which each earlier point is ≤₂ each later one.

## Result

1. **Core(R₂⁺) is bounded exactly by the chains** [Lean, `RoadChainsTwo.core_two_lt_iff`, no hypotheses]: the core of order 2 with addition lies below Λ if and only if there are chains of each finite length below Λ. This is lane A's section 2.
2. **Π¹₂-CA₀ proves, for each single k, that C_k has a covering** [hand; source Carlson 2009, and the theorem on β₂-models from Simpson's book]. More exactly: that Carlson's generated order C_k^∞ is well-ordered, which is what lane A's lemma uses.
3. So, with lane A's lemma: **Core(R₂⁺) ≤ |Π¹₂-CA₀|** [hand]. With `type_three_rows` [Lean] and the outside theorem: **Core(R₂⁺) = |Π¹₂-CA₀| = the type of the matrices with three rows ≤ κ₃**. That is the upper half of compensation for n = 2.

## Weak points first

- The proof in section 2 is by hand. Second reading, 25 December: it holds, with a repair to law (C) (`../read-chains-two/NOTE.md`). It uses Carlson's proofs that his rules are valid (8.4, 9.3, 9.6, 10.3, 13.8) for other structures than R₂. I read these proofs: they use only the laws of Definition 5.6, the reflection of Definition 5.3, and that sums exist.
- Carlson's core is the one for his variant of ≤₁, ≤₂. That it is isomorphic to the core of the elementary relations, which our Lean has, is in print: Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686, Corollaries 0.8 and 0.9. Lane A's bound rests on it, too.
- The equality in point 3 needs the outside theorem on the matrices (`pto_eq_rowLimit`) and the comparison of definitions by reading, as before.
- The other half for n = 2, κ₃ ≤ Core(R₂⁺), is open (N:compensation-pure).

## 1. The idea

Lane A's obstacle (section 4a there): a ≤₂ b asks for copies ỹ ≤₁ a of points y ≤₁ b, and "there is ỹ that is ≤₁ all ordinals" is Σ¹₃, one step too high for β₂-models. The way out by generated structures over constants failed because a ≤₂ b, for a constant a and a new point b, can become *true* without being generated.

**True relations are not needed.** The extension lemma 14.8 (3) sends C_k^∞ into any well-ordered structure whose relations satisfy the laws and reflect. So it is enough to build *some* well-founded model with a chain C_k in it. In such a model a relation holds only if we put it there, and relations that would be true by accident play no part. For free extensions over constants the obstacle is then gone, and "good for all later extensions" becomes a statement about well-foundedness of explicit orders, which is Π¹₁.

## 2. The proof

### 2.1 Models

A **model** is a well-ordered set N with sums, closed under + (its length is indecomposable, or N = {0}), with relations ⊑₁, ⊑₂, such that

- (L) the laws of Definition 5.6 hold: partial orders, ⊑₂ ⊆ ⊑₁ ⊆ ≤; if x ⊑₁ z and x ≤ y ≤ z, then x ⊑₁ y; if x ⊑₂ z, y ⊑₁ z and x ≤ y ≤ z, then x ⊑₂ y; sources of proper relations, and targets of proper ⊑₂, are indecomposable;
- (R) x ⊑ₖ y implies x ∞ₖ y in N (Definition 5.3): copies of finite Y ⊆ [x, y) below x over finite X, for k = 2 with "z ⊑₁ y goes to z̃ ⊑₁ x"; and for k = 2 the clause upwards: a pattern over X that is covered cofinally below x is covered cofinally below y;
- (C) if a is good (see below) and x ⊑ₖ y for cofinally many y < a, then x ⊑ₖ a. (Corrected 25 December. The first version asked this for all limits a; then C(Q/N) can fail to be a model, `../read-chains-two/NOTE.md`, section 2.)

"Copy" always means covering: relations are kept, new ones are allowed.

**Fact 0.** If N is a model and C_k has a covering in N, then C_k^∞ embeds in N, so it is well-ordered. *Proof.* 14.8 (3) with N in place of R₂; in print as Lemmas 0.4 and 0.6 (3\*) of Carlson, arXiv 1104.1686. ∎

A model carries a set I of **good** points, with

- (I1) a good point is ⊑₁ every later point; if c ⊑₁ g for a good g > c, then c is good;
- (I2) each good v has a certificate, defined in 2.3.

**N ⊂\* N′** means: N is an initial segment of N′ with the same relations and I ∩ N the same, and a point of N that is not good has no relation to a point of N′ ∖ N. This is transitive.

### 2.2 Free extensions

Let N be a model, X ⊂ N finite, Q a pattern on X ∪ Y with new points Y above X, X ∪ Y closed, relations from X to Y only from good points. Define **C(Q/N)**: put Y above all of N. For z ∈ N and y ∈ Y let z ⊑₁ y iff z is good, and z ⊑₂ y iff z ⊑₂ x ⊑₂ y for some x ∈ X. Then add new points in ω steps, all above N, by a fixed list in which each task returns infinitely often:

- (A) missing sums, with the least relations (8.2); the sums above max Y get only the relations from good points;
- (D1), (D2) for a new and a ⊏ₖ b: a copy of a finite Y′ ⊂ [a, b) directly below a, with relations to all points below a as Y′ has them, and marks for k = 2 (9.1, 9.4);
- (U) for a ⊏₂ b, a and b new: if a was there at stage m and a set W was put below a after stage m, copy it over the points of stage m below a to a place directly below b (10.1);
- (U′) for c ∈ N, b new, c ⊏₂ b: if a pattern X′ ∪ W is covered cofinally below c in N, put a copy of W directly below b, with z ⊑₁ w iff z ⊑₁ b, and z ⊑₂ w iff z ⊑₂ x ⊑₂ w for some x ∈ X′. By (C) x ⊑ₖ w implies x ⊑ₖ c ⊑ₖ b, so the laws hold.

C(Q/N) is arithmetical in N. No new point is good. The laws and (C) are kept at each step (9.2, 9.5, 10.2; each step is a continuous extension, so x ⊑ₖ w for new w directly below a gives x ⊑ₖ a). Each new point has the relation ⊑₂ from points z ∈ N only through finitely many x ∈ N. (R) holds for pairs of new points, as in 14.8 (7).

Call Q **legal over N** if the laws hold at the start, C(Q/N) is well-ordered, and (R) holds for all pairs except perhaps the pairs c ⊑₁ u with c good. This is a Π¹₁ statement.

Call Q **realized over N in S** if S ⊃\* N and there are a point p ∈ S ∖ N and Y* ⊂ S above p such that X ∪ Y* covers Q.

**Lemma 1.** If Q is realized over N in a well-ordered S that satisfies (L), (C), and (R) for all pairs with target ≤ max Y*, then Q is legal over N.

*Proof.* Let f₀ be the identity on N and Y → Y*. Extend f₀ step by step to the points of C(Q/N) below max Y, keeping order, sums and relations, and keeping new points above p. Steps (A), (D1), (D2), (U) are 8.4, 9.3, 9.6, 10.3; only finitely many parameters are needed, because relations ⊑₁ from N come from good points and hold by themselves, and relations ⊑₂ from N go through finitely many x. For (U′): the pattern is covered cofinally below c, so by c ⊑₂ f(b) and the clause upwards also cofinally below f(b). The union f is increasing, so C(Q/N) below max Y is well-ordered, and with it its closure under sums. (R) for c ⊏₂ u, c ∈ N, u new: a finite Z ⊂ [c, u) goes to f(Z) ⊂ [c, f(u)), with marks to marks; copies of f(Z) below c are copies of Z. The clause upwards is (U′). ∎

The point p is needed: without it a copy "directly below f(a)" could fall into N.

**Lemma 2.** *(a)* If Q is legal over N′ and N ⊂\* N′, N ≠ N′, X ⊂ N, then Q is legal over N. So "illegal" is kept by extensions. *(b)* The pattern of one new point without relations is legal over every N.

*Proof.* (a) Lemma 1 with S = C(Q/N′) and p ∈ N′ ∖ N; the pairs c ⊑₁ u with c good are supplied by Lemma 3 below, whose proof does not use Lemma 2. (b) is clear. ∎

### 2.3 Good points

A **certificate** for v in N is an increasing sequence N₀ ⊂\* N₁ ⊂\* … of models, strictly increasing, with union {z ∈ N : z < v}, such that for each l and each Q over N_l there is l′ ≥ l for which either Q is realized above N_l in N_{l′+1}, or Q is illegal over N_{l′}. (I2) says that each good v has one, and N_l ⊂\* N.

**Lemma 3.** Let S be well-ordered, with (L), (C), (I1), (I2), and (R) for all pairs except perhaps the pairs c ⊑₁ y with c good. Then (R) holds for these pairs, too.

*Proof.* Induction on y. Let c be good, X < c and η < c, Y ⊂ [c, y) finite, y₀ = max Y. By induction (R) holds for all pairs with target ≤ y₀. Take l with X, η ⊂ N_l in the certificate of c, and Q the pattern of X ∪ Y. It is realized over every N_{l′}, l′ ≥ l, in S, with p in the certificate above N_{l′}. By Lemma 1 it is legal over all these N_{l′}. So it is realized above N_l, that is, there is a copy of Y over X below c and above η. ∎

**Lemma 4.** For every model N there is a model N⁺ ⊃\* N, N⁺ ≠ N, such that a new point v on top of N⁺ has a certificate.

*Proof.* N_{l+1} = C(Q_l/N_l) if Q_l is legal over N_l, else N_{l+1} = N_l, where Q_l runs through all patterns over all N_i, each infinitely often. By Lemma 3, C(Q/N) is a model if Q is legal. By Lemma 2 (b) the sequence grows infinitely often; leave out repetitions. N⁺ is the union. ∎

"M is a model with good points as marked, and with certificates" is: there are sets (certificates, realizations, descending sequences or arithmetical failures for the illegal Q) with an arithmetical property, and N is well-ordered. So the *existence* of a model with given arithmetical properties, over a given N, is a Σ¹₂ statement. **This replaces the Σ¹₃ statement of lane A.**

### 2.4 The chain

Work in Π¹₂-CA₀ with coded β₂-models M₁ ∈ M₂ ∈ … ∈ M_k. They agree with each other and with the truth on Σ¹₂ statements with parameters in them. For i = 1, …, k we build a model N_i with a new point x_i on top, N_i ∈ M_{i+1}, N_i ∪ {x_i} ⊂\* N_{i+1}.

**The class 𝕂_i.** All models N ⊃\* N_i ∪ {x_i} (closed under sums) in which x₁, …, x_i are good and x_h ⊑₂ v for each h ≤ i and each good v > x_h. 𝕂₀ is the class of all models. 𝕂_i ⊆ 𝕂_h for h ≤ i.

**N_i** is the union of a sequence N_{i,0} ⊂\* N_{i,1} ⊂\* … of elements of M_i ∩ 𝕂_{i−1}, starting with N_{i−1} ∪ {x_{i−1}}. At step n one task is done, and each task returns infinitely often:

- *(T1)* a finite set X ⊂ N_{i,n}, a pattern Q over X, a set D of marked points: if some N″ ∈ M_i ∩ 𝕂_{i−1}, N″ ⊃\* N_{i,n}, contains a copy of Q over X above N_{i,n} in which all points of D are good, let N_{i,n+1} be such an N″.
- *(T2)* X and Q: if Q is illegal over some N″ ∈ M_i ∩ 𝕂_{i−1}, N″ ⊃\* N_{i,n}, let N_{i,n+1} be such an N″.

**Relations to a new top.** Let v be a new point on top of N⁺ ∈ 𝕂_j, or of N_i, with a certificate. Put x ⊑₁ v iff x is good, and x ⊑₂ v iff x ⊑₂ y for cofinally many y < v, or x ⊑₂ x_h or x = x_h for some h. The laws and (C) are checked directly. A point z < v with z ⊑₁ v is always good.

**x_i has a certificate:** the sequence N_{i,n}. If Q is legal over N_{i,n}, then C(Q/N_{i,n}) is a model in M_i ∩ 𝕂_{i−1} (it has no new good points), so (T1) with D = ∅ realizes Q.

**(R) for x ⊑₂ v.**

*Case 1: x ⊑₂ y for cofinally many y < v.* For Y ⊂ [x, v) take such a y above Y in a later step of the certificate. The points of Y that are ⊑₁ v are good, so ⊑₁ y. So x ∞₂ y gives the copies. The clause upwards passes from the points y to their limit v.

*Case 2: x = x_h, downwards.* Let X < x_h and η < x_h, Y ⊂ [x_h, v), D the set of its points ⊑₁ v; they are good. Take n with X, η ⊂ N_{h,n}. The part below v is a model in 𝕂_{h−1}, it is ⊃\* N_{h,n}, and it contains Y with D good. So the Σ¹₂ statement "some N″ ∈ 𝕂_{h−1}, N″ ⊃\* N_{h,n}, contains a copy of Q above N_{h,n} with D good" is true. Its parameters are in M_h. **So it is true in M_h**, and (T1) puts a copy into N_h. Its marked points are good, so they are ⊑₁ x_h. ✓

*Case 2, upwards.* Let a pattern over X ⊂ N_h be covered cofinally below x_h; we may take one isomorphism type Q. Let (T2) treat (X, Q) at step n of the sequence for N_h. Q is realized above N_{h,n+1} in N_h, with a point p between, so by Lemma 1 it is legal over N_{h,n+1}. So (T2) found nothing: in M_h, Q is legal over every N\* ∈ 𝕂_{h−1} with N\* ⊃\* N_{h,n}. This is a Π¹₂ statement with parameters in M_h, so it is true. If v is on top of N⁺ from Lemma 4, apply it to the N_l there: Q is legal over each N_l from some l on, so it is realized cofinally below v. If v = x_i, i > h: there are cofinally many good v′ below x_i (by (T1), since Lemma 4 gives extensions with a new good point), and x_h ⊑₂ v′. ✓

*Case 3: x ⊑₂ x_h.* ∞₂ is transitive: copy the part in [x_h, v) below x_h, then all of it below x. ✓

So N⁺ ∪ {v} is again in 𝕂_j, and N_i ∪ {x_i} ∈ 𝕂_i, by Lemma 3. In the last model x_h ⊑₂ x_i for all h < i. So C_k is covered in N_k ∪ {x_k}, and by Fact 0 the order C_k^∞ is well-ordered. ∎

**What was used.** For each single k, a chain of k coded β₂-models. Π¹₂-CA₀ proves that every set lies in one (Simpson VII.7; as quoted in `../kappa-upper/NOTE.md`, 1a, with Π¹₂-CA₀ equivalent to strong Σ¹₂-DC₀). The recursions in Lemma 4 use ω hyperjumps, which Π¹₂-CA₀ allows.

**Theorem** [hand]. Core(R₂⁺) ≤ |Π¹₂-CA₀|. *Proof.* Lane A's lemma (section 3 there) with T = Π¹₂-CA₀. ∎

## 3. Checks of plausibility

- *It does not prove too much.* The lower bound (`type_three_rows` with the outside theorem) says that no theory with a smaller ordinal than |Π¹₂-CA₀| can do this for all k. The number of β₂-models grows with k, as it must.
- *n = 1 comes out right.* Without ⊑₂ there is no need for 2.4: k good points in a row are enough, by Lemma 4. Each C(Q/N) is recursive in N, so all N_l lie below the next admissible ordinal, and one hyperjump for each point is enough. This gives Core(R₁⁺) ≤ |Π¹₁-CA₀|, the known value.
- *Where addition costs a quantifier.* It is "Q is legal": over constants, free extensions with sums have lengths up to the next admissible ordinal, so well-foundedness is a real Π¹₁ condition.

## 4. The questions of the order

**(a) Directly between ordinals.** Not done, and no longer needed for the upper half. The step used is weaker: not that a point of pure R₃ carries a chain with addition, but that any well-founded model with reflecting relations does.

**(b) What must hold between consecutive points.** Section 2.4 gives an answer. x_h must be a limit of models N_{h,n} such that every marked pattern that some later model realizes over N_{h,n} is realized in N_h with good marks, and no pattern covered cofinally below x_h becomes impossible later. Limits of good points alone are not enough: they give only the row-one part.

**(c) Small k.**
- *k = 2* [sketch by hand]. Let λ₀ < λ₁ < … be the points that are ≤₁ everything later in R₁⁺, so λ₀ = 1^∞. If a <₂ b, then a is a limit of points y ≤₁ a, so a ≥ λ_ω. And b must be a limit of the chains of order 1 that occur cofinally below a, so b ≥ λ_{ω+1}. The least pair should be (λ_ω, λ_{ω+1}); that λ_ω ≤₂ λ_{ω+1} holds I checked only in outline. In the usual notation b would be ψ₀(Ω_ω·(ω+1)), the matrix (0,0,0)(1,1,1)(2,0,0)(1,1,1) [memory]. It is far below (0,0,0)(1,1,1)(2,2,2), so nothing here contradicts the conjecture.
- *A wrong turn:* b = a·ω is too small. b has to be a limit of indecomposables (Carlson 5.5, part 7).
- *k = 3:* not computed. By section 2 no k can contradict the conjecture.

## 5. In Lean

`lean/LogicUnity/CrossRepo/RoadChainsTwo.lean`, built, axioms propext, Classical.choice, Quot.sound; for every presentation of the elementary relations with addition.

| Theorem | Content |
|---|---|
| `chain_cov` | every order n ≥ 1: a finite set closed under summands with fewer than L points has a covering below the point L−1 of any chain with points 0, …, L |
| `le_cov` | orders 2, 3: a least set lies below all its coverings (from lane F's `least_add`) |
| `core_lt_chain` | orders 2, 3: each point of the core lies below the last but one point of every long chain |
| `core_two_lt_iff` | order 2: the core lies below Λ iff there are chains of each finite length below Λ |

## 6. Open

- Section 2 in Lean: 2.1 to 2.3 are combinatorics of well-founded models and could be done; 2.4 needs β₂-models or a substitute.
- κ₃ ≤ Core(R₂⁺).
- n ≥ 3: for n = 3 the last step fails, Fact 0 bounds only the generated part of the core (`../chains-three/NOTE.md`).

Page texts: `texts.py` (not applied).
