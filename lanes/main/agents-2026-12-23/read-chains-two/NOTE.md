# Second reading: Core(R₂⁺) ≤ |Π¹₂-CA₀|

25 December 2026, Claude Opus 5.6 (subagent, lane D), claim `read-chains-two`. Read: `../chains-two/NOTE.md`, section 2 (lane B), and `../compensation/NOTE.md`, sections 2 and 3, the Lemma (lane A). Read against T. Carlson, *Patterns of resemblance of order 2* (author's file of 16 October 2008) and *Categoricity for patterns of order 2* (arXiv 1104.1686). The aim was to refute the proof.

## Verdict

**The proof holds, with one repair to a definition.** I found no gap that is left open. So, by hand and read twice: Core(R₂⁺) ≤ |Π¹₂-CA₀|, and with `type_three_rows` [Lean] and the outside theorem on the matrices, equality.

- *The repair:* law (C) in 2.1 is false for some free extensions as it is written. It must be asked at good points only (section 2). Nothing else changes.
- *One weak point goes away:* that Carlson's variant of ≤₁, ≤₂ has the same core as the elementary relations is in print (section 6).

**What this verdict does not cover.** It is one reader, by hand; both readers are the same model, so they can share a blind spot. The two theorems on β₂-models are quoted from papers that quote Simpson's book. I did not judge the sketch for k = 2 (chains-two, 4c); nothing rests on it. I did not judge the theorem on |Π¹₃-CA₀| in `compensation`, which is no longer needed.

## Step by step

| Step | Verdict | Reason or repair |
|---|---|---|
| Fact 0 (Carlson's rules in other structures) | holds | section 1; it is in print |
| 2.1 Models, law (C) | **holds with a repair** | section 2 |
| 2.2 Rules (A), (D1), (D2) | holds | sums exist in N; the laws follow as in 9.2, 9.5 also with an infinite part below |
| 2.2 Rule (U) | holds, wording to be completed | section 3: a must be there at stage m |
| 2.2 Rule (U′), not in Carlson | holds | section 3; same rule as (U) |
| 2.2 ⊑₂ from N through finitely many points | holds | section 3 |
| 2.2 "legal" is Π¹₁ | holds | C(Q/N) and (R) arithmetical in N, well-order Π¹₁ |
| Lemma 1 | holds | section 4 |
| Lemma 2 | holds | (a) uses Lemma 3, whose proof uses Lemma 1 only; no circle. (b) needs the repair |
| Lemma 3 | holds | section 4 |
| Lemma 4 | holds | with the repair; (I2) uses that the sequence grows, by Lemma 2 (b) |
| 2.4 𝕂 is Σ¹₂ | holds | section 5 |
| 2.4 Relations to a new top | holds | laws checked one by one; law 7 for x = x_h uses the condition of 𝕂 |
| 2.4 Certificate of x_i | holds | |
| 2.4 Cases 1, 2 down, 2 up, 3 | hold | section 5 |
| 2.4 One k at a time | holds | section 5 |
| Lane A, section 2 | holds | also `core_two_lt_iff` [Lean] |
| Lane A, section 3, Lemma | holds | section 6 |
| Carlson's variant against the elementary relations | holds | section 6; in print |

## 1. Carlson's proofs in other structures

Used of R₂, proof by proof:
- 8.4: laws 4 and 6, and that sums exist (4.5).
- 9.3, 9.6: the first clause of ∞₁, ∞₂ and finite closed supersets (2.5), which exist in any well-order with sums; 9.6 also law 4.
- 10.3: the second clause of ∞₂, and law 6.
- 13.8: that the structure induced on a finite closed set is a pattern, so the laws.
- 14.8 (3): only these.

Nowhere is it used that all ordinals are there, that a relation holds as soon as it reflects, or that something is least. Those enter in 14.8 (6), (8) and 14.9, which Fact 0 does not use.

Carlson says the same himself. Lemma 0.4 of arXiv 1104.1686: "Every generating rule is cofinally valid in B", for every structure B with laws, reflection and total sums; its proof begins "The only properties of R₂ used … are the preliminary properties we have assumed of B". Lemma 0.6, 3\*, is Fact 0. This should be cited.

One detail: N_k ∪ {x_k} is not closed under sums. Close it, or take C_k in N_{k+1}.

## 2. The repair: law (C)

**Counterexample to the text.** Let N be a model without top in which some x is ⊑₂ cofinally many points. Such N occur: N₂ before x₂ is put on top (x₁ ⊑₂ all later good points). Let Q be one new point y without relations. In C(Q/N) the point y is the limit of N, and (C) asks for x ⊑₂ y. The construction does not put it. So C(Q/N) is not a model in the sense of 2.1, although Q is legal, and Lemma 4 fails as written.

**Repair.** Replace (C) by

> (C′) if c is good and x ⊑ₖ y for cofinally many y < c, then x ⊑ₖ c.

- *It is enough.* (C) is used in one place, in (U′): c ∈ N, b new, c ⊏₂ b, a pattern covered cofinally below c. There c is good, because it has a relation to a new point. For (U), with a new, the statement "x ⊑ₖ w implies x ⊑ₖ a" comes from the construction, not from (C).
- *It is kept.* No new point of C(Q/N) is good. For a new top v it holds by the definition of the relations to v. It passes to unions and initial segments.
- For k = 1 it follows from (I2): if x ⊑₁ y with x in N_l and y outside, then x is good.

## 3. The rules

**(U) and (U′) are one rule.** Let a ⊏₂ b, b new. Let P be the points below a at a stage at which a was already there (for (U′): a = c ∈ N, P = N below c), and W a finite set above P and below a, P ∪ W closed (for (U′): a pattern over a finite X′ ⊂ P, covered cofinally below c). The copy W\* goes directly below b, with, for every point z that is there:
- z ⊑₁ w\* iff z ⊑₁ b;
- z ⊑₂ w\* iff z ⊑₂ p ⊑₂ w for some p in P (in X′);
- inside W\* as in W, and nothing from W\* to points ≥ b.

*The laws.* The key is (F): p ⊑ₖ w implies p ⊑ₖ a, so p ⊑ₖ b.
- ⊑₂ ⊆ ⊑₁: z ⊑₂ p ⊑₂ b, so z ⊑₁ b.
- Transitivity: for z ⊑₂ w\* ⊑₂ w′\* use that P ∪ W is transitive; the rest is direct.
- Law 6: from z ⊑₁ b, and from z ⊑₁ y with y ≥ b also z ⊑₁ b.
- Law 7: let z ⊑₂ w\*, t ⊑₁ w\*, z ≤ t ≤ w\*. If t is old, then t ⊑₁ b and z ⊑₂ b, so z ⊑₂ t. If t = t₀\*, then p ⊑₂ w and t₀ ⊑₁ w give p ⊑₂ t₀.
- Indecomposability: the least element of W is indecomposable, and components of W lie in P ∪ W.

No minimal liftings are needed. **"a was already there at stage m" must be said:** without it (F) fails, and the laws fail. My first test program had this mistake and found a violation of law 7.

[computation] `scratch/rules.py`: 12,000 random starts, indecomposable points only, N replaced by a finite part; 73,905 applications of (D1), (D2), (U) with these formulas; all laws, (F), and (I1) held. (U′) itself is not in the test, since it needs an infinite N.

**Finitely many sources.** Each new b has a finite F_b ⊂ N such that z ⊑₂ b iff z ⊑₂ x ⊑₂ b for some x ∈ F_b (z ∈ N). At the start F = X. A copy made by (D) or (U) takes F of its original, one made by (U′) takes X′, and sums have no ⊑₂. Relations ⊑₁ from N to new points come exactly from the good points, at every step.

**(R) for new pairs**, second clause for (a, b): choose a stage m with a, b, X there. A set Y of the cofinal family that lies beyond the points of stage m below a consists of points put in later, so (U) copies it.

## 4. Lemmas 1 to 3

**Lemma 1.** The induction needs a stronger statement than the one written: *each f on stage m that is the identity on N, keeps order, sums and relations, and sends new points above p, extends to the next stage with the points put below a above any given bound below f(a).* This is Carlson's "cofinally valid" and passes to compositions and restrictions (6.4). With it:
- (D): apply (R) to f(a) ⊑ₖ f(b) with X = the images of the finitely many new points below a, the finite sets F, the bound, all closed under summands. Relations ⊑₁ from N hold by (I1).
- (U): the images of W can be chosen cofinally below f(a), so by the second clause cofinally below f(b). Then z ⊑₁ b gives f(z) ⊑₁ f(b), so f(z) ⊑₁ f(w\*) by law 6.
- (U′): the pattern is covered cofinally below c in N, so in S, since N is an initial segment; c ⊑₂ f(b) in S.
- Copies stay above p since p < f(y) for each new y.

*In the limit.* The maps extend each other and each is strictly increasing on its stage, so the union is strictly increasing on the points ≤ max Y. This part is well-ordered; the whole order consists of finite sums over its indecomposables, so it is well-ordered, too (ACA₀). All targets used are ≤ max Y\*, as claimed, because points above max Y are sums and receive relations only from good points.

*The laws at the start* also follow: if x ⊑₂ y in Q, z is good and x < z, then in S z ⊑₁ y\*, so x ⊑₂ z in S, and so in N.

**Lemma 3.** The induction is on y for all good c at once, and the statement is arithmetical, so ACA₀ allows it. Lemma 1 is used with targets ≤ y₀ = max Y < y only, for which (R) is the hypothesis of the induction. The point p is in N_{l′+1} ∖ N_{l′}, so below c. No circle.

## 5. The chain

**Complexity.** "N ∈ 𝕂_i" says: there are sets (certificates, realizations, witnesses for "illegal") with an arithmetical property, and N is well-ordered. "Illegal" is Σ¹₁ and occurs positively. "Legal" does not occur in the definition: a certificate asks "realized or illegal". So 𝕂 is Σ¹₂. That certificates for all good points form one set needs a choice for countably many Σ¹₂ or simpler conditions; it is available, and for N_i the choices can be made inside M_i by index.

**Parameters.** N_{i−1} ∪ {x_{i−1}} is arithmetical in (a code of) M_{i−1}, truth of Σ¹₂ formulas in M_{i−1} being arithmetical in the code. So it lies in M_i. The parameters of the reflected statements are N_{h−1}, x₁, …, x_{h−1}, N_{h,n}, X, Q, D, all in M_h.

**Case 2, downwards.** The part below v lies in 𝕂_{h−1}, since 𝕂_j ⊆ 𝕂_{h−1} for j ≥ h − 1, and it is ⊃\* N_{h,n′} for every step n′ at which the task is treated. So the task succeeds.

**Case 2, upwards.** Q is realized over N_{h,n+1} in N_h, with a point between, so legal there by Lemma 1. If (T2) had found something at step n, Q would be illegal over N_{h,n+1}. So the Π¹₂ statement "legal over every N\* ∈ 𝕂_{h−1}, N\* ⊃\* N_{h,n}" is true in M_h, so true. An arbitrary certificate N_l of v has members in 𝕂_{h−1} from some l on: as soon as N_l contains x_h it contains N_{h,n}, and the conditions of 𝕂 pass to initial segments. For v = x_i the certificate N_{i,n} serves as well; the detour through good v′ is right, but not needed.

**Case 3.** Copy the part in [x_h, v) over X and the part in [x, x_h), then all of it below x. Marks: a point of [x, x_h) that is ⊑₁ v is good, so ⊑₁ x_h.

**Lemma 4 inside M_i.** That N⁺ exists is a Σ¹₂ fact with parameter N, proved outside with ω hyperjumps (Σ¹₂ induction, which Π¹₂-CA₀ has). So it is true in M_i.

**Does it prove too much?**
- *Weaker models.* Case 2 uses in both directions that a true Σ¹₂ statement with parameters in M_h is true in M_h. For β-models only Σ¹₁ is available, and both directions stop. No other step uses more than Σ¹₁ agreement and ω hyperjumps.
- *One model for two points.* x₂ needs N₁ as a parameter, and N₁ is not in M₁. So k points need k models.
- *All k at once.* That needs "for all k there is a chain of k models", an induction on a formula beyond Π¹₂. So the proof does not give the well-foundedness of all C_k^∞ together, as it must not: that would give |Π¹₂-CA₀| in Π¹₂-CA₀.
- *Order 1.* The same proof without 2.4 gives |Π¹₁-CA₀|, the known value.
- *k = 2 and the least pair.* The proof gives x₁ and x₂ as limits of good points, x₂ far above x₁. The conditions in chains-two, 4c (a is a limit of points ⊑₁ a, and b of the chains found below a) hold for it, so there is no conflict. The proof gives no small pair; it does not claim to.

## 6. Lane A's lemma, and the variant of the relations

**The Lemma.** T needs: Fact 0 (ACA₀), and that C_k^∞ is one fixed computable order. The order is computably enumerable with decidable comparison (15.1, 15.2), so computable. Its type is < |T| for each k. By 14.9 and 14.10, used in the metatheory only, it is an initial segment of R₂ that contains the least copy of C_k. With section 2 there, or `core_two_lt_iff`, the core lies below the supremum over k. Single k are enough. *Holds.*

**The variant is in print.** Carlson, arXiv 1104.1686: for a structure B with laws and reflection, with arithmetic part an initial segment of the ordinals, and with long finite ≤₂-chains, the core of B is isomorphic to the core of his R₂ (Corollary 0.8); the elementary version satisfies this (Corollary 0.9). `../conflict-links/NOTE.md`, section 1, already has this. So weak point 2 of `chains-two` and the first reading in `compensation` are [literature], not open.

*Check of 0.9* [hand]. Let α <₂ β be elementary.
- Being a limit is Π₂, so β is a limit because α is one.
- "y ≤₁ β" is, for a limit β, "y ≤₁ z for all z ≥ y below β". So "there is a copy with these marks" is Σ₂ and goes down to α, and there the marks say ỹ ≤₁ α.
- "Cofinally many Y cover the pattern over X" is Π₂ and goes up.

**β₂-models.** Used: Π¹₂-CA₀ proves that every set lies in a coded β₂-model. Quoted in `../kappa-upper/NOTE.md`, 1a, from papers that quote Simpson VII.7.4 and state that strong Σ¹₂-DC₀ and Π¹₂-CA₀ are equivalent. For order 2 no conservation theorem is needed. I did not open the book.

## 7. For the texts

`texts.py` (not applied): the repair and the citations for `chains-two/NOTE.md`, and the page texts of `chains-two/texts.py` with "read twice" in place of "no second reader". Apply it instead of that file.
