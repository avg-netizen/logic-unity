# Pure patterns of resemblance of order 3: minimal coverings are exact

25 December 2026 · Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft. It has not been sent to anyone**; the user decides whether it goes out.

For a reader who knows Carlson's and Wilken's papers on patterns of resemblance. The proof is given in full and does not need the Lean files. It was found by sessions of language models and checked in Lean 4 with mathlib. No person outside the project has read it.

**Grades.** [Lean]: proved in our Lean files; the names are in section 9. [source]: read in a text that we opened. [hand]: our own argument on paper.

## 1. The result

R₃ = (Ord; ≤, ≤₁, ≤₂, ≤₃) is the pure structure, without addition, with the relations defined together by recursion on β:

> α ≤ₖ β if α ≤ β and (α; ≤, ≤₁, ≤₂, ≤₃) is a Σₖ-elementary substructure of (β; ≤, ≤₁, ≤₂, ≤₃).

These are the standard relations, not the changed ones that Carlson proposes for higher orders (section 10).

A *pattern of order 3* is a finite respecting forest in Wilken's sense, with one more relation: a nonempty finite linear order with reflexive and transitive relations ≤₃ ⊆ ≤₂ ⊆ ≤₁ ⊆ ≤, such that x ≤ₖ y ≤ₖ z and x ≤ₖ₊₁ z give x ≤ₖ₊₁ y, for k = 0, 1, 2 (≤₀ is ≤).

A *covering* of a pattern P is a strictly increasing map f from P into the ordinals that keeps the relations: x ≤ₖ y gives f(x) ≤ₖ f(y). New relations may appear. It is *exact* if none appears, that is, if f is an isomorphism onto its image. It is *minimal* if no covering g ≠ f has g(x) ≤ f(x) for all x. Below every covering there is a minimal one, since the ordinals are well-ordered and P is finite.

> **Theorem 1** [Lean]. Every minimal covering of a pattern of order 3 in R₃ is exact.

> **Corollary 2** [Lean]. Every pattern of order 3 is isomorphic to a finite set of ordinals in R₃. The copy can be taken minimal among all coverings, and below any given covering.

Say that an ordinal H is *passed* if u ≤₁ y for some u ≤ H < y. The *core* is the set of all members of isominimal sets, that is, of finite sets of ordinals that have no other isomorphic copy pointwise below them.

> **Theorem 3** [Lean]. (a) The ordinals that are not passed are exactly the largest points of images of minimal coverings. (b) The supremum of the core is the least ordinal that is ≤₁ every later one.

**Not proved: uniqueness.** We do not know whether two minimal coverings of the same pattern of order 3 agree, that is, whether there is a pointwise *least* one. We also do not know whether the core is an initial segment of the ordinals.

## 2. What is used about ≤ₖ

Letters a, b, x, z, … are ordinals here. "In β" means in the structure (β; ≤, ≤₁, ≤₂, ≤₃). Whether x ≤ₖ y holds is the same in every β above x and y. So for given finitely many ordinals "the pⱼ have the relations of such and such a pattern" is a formula without quantifiers.

- **(L1)** Each ≤ₖ is a partial order, and ≤ₖ₊₁ ⊆ ≤ₖ.
- **(L2) Coherence.** If a ≤ y ≤ₖ z and a ≤ₖ₊₁ z, then a ≤ₖ₊₁ y, for k = 0, 1, 2. *Proof.* Let ∃u ψ(u) be Σₖ₊₁ with parameters below a. If ψ(u) holds in y for some u, it holds in z, since y ≤ₖ z and ψ is Πₖ. So ∃u ψ holds in z, hence in a. If ψ(u) holds in a, it holds in z, since a ≤ₖ z, and hence in y. For k = 0, ψ has no quantifiers. This case reads: a ≤ y ≤ z and a ≤₁ z give a ≤₁ y.
- **(L3) Limits.** If a <₁ b, then a > 0 is a limit: "there is a point above v" goes down from b to a, for v < a. If a <₂ b, then b is a limit too: "for each v there is a larger point" goes up.
- **(L4) Closure.** Let x < b, b a limit, k ∈ {1, 2}, and x ≤ₖ z for cofinally many z < b. Then x ≤ₖ b. *Proof for k = 2.* If ∃u∀v ψ holds in b, then with the same u it holds in some z < b with x ≤₂ z above u, hence in x. If it holds in x with u, then ∀v ψ(u) holds in cofinally many z, so in b. The case k = 1 is similar. *For k = 3 this argument fails.*
- **(L5)** If a <₃ b, then b is a limit of ordinals z with z ≤₁ b. *Proof.* Consider "for each q there is z > q such that z ≤₁ y for all y > z", a Π₃ sentence. It holds in a: for q < a the statement on q is Σ₂ and holds in b with z = a, since a ≤₁ y for a < y < b by (L2). So it goes down by a ≤₂ b. By a ≤₃ b the whole sentence goes up to b, and (L4) turns "z ≤₁ y for all y < b" into z ≤₁ b.

A word on the method. "There are p₁, …, pₘ with these relations to each other and to given x₁, …, xₙ, above q" is Σ₁. If one adds "and pⱼ ≤₁ z for all z > pⱼ" for some j, it is Σ₂; in a limit β the addition says pⱼ ≤₁ β, by (L4).

## 3. Set-up for the proof of Theorem 1

Let P be a pattern of order 3 and f a minimal covering. **Write x′ for f(x).** Letters a, b, c, i, j, t, x, y are now points of P. The relations between them are those of P, and those between x′, y′ are those of R₃. So i ≤ₖ j gives i′ ≤ₖ j′. The laws (L1) and (L2) hold on both sides. *Nothing else is used about P.*

**How each step ends.** We define a new map G on P with G(x) ≤ x′ for all x and G(x) < x′ for one x, and show that G is a covering. This contradicts minimality.

**Choice of b.** Suppose for some k and some a the map f makes a relation of row k at a that is new. Let b be the *least* point of P with a′ ≤ₖ b′ but not a ≤ₖ b. Then a < b, and for i < b, a′ ≤ₖ i′ gives a ≤ₖ i. Write I for the set of points i with a ≤ i < b.

## 4. Rows one and two

**Row one.** Let a′ ≤₁ b′ be new, b least. For i ∈ I we have a′ ≤₁ i′ by (L2), so a ≤₁ i. No i ∈ I is ≤₁ a point j ≥ b: otherwise i ≤₁ b, hence a ≤₁ i ≤₁ b. By a′ ≤₁ b′ there is a copy of the points i′ (i ∈ I) below a′, with the same relations to each other and to the x′, x < a. Let G move I to this copy and leave the rest. No relation leads from I to the points that stay above it, so G is a covering, and G(a) < a′. Contradiction.

**Row two.** Let a′ ≤₂ b′ be new, b least. By row one, a ≤₁ b.

1. *If i ∈ I and i ≤₁ b, then a ≤₂ i.* For i′ ≤₁ b′ and a′ ≤₂ b′ give a′ ≤₂ i′ by (L2).
2. *If i ∈ I and b ≤₁ j, then not i ≤₂ j.* Otherwise i ≤₂ b by (L2), and a ≤₂ i by 1, so a ≤₂ b.

*First case: no i ∈ I is ≤₂ a point j ≥ b.* The points i′ (i ∈ I) are places in b′ with their relations to each other and to the x′, x < a, and with i′ ≤₁ z for all later z whenever i ≤₁ b. This is a Σ₂ statement. So by a′ ≤₂ b′ there are such places pᵢ below a′, and pᵢ ≤₁ a′ whenever i ≤₁ b. Let G(i) = pᵢ on I and G(x) = x′ elsewhere. A relation from i ∈ I to j ≥ b is of row one. Then i ≤₁ b, so a ≤₂ i ≤₁ j by 1, and pᵢ ≤₁ a′ ≤₁ j′. So G is a covering with G(a) < a′. Contradiction.

*Second case: i ≤₂ c for some i ∈ I, c ≥ b.* Then i ≤₁ b, so a ≤₂ i ≤₂ c, and by 2 not b ≤₁ c. Let B be the set of points j with b ≤₁ j. It is an interval that begins with b, and by (L2) it lies below c. Consider the statement "for each q there is a copy of B above q, with the same relations to the x′, x < a". It is Π₂. It holds in a′: for q < a′ the points j′ (j ∈ B) are such a copy in c′, and a′ ≤₁ c′. By a′ ≤₂ b′ it holds in b′. Apply it there with q the largest x′ with x < b. Let G move B to the copy obtained, and leave the rest.
- G ≤ f and G(b) < b′, since the copy lies below b′. The order is kept by the choice of q.
- From x < a to B: right by the choice of the copy.
- From i ∈ I to j ∈ B: by 2 the relation is of row one. From i′ < G(j) ≤ j′ and i′ ≤₁ j′ we get i′ ≤₁ G(j).
- From j ∈ B to a later point outside B there is no relation, since it would lie in B.

So G is a covering. Contradiction. Hence f adds no relation in rows one and two. This proves Theorem 1 for order 2.

## 5. Row three: the bound points

Let a′ ≤₃ b′ be new, b least. By section 4, a ≤₂ b. Both a′ and b′ are limits, and a′ > 0. Let i ∈ I and b ≤₁ j.

- **(F1)** If i ≤₁ j, then i ≤₁ b, and a ≤₂ i by (L2). (For this b ≤ j is enough.)
- **(F2)** If i ≤₂ j, then i ≤₂ b. Then a′ ≤₃ i′ by (L2), so a ≤₃ i by the choice of b.
- **(F3)** If i ≤₃ j, then a ≤₃ i ≤₃ j by (F2), so a ≤₃ j.

We call a point y **bound** if b ≤₁ y and a ≤₃ y. Then y > b. By (F3), relations of row three from I lead only to bound points, among the points above b for ≤₁. If I is moved below a′, these relations are the ones that cannot be saved. In order 2 there is no such obstacle: a ≤₂ y and b ≤₁ y would give a ≤₂ b.

The idea is to move the bound points as well, but only a little.

**Notation.** B is again the set of all j with b ≤₁ j. K is an initial part of the interval B with b ∈ K. For a bound y in K, the *block* of y is the set of all j ∈ K with y ≤₁ j.

**The property Φ.** Let pᵢ (i ∈ I) be ordinals below a limit β > a′ or β = a′. We say Φ(p) holds in β if:
- (Φ0) the map x ↦ x′ (x < a), i ↦ pᵢ (i ∈ I) keeps order and relations;
- (Φ1) if i ≤₁ b, then pᵢ ≤₁ z for all z > pᵢ;
- (Φ2) if i ≤₂ b, then for each q there is z > q with pᵢ ≤₂ z;
- (Φ3) for each bound y ∈ K and each q there are places wⱼ > q, for j in the block of y, such that the map of (Φ0) together with j ↦ wⱼ keeps order and relations.

Φ depends on K. It is a Π₂ statement on the pᵢ with parameters x′, x < a. So "there are p with Φ(p)" is Σ₃.

## 6. Two lemmas

> **Lemma A (filling).** Let pᵢ < a′ (i ∈ I), and let Φ(p) hold in a′. Then there are wⱼ (j ∈ K) with a′ < wⱼ ≤ j′ such that x ↦ x′ (x < a), i ↦ pᵢ, j ↦ wⱼ keeps order and relations. Moreover wⱼ = j′ for all j that lie in no block.

*Proof.* Let y ∈ K be bound. Then a′ ≤₂ y′, since a ≤₃ y. (Φ3) for this y is Π₂ with parameters below a′, so it holds in y′ too. Take q = u′, where u is the last point of P before y; so u ≥ b. This gives places wʸⱼ for the block of y, with u′ < wʸⱼ < y′.

For j in some block let r(j) be the *least* bound y ∈ K with y ≤₁ j, and wⱼ the place wʸⱼ for y = r(j). For the other j let wⱼ = j′. Then wⱼ ≤ j′, and wⱼ > a′.

Let i < j be two points, j ∈ K, or both below b. We check order and relations.

*Both below b.* This is (Φ0).

*j lies in a block; r = r(j).* So wⱼ lies above all u′ with u < r, and below r′.
- *i < b.* This is (Φ3) for r.
- *i ≥ r.* From r ≤₁ j we get r ≤₁ i. So i lies in a block, r(i) ≤ r, and r(i) ≤₁ i gives r(i) ≤₁ r ≤₁ j. So r(i) = r, by the choice of r(j). Both places belong to the same copy.
- *b ≤ i < r.* The order is right, since wᵢ ≤ i′ < wⱼ. Let i ≤ₖ j. Then i ≤₁ r. First, i lies in no block: otherwise r(i) ≤₁ i ≤₁ r ≤₁ j with r(i) < r, against the choice of r. Second, k = 1: otherwise i ≤₂ r by (L2), since r ≤₁ j; then a ≤₃ i by (L2), since a ≤₃ r; so i would be bound and lie in its own block. So wᵢ = i′ ≤₁ r′, and i′ < wⱼ < r′ gives i′ ≤₁ wⱼ.

*j lies in no block, j ∈ K.* So wⱼ = j′.
- *i < a.* Clear.
- *i ∈ I.* The order is right, since pᵢ < a′ < j′. Let i ≤ₖ j. If k = 3, then j is bound by (F3) and lies in its own block, which is excluded. If k = 1, then i ≤₁ b by (F1). By (Φ1) and (L4), pᵢ ≤₁ a′, and a ≤₁ b ≤₁ j gives a′ ≤₁ j′. If k = 2, then i ≤₂ b and a ≤₃ i ≤₂ j by (F2). By (Φ2) and (L4), pᵢ ≤₂ a′ ≤₂ j′.
- *i ∈ K.* If i ≤ₖ j, then i lies in no block, for r(i) ≤₁ i ≤₁ j would put j into one. So i and j both keep their places. The order is right in any case, since wᵢ ≤ i′ < j′. ∎

> **Lemma B (the old places).** Suppose there is t with b ≤₁ t such that all points of all blocks (in K) are < t. Then Φ holds in b′ for the old places pᵢ = i′.

*Proof.* (Φ0) holds since f is a covering. (Φ1): i′ ≤₁ b′, and (L2). (Φ2): let q < b′. By (L5) there is z with q, i′ < z < b′ and z ≤₁ b′. From i′ ≤₂ b′ and (L2), i′ ≤₂ z. (Φ3): let y be bound and q < b′. "There are places above q for the block of y, with the right relations to the x′ (x < b)" is Σ₁ with parameters below b′. It holds in t′, by the places j′: they are < t′, and they are ≥ b′ > q. Since b′ ≤₁ t′, it holds in b′. ∎

## 7. Row three: the three cases

Let t be the last point of P with b ≤₁ t. So B is the interval from b to t.

**Case 1. No bound point is ≤₁ t, and a′ is ≤₁ no ordinal above t′.** *Here I moves below a′.* Let K = B. No block contains t, so Lemma B applies, and "there are p with Φ(p)" holds in b′. It is Σ₃ with parameters below a′, so by a′ ≤₃ b′ it holds in a′. Take such p, and w from Lemma A. Let G(i) = pᵢ on I, G(j) = wⱼ on B, and G(x) = x′ elsewhere. Then G ≤ f and G(a) = pₐ < a′. Lemma A gives all relations among the points up to t. Let i ≤ₖ j with j > t.
- If i < a or i > t, both points keep their places.
- If i ∈ I, then a ≤₂ i ≤₁ j by (F1), so a′ ≤₁ j′ with j′ > t′. This is excluded.
- If i ∈ B, then b ≤₁ i ≤₁ j, so j ∈ B. This is excluded.

So G is a covering. Contradiction.

**In the other two cases a part K of B moves below b′.** Let L be a set of points of K, to be chosen. Consider

> (S) For all p and q: if Φ(p), then there are wⱼ > q (j ∈ K) such that x ↦ x′ (x < a), i ↦ pᵢ, j ↦ wⱼ keeps order and relations, and wⱼ ≤₁ z for all z > wⱼ whenever j ∈ L.

Φ(p) is Π₂ and the conclusion is Σ₂ (Σ₁ if L is empty). So (S) is Π₃, with parameters below a′.

**Case 2. Some bound c has c ≤₁ t.** Take the least such c. Let K be the set of all j ∈ B with j < c, and L the set of all j ∈ K with j ≤₁ c.

*(S) holds in a′.* Let p, q < a′ with Φ(p) in a′. Take w from Lemma A. In c′ the wⱼ have what the conclusion of (S) asks. For wⱼ > a′ > q, and wⱼ ≤ j′ < c′. A point j ∈ L lies in no block: if y ≤₁ j for a bound y ∈ K, then y ≤₁ j ≤₁ c ≤₁ t with y < c, against the choice of c. So wⱼ = j′ ≤₁ c′ for j ∈ L. The conclusion of (S) is Σ₂ with parameters below a′, and a′ ≤₂ c′. So it holds in a′.

*So (S) holds in b′,* by a′ ≤₃ b′. Lemma B applies with c in the place of t: b ≤₁ c, and K lies below c. So Φ holds in b′ for the old places. Apply (S) in b′ to them, with q the largest x′ with x < b. We get wⱼ < b′ for j ∈ K. Let G(j) = wⱼ on K and G(x) = x′ elsewhere. Then G ≤ f and G(b) < b′. The order is kept by the choice of q. The relations among the points before c are given by (S). A relation between two points outside K is kept. There remains i ≤ₖ j with i ∈ K, j ∉ K, j > i. Then b ≤₁ i ≤₁ j, so j ∈ B, c ≤ j ≤ t, and c ≤₁ j since c ≤₁ t. Also i ≤₁ c, so i ∈ L.
- If k ≥ 2, then i ≤₂ c by (L2), and a ≤₃ i since a ≤₃ c. So i is bound, and i ≤₁ c ≤₁ t with i < c, against the choice of c.
- So k = 1. By (S) and (L4), wᵢ ≤₁ b′, and b′ ≤₁ j′.

So G is a covering. Contradiction.

**Case 3. No bound point is ≤₁ t, but a′ ≤₁ e for some e > t′.** Let K = B and L = ∅. Then (S) holds in a′: with w from Lemma A, the wⱼ ≤ j′ ≤ t′ < e are as asked in e. The conclusion of (S) is now Σ₁, and a′ ≤₁ e. By a′ ≤₃ b′, (S) holds in b′. No block contains t, so Lemma B applies. As in case 2 we get wⱼ < b′ for j ∈ B, and G. No relation leads from B to a point outside B above it. So G is a covering with G(b) < b′. Contradiction. ∎ (Theorem 1)

**Corollary 2.** Every pattern has a covering. For there are arbitrarily long finite chains of ordinals g₀ < g₁ < … with gᵢ ≤₃ gⱼ for all i < j, for example from the closed unbounded set of α < ω₁ for which (α; ≤, ≤₁, ≤₂, ≤₃) is an elementary substructure of (ω₁; ≤, ≤₁, ≤₂, ≤₃). Take a minimal covering below the given one, and apply Theorem 1. ∎

**Where order 3 enters.** The proof uses a′ ≤₃ b′ once in each case, to bring one statement with three blocks of quantifiers from a′ to b′ or back. Finding the statements is the whole difficulty. Φ must be Π₂, so that a′ ≤₂ y′ carries it to y′ in Lemma A.

## 8. Theorem 3

By Theorem 1 the isominimal sets are the same whether one asks for isomorphic copies or for coverings: if a covering g of U lies below the identity, so does a minimal one below g, and this is an isomorphic copy. In particular the image of a minimal covering is isominimal. The argument that follows is written for this text [hand]. The Lean proof of the second and third part goes another way.

**Largest points are not passed.** Let f be a minimal covering, V its largest value, and u ≤₁ y with u ≤ V < y. Then u ≤₁ V+1. The values of f from u on have a copy below u with the same relations to the values below u. This gives a smaller covering. Contradiction.

**An ordinal H that is not passed is the largest point of an isominimal set.** We show by induction on H that there is a finite set U with largest point H such that g(H) ≥ H for every covering g of U. A minimal covering of U below the identity then has the largest value H.

For H = 0 take {0}. Let H > 0, and let κ be the supremum of W+1 for all W < H that are not passed. There are such W, for example 0.

*κ ≤₁ H.* The e in [κ, H] with κ ≤₁ e form an interval, by (L2), and have a largest element, by (L4) for k = 1. Suppose it is e < H. We show that e is not passed. Suppose u ≤ e and u ≤₁ e+1. If u < κ, some W with u ≤ W < κ ≤ e would be passed. If u ≥ κ, then κ ≤₁ u ≤₁ e+1, against the choice of e. So e is not passed, and e+1 ≤ κ ≤ e, a contradiction.

*The set U.* H is not passed, so κ ≤₁ H+1 fails. Hence there are finite X ⊂ κ and Y ⊂ [κ, H] such that Y has no copy below κ with the same relations to X. We may add H to Y. Choose W < κ that is not passed, with all of X at or below W, and the set U(W) for W by induction. Let U = U(W) ∪ Y.

Suppose a covering g of U has g(H) < H. By Theorem 1 we may take g exact. By the choice of U(W), g(W) ≥ W, so g(Y) lies above W. No point of X is ≤₁ a point above W. So g(Y) is a copy of Y with the same relations to X, namely none. If g(Y) lies below κ, this contradicts the choice of X and Y. Otherwise g(Y) ⊂ H, and by κ ≤₁ H the part of g(Y) from κ on has a copy below κ, with the same relations to W, X and the rest of g(Y). This gives a copy of Y below κ and above W, again a contradiction.

**The supremum of the core.** Each H that is not passed is the least possible largest value for the coverings of one pattern. So there are only countably many of them. Let λ be the supremum of all H+1. As above, λ ≤₁ y for every y > λ: otherwise the largest e ≥ λ with λ ≤₁ e is not passed. If κ < λ, some H ≥ κ is not passed, so κ ≤₁ H+1 fails. So λ is the least ordinal that is ≤₁ every later one. If H is not passed, neither is H+1, since a successor is not ≤₁ a larger ordinal, by (L3). So λ is also the supremum of these H. They lie in the core, by (a), and each member of the core is at most the largest point of its isominimal set, which is not passed. So λ is the supremum of the core. ∎

## 9. The steps and their Lean names

`P` stands for `RoadWalls3Patterns` (abstract patterns), `E` for `RoadWalls3CoverExact` (the first version, for finite sets of ordinals), `V` for `RoadWalls3Values`. All use the axioms propext, Classical.choice, Quot.sound only.

| Step | Lean |
|---|---|
| definition of ≤ₖ; pattern; covering | `presents (· ≤ 3) false`; `pattern 3`; `covers`, `P.Cov` |
| a statement with k blocks goes from a to b if a ≤ₖ b | `RoadWallsDef.Sg.transfer`, `Pg.transfer` |
| (L2); (L4); (L5) | `rowOne_between`, `row_succ_respects`; `rowOne_of_cofinal_rowOne`, `rowTwo_of_cofinal_rowTwo_N`; `third_target_rowOne_cofinal` |
| a minimal covering below each one | `P.exists_min_below` |
| the least new b | `P.least_new` |
| row one; row two (its first case is `P.move_low`) | `P.one`; `P.two` |
| (F1) to (F3); bound, block, Φ, (S) | `P.Spur.edge`; `P.Bound`, `P.Blk`, `P.Phi`, `P.Sen` |
| Φ is Π₂; (S) is Π₃ | `P.pg_phi`; `P.pg_sen` |
| Lemma A; Lemma B | `P.Spur.fill`; `P.Spur.phi_up` |
| cases 2 and 3: K moves | `P.Spur.move_down` |
| the three cases put together | `P.Spur.absurd'` |
| Theorem 1 | `P.min_exact`; for sets of ordinals `E.minimal_exact` |
| Corollary 2 | `P.exists_exact_below`, `P.pattern_occurs` |
| Theorem 3 (a) | `P.hardWall_iff_top`; its first half `P.top_hardWall` |
| Theorem 3 (b) | `V.core_isLeast_three`, `V.core_three` |

"H is not passed" is `HardWall R H` in Lean. By Theorem 1, the sets U in `P.hardWall_iff_top` (the identity is a minimal covering of U) are the isominimal sets.

## 10. What is known, and what is open

**Order 1.** Carlson 2001 [source, introduction]: over 0, + and ≤, each finite closed substructure of R₁ has a unique isominimal copy, and the core is the least κ that is ≤₁ every later ordinal. In the pure case, section 10 there, the core is ε₀.

**Order 2.** Carlson 2009 [source], over an arithmetic structure: Theorem 14.10, a covered pattern has an isomorphic isominimal copy, pointwise below every closed covering; Theorem 14.14, the core is the least κ ≤₁ ∞, or all ordinals. Wilken 2018 [source], pure: Corollary 4.8, every respecting forest of order 2 has a unique isominimal realization; by the introduction these are "pointwise minimal among all covers of the given forest". So each forest is a pure pattern. Both give more than Theorem 1 for order 2, namely uniqueness.

**Order 3 and above.** We did not find Theorem 1 or Corollary 2 for order 3 in the places where we searched. That is no claim that they are new. Carlson 2009, section 16 [source], sketches an extension to all finite orders at once. For the standard relations, he says, the core "will not generally be an initial segment of the ordinals (e.g. if one assumes ZF)". So he passes to *changed* ("collapsed") relations and names, as the main gap there, part 8 of his Lemma 14.8. Our theorem is about the standard relations and does not fill this gap. Wilken 2021 [source] calls a detailed arithmetical analysis of R₃ "the subject of ongoing work". koteitan, in a comparison of Bashicu matrices with patterns (repository bms-elem-pattern, September 2026) [source], uses that each respecting forest has a unique isominimal realization below every covering, and writes that this step "is not known for order 3". Corollary 2 gives it without the uniqueness.

**Open for us.**
1. *Uniqueness for order 3.* The pointwise minimum of two coverings keeps ≤₁, but we could not show this for ≤₂ [hand].
2. *Is the core of order 3 an initial segment?* Carlson's remark above is about all finite orders together.
3. *Order n ≥ 4.* In Rₙ a minimal covering of a finite set of ordinals adds no relation in rows one to three [Lean, `E.minimal_exact_three`]. For the rows from four on we have no proof and no counterexample.
4. *A way to compute.* The proof takes minimal elements among the ordinals. It gives no program that compares two patterns.

## References

- T. J. Carlson, *Elementary patterns of resemblance*, Ann. Pure Appl. Logic 108 (2001), 19–77.
- T. J. Carlson, *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124.
- G. Wilken, *Pure patterns of order 2*, 2018, arXiv 1608.08421.
- G. Wilken, *Pure Σ₂-elementarity beyond the core*, 2021, arXiv 1710.01870.
- koteitan, repository `bms-elem-pattern`, commit 201f695.
