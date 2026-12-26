# Pure patterns of resemblance of order 3: minimal coverings are exact and unique

25 December 2026 · Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft. It has not been sent to anyone**; the user decides whether it goes out.

For a reader who knows Carlson's and Wilken's papers on patterns of resemblance. The proof is given in full and does not need the Lean files. It was found by sessions of language models and checked in Lean 4 with mathlib. No person outside the project has read it.

**Grades.** [Lean]: proved in our Lean files; the names are in section 12. [source]: read in a text that we opened. [hand]: our own argument on paper.

## 1. The result

R₃ = (Ord; ≤, ≤₁, ≤₂, ≤₃) is the pure structure, without addition, with the relations defined together by recursion on β:

> α ≤ₖ β if α ≤ β and (α; ≤, ≤₁, ≤₂, ≤₃) is a Σₖ-elementary substructure of (β; ≤, ≤₁, ≤₂, ≤₃).

These are the standard relations, not the changed ones that Carlson proposes for higher orders (section 13).

A *pattern of order 3* is a finite respecting forest in Wilken's sense, with one more relation: a nonempty finite linear order with reflexive and transitive relations ≤₃ ⊆ ≤₂ ⊆ ≤₁ ⊆ ≤, such that x ≤ₖ y ≤ₖ z and x ≤ₖ₊₁ z give x ≤ₖ₊₁ y, for k = 0, 1, 2 (≤₀ is ≤).

A *covering* of a pattern P is a strictly increasing map f from P into the ordinals that keeps the relations: x ≤ₖ y gives f(x) ≤ₖ f(y). New relations may appear. It is *exact* if none appears, that is, if f is an isomorphism onto its image. It is *minimal* if no covering g ≠ f has g(x) ≤ f(x) for all x. Below every covering there is a minimal one, since the ordinals are well-ordered and P is finite.

> **Theorem 1** [Lean]. Every minimal covering of a pattern of order 3 in R₃ is exact.

> **Corollary 2** [Lean]. Every pattern of order 3 is isomorphic to a finite set of ordinals in R₃. The copy can be taken minimal among all coverings, and below any given covering.

Say that an ordinal H is *passed* if u ≤₁ y for some u ≤ H < y. The *core* is the set of all members of isominimal sets, that is, of finite sets of ordinals that have no other isomorphic copy pointwise below them.

> **Theorem 3** [Lean]. (a) The ordinals that are not passed are exactly the largest points of images of minimal coverings. (b) The supremum of the core is the least ordinal that is ≤₁ every later one.

> **Theorem 4** [Lean]. Every pattern of order 3 has a covering that lies pointwise below all its coverings. So it has exactly one minimal covering, and by Theorem 1 this is exact.

> **Theorem 5** [Lean]. The core is not an initial segment of the ordinals. The same holds for every Rₙ with n ≥ 3.

For R₃ the statement of Theorem 5 is known (Carlson 2009, section 16; Wilken 2020, p. 438); the proof in section 10 is short. Theorems 1, 4 and 5 also hold with addition, for closed finite sets of ordinals, but the counterpart of Theorem 3 (a) fails there (section 11).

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

## 9. Proof of Theorem 4: uniqueness

This proof does not use Theorem 1. It uses (L1) to (L4), and that statements with one block of quantifiers pass along ≤₁, those with two blocks along ≤₂. The relation ≤₃ is used only through (L2).

**Set-up.** Let P be a pattern of order 3. Among its coverings let f be the least one in the *lexicographic* order: if a covering F differs from f, then F(x) > f(x) at the first point x where they differ. It exists, since the ordinals are well-ordered and P is finite. We show f ≤ g for every covering g. Suppose not, and let v be the first point with g(v) < f(v). So f(x) ≤ g(x) for x < v, and

> (∗) g(z) < g(v) < f(v) ≤ f(c) for z < v ≤ c.

Call z < v *moved* if f(z) < g(z). For a point z and k = 1, 2 let **zₖ be the last point c with z ≤ₖ c**. By (L2), z ≤₁ x for all x from z to z₁.

> **Lemma C (lowering).** Let s be a point, and G a covering of the part {x : x ≤ s₁} of P, with G = f before s. Let k be 1 or 2, and y an ordinal with f(s) ≤ₖ y and G(sₖ) < y, f(s) < y. Then f is not the lexicographically least covering.

*Proof for k = 1.* The places G(j), s ≤ j ≤ s₁, lie below y. So by f(s) ≤₁ y there is a copy of them below f(s), with the same relations to each other and to the f(x), x < s. Move the points from s to s₁ there, and leave the others at their f-places. No relation leads from the moved points to a later one, since it would come from s too. So this is a covering. It is f before s, and smaller at s.

*Proof for k = 2.* Let M be the set of all j ≥ s with s ≤₁ j and one of these: j ≤ s₂; or i ≤₁ j for some i ≤ s₂ for which G(i) ≤₁ y is false. By (L2) M is an interval that begins with s. On M we have G(j) < y. For j ≤ s₂ this is clear. In the other case G(i) ≤₁ G(j), and y ≤ G(j) would give G(i) ≤₁ y by (L2).

"There are places for M, with the right relations to each other and to the f(x), x < s, such that the place of j is ≤₁ all later points whenever G(j) ≤₁ y" is Σ₂. It holds in y, so in f(s). This gives places wⱼ < f(s), and wⱼ ≤₁ f(s) if G(j) ≤₁ y, by (L4). Let F(j) = wⱼ on M and F(x) = f(x) elsewhere. The order is right. The relations inside M and from the points before s to M are right by the choice of the wⱼ. Let i ≤ₗ j with i ∈ M, j ∉ M, j > i. Then s ≤₁ i ≤₁ j, so j > s₂.
- We have i ≤ s₂ and G(i) ≤₁ y. Otherwise some x ≤ s₂, for which G(x) ≤₁ y is false, has x ≤₁ i ≤₁ j, and j would be in M.
- l = 1. Otherwise i ≤₂ j. By (L2), i ≤₁ s₂, so s ≤₂ i, and s ≤₂ j, against the choice of s₂.
- wᵢ ≤₁ f(s) ≤₁ f(j).

So F is a covering, equal to f before s and smaller at s. ∎

> **Lemma D (repair).** Let u ≤ v be a point and E an initial part of P. Suppose for all moved z < u and all r ∈ E with r ≥ u:
> - (R1) if z ≤₁ r, then g(z) ≤ f(z₁) ≤ g(z₁);
> - (R2) if z ≤₂ r, then g(z) ≤ f(z₂) ≤ g(z₂);
> - (R3) if z ≤₃ r, then g(z) ≤ f(r).
>
> Then there is a covering G of E with G = f before u and G ≤ g.

*Proof.* Let H be f before u and g from u on. It keeps the order.

*H keeps ≤₁ and ≤₂.* Let z < u ≤ r, z moved. (If z is not moved, H(z) = g(z), and nothing is to do.) If z ≤₁ r, then f(z) ≤₁ f(z₁) and (R1) give f(z) ≤₁ g(z) by (L2), and g(z) ≤₁ g(r). If z ≤₂ r, then g(z) ≤ f(z₂) ≤ f(z₁) ≤ g(z₁) and g(z) ≤₁ g(z₁), so g(z) ≤₁ f(z₂). With f(z) ≤₂ f(z₂) we get f(z) ≤₂ g(z) by (L2), and g(z) ≤₂ g(r).

*Row three.* Let z ≤₃ r with z moved, z < u ≤ r. If g(z) ≤₂ f(r), then f(z) ≤₃ f(r) gives f(z) ≤₃ g(z) by (L2), and g(z) ≤₃ g(r). So all is well. We call r ∈ E, r ≥ u, **bad** if for some moved z < u with z ≤₃ r the relation g(z) ≤₂ f(r) is false. Fix such a z for each bad r. Let the *cone* of r be the set of all j ∈ E with r ≤₁ j.

*Copies of the cone.* Let r be bad, with z. We have g(z) ≤ f(r) ≤ f(z₂) ≤ g(z₂) by (R3) and (R2). For j in the cone, f(j) < g(z₂): otherwise f(r) ≤₁ f(j) gives f(r) ≤₁ g(z₂) by (L2), and then g(z) ≤₂ g(z₂) gives g(z) ≤₂ f(r), which is false. Consider "for each q there is a copy above q of the places f(j), j in the cone, with the same relations to each other and to the f(x) for x < u with f(x) < g(z)". It is Π₂. It holds in g(z): for q < g(z) the f(j) themselves are such a copy in g(z₂), and g(z) ≤₁ g(z₂). By g(z) ≤₂ g(r) it holds in g(r). Take q as the largest H(x) with x < r. This gives places wʳⱼ for the cone, above all H(x) with x < r, and below g(r).

*The map G.* If j lies in a cone, let r(j) be the least bad r with r ≤₁ j, and G(j) = wʳⱼ for r = r(j). Otherwise let G(j) = H(j). Then G ≤ H ≤ g, and G = f before u. Let i < j in E; we check order and relations.

- *j lies in a cone, r = r(j), i ≥ r.* Then r ≤₁ i, and r(i) = r as in Lemma A. Both places belong to one copy.
- *j lies in a cone, r = r(j), i < r.* The order is right, since G(i) ≤ H(i) < G(j). Let i ≤ₖ j. Then i ≤₁ r. So i lies in no cone: otherwise r(i) ≤₁ i ≤₁ r ≤₁ j with r(i) < r. So G(i) = H(i) ≤₁ g(r), and G(j) < g(r). By (L2) G(i) ≤₁ G(j). Let k ≥ 2. Then i ≤₂ r by (L2). With the z of r we show i < u and f(i) < g(z). Then G(i) = f(i) is one of the points to which the copy has the right relations.
  - If i ≥ u, then z ≤₃ i by (L2). Since i is not bad, g(z) ≤₂ f(i) ≤₂ f(r), which is false.
  - If i < u and g(z) ≤ f(i), then f(z) < f(i), so z < i, and z ≤₃ i by (L2). From f(i) = H(i) ≤₁ g(r) and f(i) ≤ g(i) < g(r) we get f(i) ≤₁ g(i). With g(z) ≤₂ g(i) this gives g(z) ≤₂ f(i) ≤₂ f(r), which is false.
- *j lies in no cone.* If i ≤ₖ j, then i lies in none either, so G = H at both points. For k ≤ 2 this is done. For k = 3 the only case left is i < u ≤ j with i moved. Since j is not in its own cone, j is not bad. ∎

> **Lemma E (reach).** If z < v is moved, k is 1 or 2, and zₖ ≥ v, then f(zₖ) ≤ g(zₖ).

*Proof.* Suppose not. Let s be the least z for which this fails, for one of the two k, and d = sₖ. So s < v ≤ d and g(d) < f(d).

(T) *For l = 1, 2, if f(s) ≤ₗ y, then y ≤ f(sₗ).* This is Lemma C with G = f.

(K) *If z < s is moved and z ≤₂ s, then g(z) ≤ f(s).* Suppose f(s) < g(z). We have z ≤₁ s ≤₁ d, so z₁ ≥ d ≥ v, and f(z₁) ≤ g(z₁) by the choice of s. By (∗) g(z) ≤ f(d) ≤ f(z₁), and with g(z) ≤₁ g(z₁) we get g(z) ≤₁ f(d) and g(z) ≤₁ f(z₁).
- Let k = 1. From f(s) ≤₁ f(d) we get f(s) ≤₁ g(z) ≤₁ f(z₁). By (T), f(z₁) ≤ f(d). So z₁ = d, but f(z₁) ≤ g(z₁) and g(d) < f(d).
- Let k = 2. Then z ≤₂ s ≤₂ d, so z₂ ≥ d, and f(z₂) ≤ g(z₂) by the choice of s. From f(s) ≤₂ f(d) and g(z) ≤₁ f(d) we get f(s) ≤₂ g(z) ≤₂ g(z₂). By (T), f(z₂) ≤ g(z₂) ≤ f(d). So z₂ = d, a contradiction as before.

*Lemma D applies with u = s and E = {x : x ≤ s₁}.* Let z < s be moved, and s ≤ r ≤ s₁, so s ≤₁ r.
- (R1). If z ≤₁ r, then z ≤₁ s ≤₁ d, so z₁ ≥ v. Use (∗) and the choice of s.
- (R2). Let z ≤₂ r. If z₂ ≥ v, argue in the same way. If z₂ < v, then f(z₂) ≤ g(z₂), and s ≤ z₂ < d, so s ≤₁ z₂ and z ≤₂ s by (L2). By (K), g(z) ≤ f(s) ≤ f(z₂).
- (R3). If z ≤₃ r, then z ≤₂ s by (L2), and g(z) ≤ f(s) ≤ f(r) by (K).

So there is a covering G of E with G = f before s and G(d) ≤ g(d) < f(d). Put y = f(d). Then f(s) ≤ₖ y, f(s) < y and G(sₖ) < y. By Lemma C, f is not lexicographically least. Contradiction. ∎

**End of the proof.** Lemma D applies with u = v and E = P. For if z < v is moved, r ≥ v and z ≤ₖ r with k ≤ 2, then zₖ ≥ v, and (R1), (R2) hold by (∗) and Lemma E. (R3) holds by (∗). So there is a covering G with G = f before v and G(v) ≤ g(v) < f(v). This contradicts the choice of f. ∎ (Theorem 4)

**Remark.** The proof speaks only of the relations ≤₁, ≤₂, ≤₃. So it also holds for these three relations inside Rₙ, n ≥ 4: a pattern of order 3 has the same least covering there as in R₃ [Lean]. It says nothing on the relations ≤ₖ with k ≥ 4.

## 10. Proof of Theorem 5: the core has gaps

A finite set U is called isominimal here if g(x) ≥ x for every covering g of U and every x ∈ U. For order 3 this is the same as in section 1, by Theorems 1 and 4. For n ≥ 4 it is the definition used in this proof. That the core has a gap for every n ≥ 3 also with the definition of section 1, by isomorphic copies, is in Lean (`OrderThree.gap`).

> **Lemma F.** Let k ≥ 1, and let a be a limit of ordinals x < a with x ≤ₖ a. Suppose there is no s > a with a ≤ₗ s for an l > k, and no x < a with x ≤ₗ a for an l > k + 1. Then a does not lie in the core.

*Proof.* Let U be a finite set with a ∈ U. Take z < a with z ≤ₖ a above all points of U below a. Put z in the place of a. If a ≤ₗ s with s > a, then l ≤ k, and z ≤ₗ a ≤ₗ s. If x ≤ₗ a with x < a, then l ≤ k + 1, and x ≤ₗ z by (L2), since z ≤ₗ₋₁ a. So this is a covering of U, nowhere above the identity and below it at a. Hence U is not isominimal. ∎

**The theorem.** Let b be the least ordinal with b <₃ c for some c, and c the least one for this b. (There are such pairs, see Corollary 2.)

1. *b is a limit of ordinals x with x ≤₂ b.* Let q < b. Consider "there is w > q such that for each y > w there is z > y with w ≤₂ z". It is Σ₃. It holds in c with w = b: by (L5) there are cofinally many z < c with z ≤₁ c, and b ≤₂ z by (L2). So it holds in b, and w ≤₂ b by (L4). (This is Lemma 21.15 of Wilken 2020, for his R₃.)
2. *There is a < b that is a limit of ordinals x with x ≤₂ a.* "There is w > 0 such that for each p < w there is x with p < x < w and x ≤₂ w" is Σ₃, and holds in c with w = b by 1. So it holds in b.
3. *a does not lie in the core.* By the choice of b, no ordinal below b has a proper ≤₃-successor. So Lemma F applies with k = 2.
4. *b lies in the core.* Let g be a covering of {b, c}. Then g(b) ≥ b by the choice of b. If g(b) = b, then g(c) ≥ c by the choice of c. If b < g(b) and g(c) < c, then by b ≤₁ c there is a pair as g(b) <₃ g(c) below b, against the choice of b. So {b, c} is isominimal.

So a < b, b is in the core, and a is not. In Rₙ with n ≥ 4 the proof is the same, since each relation of a row above three is one of row three. ∎

This gives one missing ordinal. For R₃ Wilken 2020 states more (p. 438): with his notation no point of the interval [υ_ω, υ_(ω²)) lies in the core. He refers to his Theorem 21.16, by which υ_(ω²) <₃ υ_(ω²+2) is the least pair of <₃; the step from there to the whole interval is not written out [source; not in our Lean files].

## 11. With addition

Let now + belong to the language, and call a finite set of ordinals *closed* if with each decomposable member x it contains two smaller members with sum x. A covering of a closed set also keeps sums and indecomposable points. The structures are R₂⁺ and R₃⁺. [Lean] for the following:

- For orders 2 and 3 a minimal covering of a closed set adds no relation, and there is only one: it lies below all other coverings. For order 2, over a different arithmetic base and with the relations defined there, this is Carlson 2009, Theorem 14.10.
- Every abstract pattern of order 2 or 3 with addition occurs as a closed set, and the least one lies in the core. Such a pattern is a finite linear order in which each point has a list of terms, with rows. The lists are those of a finite closed set of ordinals (this can be said without ordinals: the terms are indecomposable, no list increases, the order is the lexicographic one, and each point with two or more terms is a sum of two smaller points). The rows satisfy the laws of a pure pattern, and if x ≤ₖ y with x < y, then x is indecomposable, and for k ≥ 2 also y. For order 2 these are the laws of Carlson 2009, Definition 5.6. They are also necessary. The proof of exactness uses only them, and a covering is found by putting the indecomposable points on a chain of ordinals that are ≤ₙ each other.
- The proof is the one of section 9, for the indecomposable points. If x moves down to a new place, so do the sums in which it occurs; a relation to a sum is one of row one, and is kept by (L2). One new point: a sum in the cone of a bad r can have terms t < r, which get places of their own. So the statement that goes from g(z) to g(r) says: for all places u of these terms there are copies of the cone above them. This is still Π₂.
- Lemma F and Theorem 5 hold with addition, for every order n ≥ 3. The point a is indecomposable there, and if z takes its place, a + y goes to z + y.
- **Theorem 3 (a) fails with addition, for every order n ≥ 3.** If H is not passed and x < H, then H + x is not passed, since only indecomposable ordinals are ≤₁ a larger one. If H is indecomposable, x < H, and H + x lies in the core, then so does x. Now let x be an ordinal outside the core with a member of the core above it; there is one by Theorem 5. Above this member there is an indecomposable H in the core that is not passed. Then H + x is not passed, but does not lie in the core, so it is not the largest point of an isominimal set.

## 12. The steps and their Lean names

The numbered theorems, Corollary 2, and the main statements of section 11 are stated from plain definitions, with mathlib only, in `RoadOrderThreePlain` and proved in `RoadOrderThreePlainProof` (`orderThree`). With addition the gap is stated there for n = 3 by isomorphic copies, and for n ≥ 3 by coverings. In the table `P` stands for `RoadWalls3Patterns` (abstract patterns), `E` for `RoadWalls3CoverExact` (the first version, for finite sets of ordinals), `V` for `RoadWalls3Values`, `Q` for `RoadWalls3Unique` (the files `RoadWalls3Unique` and `RoadWalls3UniqueCore`), `Gap` for `RoadWalls3CoreGap`; with addition `A3`, `AC`, `AQ`, `AG` for `RoadWallsAdd` followed by `Three`, `Core`, `Unique`, `Gap`, and for abstract patterns `RoadWallsAddPat.min_exact`, `occurs`, `occurs_iff`. All use the axioms propext, Classical.choice, Quot.sound only.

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
| f lexicographically least; zₖ | `Q.LexMin`, `Q.exists_lexMin`; `Q.Top` |
| Lemma C; Lemma D; Lemma E | `Q.lower_one`, `Q.lower_two`; `Q.repair`; `Q.reach` |
| Theorem 4 | `Q.least`, `Q.min_unique`; for sets of ordinals `Q.unique_three`; with exactness `Q.isoCopy_three`, `Q.pattern_least` |
| the three relations inside Rₙ | `Q.pattern_least_rows` |
| Lemma F; Theorem 5 | `Gap.limit_not_core`; `Gap.core_not_initial` |
| 1 and 2 in the proof of Theorem 5 | `R3FirstLaws.third_source_rowTwo_cofinal`, `third_source_limit_of_rowTwo_limits` |
| with addition: exact; unique; both together | `A3.minimal_exact_add`; `AQ.unique_add`, `AQ.least_add`; `AQ.isoCopy_add` |
| with addition: Theorem 5; failure of Theorem 3 (a) | `AG.core_not_initial`; `AC.gap_wall`, `AG.wall_not_value` |

"H is not passed" is `HardWall R H` in Lean. By Theorem 1, the sets U in `P.hardWall_iff_top` (the identity is a minimal covering of U) are the isominimal sets.

## 13. What is known, and what is open

**Order 1.** Carlson 2001 [source, introduction]: over 0, + and ≤, each finite closed substructure of R₁ has a unique isominimal copy, and the core is the least κ that is ≤₁ every later ordinal. In the pure case, section 10 there, the core is ε₀.

**Order 2.** Carlson 2009 [source], over an arithmetic structure: Theorem 14.10, a covered pattern has an isomorphic isominimal copy, pointwise below every closed covering; Theorem 14.14, the core is the least κ ≤₁ ∞, or all ordinals. Wilken 2018 [source], pure: Corollary 4.8, every respecting forest of order 2 has a unique isominimal realization; by the introduction these are "pointwise minimal among all covers of the given forest". So each forest is a pure pattern. Both give more than Theorem 1 for order 2, namely uniqueness.

**Order 3 and above.** We did not find Theorem 1, Corollary 2, Theorem 3 or Theorem 4 for order 3 in the places where we searched, among them Wilken's chapter of 2020, read in full. That is no claim that they are new. Coverings are known to exist: Carlson, in the draft of 2008 of *Generalizing Kruskal's theorem to pairs of cohabitating trees*, section 5 [source], says that every pattern, of any finite order, has a covering into R_ω, since each ≤ᵢ has arbitrarily long finite chains. He takes the lexicographically least one and does not say that it is an exact copy or that it is pointwise least. He adds that the comparison of patterns by the largest points of these coverings is computable for order 2, and that "modifications of the arguments there generalize to patterns of order 3". The journal version of 2016 does not have this passage. Carlson 2009, section 16 [source], sketches an extension to all finite orders at once. For the standard relations, he says, the core "will not generally be an initial segment of the ordinals (e.g. if one assumes ZF)". This is the statement of Theorem 5, as a remark on all finite orders together; he gives no proof there. Wilken 2020 [source], a first step into R₃ with the standard relations, closes with the observation that the core of R₃ "is not an initial segment of the ordinals", "communicated to the author by Carlson some time ago", and "confirmed by our results here (Theorem 21.16), as the interval [υ_ω, υ_(ω²)) and Core(R₃) are disjoint" (p. 438). He defines this core as "the union of isominimal realizations of all finite isomorphism types of R₃". That such realizations exist and are unique he quotes for orders 1 and 2 only (p. 417 and 421); for order 3 the chapter has no statement about it. In 2009 Carlson then passes to *changed* ("collapsed") relations and names, as the main gap there, part 8 of his Lemma 14.8. Our theorem is about the standard relations and does not fill this gap. Wilken calls a detailed arithmetical analysis of R₃ "the subject of ongoing work", in 2020 (p. 422) and in 2021 [source]. On his slides of 2015 the theorem on unique isominimal copies is stated for n = 1, 2 [source]. koteitan, in a comparison of Bashicu matrices with patterns (repository bms-elem-pattern, September 2026) [source], uses that each respecting forest has a unique isominimal realization below every covering, and writes that this step "is not known for order 3". Corollary 2 and Theorem 4 together give it. With it his argument goes through for three rows [Lean, `RoadStrength.label_order`]: the last value of the least label follows the order of the standard matrices. So these are not longer than the patterns of order 3; whether they are as long is open.

**With addition.** For order 1 Carlson 2001, for order 2 Carlson 2009 (Theorem 14.10; from section 5 on with modified relations ≤₁, ≤₂). For the elementary relations of order 2 Wilken 2020 announces that the core is an initial segment ("as will be shown for R₂⁺ (work in preparation)", p. 438). For order 3 with addition we found nothing.

**Open for us.**
1. *Which ordinals are missing in the core of order 3?* Lemma F gives a sufficient condition only.
2. *Order n ≥ 4.* In Rₙ a minimal covering of a finite set of ordinals adds no relation in rows one to three [Lean, `E.minimal_exact_three`]. For the rows from four on we have no proof and no counterexample, and we did not look at uniqueness for them.
3. *A way to compute.* The proofs take minimal elements among the ordinals. They give no program that compares two patterns. (See Carlson's remark of 2008 above.)

## References

- T. J. Carlson, *Elementary patterns of resemblance*, Ann. Pure Appl. Logic 108 (2001), 19–77.
- T. J. Carlson, *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124.
- T. J. Carlson, *Generalizing Kruskal's theorem to pairs of cohabitating trees*, author's draft of 6 October 2008; journal version Arch. Math. Logic 55 (2016).
- G. Wilken, *Pattern notations*, slides, Singapore, April 2015.
- G. Wilken, *Pure patterns of order 2*, 2018, arXiv 1608.08421.
- G. Wilken, *A glimpse of Σ₃-elementarity*, in: R. Kahle, M. Rathjen (eds.), The Legacy of Kurt Schütte, Springer 2020, 415–441, doi 10.1007/978-3-030-49424-7_21.
- G. Wilken, *Pure Σ₂-elementarity beyond the core*, 2021, arXiv 1710.01870.
- koteitan, repository `bms-elem-pattern`, commit 201f695.
