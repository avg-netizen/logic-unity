# Bashicu matrices with n+1 rows and patterns of resemblance of order n with addition

25 December 2026 · Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft. It has not been sent to anyone**; the user decides whether it goes out.

These are two bounds with their proofs, and questions to people who know patterns of resemblance. The proofs were found by sessions of the same language model. The lower bound is checked in Lean 4. Of the upper bound, for n = 2, the reduction in 5.2 and the construction in 5.3 to 5.6 are checked in Lean 4; the count of the strength is by hand. No person outside the project has read either.

**Grades.** [Lean]: proved in our Lean files. [source]: read in a text that we opened. [outside]: a theorem of other people's Lean projects; we compiled it and checked its axioms and definitions, but have not read its proof. [hand]: our own argument on paper, not in Lean. [hand, read twice]: the same, and a second session of the same model has gone through it with the aim to refute it; the two readers can share a blind spot. [reading]: our comparison of two texts.

## 1. The statements

> **Theorem 1** [Lean]. Let n ≥ 1. The standard Bashicu matrices with n+1 rows have order type at most that of the core of R_n⁺, the structure of patterns of resemblance of order n with addition.

> **Theorem 2** [hand, read twice]. The core of R₂⁺ has order type at most |Π¹₂-CA₀|, the proof-theoretic ordinal of Π¹₂-comprehension with set induction only.

Theorem 2 uses results of Carlson (2009, 2011) and theorems on coded β₂-models from Simpson's book; section 5 has the proof. The second reading repaired one definition; the text below has the repaired form.

> **Consequence for n = 2** [Theorems 1 and 2, then outside and reading]. The core of R₂⁺ has order type |Π¹₂-CA₀|, and this is the order type of the standard matrices with three rows.

The bound from below comes from Theorem 1 and a theorem of others on the matrices (section 6). The bound from above does not use matrices.

For n = 1 the size was known, and the two sides of Theorem 1 are equal (section 6). For n ≥ 2 we did not find these bounds in the places where we searched. We do not see how the value for n = 2 fits a sentence in the literature. That is our question, in section 7.

## 2. Definitions

**The structures** (Carlson; the name R_n⁺ is Wilken's, for n = 1, 2). R_n⁺ is the class of ordinals with 0, +, ≤ and relations ≤₁, …, ≤ₙ. These are defined together, by recursion on β:

> α ≤ₖ β if (α; 0, +, ≤, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; 0, +, ≤, ≤₁, …, ≤ₙ).

Here α is the set of smaller ordinals, and + is the graph of addition restricted to the segment, not the function [source: Carlson 2009, introduction, for n = 2]. We write α <ₖ β for α ≤ₖ β and α ≠ β.

Carlson 2009 later works with a variant of ≤₁, ≤₂, given by finite sets. For n = 2 the cores of the two versions are isomorphic [source: Carlson 2011, Corollaries 0.8 and 0.9; that the elementary relations satisfy the hypotheses of his theorem is also in Lean]. Section 5 uses the variant. For n ≥ 3 Theorem 1 is about the definition above, and we say nothing on the variant.

**The core.** Take a finite set of ordinals. It is *closed* if each member that is a sum of two smaller ordinals is a sum of two smaller members. Two finite sets are *isomorphic* if the increasing bijection preserves, in both directions, ≤₁, …, ≤ₙ, the graph of + and 0. A closed finite set is *isominimal* if no other closed set isomorphic to it lies pointwise below it. The *core* is the set of all members of isominimal sets.

Some texts take minimal copies among all finite sets, not only the closed ones. For the bound this makes no difference: every ordinal Λ above all members of the core, in either sense, is at least as large as the order type of the matrices [Lean]. For the definition with closed sets, which is the one above, the order type of the core itself is at least that of the matrices [Lean].

**The matrices** (Bashicu; version 4, as Hunter defines it). A matrix is a finite sequence of columns of natural numbers, here with n+1 entries each. Rows are numbered from 1.

- The *1-parent* of a column is the last column before it with a smaller entry in row 1. For k > 1 the *k-parent* is the last (k−1)-ancestor with a smaller entry in row k. The *k-ancestors* are the k-parent, its k-parent, and so on.
- Let C be the last column of A, m the greatest row in which C has a parent, and r that parent. Write A = G B C, where B begins with r. Then A[t] = G B₀ B₁ … B_t. Here Bᵢ is B with i·(C − r) added in the rows k < m, to those columns that are r or have r as a k-ancestor. If C has no parent, A[t] is A without C.
- *Standard* matrices are those that arise by such *expansions* from (0…0)(1…1). They are ordered by "A arises from B by one or more expansions". Hunter proved that this is a well-order.

With exactly n+1 rows one starts from the chains (0…0)(1…1)…(t…t) instead. That gives Hunter's matrices with at most n+1 rows, with zero rows added at the bottom [Lean].

## 3. The idea: n relations and addition give n+1 relations

In a pure pattern of order N, without addition, one can let the k-ancestors of a matrix with N rows be the relation ≤ₖ between points. Addition gives one more row.

Every ordinal y > 0 is y = δ + s, where s is the last term of its Cantor normal form. Put last(y) = s. For y < y′ define

| Row | y ⊲ y′ if | Comes from |
|---|---|---|
| 1 | y′ = δ + v with s <₁ v | ≤₁ |
| 2 | row 1 holds, and last(y) < last(y′) | addition |
| k+1, for 2 ≤ k ≤ n | rows 1 and 2 hold, and last(y) <ₖ last(y′) | ≤ₖ |

A *realization* of a matrix with n+1 rows sends its columns, in increasing order, to ordinals > 0, such that k-ancestors go to the relation of row k.

*Example, n = 2.* Let g <₂ r <₁ r·ω.

- (0,0,0)(1,1,1)(2,2,0) is realized by g, r, r·ω. The third column has the second as its parent in rows 1 and 2, and the last term grows from r to r·ω.
- (0,0,0)(1,1,1)(2,1,1) is realized by g, r, r + r* with g <₂ r* < r. Here the third column has the second as its parent in row 1 only, and the first one in rows 2 and 3.

The second case shows why row 3 asks for <₂ only between last terms. If a <₂ b, then b is a limit of additively indecomposable ordinals, so asking it of r + r* itself would be impossible.

## 4. The proof of Theorem 1

**Realizations exist, and the core contains one with the least end.** Call g₀ < … < g_L a *chain* if gᵢ ≤ₖ gⱼ for all i < j and all k ≤ n. By the reflection theorem there are chains of every finite length. If α <₁ β, then α is additively indecomposable. So the points g₀, …, g_{L−1} are their own last terms, and they realize *every* matrix with n+1 rows and L columns.

Let v(A) be the least possible value of the last column in a realization of A. Choose a realization that ends in v(A), and close it to a finite closed set. An isominimal copy below it realizes A again. So v(A) lies in the core.

**Expansion lowers the value: v(A[t]) < v(A).** Then v is strictly increasing on the standard matrices, and Theorem 1 follows. Let f realize A with f(C) = v(A), and let r be the bad root, that is, the parent from the definition of A[t].

1. *Reflection.* Suppose a <₁ b. Then every finite set in [a, b) has copies arbitrarily high below a. They keep the order, sums, all ≤ₖ, and the relations to finitely many given points below a. Suppose also a <ₖ e with k ≥ 2. Then the copies can also be placed arbitrarily high below e. If y is one of finitely many given points below e, with y <ᵢ e for some i < k, then y also gets the relation ≤ᵢ to the copies of those points z with a ≤ᵢ z. For this, "y <ᵢ the whole segment" must be said by a formula of low complexity inside the segment. There is a Πᵢ formula for it.
2. *Shift.* If all terms of δ are at least a, and a ≤ u < u′ with a indecomposable, then the rows between δ + u and δ + u′ are those between u and u′.
3. *Copies of B.* Let m be the row of the bad root, and write f(r) = δ + a and f(C) = δ + b, where a = last(f(r)). Then a <₁ b.
   - For m = 1 the copies of B have no relations between them. Reflection below a gives them one after the other.
   - For m = 2 the last term of f(C) is larger than a. So between the points already used and f(C) there is room for sums whose last part is a copy from below a.
   - For m = k+1 with k ≥ 2 we have a <ₖ last(f(C)). Reflection up to last(f(C)) gives the copies, with the relations that rows 3 to k need.

   In each case all of A[t] is realized below f(C).

That the ancestors in A[t] are as this needs is a fact about matrices only (after Hunter's Lemma 2.5). ∎

**The supremum, more directly.** The first paragraph gives v(A) ≤ g_{L−1} for each chain with L+1 points and each A with L columns. So a set of ordinals that contains a chain of each finite length has, above all its members, only ordinals that are at least the order type of the matrices. No other property of the core is used.

## 5. The upper bound for n = 2

This section is the proof of Theorem 2. The construction in 5.3 to 5.6 is also in Lean: for each k the order generated by C_k is well-founded, from the hypothesis that certain existence statements about models reflect to a set of models; this is used k times, and it holds in ZFC. The reduction in 5.2 is in Lean, too: the core is the union of the generated orders, each an initial segment. By hand is the claim that Π¹₂-CA₀ is enough, that is, that each use costs one coded β₂-model and that all other steps can be done in this theory. In this section R₂⁺ carries Carlson's variant of the relations, which we recall first. For the core this is no loss: the two cores are isomorphic [source: Carlson 2011, Corollaries 0.8, 0.9]. Numbers like 14.8 are those of Carlson 2009.

### 5.1 Laws, reflection, coverings

A *covering* of a finite structure is an increasing map that preserves 0 and sums in both directions, and preserves ≤₁ and ≤₂. New relations may arise.

**Laws** (5.6). (1) 0 and + behave as for ordinals. (2) If a <₁ b, then a is indecomposable. (3) If a <₂ b, then b is indecomposable. (4), (5) ≤₂ ⊆ ≤₁ ⊆ ≤ are partial orders. (6) If x ≤₁ z and x ≤ y ≤ z, then x ≤₁ y. (7) If x ≤₂ z, y ≤₁ z and x ≤ y ≤ z, then x ≤₂ y. A *pattern* is a finite structure with these laws.

**Reflection** (5.3). For a < b write a ∞₁ b if for all finite X below a and Y in [a, b) with X ∪ Y closed there is Ỹ below a and above X such that X ∪ Ỹ is closed and covers X ∪ Y, X fixed. Write a ∞₂ b if

- *down:* the same holds, and in addition y ≤₁ b implies ỹ ≤₁ a for the corresponding points; and
- *up:* if a pattern P is covered by X ∪ Y for cofinally many Y below a, X fixed and X ∪ Y closed, then also for cofinally many Y below b.

In Carlson's structure a ≤ₖ b holds exactly if a ∞ₖ b.

**Copies above a bound.** By putting a further point η < a into X one gets Ỹ above η. We use this all the time.

### 5.2 Reduction to one well-order for each k

Let C_k be the pattern of k indecomposable points in which each earlier one is ≤₂ each later one.

1. *Chains bound the core.* A pattern with fewer than k indecomposables is covered by the first points of any covering x₁ < … < x_k of C_k: if a <₁ b in the pattern, then a goes to some xᵢ, and the image of b lies between xᵢ and x_k, so law (6) applies; if a <₂ b, both are indecomposable. A least copy lies below every covering (14.10). So the core lies below any Λ that is above chains of each finite length. For the elementary relations this is [Lean].
2. *The generated order.* Carlson's generating rules, applied to C_k in a fair way, give a computable linear order C_k^∞ (15.1). It is an initial segment of R₂⁺ and contains the least copy of C_k (14.8, 14.9). In Lean this is proved for the elementary relations directly, without Carlson's theorems: each C_k^∞, given by a program on finite data, is isomorphic to an initial segment of the core; the core is the union of these segments; and its type is the supremum of their types [Lean].
3. So it is enough that **Π¹₂-CA₀ proves, for each single k, that C_k^∞ is well-ordered.** Then its type is below |Π¹₂-CA₀|, and the core is the supremum of these types. Point 2 is used outside the theory only.
4. *Extension of coverings.* Let N be a well-ordered structure with total sums in which the laws hold and in which a ≤ₖ b implies a ∞ₖ b. If C_k has a covering in N, it extends to one of C_k^∞, so C_k^∞ is well-ordered. This is 14.8 (3) for N in place of R₂⁺. Carlson 2011 has it in this generality (Lemmas 0.4 and 0.6, 3*).

By point 4 we do not need the *true* relations ≤₁, ≤₂ on the ordinals. **We need some well-founded model with a chain in it.** This is the main point. The statement "there is y with y ≤₁ all ordinals" is too complex for what follows. In a model that we build, a relation holds only where we put it.

### 5.3 Models with good points

We write ⊑₁, ⊑₂ for the relations of a model. A **model** is a well-ordered N, closed under sums, with a set of **good** points, such that

- (L) the laws hold;
- (R) x ⊑ₖ y implies x ∞ₖ y in N;
- (C) if c is good and x ⊑ₖ y for cofinally many y < c, then x ⊑ₖ c;
- (I1) a good point is ⊑₁ every later point, and if c ⊑₁ g for a good g > c, then c is good;
- (I2) each good point has a certificate (5.5).

Good points play the part of the ordinals that are ≤₁ everything above them.

**N ⊂* N′** means: N is an initial segment of N′, with the same relations and the same good points, and a point of N that is not good has no relation to a point of N′ outside N. This is transitive.

### 5.4 Free extensions

Let N be a model, X ⊂ N finite, and Q a pattern on X ∪ Y, where the points of Y are new and above X, and only good points of X have relations to Y. Define **C(Q/N)** as follows. Put Y above all of N. For z in N and y in Y put z ⊑₁ y if and only if z is good, and z ⊑₂ y if and only if z ⊑₂ x ⊑₂ y for some x in X. Then add points in ω steps, all above N, so that each of the following tasks is done for all data that ever arise, again and again. No new point is called good.

- **Sums.** Add missing sums, with only the relations that law (6) and (I1) force.
- **Down 1.** Let a ⊏₁ b, a new, and Y′ a finite subset of [a, b), closed together with the points below a. Put a copy of Y′ directly below a, that is, above all present points below a. To the points below a it has the relations of Y′; it has none to points ≥ a.
- **Down 2.** The same for a ⊏₂ b, but now ỹ ⊑₁ z for z ≥ a if and only if y ⊑₁ b and a ⊑₁ z. No ⊑₂ from ỹ to points ≥ a.
- **Up.** Let a ⊏₂ b, b new. Take a set P of points below a and a finite W above P and below a, P ∪ W closed, as follows. If a is new: P is the set of points below a at some earlier stage *at which a was already there*, and W was put in later. If a is in N: W stands for any pattern over a finite X′ ⊂ N that is covered cofinally below a in N, and P is X′. Put a copy W* directly below b. For present points z put z ⊑₁ w* if and only if z ⊑₁ b, and z ⊑₂ w* if and only if z ⊑₂ p ⊑₂ w for some p in P. Inside W* the relations are those of W. There are none from W* to points ≥ b.

*The laws are kept.* For Sums, Down 1 and Down 2 see 8.2, 9.2, 9.5. For Up the key is: p ⊑ₖ w implies p ⊑ₖ a, hence p ⊑ₖ b. If a is new, this holds because of the way W was put in below a. If a is in N, then a is good, since it has a relation to a new point; p has the relation to the copies of w, which are cofinal below a, and (C) applies. Now ⊑₂ ⊆ ⊑₁, transitivity and law (6) are direct. Law (7): let z ⊑₂ w*, t ⊑₁ w*, z ≤ t. If t is an old point, then t ⊑₁ b and z ⊑₂ b, so z ⊑₂ t. If t is the copy of t₀, then z ⊑₂ p ⊑₂ w and t₀ ⊑₁ w give p ⊑₂ t₀, so z ⊑₂ t.

*Finitely many sources.* Each new b has a finite F_b ⊂ N such that, for z in N, z ⊑₂ b if and only if z ⊑₂ x ⊑₂ b for some x in F_b. Relations ⊑₁ from N to new points come exactly from the good points.

*Reflection between new points* holds because all tasks are done, as in 14.8 (7).

**Q is legal over N** if the laws hold at the start, C(Q/N) is well-ordered, and (R) holds in it for all pairs, except perhaps the pairs c ⊑₁ u with c good and u new. C(Q/N) is arithmetical in N. So this is a Π¹₁ statement about N.

**S contains Q above N** if N ⊂* S and there is a set Y* in S, above all of N, such that X ∪ Y* covers Q, X fixed. It contains Q above N **with a gap** if, moreover, some point p of S outside N lies below Y*.

> **Lemma 1.** Let S be a well-ordered structure with (L), (C), (I1), and with (R) for all pairs whose target is at most max Y*. If S contains Q above N with a gap, by Y*, then Q is legal over N.

*Proof.* Consider maps f from a stage of the construction, points up to max Y only, into S. They are the identity on N, preserve order, sums and relations, and send new points above p. We claim: each such f extends to the next stage, and the points put directly below a go above any given bound below f(a).

- *Down.* Apply (R) to f(a) ⊑ₖ f(b). Into the finite set of parameters put the images of the finitely many new points below a, the finite sets of sources F, and the bound. The relations ⊑₁ from N hold by (I1).
- *Up, a new.* By the claim for the earlier stages the images of W can be found cofinally below f(a). So by the second half of a reflection they are found cofinally below f(b). If z ⊑₁ b, then f(z) ⊑₁ f(b), so f(z) ⊑₁ f(w*) by law (6).
- *Up, a in N.* The pattern is covered cofinally below a in N, hence in S, and a ⊑₂ f(b).
- The copies stay above p, because p can be taken as a bound.

The maps extend each other, so their union is strictly increasing. So the part of C(Q/N) up to max Y is well-ordered, and with it its finite sums. The gap matters: without it a copy "directly below f(a)" could fall into N.

It remains to see (R) for c ⊏₂ u with c in N, u new. Down: send a finite Z ⊂ [c, u) to f(Z) ⊂ [c, f(u)) and take copies below c in S. Up: this is the task Up for a in N. The laws at the start follow from those in S. ∎

### 5.5 Certificates

A **certificate** for v in N is a strictly increasing sequence of models N₀ ⊂* N₁ ⊂* …, all ⊂* N, whose union is the set of points of N below v, such that:

> for each l and each pattern Q over N_l as in 5.4 there is l′ ≥ l such that N_{l′+1} contains Q above N_l, or Q is illegal over N_{l′}.

> **Lemma 2.** Let S be well-ordered with (L), (C), (I1), (I2), and with (R) for all pairs except perhaps the pairs c ⊑₁ y with c good. Then (R) holds for these pairs, too.

*Proof.* By induction on y, for all good c at once. Let X and η lie below c, Y ⊂ [c, y) finite, X ∪ Y closed. By induction (R) holds for all pairs with target at most max Y. Take N_l in the certificate of c that contains X and η, and let Q be the pattern of X ∪ Y. For each l′ ≥ l, S contains Q above N_{l′} with a gap, since the sequence is strictly increasing. By Lemma 1, Q is legal over each N_{l′}. So some N_{l′+1} contains Q above N_l: this is a copy of Y above η and below c. ∎

So C(Q/N) is a model whenever Q is legal over N.

> **Lemma 3.** (a) If N ⊂* N′, N ≠ N′, and Q is legal over N′, with X in N, then Q is legal over N. (b) One new point without ⊑₂ is legal over every N.

*Proof.* (a) Lemma 1 with S = C(Q/N′), which is a model by Lemma 2; the gap is a point of N′ outside N. (b) Only sums are added. ∎

So "illegal over N" passes to all later models.

> **Lemma 4.** For each model N there is a model N⁺ ≠ N with N ⊂* N⁺ such that a new point v put on top of N⁺ has a certificate.

*Proof.* Run through all patterns Q over all models of the sequence, each infinitely often. In step l put N_{l+1} = C(Q/N_l) if Q is legal over N_l, else N_{l+1} = N_l. By Lemma 3 (b) the sequence grows infinitely often. Omit repetitions, and let N⁺ be the union. ∎

**Complexity.** Instead of "legal", a certificate speaks of "illegal", which is Σ¹₁. So "N is a model with these good points" says: there are sets with an arithmetical property, and N is well-ordered. *That there is a model with given arithmetical properties over a given N is a Σ¹₂ statement.*

### 5.6 The chain

Work in Π¹₂-CA₀ and fix k. Take coded β₂-models M₁ ∈ M₂ ∈ … ∈ M_k: Σ¹₂ statements with parameters in Mᵢ are true in Mᵢ if and only if they are true. We build models Nᵢ, i = 1, …, k, and new points xᵢ on top of them, with Nᵢ an element of Mᵢ₊₁ and Nᵢ ∪ {xᵢ} ⊂* Nᵢ₊₁.

**The class 𝕂ᵢ** consists of the models N (closed under sums) with Nᵢ ∪ {xᵢ} ⊂* N in which x₁, …, xᵢ are good and x_h ⊑₂ v for each h ≤ i and each good v > x_h. 𝕂₀ is the class of all models. Membership is again a Σ¹₂ property. 𝕂ᵢ ⊆ 𝕂_h for h ≤ i, and the conditions pass to initial segments that contain Nᵢ ∪ {xᵢ}.

**Nᵢ** is the union of a sequence N_{i,0} ⊂* N_{i,1} ⊂* … of elements of Mᵢ that lie in 𝕂ᵢ₋₁. In step n one of the following tasks is done, and each one returns infinitely often.

- **(T1)** Given a pattern Q over X ⊂ N_{i,n} and a set D of its new points: if some N″ in Mᵢ ∩ 𝕂ᵢ₋₁, N_{i,n} ⊂* N″, contains Q above N_{i,n} so that all points of D are good, let N_{i,n+1} be such an N″.
- **(T2)** Given Q over X ⊂ N_{i,n}: if Q is illegal over some N″ in Mᵢ ∩ 𝕂ᵢ₋₁ with N_{i,n} ⊂* N″, let N_{i,n+1} be such an N″.

**Relations to a new top.** Let v be put on top of a model N in 𝕂ⱼ as in Lemma 4, or let v = xᵢ on top of Nᵢ, j = i − 1. Declare v good. Put x ⊑₁ v if and only if x is good. Put x ⊑₂ v if and only if x ⊑₂ y for cofinally many y < v, or x = x_h or x ⊑₂ x_h for some h ≤ j. The laws and (C) are checked directly; law (7) for x = x_h uses the condition of 𝕂ⱼ.

**Certificate of xᵢ:** the sequence N_{i,n}. If Q is legal over N_{i,n}, then C(Q/N_{i,n}) is a model in Mᵢ, and it is in 𝕂ᵢ₋₁, since it has no new good point. So (T1) with D empty finds a model that contains Q.

**Reflection for x ⊑₂ v.**

*Case 1: x ⊑₂ y for cofinally many y < v.* Down: given Y in [x, v), take such a y above Y. The points of Y that are ⊑₁ v are good, so they are ⊑₁ y, and x ∞₂ y gives the copies. Up: go from these y to their limit v.

*Case 2: x = x_h, down.* Let X and η lie below x_h, let Y ⊂ [x_h, v), Q the pattern of X ∪ Y, and D the set of the points of Y that are ⊑₁ v; they are good. Take n such that N_{h,n} contains X and η. The part of the model below v lies in 𝕂_{h−1} and contains Y. So the statement

> "there is a model N″ in 𝕂_{h−1}, N_{h,n} ⊂* N″, that contains Q above N_{h,n} with all points of D good"

is true. It is Σ¹₂ with parameters in M_h. **So it is true in M_h**, and (T1) puts such a copy into N_h, below x_h. Its points from D are good, so they are ⊑₁ x_h, as the definition of ∞₂ asks.

*Case 2, up.* Let a pattern over X be covered cofinally below x_h. There are finitely many isomorphism types of coverings, so we may take one type Q that occurs cofinally. (Copies above a model N_{h,n} that contains X have relations from good points of X only, so Q is of the kind asked for in 5.4.) Let (T2) treat Q in step n. N_h contains Q above N_{h,n+1} with a gap, so by Lemma 1 Q is legal over N_{h,n+1}. So (T2) found nothing: in M_h the statement

> "Q is legal over every N″ in 𝕂_{h−1} with N_{h,n} ⊂* N″"

is true. It is Π¹₂ with parameters in M_h, **so it is true.** The models N_l of the certificate of v belong to these N″ from some l on. So from there on the certificate never finds Q illegal, and copies of Q occur cofinally below v.

*Case 3: x ⊑₂ x_h.* Copy the part in [x_h, v) below x_h by case 2, then all of it below x. A point of [x, x_h) that is ⊑₁ v is good, so ⊑₁ x_h.

With Lemma 2, N ∪ {v}, closed under sums, is again a model in 𝕂ⱼ, and Nᵢ ∪ {xᵢ}, closed under sums, is in 𝕂ᵢ. In the last one x₁, …, x_k is a covering of C_k. By 5.2 (4), C_k^∞ is well-ordered. ∎

### 5.7 What is used, and three checks

*Theorems on β₂-models.* Π¹₂-CA₀ is equivalent to strong Σ¹₂-DC₀, and this to "every set lies in a coded β₂-model" [source: arXiv 2209.04082, section 1.1, and arXiv 2411.17415, Theorem 2.7; both refer to Simpson's book, VII.7, which we did not open]. The choice of all certificates at once, and the recursion in Lemma 4, need no more than this. For the version in Lean the count is written out lemma by lemma [hand, N:count-two]: k coded β₂-models, one for each point; all other steps in ACA₀, with Σ¹₁ choice once. The same note proves the theorem on β₂-models from Kondo's uniformization theorem.

*Checks.*
- The number of β₂-models grows with k. The proof does not give all k at once inside Π¹₂-CA₀, as it must not.
- The step from "true" to "true in M_h" is needed for Σ¹₂ statements in case 2, in both directions. With β-models in place of β₂-models both directions stop.
- Without ⊑₂ the same proof needs no 5.6: k good points in a row are enough. This gives |Π¹₁-CA₀| for the core of R₁⁺, the known value.

*Where we would look first for a mistake.* The task Up for a point a of N is not one of Carlson's rules. Lemma 1 and case 2, up, depend on it.

*n ≥ 3.* We have no upper bound by a theory. Point 2 of 5.2 uses that the generated order is an initial segment of the structure. This rests on part 8 of Lemma 14.8, and for higher orders Carlson calls that part "the main gap which remains" (2009, section 16).

## 6. What is in Lean, what is quoted

| Statement | Lean name, in `LogicUnity.CrossRepo.PatMat.Add` | Module `RoadPatMat…` |
|---|---|---|
| The rows, last terms, shift | `T`, `last`, `T_shift` | `AddSum` |
| Reflection with sums, below a and below e | `copy_one`, `copy_top` | `AddRefl`, `AddTop` |
| The step for A[t] | `add_step`, `rz_expand`, `addVal_expand` | `AddStep`, `AddCore` |
| v(A) lies in the core | `addVal_mem` | `AddCore` |
| **Theorem 1** | `type_std_le_core`; n = 2: `type_three_rows` | `AddCore` |
| Chains; the bound for every reading of "core" | `rz_of_chain`, `type_std_le_of_chains`, `type_std_le_of_core_below` | `AddChain` |

For n = 2 there are also, in `LogicUnity.CrossRepo`: the core lies below Λ if and only if there are chains of each finite length below Λ (`RoadChainsTwo.core_two_lt_iff`, which is 5.2 (1)); and the elementary relations satisfy the hypotheses of Carlson's theorem of 2011 (`RoadCarlson.hyp_canon`).

**Not in Lean:** Theorem 2, that is, sections 5.2 (2) to 5.6; and all statements about theories.

**To check the statement of Theorem 1, two files are enough:** `RoadStrengthPlain` (matrices, chains, 1^∞, all statements) and sections 1 and 3 of `RoadOrderThreePlain` (the relations, isominimal sets, the core). They use mathlib only. `Strength.strength` in `RoadStrengthPlainProof` proves all statements there, among them `Bound` (Theorem 1) and `TwoRows` (the matrices with two rows have type 1^∞).

The Lean theorems use only the axioms propext, Classical.choice and Quot.sound. The repository is private; the files can be made available.

**Quoted, not proved by us.**

- *The size of the matrices.* The standard matrices with at most n+1 rows have order type |Π¹ₙ-CA₀| [outside: `BMSBounds.pto_eq_rowLimit` by hzyhhzy, github.com/hzyhhzy/proof-theoretic-ordinal-results, commit dc3aa06, December 2026]. It is built on A. P. Goucher's project (github.com/apgoucher/z2_eq_bm4), which shows that all matrices together have the ordinal of full second order arithmetic. The ordinal there is a supremum over a somewhat larger class of orders than usual. This does no harm: we use only that it is at least the usual ordinal. For the lower bound that is enough, and Theorem 2 is about the usual ordinal, so for n = 2 all of them agree. That the matrices there are ours was checked by reading the definitions and, for small matrices, by a program.
- *n = 1.* The core of R₁⁺ has the length of |Π¹₁-CA₀| [source: Wilken's slides of 2015, which quote his paper of 2007]. With the theorem on matrices, two rows and the core of R₁⁺ have the same length.

**Credits.** The relations and the core are Carlson's. That patterns of resemblance could serve in a proof of termination for Bashicu matrices is said in Hunter's paper (arXiv 2307.04606), where the well-order is proved. koteitan carried this out in Lean for pure patterns, with the relations of R_N for matrices with N rows (github.com/koteitan/bms-elem-pattern, September 2026). The same project contains a program that translates matrices with two rows into patterns of order 1 with addition. It is described there as not a proof, and three rows as not supported yet. The size of the matrices for each number of rows is due to hzyhhzy, and for all rows together to Goucher. For section 5: the generating rules, the generated order and the extension of coverings are Carlson's, also for structures other than the true one (2011). That every set lies in a coded β₂-model is from Simpson's book. In 2001 Carlson wrote that he expects the core of R_ω, with all ≤ₙ, to give the ordinal of full second order arithmetic. What we add, as far as we know, is the map of section 3 for all n with its proof, the free extensions with good points and the chain of section 5, and the two bounds. Our search for earlier work has gaps: some texts could not be opened, among them Wilken's dissertation (2004). Wilken's *A glimpse of Σ₃-elementarity* (2020) was read in full; it contains no proof of a bound of this kind. For order 2 with addition we found no printed value other than Wilken's, quoted in the next section.

## 7. Questions on n = 2

Wilken writes in *Pure Σ₂-elementarity beyond the core* (2021), introduction:

> "We claim, as in [61], that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)."

The text cited there is his *A glimpse of Σ₃-elementarity* (2020). It has the same sentence (p. 421), also as a claim, without a proof. In both he adds that the analysis of R₂⁺ is a topic of future work. In 2018 he compared the strength with that of a limit of models of KPi. On slides of 2015 he had conjectured that the core reaches beyond |KPi|, which agrees with ours.

We read the sentence as an upper bound for Core(R₂⁺), and by our understanding such notations stay below |Π¹₂-CA₀|. In Π¹₂-CA₀ every set lies in a coded β₂-model (5.7). Such a model satisfies Δ¹₂-CA with bar induction, and also "every set lies in a coded β-model of Δ¹₂-CA with bar induction" [hand]. So the sentence, as we read it, gives a smaller value than the consequence in section 1, and we cannot bring the two together. We found no argument for the sentence in print that we could compare with ours, and we may well have misread a definition.

It is the bound from *below* that does not fit: Theorem 1 with the theorem on three-row matrices. Theorem 2 would be compatible with both values. It shows that the bound from below cannot be raised.

We would be grateful for an answer to any of these questions.

*To G. Wilken:*

1. Are the relations, the core and the graph of addition of section 2 those that are meant for R₂⁺?
2. Which notation system is meant by the one "derived from the first ω-many weakly inaccessible cardinals", and which theory belongs to it? Is its ordinal below |Π¹₂-CA₀|, as we think?
3. If we have understood both correctly: is there an argument for the sentence that we could compare with Theorem 1?

*To T. Carlson:*

4. Is the strength of order 2 with addition known to you, from below or from above?
5. Section 5 uses your generating rules in well-founded structures whose relations satisfy the laws and reflect, but need not be the true ones. Is this use correct, and is a proof of this kind known?

The value can be tested without any matrices. The core contains elements g₀ <₂ g₁ <₂ … <₂ g_L for every L. Let c_L be the least possible g_L. Our two bounds say that the supremum of the c_L is |Π¹₂-CA₀|. A single L with c_L beyond the notations in question would decide between the two readings, and so would a bound for all c_L by these notations.

**Texts opened** (at the places used). T. J. Carlson, *Patterns of resemblance of order 2*, APAL 158 (2009), author's version of 2008; *Categoricity for patterns of order 2*, arXiv 1104.1686 (2011; read in full); *Elementary patterns of resemblance*, APAL 108 (2001). G. Wilken, *Pure patterns of order 2*, APAL 169 (2018), arXiv 1608.08421; *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021), arXiv 1710.01870; *A glimpse of Σ₃-elementarity*, in: The Legacy of Kurt Schütte, Springer 2020, 415–441 (read in full); slides *Pattern notations*, Singapore 2015. R. Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606. *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082. J. P. Aguilera, Y. Suzuki, K. Yokoyama, *On some subtheories of strong dependent choice*, arXiv 2411.17415. The projects of koteitan, hzyhhzy and Goucher named above.
