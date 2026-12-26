# The core of the patterns of resemblance of order 2 with addition has order type |Π¹₂-CA₀|

*A newer joint draft of this text and `patterns-text` is `../one-paper/PAPER.md`. This text stays as it was.*

25 December 2026 · Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft. It has not been sent to anyone**; the user decides whether it goes out.

This text has one main theorem, its proof, some consequences, and questions to people who know patterns of resemblance. The proofs were found by sessions of the same language model. Most of the proof is checked in Lean 4. One part, the count of the strength in section 6, is on paper only. No person outside the project has read any of it.

**Grades.** [Lean]: proved in our Lean files, without hypotheses, with the axioms propext, Classical.choice and Quot.sound only. [hand]: our own argument on paper. [source]: read in a text that we opened. [outside]: a theorem of other people's Lean projects; we compiled it and checked its axioms and definitions, but have not read its proof. [reading]: our comparison of two texts. [memory]: from the literature, not opened. "N:name" is a note in the project's private repository; the notes can be made available.

## 1. The theorem, and what it rests on

R₂⁺ is Carlson's structure of the ordinals with addition and the relations ≤₁, ≤₂. |T| is the proof-theoretic ordinal of T: the supremum of the order types of the recursive linear orders of which T proves that they are well-ordered. Π¹₂-CA₀ has comprehension for Π¹₂ formulas and induction for sets only.

> **Main theorem.** The core of R₂⁺ has order type |Π¹₂-CA₀|. This is also the order type of the standard Bashicu matrices with three rows.

The proof goes once around a circle of three inequalities (≤ compares order types):

> three-row matrices ≤ Core(R₂⁺) ≤ |Π¹₂-CA₀| ≤ three-row matrices.

| Step | Statement | Rests on | Section |
|---|---|---|---|
| **A** | For n ≥ 1 the standard matrices with n+1 rows are at most as long as the core of R_n⁺ | **Lean** | 3 |
| **B1** | The core of R₂⁺ is the union of explicit orders C_k^∞, k = 1, 2, …, each an initial segment of it; its type is the supremum of their types | **Lean** | 4 |
| **B2** | Each C_k^∞ is well-ordered, by a construction that uses k times that certain existence statements reflect | **Lean** | 5 |
| **B3** | For each single k this construction can be carried out in Π¹₂-CA₀. So the type of C_k^∞ is below \|Π¹₂-CA₀\| | **by hand**, with a second reader of the same model; it cites that Π¹₂-CA₀ puts every set into a coded β₂-model | 6 |
| **C** | \|Π¹₂-CA₀\| is at most the order type of the three-row matrices | **Lean**, together with an outside project: a theorem of hzyhhzy, compiled next to our library and joined to our matrices there; used in this direction only | 7 |

So a reader who trusts Lean has one proof to check: section 6. In addition one must agree that the formal definitions are the usual ones; section 11 names the files to read.

*Without step C* one still has: matrices with three rows ≤ Core(R₂⁺) ≤ |Π¹₂-CA₀|. Steps B1 to B3 do not mention matrices.

Section 8 has the consequences: one half of Carlson's compensation conjecture for n = 2, the whole conjecture for n = 1, and why this way of proof stops at n ≥ 3. Section 9 sets the theorem beside a sentence of Wilken's, and section 10 has our questions.

## 2. Definitions

**The structures** (Carlson; the name R_n⁺ is Wilken's, for n = 1, 2). R_n⁺ is the class of ordinals with 0, +, ≤ and relations ≤₁, …, ≤ₙ. These are defined together, by recursion on β:

> α ≤ₖ β if (α; 0, +, ≤, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; 0, +, ≤, ≤₁, …, ≤ₙ).

Here α is the set of smaller ordinals, and + is the graph of addition restricted to the segment, not the function [source: Carlson 2009, introduction, for n = 2]. We write α <ₖ β for α ≤ₖ β and α ≠ β.

Carlson 2009 later works with a variant of ≤₁, ≤₂, given by finite sets; section 4 recalls it. For n = 2 the cores of the two versions are isomorphic [source: Carlson 2011, Corollaries 0.8 and 0.9; that the elementary relations satisfy the hypotheses of his theorem is also in Lean, `RoadCarlson.hyp_canon`]. So the main theorem holds for his variant, too. The proof below is about the definition above throughout and does not need this. For n ≥ 3 we say nothing on the variant.

**The core.** Take a finite set of ordinals. It is *closed* if each member that is a sum of two smaller ordinals is a sum of two smaller members. Two finite sets are *isomorphic* if the increasing bijection preserves, in both directions, ≤₁, …, ≤ₙ, the graph of + and 0. A closed finite set is *isominimal* if no other closed set isomorphic to it lies pointwise below it. The *core* is the set of all members of isominimal sets.

Other texts take minimal copies among all finite sets, or sets that lie below all their copies. For order 2 the second form gives the same core [Lean]. For the first form, step A holds for the supremum of the core: every ordinal above all its members is at least the order type of the matrices [Lean].

**The matrices** (Bashicu; version 4, as Hunter defines it). A matrix is a finite sequence of columns of natural numbers, here with n+1 entries each. Rows are numbered from 1.

- The *1-parent* of a column is the last column before it with a smaller entry in row 1. For k > 1 the *k-parent* is the last (k−1)-ancestor with a smaller entry in row k. The *k-ancestors* are the k-parent, its k-parent, and so on.
- Let C be the last column of A, m the greatest row in which C has a parent, and r that parent. Write A = G B C, where B begins with r. Then A[t] = G B₀ B₁ … B_t. Here Bᵢ is B with i·(C − r) added in the rows k < m, to those columns that are r or have r as a k-ancestor. If C has no parent, A[t] is A without C.
- *Standard* matrices are those that arise by such *expansions* from (0…0)(1…1). They are ordered by "A arises from B by one or more expansions". Hunter proved that this is a well-order.

With exactly n+1 rows one starts from the chains (0…0)(1…1)…(t…t) instead. That gives Hunter's matrices with at most n+1 rows, with zero rows added at the bottom [Lean].

## 3. Step A: the bound from below, for every n ≥ 1

> **Theorem A** [Lean]. Let n ≥ 1. The standard Bashicu matrices with n+1 rows have order type at most that of the core of R_n⁺.

### 3.1 The idea: n relations and addition give n+1 relations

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

### 3.2 The proof

**Realizations exist, and the core contains one with the least end.** Call g₀ < … < g_L a *chain* if gᵢ ≤ₖ gⱼ for all i < j and all k ≤ n. By the reflection theorem there are chains of every finite length. If α <₁ β, then α is additively indecomposable. So the points g₀, …, g_{L−1} are their own last terms, and they realize *every* matrix with n+1 rows and L columns.

Let v(A) be the least possible value of the last column in a realization of A. Choose a realization that ends in v(A), and close it to a finite closed set. An isominimal copy below it realizes A again. So v(A) lies in the core.

**Expansion lowers the value: v(A[t]) < v(A).** Then v is strictly increasing on the standard matrices, and Theorem A follows. Let f realize A with f(C) = v(A), and let r be the bad root, that is, the parent from the definition of A[t].

1. *Reflection.* Suppose a <₁ b. Then every finite set in [a, b) has copies arbitrarily high below a. They keep the order, sums, all ≤ₖ, and the relations to finitely many given points below a. Suppose also a <ₖ e with k ≥ 2. Then the copies can also be placed arbitrarily high below e. If y is one of finitely many given points below e, with y <ᵢ e for some i < k, then y also gets the relation ≤ᵢ to the copies of those points z with a ≤ᵢ z. For this, "y <ᵢ the whole segment" must be said by a formula of low complexity inside the segment. There is a Πᵢ formula for it.
2. *Shift.* If all terms of δ are at least a, and a ≤ u < u′ with a indecomposable, then the rows between δ + u and δ + u′ are those between u and u′.
3. *Copies of B.* Let m be the row of the bad root, and write f(r) = δ + a and f(C) = δ + b, where a = last(f(r)). Then a <₁ b.
   - For m = 1 the copies of B have no relations between them. Reflection below a gives them one after the other.
   - For m = 2 the last term of f(C) is larger than a. So between the points already used and f(C) there is room for sums whose last part is a copy from below a.
   - For m = k+1 with k ≥ 2 we have a <ₖ last(f(C)). Reflection up to last(f(C)) gives the copies, with the relations that rows 3 to k need.

   In each case all of A[t] is realized below f(C).

That the ancestors in A[t] are as this needs is a fact about matrices only (after Hunter's Lemma 2.5). ∎

**The supremum, more directly.** The first paragraph gives v(A) ≤ g_{L−1} for each chain with L+1 points and each A with L columns. So a set of ordinals that contains a chain of each finite length has, above all its members, only ordinals that are at least the order type of the matrices. No other property of the core is used.

## 4. The core is made of explicit orders

In this section and the next we work with indecomposable points only. A **sum** over a linear order E is a non-increasing finite list of elements of E; sums are compared lexicographically, and a point a is the sum [a]. If E is a set of indecomposable ordinals, this is the order of the ordinals themselves. We write ⊏₁ for a proper relation 1; it goes from a point to a later sum. We write ⊏₂ for a proper relation 2; it goes from a point to a later point. That sources of ≤₁, and targets of ≤₂, are indecomposable is so built in.

**Laws** (Carlson 2009, Definition 5.6, in this format). ⊏₂ is contained in ⊏₁; both are transitive; and

- *betweenness:* if x ⊏₁ t and x < s ≤ t, then x ⊏₁ s;
- *law 7:* if x ⊏₂ z, y ⊏₁ z and x < y, then x ⊏₂ y.

**Templates.** A template P over a set of parameters is a finite list of new points i₁ < … < i_m with finitely many required relations: i ⊏₁ t, where t is a sum of new points and parameters; i ⊏₂ j; and x ⊏₂ i for parameters x. (Relations ⊏₁ from parameters need not be listed.) A **copy** of P in a structure is an increasing choice of points with the required relations. Further relations are allowed.

**Reflection** (Carlson 2009, Definition 5.3, in this format). Let "cofinally below a" mean: above any given finite set of points below a.

- a ∞₁ s: if a template with parameters below a has a copy in [a, s), its targets below s, then it has copies cofinally below a.
- a ∞₂ b, *down:* the same with b for s; moreover, points of the copy that are ⊏₁ b can be sent to points that are ⊏₁ a.
- a ∞₂ b, *up:* if a template with parameters below a has copies cofinally below a, then also cofinally below b.

For ordinals, a ≤ₖ b implies a ∞ₖ b. This is a remark of Carlson's, and it is in Lean.

### 4.1 The rules

Let C_k be the pattern of k points in which each earlier one is ⊏₂ each later one. We extend it step by step to a structure with points in ℚ.

*Insertion.* To put a template P directly below d means: add points w₁ < … < w_m above all present points below d. The relations are the least possible ones: wᵢ has those to sums and to other wⱼ that P asks for, and by betweenness those to smaller sums. An old point x gets x ⊏₂ wᵢ exactly if x = p or x ⊏₂ p for a parameter p with p ⊏₂ i in P. If i is *marked*, then also wᵢ ⊏₁ d, and wᵢ ⊏₁ t whenever d ⊏₁ t. From an old x < d one has x ⊏₁ wᵢ exactly if x ⊏₁ d.

*The allowed insertions.*

- **(D1)** If a ⊏₁ s: put directly below a the template of finitely many points in [a, s), over finitely many parameters below a. No marks.
- **(D2)** If a ⊏₂ b: put directly below a the template of finitely many points in [a, b), over parameters below a that contain enough sources of ⊏₂. Marked are the points that are ⊏₁ b.
- **(U)** If a ⊏₂ b: take a stage at which a was already there, and finitely many points that were later put below a, above all points that stage had below a. Put their template, over parameters below a from that stage, directly below b. No marks.

These are Carlson's generating rules (2009, sections 8 to 10 and 13). A rule for missing sums is not needed in this format. A **task** is a place together with a template and marks. Take a list e of tasks in which each task occurs infinitely often. In step n do the task e(n) if it is an allowed insertion. Let L_k be the set of points that arise from C_k, and

> C_k^∞ = the set of all sums over L_k, with the lexicographic order.

The rules decide by a finite search whether an insertion is allowed. So L_k is listed by a program, and its order is that of ℚ. The program is part of our files (`stg`, `names`; in the plain form `prog`), and Lean proves that it computes this construction for a list e of the required kind. The orders C_k^∞ are recursive in the formal sense, uniformly in k: there is one computable relation R(k, x, y) on the natural numbers which for each k is a copy of C_k^∞ [Lean: `CoreTwo.Recursive`].

### 4.2 The theorem

> **Theorem B1** [Lean: `CoreTwo.coreTwo`; in the library `core_generated_prog`, `core_type_prog`]. For each k, C_k^∞ is well-ordered and isomorphic to an initial segment of the core of R₂⁺. The core is the union of these segments. So its order type is the supremum of the types of the C_k^∞.

The theorem speaks of the elementary relations ≤₁, ≤₂ and of the core as defined in section 2.

> For readers who want to check this theorem without our library, `RoadCoreTwoPlain` states it from plain definitions. There the rules are given as a relation between two stages, and the theorem holds for every sequence of steps in which each step that is allowed at some time is carried out then or later. The names of the new points do not matter.

*Source and proof.* For Carlson's variant of the relations this is his theorem (2009, Lemmas 14.8 and 14.9). The proof in Lean does not cite him and takes a different way. In outline:

1. Call a finite closed set of ordinals *least* if no covering makes a point smaller. (A covering is an increasing map that keeps sums, ≤₁ and ≤₂; it may create relations.) For order 2 with addition each finite pattern that satisfies the laws occurs as a least set, and least sets lie below all their coverings [Lean].
2. At each stage finitely many targets of ⊏₁ determine the rest. So a stage is a finite pattern and has a least copy.
3. *The extension lemma* (Carlson 2009, 14.8 (3); 2011, Lemmas 0.4 and 0.6): a covering of a stage, in any structure in which the laws hold and the relations reflect, extends to all later stages. For (D1) and (D2) this is reflection down, for (U) reflection up. So the least copies of the stages fit together, and their union H_k is isomorphic to C_k^∞.
4. H_k is a union of least sets, and in it the relations are determined by the set alone: they are those given by reflection inside H_k. Therefore H_k can be mapped into any other set of this kind that contains a given least set, with this least set fixed. From this one gets that H_k is an initial segment of the core.
5. Each least set lies in the generated structure of its own pattern; and each point of the core lies below the last points of all long chains for ≤₂ (`core_two_lt_iff`). So the H_k exhaust the core. ∎

## 5. The generated orders are well-ordered

That C_k^∞ is well-ordered follows from section 4, but there it was read off from the ordinals, with full set theory. Here is a proof that can be counted. It never speaks of the true relations ≤₁, ≤₂ on the ordinals. Its idea:

> By the extension lemma it is enough to find *some* well-ordered structure with laws and reflection that contains a chain of k points. We build one. In it a relation holds only where we put it.

All of this section is in Lean (13 modules `RoadFreeExt*`, namespace `RoadFree`). The names are given in brackets.

### 5.1 Models

A **model** N consists of a well-ordered set E of points, relations ⊏₁, ⊏₂, and a set of **good** points, such that

- (L) the laws hold, and x ⊏ₖ y implies x ∞ₖ y in N;
- (C) if c is good and x ⊏₂ y for y < c cofinally below c, then x ⊏₂ c;
- (G) a good point is ⊏₁ every later sum; if c ⊏₁ g for a good g, then c is good;
- (Z) every good point has a certificate, defined in 5.3.

Good points play the part of the ordinals that are ≤₁ everything above them.

**N ⊂* N′** means: N is an initial part of N′, with the same relations and good points, and a point of N that is not good has no relation to a sum that is not over N.

### 5.2 Free extensions

Let N be a model and Q a template with parameters in N, which satisfies the laws in itself. **C(Q/N)**, for a list e of tasks, is obtained as follows. Put the points of Q above all of N. For x in N let x ⊏₁ s, for every sum s that begins with a new point, if and only if x is good; and x ⊏₂ i if and only if x = p or x ⊏₂ p for a parameter p with p ⊏₂ i in Q. Then do the tasks of e one after the other. Allowed are (D1), (D2), (U) for new points a, b, with parameters old or new, and

- **(V)** If c in N is good, c ⊏₂ b, b new, and P is a template over N with parameters below c, satisfying the laws in itself, that has copies *cofinally below c in N*: put P directly below b.

No new point is called good. All insertions keep the laws [`move_ok`]. The key for (U) and (V) is: if a parameter p is ⊏₂ a point of the template, then p ⊏₂ a, hence p ⊏₂ b. For (V) this is where (C) is used. For (U) one needs that a was there at the earlier stage.

A list e is *fair* if each task with parameters in N or new occurs infinitely often. **Q is legal over N** if for each fair list e

- the laws hold when Q is put above N;
- C(Q/N) is well-ordered;
- if c in N, u new and c ⊏₂ u, then the *down* half of c ∞₂ u holds in C(Q/N).

The rest of reflection for new targets of ⊏₂, and for ⊏₁ between new points, holds in every C(Q/N) with a fair list, since all tasks are done [`free_ref1`, `free_ref2`, `free_up`, `free_up_old`].

Let N ⊂* S. **S contains Q above N** if Q has a copy in S above all points of N. It does so **with a gap** if there is moreover a point of S outside N below the copy (or N is empty).

> **Lemma 1** [`legal_of_real`]. Let S be a well-ordered structure in which the laws, (C) and (G) hold and the relations reflect. If N ⊂* S, and S contains Q above N with a gap, then Q is legal over N. It is enough that relations of S reflect whose target is at most as large as the points and targets of the copy.

*Proof.* Let f be a map from a stage of C(Q/N) into S that is the identity on N, keeps order and relations, and sends new points above the gap point. Let the next insertion be allowed. Then f extends to the new points, and these can be sent above any given finite set below the image of the place: for (D1), (D2) by reflection down in S; for (U) by reflection up, since at each stage the images of points inserted below a can be found cofinally below f(a); for (V) by reflection up from c, since N is an initial part of S. The gap point can always be put into the finite set, so that copies do not fall into N. Relations from good points of N hold by (G). The union of these maps is strictly increasing from C(Q/N) into S, so C(Q/N) is well-ordered. If c ⊏₂ u, a copy in [c, u) goes to one in [c, f(u)); it has copies cofinally below c in S, that is, in N. The laws at the start hold because they hold in S. ∎

### 5.3 Certificates

For v in N, or v a new point on top of N, a **certificate** is a strictly increasing sequence α₀ < α₁ < … of points, cofinal below v, such that for the initial parts N_l = {x < α_l} we have N_l ⊂* N, and

> for each l and each template Q over N_l that satisfies the laws in itself there is l′ ≥ l such that N_{l′+1} contains Q above N_l, or Q is illegal over N_{l′}.

> **Lemma 2** [`good_reflect`]. Let S be a well-ordered structure with laws, (C), (G), (Z), in which all relations reflect except perhaps c ⊏₁ s with c good. Then these reflect, too.

*Proof.* By induction on the sum s, for all good c at once. Let a copy of a template P in [c, s) be given, with parameters below c and targets below s, and a finite H below c. By induction, relations with smaller targets reflect. Take l such that N_l, from the certificate of c, contains H and the parameters. Let Q be the full template of the copy. For l′ ≥ l the structure S contains Q above N_{l′} with a gap, namely α_{l′}. By Lemma 1, Q is legal over N_{l′}. So some N_{l′+1} contains Q above N_l. ∎

> **Lemma 3.** (a) [`Mod.extend`] If Q is legal over the model N, then C(Q/N) is a model that contains Q above N, N ⊂* C(Q/N), and it has no new good point. (b) [`Leg.down`] If N ⊂* N′ are models, N ≠ N′, and Q is legal over N′, with parameters in N, then Q is legal over N. (c) [`pt_leg`] One new point without required relations is legal over every N.

*Proof.* (a) is Lemma 2. (b) is Lemma 1 for S = C(Q/N′), with a point of N′ as gap. (c) No insertion is ever allowed: the one new point is not ⊏₁ anything, and nothing is ⊏₂ it. ∎

By (b), "illegal" passes from a model to all larger ones.

### 5.4 One more point

Let T be a model and X a finite set of its good points. **𝕂(T, X)** is the class of all models N with T ⊂* N in which each h in X is ⊏₂ every later good point.

**The hypothesis.** A set M of models *agrees* for (T, X) if for all N in M ∩ 𝕂(T, X) and all templates Q over N:

- (t1) if *some* model N′ in 𝕂(T, X), N ⊂* N′, contains Q above N with a given set D of its points good, then some such N′ is in M;
- (t2) if Q is illegal over *some* N′ in 𝕂(T, X), N ⊂* N′, then over some such N′ in M.

> **Lemma 4** [`exists_limit`]. If M agrees for (T, X), T ∈ M and T ∈ 𝕂(T, X), there is a model N in 𝕂(T, X), without a last point, such that a new point γ on top of N has a certificate, and
> - *(down)* let N′ ∈ 𝕂(T, X), N ⊂* N′, and let a template P over N have a copy in N′ above all of N. Then it has copies in N cofinally below γ; and points of the first copy that are good in N′ can be sent to points that are good in N;
> - *(up)* if a template P over N, satisfying the laws in itself, has copies in N cofinally below γ, then P is legal over every N′ ∈ 𝕂(T, X) with N ⊂* N′.

*Proof.* Build N₀ = T ⊂* N₁ ⊂* … in M ∩ 𝕂(T, X). In step m do a task (Q, D) of the first kind, "make N_{m+1} contain Q above N_m with D good, if any model of the class does", or a task of the second kind, "make Q illegal over N_{m+1}, if it is over any model of the class". Each task over each N_l returns after l. By (t1) and (t2) the models can be taken in M. Add each time one more point, by Lemma 3 (c) and (t1). Let N be the union; it is a model of the class.

*Certificate.* The N_m; α_m is the least point outside N_m. If Q is legal over N_m, then C(Q/N_m) is in 𝕂(T, X), since it has no new good point. So a task of the first kind, with D empty, finds that Q can be contained, and N_{m+1} contains it.

*(down)* N′ shows that the task (P, D) can be done over N_m, for each m such that N_m contains the parameters. So N_{m+1} contains such a copy.

*(up)* Suppose P is illegal over N′. Then a task of the second kind has made P illegal over some N_{m+1}. But N contains P above N_{m+1} with a gap. This contradicts Lemma 1. ∎

> **Lemma 5** [`top_mod`, `Chn.step`]. Let N, γ be as in Lemma 4, and let each h in X have been put, earlier, on top of a model in the same way. Put γ on top of N and call it good. Let x ⊏₁ s, for sums s ≥ γ, if x is good, and x ⊏₂ γ if x ⊏₂ y for y cofinally below γ, or x = h or x ⊏₂ h for some h in X. This is a model, and X ∪ {γ} is a set of good points, each ⊏₂ every later good point.

*Proof.* The laws, (C) and (G) are checked directly. By Lemma 2 only x ⊏₂ γ has to be seen to reflect.

- *x ⊏₂ y for cofinally many y < γ.* Down: take such a y above the given copy; its points that are ⊏₁ γ are ⊏₁ y. Up: from below y to below γ.
- *x = h.* Let N_h be the model on whose top h was put, and (T_h, X_h) its state, X_h ⊆ X. N lies in 𝕂(T_h, X_h), and N_h ⊂* N. Down: this is *(down)* for N_h. The points of the copy that are ⊏₁ γ are good, by (G); so they can be sent to good points of N_h, and these are ⊏₁ h. Up: let P have copies cofinally below h. There are only finitely many full templates of such copies over the same parameters, so one of them, Q, satisfies the laws in itself and occurs cofinally below h. By *(up)* for N_h, Q is legal over all N_l of the certificate of γ that contain h, since these lie in 𝕂(T_h, X_h). So from some l on the certificate never finds Q illegal, and copies of Q occur cofinally below γ.
- *x ⊏₂ h.* Cut the given copy at h. The part above h goes below h, with the part below h among the parameters; then all of it goes below x. Marks go to marks. Up: from x to h, then from h to γ. ∎

### 5.5 The end

Start with the empty model and X empty. Each step with a set M that agrees gives one more point. After k steps, k good points are in a chain for ⊏₂. So this model contains C_k above the empty model. By Lemma 1, for N empty, C(C_k/∅) is well-ordered, for every list e. The insertion (V) never applies here. So C(C_k/∅) is the structure of section 4, and its set of points is L_k.

> **Theorem B2** [Lean: `ck_wf`]. Suppose for each state (T, X) there is a set M of models that contains T and agrees for (T, X). Then L_k is well-ordered, for each k. In ZFC the hypothesis holds [Lean: `refl_holds`, `chains`].

For fixed k the hypothesis is used exactly k times.

## 6. The count: Π¹₂-CA₀ is enough for each k

**This section is by hand.** The count has had a second reader, of the same model (section 11, Limits). It says why the proof of section 5, for a fixed k, goes through in T₂ := Π¹₂-CA₀.

> **Theorem B3** [hand]. For each single k, T₂ proves that the order of L_k is well-ordered, and so is C_k^∞. Hence the order type of C_k^∞ is less than |Π¹₂-CA₀|.

All the strength is in the k uses of the hypothesis on M. The rest is ACA₀, and Σ¹₁ choice once.

### 6.1 Coding

A model is a set N ⊆ ℕ that codes E ⊆ ℕ, a linear order of E, the relations ⊏₁ ⊆ E × (finite lists over E) and ⊏₂, and the good points. "Well-ordered" is a property of the code, not of an ordinal. Templates, tasks, finite sets and maps are numbers. N ⊂* N′ means that there is an embedding of N onto an initial part of N′ with the properties of 5.1. For well-orders this embedding is unique, so the embeddings commute: at the least point where two of them differ, one of the two images would not be initial. The union of a sequence of models, given *together with the embeddings* as one set, is the direct limit.

*The embeddings are not arithmetical.* In general the embedding of N into N′ is not arithmetical in N and N′. So a sequence of models alone does not give the sequence of the embeddings in ACA₀. Where we build such a sequence, in 6.4, both are chosen together.

*Invariance.* In Lean the models live on ordinals, and the initial part of a union that belongs to N is N itself. Here it is only isomorphic to N. So one needs that all notions of 6.2 are invariant: if h is an isomorphism from N to N₁, then "legal", "illegal", "has a certificate", "is a model", "lies in 𝕂(T, X)", and *(down)* and *(up)* of Lemma 4 hold for N if and only if they hold for N₁, with the parameters moved by h. For a given h this is provable in ACA₀. A list e₁ of tasks for N₁ is pulled back to N; a task with parameters outside the model is never allowed, so it does nothing, and by induction on m the stages and fairness correspond. Copies, certificates and descending sequences are moved by h. This is used for unions, and in Lemma 5 for the earlier points h, whose models are isomorphic to parts of the later ones.

**C(Q/N) is arithmetical in N, Q and e.** The recursion of 5.2 looks like one over infinite structures. It is one over numbers: stage m is determined by N and a finite object σ_m. For by 5.2 the old points have only the relations ⊏₁ to new sums that good points have, and σ_m contains the rest:

- the finitely many new points, and the sets of new points of the earlier stages;
- for each new q a finite list of targets such that q ⊏₁ s if and only if s > q is at most one of them;
- for each new q a finite set F_q of points, old or new, such that x ⊏₂ q if and only if x is in F_q or x ⊏₂ y for a y in F_q.

"The insertion e(m) is allowed at stage σ_m" is arithmetical in N; only (V) speaks of infinitely many points of N. For (D1), (D2), (U) the search is finite: in (D1) one may take for s the greatest target of a. So σ_{m+1} = φ(σ_m, e(m)) with φ arithmetical in N. ACA₀ forms the graph of φ as a set, and then the sequence (σ_m) by primitive recursion. For N empty and e recursive, the σ_m are computable. So L_k is recursively enumerable, with a decidable order.

### 6.2 Complexity of the notions

| Notion | Form | Class |
|---|---|---|
| Laws, (C), (G), "contains Q above N", copies cofinally below a point | quantifiers over points, lists, templates, finite maps | arithmetical in the structures |
| all relations reflect | the same: "for each template and each copy, and each finite H, there is a copy …" | arithmetical |
| E is well-ordered | no descending sequence | Π¹₁ |
| Q is legal over N | for all e: if e is fair, then C(Q/N) is well-ordered, and an arithmetical condition | **Π¹₁** |
| Q is illegal over N | there are a fair e and, say, a descending sequence | **Σ¹₁** |
| v has a certificate | there is a sequence α such that for all l, Q there is l′ with (arithmetical, or Q illegal over N_{l′}) | Σ¹₁, by Σ¹₁ choice for the countably many pairs (l, Q) |
| **N is a model** | arithmetical, E well-ordered, each good point has a certificate | **Π¹₁ ∧ Σ¹₁**, by Σ¹₁ choice for the good points |
| N ∈ 𝕂(T, X) | the same with T ⊂* N | Π¹₁ ∧ Σ¹₁ |
| **the questions in (t1) and (t2)** | there is N′ in 𝕂(T, X) with N ⊂* N′ and an arithmetical, or a Σ¹₁, property | **Σ¹₂**, with parameters N, T |
| *(down)* and *(up)* of Lemma 4, for given N | for all N′ in 𝕂(T, X) with N ⊂* N′: arithmetical, or legal | Π¹₂ |
| "there is a state with k points" | there is T such that Π¹₂ | Σ¹₃ |

It matters that a certificate says "illegal" and not "not contained, although legal": "illegal" is Σ¹₁ and occurs only positively, so the existence of certificates does not raise the complexity.

### 6.3 The steps

Three tools, all in ACA₀:

- **(a)** *If E is well-ordered, so is the set of sums over E.* Let l₀ > l₁ > … be sums. Their first entries do not increase, so they are finally constant, = a₀; from there on the second entries are finally constant, = a₁; and so on. If this ends because the lists end, the sequence is finally constant, a contradiction. Otherwise a₀ ≥ a₁ ≥ …, which is constant, = a, from some place p on. Take a list l in the sequence such that *from l on the first p+1 entries* no longer change. In l the entry at place p is a, and from there on only finitely many entries a follow, say m; then l ends or goes on with a smaller entry. A later list begins with a₀, …, a_{p−1} and m+1 entries a, so it is larger than l, a contradiction. The aᵢ are arithmetical in the sequence.
- **(b)** Induction along a well-order for arithmetical statements, since the set of counterexamples exists.
- **(c)** Induction on ℕ for arithmetical statements. T₂ has induction for sets only; no more is used.

| Step | Why it is in ACA₀ (or what else it needs) |
|---|---|
| Insertions keep the laws; stages exist | finite combinatorics; 6.1; (c) for an arithmetical statement on σ_m |
| Extension of maps, Lemma 1 | a map from a stage into S that is the identity on N is a finite object. "Can be extended above any finite set" is arithmetical in N, S, e; (c). In each step take the least code of an extension. A descending sequence in C(Q/N) is sent to one in S. This is done for a given e, so it gives "for all e" |
| Reflection in C(Q/N) | finitely many points lie in one stage; fairness |
| A fair list exists | by an enumeration of the tasks over N |
| Lemma 2 | (a), and (b) along the sums of S for the statement "each c ⊏₁ s with c good reflects", which is arithmetical. In the induction step one uses *one* certificate of *one* c, and no set is formed from the certificates |
| Lemma 3 | one fair e; Lemmas 1 and 2 |
| Unions of chains of models | the chain, with its embeddings, is given as one set. A descending sequence stays in the part in which it begins. A certificate of a good point of a part is one in the union |
| **Lemma 4** | uses M; see 6.4 |
| Lemma 5 | the new relations are arithmetical in N. *(down)* and *(up)* are Π¹₂ statements, but they are applied to two given models N′ only: to N, and to a member of the certificate of γ. No comprehension or induction for them is needed. *Finitely many full templates* (the case x = h, up): for a copy y of P let Q be the template of all relations between the points of y and finitely many parameters, among them those of P. There is an explicit finite bound for the number of these Q. That each copy of Q is a copy of P need not be stated for all structures, with a quantifier over sets: it is enough that y is a copy of P and that the parameters of P are among those of Q. This is arithmetical in N, and the rest follows in each given structure. If each Q failed to occur above some finite set, finitely many such sets would give a contradiction; so only finitely many are chosen |
| **k steps** | in Lean this is an induction on k, for a Σ¹₃ formula. For a fixed k one writes the step down k times |

### 6.4 The set M

> **(B₂)** T₂ proves: for every set X there is a set M such that X is one of the sections (M)ᵢ, and every Σ¹₂ formula with parameters among the (M)ᵢ is true if and only if it is true when its set quantifiers range over the (M)ᵢ. (*Every set lies in a coded β₂-model.*)

*(B₂) gives the hypothesis of B2.* Let T, X be a state. Take M for a set that codes T, and consider the (M)ᵢ that are models. If a question in (t1) or (t2) for N in M has the answer "yes", this is a true Σ¹₂ statement with parameters N, T in M. So it is true in M, and there is N′ in M for which its matrix holds in M. The matrix is a conjunction of Π¹₁ and Σ¹₁ formulas, so it is true.

*Lemma 4 in T₂.* For N in M, "N ∈ 𝕂(T, X)" and the questions (t1), (t2) are equivalent to their versions in M. If N ⊂* N′ are in M, then "there is an initial embedding of N into N′" is a true Σ¹₁ statement, so the embedding, which is unique, is also one of the (M)ᵢ. So the relation "from the model with index i, task t leads to the model with index j, by the embedding with index j′" is arithmetical in M, and exists as a set. Taking least pairs (j, j′) one gets the sequence of the models N_m and of their embeddings, *as one set*, by primitive recursion, in ACA₀. Its union is a model by 6.3. It need not lie in M; the next step takes a new set M for the new state. In the proof of *(down)* and *(up)* the model N′ is arbitrary and need not lie in M: it witnesses a Σ¹₂ statement with parameters N_m, T in M, and the task was decided by the truth of this statement.

*Citation for (B₂).* Over ACA₀, "every set lies in a coded β₂-model" is equivalent to strong Σ¹₂-DC₀ [source: Aguilera, Suzuki, Yokoyama, arXiv 2411.17415, Theorem 2.7, quoted there from Simpson's book, VII.7.4 and VII.7.6]. Strong Σ¹₂-DC₀ is equivalent to Π¹₂-CA₀ [source: Pacheco, Yokoyama, arXiv 2209.04082, section 1.1, quoted there from Simpson, VII.6.9]. We have not opened Simpson's book. Strong Σ¹₂-DC₀ also gives the Σ¹₁ choice used in 6.2.

*A direct proof of (B₂)* [hand], from Kondo's theorem that every Π¹₁ relation θ(n, U, Y) contains a Π¹₁ relation θ* which has exactly one Y for each n, U for which θ has some; this is provable in Π¹₁-CA₀ [memory: Simpson, VI.2].

1. Code the triples by numbers n = (c, i, j) > 0 such that i, j < n. For such n let θ(n, U, Y) say that Y satisfies the Π¹₁ formula with number c and the parameters (U)ᵢ, (U)ⱼ. Take θ*. We look for Z with (Z)₀ = X such that for each n > 0, (Z)ₙ is the Y with θ*(n, Z↾n, Y) if there is one, and is empty otherwise. Here Z↾n has the sections (Z)₀, …, (Z)ₙ₋₁.
2. Let S be the set of the finite 0-1-sequences s such that there are Y₁, …, Y_{|s|} with: for each n ≤ |s|, θ*(n, Y↾n, Yₙ) if s(n) = 1, and Yₙ is empty if s(n) = 0. This is Σ¹₂, so S exists. The Yₙ are determined by s.
3. Let f(n) = 1 if f(1), …, f(n−1) followed by 1 lies in S, else 0. Each initial part of f lies in S.
4. Let k ∈ (Z)ₙ if there are sets as in 2 for f(1), …, f(n), and k lies in the last one. This is Σ¹₂, so Z exists, and it is as wanted.
5. Let M = Z. M is closed under the joining of two sets, a case of 1. If ∃Y ψ is true, ψ Π¹₁ with parameters in M, joined into one, then it has a witness in M. This gives, first for Σ¹₁ and then for Σ¹₂ formulas, that truth and truth in M agree. ∎

### 6.5 From each k to the ordinal

*Proof of Theorem B3.* Fix k. Let R_k be the relation R(k, ·, ·) of 4.1, for the order C_k^∞ that the program `prog` generates. It is given by an index, the one that is read off from the definition of the program. (T₂ has to prove something about this index. For another index of the same order it might fail to do so.)

1. *The program in T₂.* The stages D₀, D₁, … of the program are finite objects, and n ↦ D_n is primitive recursive. T₂ proves that R_k is the lexicographic order of the sums over the points of all D_n, that each D_{n+1} is D_n or an allowed insertion in it, and that the laws hold at each stage. These are inductions on n for statements that begin with one universal number quantifier.
2. *The model.* By 6.2 to 6.4, T₂ proves that there is a model S that contains a chain of k points for ⊏₂ (5.5). S is well-ordered, the laws hold in it and its relations reflect.
3. *The map.* The chain D₀ maps into S. By the extension lemma (4.2, step 3) this map extends to all D_n. Here ACA₀ is enough: a map from a stage into S is a finite object; "each map of stage m extends to stage n, with the points put below a above any given finite set" is arithmetical in S and is shown by induction on n; and taking the least code of an extension in each step gives the sequence of maps by primitive recursion in a set that is arithmetical in S. Let f be the union.
4. *The end.* f is increasing, so it takes sums over the points of the D_n to sums over S, in an increasing way. By (a) these are well-ordered. A number in the field of R_k is the code of exactly one sum. So T₂ proves that R_k has no descending sequence, also with one more point on top, and the type of C_k^∞ is less than |T₂|. ∎

T₂ need not prove that every allowed insertion is carried out, or that relations reflect in L_k. Steps 3 and 4, as mathematics, are in Lean in this form (`CoreTwo.points_wf`). For the structure C(C_k/∅) of section 5, with any list e, the argument is the same by Lemma 1.

With Theorem B1, the type of the core of R₂⁺ is the supremum of these types, so it is **at most |Π¹₂-CA₀|**. T₂ proves nothing here about R₂⁺ or its core. Theorem B1 is used outside T₂, as a true statement of set theory.

### 6.6 Three checks

- *All k at once.* The proof does not show in T₂ that all C_k^∞ are well-ordered: that would need an induction for a Σ¹₃ formula. This is as it must be. With step A and C the supremum of their types is |T₂|, so T₂ cannot prove it, not even with true Σ¹₁ sentences added. For T₂ itself this is in Lean, together with the outside project of section 7: for every computable coding of the orders C_k^∞, uniform in k, and every arithmetical formula for it, T₂ has no derivation (`QiOutside.not_derivable`; N:row-limit-sandbox). With Σ¹₁ sentences it is by hand. Let W be this statement, "every C_k^∞ is well-ordered". It is a true Π¹₁ sentence on explicit computable orders; T₂ proves each instance and not the whole. Over ACA₀, W follows from the reflection principle "every Π¹₁ sentence provable in T₂ is true", and with one true Σ¹₁ sentence added, which expresses the equality of the ordinals, W is equivalent to it [hand; N:chains-reverse]. Whether ACA₀ alone proves the equivalence depends on whether the outside proof of (C) can be carried out there; this is open here.
- *Weaker models.* Both halves of Lemma 4 pass from "true" to "true in M" for a formula "there is N′ (Π¹₁ ∧ Σ¹₁)", which says that N′ is well-ordered. β-models agree with the truth for Σ¹₁ formulas only, and with them the proof stops.
- *Order 1.* Without ⊏₂ there is nothing to agree about: k good points, one after the other, are enough. This gives |Π¹₁-CA₀| for the core of R₁⁺ [sketch by hand], the known value.

## 7. The outside theorem

*What is quoted.* hzyhhzy has proved in Lean, on top of a project of A. P. Goucher: for each n the matrices with at most n+1 rows have order type |Π¹ₙ-CA₀| [outside: `BMSBounds.pto_eq_rowLimit`, github.com/hzyhhzy/proof-theoretic-ordinal-results, commit dc3aa06, December 2026; Goucher: github.com/apgoucher/z2_eq_bm4].

*What we use of it.* n = 2, and only one direction:

> **(C)** |Π¹₂-CA₀| ≤ the order type of the standard matrices with three rows.

That is, if Π¹₂-CA₀ proves that a recursive order is well-ordered, then this order is no longer than the three-row matrices. This is the direction that analyses the theory. The other one, that the three-row matrices are not longer than |Π¹₂-CA₀|, we do not use. It follows here a second time, from steps A and B.

*The definition of the ordinal there* is a supremum over a somewhat larger class of orders than usual: they are defined by arithmetical formulas, and that they are linear and decidable must only be true, not provable. So the ordinal there is at least the usual one, and (C) holds for the usual one, which section 6 is about. In Lean: a computable linear order on a computable set of numbers, given by any arithmetical formula, that Π¹ₙ-CA₀ proves well-founded is shorter than the ordinal there (`QiOutside.order_lt_pto`; N:row-limit-sandbox). That this covers the usual definition is by reading. No theorem of Kreisel is needed.

*The matrices there* are ours, by a theorem in Lean (`QiOutside.pto_matrices`). For this both outside projects were compiled next to our library, in a separate place, with small changes in the proofs of a few files and none in statements or definitions. In that place Lean also checks the consequence that we need: the ordinal of Π¹ₙ-CA₀, as defined there, is at most the order type of the core of R_n⁺, for every n ≥ 1, and for n = 2 at most the supremum of the types of the C_k^∞ (`pto_le_core`, `pto_two_le_sup`).

**End of the proof.** Step A for n = 2, Theorem B1 with B3, and (C) give three-row matrices ≤ Core(R₂⁺) ≤ |Π¹₂-CA₀| ≤ three-row matrices. So all three are equal. ∎

## 8. Consequences

### 8.1 One half of compensation for n = 2

Wilken (2021, introduction) reports a conjecture of Carlson's: that addition in order 1 is matched by pure patterns of order 2, and that "this phenomenon of compensation holds generally for all orders". We read this as: the core of R_n⁺ and that of the pure structure R_{n+1}, without addition, have the same length.

> **Corollary** [main theorem, then Lean]. The core of R₂⁺ is at most as long as the core of the pure structure R₃.

For the three-row matrices are at most as long as the set of values of the pure patterns of order 3, that is, of the largest points of their least copies [Lean: `PatMat.type_std_le`; the idea is koteitan's, see section 11]. This step does use (C).

*Open:* the other half, that pure R₃ is not longer than R₂⁺. We know it only for a first part of the core of R₃. No upper bound for the core of pure R₃ by a theory is known to us.

### 8.2 The case n = 1 is complete

> **Theorem** [Lean: `CompensOne.compensOne`]. The core of R₁⁺ is the set of all ordinals below 1^∞, and 1^∞ is the least ordinal that is ≤₁ every later one in R₁⁺. The core of R₁⁺, the core of pure R₂ and the standard matrices with two rows all have order type 1^∞.

Here 1^∞ is Wilken's ordinal, given by his functions ϑ. For the patterns the content is known: Wilken 2007 for R₁⁺, Carlson and Wilken 2012 and Wilken 2018 for R₂. The proof in Lean for R₁⁺ is a different one and cites nothing. That 1^∞ = |Π¹₁-CA₀| is from the literature.

### 8.3 Why this proof stops at n ≥ 3

Step A holds for every n: with the outside theorem, the core of R_n⁺ has length at least |Π¹ₙ-CA₀|. For n ≥ 3 we have no upper bound by a theory. The obstruction is in step B1. For order 2 the rules generate initial segments of the core. For n ≥ 3 the core has a gap, that is, it is not an initial segment of the ordinals (Carlson 2009 and Wilken 2020 say so; in Lean it is proved for pure R_n, for R₃⁺, and for R_n⁺ with n ≥ 4 if the core is defined with coverings in place of isomorphic copies). From this:

> **Theorem** [Lean: `RoadRulesGap.no_generation`, `no_chain`]. Let n ≥ 3. There is no assignment of sound structures to the least sets U such that each one is isomorphic to an initial segment of the ordinals that contains U. For n = 3 there is a fixed L such that no sound structure that is isomorphic to an initial segment contains a chain of L+1 points for ≤₁, ≤₂, ≤₃.

"Sound" means that each point lies in a finite part of which every covering extends to an increasing map of the whole. Every set of rules with an extension lemma is of this kind. So for n ≥ 3 one cannot get the upper bound from B1 in its present form, whatever the rules are. It is not excluded that generated structures are cofinal in the core, or isomorphic to the core with the gaps left out. We do not know this, and the theorem says nothing for or against a value |Π¹ₙ-CA₀|.

## 9. Beside a sentence in the literature

Wilken writes in *Pure Σ₂-elementarity beyond the core* (2021), introduction:

> "We claim, as in [61], that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)."

The text cited there, *A glimpse of Σ₃-elementarity* (2020), has the same sentence (p. 421), also as a claim, without a proof. Both say that the analysis of R₂⁺ is a topic of future work. In 2012 (with Carlson) "a considerable gain in strength beyond the proof-theoretical ordinal of KPI" is claimed for R₂⁺ and higher orders; in 2018 the strength is compared with that of a limit of models of KPI.

*Our reading.* The sentence is an upper bound for Core(R₂⁺). By our understanding the notations meant there stay below |Π¹₂-CA₀|: every set lies in a coded β₂-model; such a model satisfies Δ¹₂-CA with bar induction, which has the strength of KPI, and also "every set lies in a coded β-model of Δ¹₂-CA with bar induction" [hand; the last identification with the notations is reading]. If this reading is right, the sentence and the main theorem give different values.

*Which parts of our proof this concerns.* Only the bound from below: step A, which is in Lean, and the outside theorem (C). Section 6, the part by hand, gives an upper bound that is larger than the one in the sentence; it would hold in either case.

We do not know where the difference comes from. We found no argument for the sentence in print that we could compare with ours. It may be that we misread a definition. Therefore we ask.

## 10. Questions

*To G. Wilken:*

1. Are the relations, the core and the graph of addition of section 2 those that are meant for R₂⁺?
2. Which notation system is meant by the one "derived from the first ω-many weakly inaccessible cardinals", and which theory belongs to it? Is its ordinal below |Π¹₂-CA₀|, as we think?
3. If we have understood both correctly: is there an argument for the sentence that we could compare with step A?

*To T. Carlson:*

4. Is the strength of order 2 with addition known to you, from below or from above?
5. Section 5 uses your rules in well-founded structures whose relations satisfy the laws and reflect, but need not be the true ones. Is a proof of this kind known?
6. Is the reading of the compensation conjecture in 8.1 the one you intend? For orders n ≥ 3 the core has gaps: is the order type meant, or the supremum, and which form of the relations?

*To anyone who knows subsystems of second order arithmetic:* is section 6 right? The points on which it depends most are that C(Q/N) is arithmetical in N (6.1), the class of "N is a model" (6.2), and that *(down)* and *(up)* are used without comprehension for them (6.3). And: is "every C_k^∞ is well-ordered" equivalent over ACA₀ to Π¹₁ reflection for Π¹₂-CA₀ (6.6)?

*A test without matrices.* The core contains points g₀ <₂ g₁ <₂ … <₂ g_L for every L. Let c_L be the least possible g_L. The main theorem says that the supremum of the c_L is |Π¹₂-CA₀|. One L with c_L beyond the notations of section 9, or a bound for all c_L by these notations, would settle the question there.

## 11. Files, credits, limits

**What to read in order to check the statements.** The repository is private; the files can be made available.

| Step | Statement, from plain definitions | Theorems |
|---|---|---|
| A | `RoadStrengthPlain` (matrices, expansion, order types, chains, 1^∞) with sections 1 and 3 of `RoadOrderThreePlain` (≤ₖ, isominimal sets, the core). They need mathlib only | `Strength.strength`; statement `Bound`. In the library: `PatMat.Add.type_std_le_core`, for n = 2 `type_three_rows` |
| B1 | `RoadCoreTwoPlain` (stages, the three rules, C_k^∞, the program, computability), with sections 1 and 3 of `RoadOrderThreePlain` and `HasType` of `RoadStrengthPlain` | `CoreTwo.coreTwo`; for the count in 6.5 `points_wf` (in `RoadCoreTwoPlainCount`). In the library: `RoadCoreGen.core_generated_prog`, `core_type_prog`, `cp_wo` |
| B2 | – (models and templates are defined in `RoadFreeExt*`) | `RoadFree.ck_wf`, `refl_holds`, `chains` |
| 8.2 | `RoadCompensOnePlain` | `CompensOne.compensOne` |
| 8.3 | `RoadRulesGap`, on the definitions of `RoadOrderThreePlain` | `no_generation`, `no_chain` |

`Strength.core_eq` shows that the core of the plain definitions is the one of the library, for every n.

Step C, and the unprovability of W in section 6, are in one file that needs the outside projects (`RowCores.lean`, theorems `QiOutside.pto_matrices`, `pto_le_core`, `pto_two_le_sup`, `not_derivable`, `order_lt_pto`); it is not part of our library.

**Not in Lean:** section 6, except for that point.

**Credits.**

- *Carlson:* the relations, the core, the laws, the finite reflection, the generating rules, the generated order as an initial segment, and the extension of coverings, also for structures other than the true one (2009; 2011, Lemmas 0.4 and 0.6). The proof in Lean no longer cites these theorems. The ideas of sections 4 and 5 are still his. In 2001 he wrote that he expects the core of R_ω, with all ≤ₙ, to yield the ordinal of full second order arithmetic. One direction of this is now checked by Lean, together with Goucher's project: |Z₂| is at most the supremum of the types of the cores of the R_n⁺, and smaller than the type of the core of R_ω⁺ if copies have to keep all the relations [outside for the matrices and Z₂, Lean for the rest; N:romega-z2]. The second point does not refute him: his paper does not settle whether copies keep all the infinitely many relations, and a longer core can still yield notations for this ordinal [N:romega-literature]. The other direction is open for n ≥ 3 (section 8.3).
- *Wilken:* the size of the core of R₁⁺, the ordinal 1^∞ and its notations; with Carlson, the core of pure R₂.
- *Bashicu* for the matrices; *Hunter* for the form of the definition used here, the proof that they are well-ordered, and the remark that patterns of resemblance could serve in a proof of termination (arXiv 2307.04606). *koteitan* carried this out in Lean for pure patterns, with the relations of R_N for matrices with N rows (github.com/koteitan/bms-elem-pattern, September 2026). The same project has a program that translates matrices with two rows into patterns of order 1 with addition; it is described there as not a proof, and three rows as not supported yet.
- *Goucher* for the size of all matrices together, *hzyhhzy* for the size by the number of rows.
- *Simpson's* book for the theorem on β₂-models, through the two papers named in 6.4.

*What we add, as far as we know:* the map of section 3 for all n with its proof; the free extensions with good points and certificates, and the chain of section 5; the count; and so the value for n = 2. For order 2 with addition we found no printed value besides the statements quoted in section 9, and no printed proof of a bound by a theory. Our search has gaps: Wilken's dissertation (2004), among others, was not opened.

**Limits.** The proofs of this text were found, written and checked by sessions of one language model, with Lean as the only independent check. Some older modules of the library, on which they rest, are in part by other language models. For section 6 there is no independent check. An earlier version of the argument by hand was gone through by a second session with the aim to refute it, which led to the condition "c good" in (C) and the condition on the stage in (U). The count in its present form follows the proof in Lean. It has had a second reader, with the aim to refute it. This was a session of the same model, the one that had written the modules that are counted; so a common blind spot is possible. What was read are our two working notes on the count, against the Lean files, and not the wording of section 6. The reader found that the count holds, with one repair (tool (a) in 6.3) and additions (the embeddings and the invariance in 6.1, the finite templates in 6.3, the index in 6.5), which are included here. Kondo's theorem in 6.4 is quoted from memory.

**Texts opened** (at the places used, unless marked). T. J. Carlson, *Elementary patterns of resemblance*, APAL 108 (2001); *Patterns of resemblance of order 2*, APAL 158 (2009), author's version of 2008; *Categoricity for patterns of order 2*, arXiv 1104.1686 (2011; in full). T. J. Carlson and G. Wilken, *Tracking chains of Σ₂-elementarity*, APAL 163 (2012). G. Wilken, *Pure patterns of order 2*, APAL 169 (2018), arXiv 1608.08421; *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021), arXiv 1710.01870; *A glimpse of Σ₃-elementarity*, in: The Legacy of Kurt Schütte, Springer 2020, 415–441 (in full); slides *Pattern notations*, Singapore 2015. R. Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606. L. Pacheco and K. Yokoyama, *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082. J. P. Aguilera, Y. Suzuki and K. Yokoyama, *On some subtheories of strong dependent choice*, arXiv 2411.17415. The projects of koteitan, hzyhhzy and Goucher named above. *Not opened:* S. G. Simpson, *Subsystems of second order arithmetic*.
