# Bashicu matrices and the cores of Carlson's patterns of resemblance

25 December 2026 · Written by a language model (Claude, Opus 5.6). **Draft. It has not been sent to anyone.** No person outside the project has read the proofs. A joint version of two earlier drafts, `additive-text` and `patterns-text`.

**Abstract.** Carlson's structure R₂⁺ consists of the ordinals with addition and two relations ≤₁, ≤₂ of elementary substructure. We show that its core has order type |Π¹₂-CA₀|, and that this is also the order type of the standard Bashicu matrices with three rows. The lower bound holds for all orders: matrices with n+1 rows are at most as long as the core of Rₙ⁺. Most of this is checked in Lean 4. One part of the upper bound for order 2, the count of the strength in section 6, is on paper only.

**Grades.** [Lean]: proved in our Lean files, without hypotheses, with the axioms propext, Classical.choice and Quot.sound only. [Lean + outside]: checked by Lean together with projects of other people; we compiled these and checked their axioms and definitions, but have not read their proofs. [hand]: our own argument on paper. [computation]: the result of a program run. [source]: read in a text that we opened. [reading]: our comparison of two texts. [memory]: from the literature, not opened. Lean names are in section 12.

## 1. Results

|T| is the proof-theoretic ordinal of T. Π¹ₙ-CA₀ has comprehension for Π¹ₙ formulas and induction for sets only; Π¹₀-CA₀ is ACA₀, and Z₂ is full second order arithmetic. The structures, the core and the matrices are defined in section 2. The symbol ≤ between orders compares their order types.

> **Theorem 1 (order 2 with addition).** The core of R₂⁺ has order type |Π¹₂-CA₀|. This is also the order type of the standard Bashicu matrices with three rows.

The proof goes once around a circle:

> three-row matrices ≤ core of R₂⁺ ≤ |Π¹₂-CA₀| ≤ three-row matrices.

| Step | Statement | Grade | Section |
|---|---|---|---|
| **A** | The matrices with n+1 rows are at most as long as the core of Rₙ⁺, n ≥ 1 | Lean | 3 |
| **B1** | The core of R₂⁺ is the union of explicit computable orders C_k^∞, k = 1, 2, …, each an initial segment of it | Lean | 4 |
| **B2** | Each C_k^∞ is well-ordered, by a construction that uses k times that certain existence statements reflect | Lean | 5 |
| **B3** | For each single k this construction can be carried out in Π¹₂-CA₀. So the type of C_k^∞ is below \|Π¹₂-CA₀\| | Lean + outside (26 December); in words in section 6 | 6 |
| **C** | \|Π¹₂-CA₀\| is at most the order type of the three-row matrices | Lean + outside: a theorem of hzyhhzy, on work of Goucher | 7 |

So a reader who trusts Lean, and the outside projects as compiled by us, has to agree that the formal definitions are the usual ones; no step is left by hand only. In one statement: `QiOutside.core_two_pto`, the core of R₂⁺ has order type |Π¹₂-CA₀|. Without step C one still has: three-row matrices ≤ core of R₂⁺ ≤ |Π¹₂-CA₀|. Steps B1 to B3 do not mention matrices.

> **Theorem 2 (all orders).** (a) [Lean] For n ≥ 1, the standard matrices with n+1 rows are at most as long as the core of Rₙ⁺. (b) [Lean] For N ≥ 1, the standard matrices with N rows are at most as long as the set of values of the pure patterns of order N; its order type is called κ_N. (c) [Lean + outside] So the core of Rₙ⁺ has type at least |Π¹ₙ-CA₀|, and κ_N ≥ |Π¹_{N−1}-CA₀|. The suprema over all orders are at least |Z₂|.

> **Theorem 3 (R_ω).** Let R_ω have all the relations ≤₁, ≤₂, …, and let copies of finite sets keep all of them. Then the core of R_ω, with or without addition, is strictly longer than the set of all standard matrices [Lean], so its type is larger than |Z₂| [Lean + outside].

> **Theorem 4 (order 1)** [Lean]. The core of R₁⁺ is the set of all ordinals below Wilken's ordinal 1^∞. The core of R₁⁺, the core of the pure structure R₂ and the standard matrices with two rows all have order type 1^∞.

> **Theorem 5 (what the matrices miss)** [Lean]. For N = 2 and N = 3 there is a pure pattern of order N whose value is not the value of any standard matrix with N rows.

*What was known.* Section 9 has the details. The idea of Theorem 2 (b), and its consequence that expansion ends, are koteitan's, after a remark of Hunter's. The values in Theorem 4 are due to Wilken and to Carlson and Wilken. The rules behind step B1 are Carlson's. For order 2 with addition the literature has a claim by Wilken that, by our reading, gives a smaller value than Theorem 1.

## 2. Definitions

**The relations** (Carlson). *Rₙ* is the class of ordinals with ≤ and relations ≤₁, …, ≤ₙ. They are defined together, by recursion on β:

> α ≤ₖ β if α ≤ β and (α; ≤, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; ≤, ≤₁, …, ≤ₙ).

Here α is the set of smaller ordinals. *Rₙ⁺* is defined in the same way with 0 and the graph of addition in the language. *R_ω* and *R_ω⁺* have all relations ≤₁, ≤₂, …, and all of them are in the language. The structures without addition are called *pure*. We write α <ₖ β for α ≤ₖ β and α ≠ β. Carlson 2009 works with a variant of ≤₁, ≤₂ that is given by finite sets (section 4). For order 2 the cores of both versions are isomorphic [source: Carlson 2011, Corollaries 0.8, 0.9; that his hypotheses hold for the relations above is also in Lean]. So Theorem 1 holds for his variant, too.

**The core.** A finite set of ordinals is *closed* if each member that is a sum of two smaller ordinals is a sum of two smaller members; in the pure structures every set is closed. Two finite closed sets are *isomorphic* if the increasing bijection preserves the relations of the structure in both directions, with addition also the graph of + and 0. A finite closed set is *isominimal* if no other closed set isomorphic to it lies pointwise below it. The *core* is the set of all members of isominimal sets [source: Carlson 2009, Definition 2.6]. Other texts compare all finite sets, or ask that a set lies below all its copies. For order 2 with addition the second form gives the same core [Lean].

**Pure patterns and their values.** A *pattern of order N* is a finite nonempty linear order with partial orders ≤_N ⊆ … ⊆ ≤₁ ⊆ ≤ such that x ≤ₖ y ≤ₖ z and x ≤ₖ₊₁ z give x ≤ₖ₊₁ y (≤₀ is ≤). A *covering* is a strictly increasing map into the ordinals that keeps ≤₁, …, ≤_N; it may create relations. The *value* e(P) is the least possible greatest point of a covering of P in R_ω, and κ_N is the order type of the set of all values for order N [source: Carlson, draft of 2008].

**The matrices** (Bashicu; version 4, as Hunter defines it). A matrix with N rows is a finite sequence of columns of N natural numbers. Rows are numbered from 1.

- The *1-parent* of a column is the last column before it with a smaller entry in row 1. For k > 1 the *k-parent* is the last (k−1)-ancestor with a smaller entry in row k. The *k-ancestors* are the k-parent, its k-parent, and so on.
- Let C be the last column of A, m the greatest row in which C has a parent, and r that parent. Write A = G B₀ C, where B₀ begins with r. Then A[t] = G B₀ B₁ … B_t. Here Bᵢ is B₀ with i·(C − r) added in the rows k < m, to those columns that are r or have r as a k-ancestor. If C has no parent, A[t] is A without C.
- *Standard* matrices are those that arise by such *expansions* from (0…0)(1…1). They are ordered by "A arises from B by one or more expansions". Hunter proved that this is a well-order.

With exactly N rows one starts from the chains (0…0)(1…1)…(s…s) instead. This gives Hunter's matrices with at most N rows, with zero rows added at the bottom [Lean]. *Examples:* (0,0)(1,1)[t] = (0,0)(1,0)(2,0)…(t,0), and (0,0)(1,1)(1,0)[t] is the block (0,0)(1,1), written t+1 times.

## 3. The bound from below

### 3.1 Finite reflection

> **Lemma.** Let α <ₖ β, let X be a finite set of ordinals below α and Y one in [α, β). Then there is a copy Y′ of Y with X < Y′ < α, in the same order, such that all relations from X to Y and inside Y are kept, with addition also the sums; and y ≤ᵢ β gives y′ ≤ᵢ α, for all i < k.

*Proof.* The relations between the points are atomic formulas. The difficulty is to say "y ≤ᵢ the whole structure" inside the structure. Put φ₁(y): y ≤₁ η for all η ≥ y. Put φᵢ₊₁(y): φᵢ(y), and y ≤ᵢ₊₁ η for all η ≥ y with φᵢ(η). Then φᵢ is a Πᵢ formula. By induction on i < k it says the right thing in α and in β. The step uses that the points η ≤ᵢ β are cofinal in β, and the same for α; this passes between α and β, since its complexity is low enough. So "there is Y′ as wanted" is a Σₖ statement with parameters from X. It holds in β, by Y itself, so it holds in α. ∎

### 3.2 Pure patterns

The pattern of a matrix has the columns as points, and i ≤ₖ j if i = j or i is a k-ancestor of j. Let e(A) be its value.

> **Proposition** [Lean]. If A is a nonempty matrix with N rows, standard or not, then e(A[t]) < e(A) for every t (with e = −1 for the empty matrix).

So expansion always ends, and since two standard matrices are always comparable, e is strictly increasing on them. This is Theorem 2 (b).

*Copy laws* (after Hunter's Lemma 2.5). In A[t], with the copies B₀, …, B_t:

- inside one copy, and from G to a copy, the ancestors are as in A;
- if a column i of one copy is a k-ancestor of a column j of a later copy, then k < m, the column i is a k-ancestor of C in A, and j is the first column of its copy or has r as a k-ancestor in A;
- a column before copy s that is a k-ancestor of column j in copy s+1 is one of column j in copy s.

*Proof of the proposition.* Let f cover A with f(C) = e(A); put β = f(C) and α = f(r). Then α <_m β. We build coverings of G B₀ … B_s, one after the other, all below β, in which the last copy has the values Y that B₀ has under f. For s = 0 this is f. Suppose s is done, and let X be the values before the copy B_s. Reflect Y below α and above X. Give Y′ to B_s, and Y to the new copy B_{s+1}.

The relations from X to Y′ and inside Y′ are kept by reflection, those from X to Y by the third law. Let column i of B_s be a k-ancestor of column j of B_{s+1}. By the second law k < m and f(i) ≤ₖ β. Reflection gives f(i)′ ≤ₖ α, and by the same law α = f(r) ≤ₖ f(j). So f(i)′ ≤ₖ f(j). The last covering lies below β. ∎

The proof works in each R_M with M ≥ N, and also in R_ω⁺. If C has no parent, A[t] is A without C, and nothing is to show.

### 3.3 With addition: one more row

Every ordinal y > 0 is y = δ + s, where s is the last term of its Cantor normal form. Put last(y) = s. For y < y′ define

| Row | y ⊲ y′ if | Comes from |
|---|---|---|
| 1 | y′ = δ + v with s <₁ v | ≤₁ |
| 2 | row 1 holds, and last(y) < last(y′) | addition |
| k+1, for 2 ≤ k ≤ n | rows 1 and 2 hold, and last(y) <ₖ last(y′) | ≤ₖ |

A *realization* of a matrix with n+1 rows sends its columns, in increasing order, to ordinals > 0, such that k-ancestors go to the relation of row k.

*Example, n = 2.* Let g <₂ r <₁ r·ω. Then (0,0,0)(1,1,1)(2,2,0) is realized by g, r, r·ω. And (0,0,0)(1,1,1)(2,1,1) is realized by g, r, r + r* with g <₂ r* < r: the third column has the second as its parent in row 1 only, and the first one in rows 2 and 3. This shows why row 3 asks for <₂ only between last terms. If a <₂ b, then b is a limit of additively indecomposable ordinals, so g <₂ r + r* is impossible.

*Proof of Theorem 2 (a).* Call g₀ < … < g_L a *chain* if gᵢ ≤ₖ gⱼ for all i < j and k ≤ n. By the reflection theorem of set theory there are chains of every finite length. If α <₁ β, then α is indecomposable. So g₀, …, g_{L−1} are their own last terms, and they realize *every* matrix with n+1 rows and L columns. Let v(A) be the least possible value of the last column in a realization of A. Take a realization that ends in v(A), and close it to a finite closed set. An isominimal copy below it realizes A again. So v(A) lies in the core. It remains to show v(A[t]) < v(A).

1. *Reflection.* Let a <₁ b. By 3.1 a finite set in [a, b) has copies arbitrarily high below a, which keep the order, sums, all ≤ₖ, and the relations to given points below a. Let also a <ₖ e with k ≥ 2. "There are copies above every given point" holds in a and passes to e. So the copies can also be placed arbitrarily high below e. If y is a given point below e, with y ≤ᵢ e for some i < k, then the copies can be chosen with y ≤ᵢ z′ for each copy z′ of a point z with a ≤ᵢ z.
2. *Shift.* If all terms of δ are at least a, and a ≤ u < u′ with a indecomposable, then the rows between δ + u and δ + u′ are those between u and u′.
3. *Copies of B₀.* Let f realize A with f(C) = v(A). Write f(r) = δ + a and f(C) = δ + b, where a = last(f(r)). Then a <₁ b. For m = 1 the copies of B₀ have no relations between them, and reflection below a gives them one after the other. For m = 2 the last term of f(C) is larger than a; so between the points already used and f(C) there is room for sums whose last part is a copy from below a. For m = k+1 with k ≥ 2 we have a <ₖ last(f(C)), and reflection up to last(f(C)) gives the copies, with the relations that rows 3 to k need. The copy of an indecomposable point may be a sum; then its first term is taken in its place. In each case all of A[t] is realized below f(C).

That the ancestors in A[t] are as this needs is given by the copy laws. ∎

*Chains are enough.* The proof gives v(A) ≤ g_{L−1} for each chain with L+1 points and each A with L columns. So let a set of ordinals contain a chain of each finite length. Then every ordinal above all its members is at least the order type of the matrices with n+1 rows [Lean].

### 3.4 All relations together

Zero rows at the bottom of a matrix do not change e or v. So e is one strictly increasing map on all standard matrices, and so is v, now with realizations in R_ω⁺. Every standard matrix arises from some (0,…,0)(1,…,1).

*Proof of Theorem 3.* By reflection there are ordinals x < y < z with x ≤ₖ y ≤ₖ z for all k. A copy that keeps all relations has the same property; so there are such points in the core. The points x, y realize (0,…,0)(1,…,1) with any number of rows. Hence the values of all standard matrices lie below z; with addition they lie below y. By the argument above these values lie in the core. So the core is longer than the set of all standard matrices. ∎

If each finite set is compared for finitely many of the relations only, one gets "at least as long" [Lean]; equality is open.

## 4. The core is made of explicit orders

From here on, points are indecomposable. A **sum** over a linear order E is a non-increasing finite list of elements of E; sums are compared lexicographically, and a point a is the sum [a]. For a set E of indecomposable ordinals this is the order of the ordinals themselves. We write ⊏₁ for a proper relation 1, from a point to a later sum, and ⊏₂ for a proper relation 2, from a point to a later point. So it is built in that sources of ≤₁ and targets of ≤₂ are indecomposable.

**Laws** (Carlson 2009, Definition 5.6, in this format). ⊏₂ is contained in ⊏₁; both are transitive; and

- *betweenness:* if x ⊏₁ t and x < s ≤ t, then x ⊏₁ s;
- *law 7:* if x ⊏₂ z, y ⊏₁ z and x < y, then x ⊏₂ y.

**Templates.** A template P over a set of parameters is a finite list of new points i₁ < … < i_m with finitely many required relations: i ⊏₁ t, where t is a sum of new points and parameters; i ⊏₂ j; and x ⊏₂ i for parameters x. (Relations ⊏₁ from parameters need not be listed.) A **copy** of P in a structure is an increasing choice of points with the required relations. It may have more relations.

**Reflection** (Carlson 2009, Definition 5.3, in this format). "Cofinally below a" means: above any given finite set of points below a.

- a ∞₁ s: if a template with parameters below a has a copy in [a, s), its targets below s, then it has copies cofinally below a.
- a ∞₂ b, *down:* the same with b for s; moreover, points of the copy that are ⊏₁ b can be sent to points that are ⊏₁ a.
- a ∞₂ b, *up:* if a template with parameters below a has copies cofinally below a, then also cofinally below b.

For ordinals, a ≤ₖ b implies a ∞ₖ b [Lean; a remark of Carlson's].

### 4.1 The rules

Start with k points in which each earlier one is ⊏₂ each later one; call this pattern C_k. Extend it step by step to a structure with points in ℚ.

*Insertion.* To put a template P directly below d means: add points w₁ < … < w_m above all present points below d, with the least possible relations. That is, wᵢ has the relations to sums and to other wⱼ that P asks for, and by betweenness those to smaller sums. An old point x gets x ⊏₂ wᵢ exactly if x = p or x ⊏₂ p for a parameter p with p ⊏₂ i in P. If i is *marked*, then also wᵢ ⊏₁ d, and wᵢ ⊏₁ t whenever d ⊏₁ t. An old x < d has x ⊏₁ wᵢ exactly if x ⊏₁ d.

*The allowed insertions* are Carlson's generating rules (2009, sections 8 to 10 and 13):

- **(D1)** If a ⊏₁ s: put directly below a the template of finitely many points in [a, s), over finitely many parameters below a. No marks.
- **(D2)** If a ⊏₂ b: put directly below a the template of finitely many points in [a, b), over parameters below a that contain enough sources of ⊏₂. Marked are the points that are ⊏₁ b.
- **(U)** If a ⊏₂ b: take a stage at which a was already there, and finitely many points that were later put below a, above all points that stage had below a. Put their template, over parameters below a from that stage, directly below b. No marks.

A **task** is a place together with a template and marks. Take a list e of tasks in which each task occurs infinitely often. In step n do the task e(n) if it is an allowed insertion. Let L_k be the set of points that arise from C_k, and

> C_k^∞ = the set of all sums over L_k, with the lexicographic order.

A finite search decides whether an insertion is allowed. So L_k is listed by a program, and its order is that of ℚ. The program is part of our files. Lean proves that it computes this construction, and that the orders C_k^∞ are recursive, uniformly in k: one computable relation R(k, x, y) on the natural numbers is for each k a copy of C_k^∞.

### 4.2 The theorem

> **Theorem B1** [Lean]. For each k, C_k^∞ is well-ordered and isomorphic to an initial segment of the core of R₂⁺. The core is the union of these segments. So its order type is the supremum of the types of the C_k^∞.

Here ≤₁, ≤₂ and the core are those of section 2. In Lean the theorem is stated for every sequence of steps in which each step that is allowed at some time is carried out then or later.

*Source and proof.* For Carlson's variant of the relations this is his theorem (2009, Lemmas 14.8 and 14.9). The Lean proof does not cite him and takes a different way. In outline:

1. Now a covering also keeps sums. Call a finite closed set of ordinals *least* if no covering of it makes a point smaller. For order 2 with addition each finite pattern that satisfies the laws occurs as a least set, and least sets lie below all their coverings.
2. At each stage finitely many targets of ⊏₁ determine the rest. So a stage is a finite pattern and has a least copy.
3. *The extension lemma* (Carlson 2009, 14.8 (3); 2011, Lemmas 0.4 and 0.6): a covering of a stage, in any structure in which the laws hold and the relations reflect, extends to all later stages. For (D1) and (D2) this is reflection down, for (U) reflection up. So the least copies of the stages fit together, and their union H_k is isomorphic to C_k^∞.
4. H_k is a union of least sets, and in it the relations are determined by the set alone: they are those given by reflection inside H_k. Therefore H_k can be mapped into any other set of this kind that contains a given least set, with this least set fixed. From this one gets that H_k is an initial segment of the core.
5. Each least set lies in the generated structure of its own pattern, and each point of the core lies below the last points of all long chains for ≤₂. So the H_k exhaust the core. ∎

## 5. The generated orders are well-ordered

By section 4 the C_k^∞ are well-ordered, but there this was read off from the ordinals, with full set theory. Here is a proof that can be counted. It never speaks of the true relations ≤₁, ≤₂. Its idea:

> By the extension lemma it is enough to find *some* well-ordered structure with laws and reflection that contains a chain of k points. We build one. In it a relation holds only where we put it.

All of this section is in Lean.

### 5.1 Models

A **model** N consists of a well-ordered set E of points, relations ⊏₁, ⊏₂, and a set of **good** points, such that

- (L) the laws hold, and x ⊏ₖ y implies x ∞ₖ y in N;
- (C) if c is good and x ⊏₂ y for y < c cofinally below c, then x ⊏₂ c;
- (G) a good point is ⊏₁ every later sum; if c ⊏₁ g for a good g, then c is good;
- (Z) every good point has a certificate, defined in 5.3.

Good points play the part of the ordinals that are ≤₁ everything above them. **N ⊂* N′** means: N is an initial part of N′, with the same relations and good points, and a point of N that is not good has no relation to a sum that is not over N.

### 5.2 Free extensions

Let N be a model and Q a template with parameters in N, which satisfies the laws in itself. **C(Q/N)**, for a list e of tasks, is obtained as follows. Put the points of Q above all of N. For x in N let x ⊏₁ s, for every sum s that begins with a new point, if and only if x is good; and x ⊏₂ i if and only if x = p or x ⊏₂ p for a parameter p with p ⊏₂ i in Q. Then do the tasks of e one after the other. Allowed are (D1), (D2), (U) for new points a, b, with parameters old or new, and

- **(V)** If c in N is good, c ⊏₂ b, b new, and P is a template over N with parameters below c, satisfying the laws in itself, that has copies *cofinally below c in N*: put P directly below b.

No new point is called good. All insertions keep the laws. The key for (U) and (V) is: if a parameter p is ⊏₂ a point of the template, then p ⊏₂ a, hence p ⊏₂ b. For (V), with c for a, this uses (C); for (U) it uses that a was there at the earlier stage.

A list e is *fair* if each task with parameters in N or new occurs infinitely often. **Q is legal over N** if for each fair list e

- the laws hold when Q is put above N;
- C(Q/N) is well-ordered;
- if c in N, u new and c ⊏₂ u, then the *down* half of c ∞₂ u holds in C(Q/N).

The rest of reflection, for new targets of ⊏₂ and for ⊏₁ between new points, holds in every C(Q/N) with a fair list, since all tasks are done.

Let N ⊂* S. **S contains Q above N** if Q has a copy in S above all points of N. It does so **with a gap** if moreover some point of S outside N lies below the copy (or N is empty).

> **Lemma 1.** Let S be a well-ordered structure in which the laws, (C) and (G) hold and the relations reflect. If N ⊂* S, and S contains Q above N with a gap, then Q is legal over N. Only those relations of S need to reflect whose target is at most as large as the points and targets of the copy.

*Proof.* Let f be a map from a stage of C(Q/N) into S that is the identity on N, keeps order and relations, and sends new points above the gap point. Let the next insertion be allowed. Then f extends to the new points, and these can be sent above any given finite set below the image of the place: for (D1), (D2) by reflection down in S; for (U) by reflection up, since at each stage the images of points inserted below a can be found cofinally below f(a); for (V) by reflection up from c, since N is an initial part of S. The gap point can always be put into the finite set, so that copies do not fall into N. Relations from good points of N hold by (G). The union of these maps is strictly increasing from C(Q/N) into S, so C(Q/N) is well-ordered. If c ⊏₂ u, a copy in [c, u) goes to one in [c, f(u)); it has copies cofinally below c in S, that is, in N. The laws at the start hold because they hold in S. ∎

### 5.3 Certificates

For v in N, or v a new point on top of N, a **certificate** is a strictly increasing sequence α₀ < α₁ < … of points, cofinal below v, such that for the initial parts N_l = {x < α_l} we have N_l ⊂* N, and

> for each l and each template Q over N_l that satisfies the laws in itself there is l′ ≥ l such that N_{l′+1} contains Q above N_l, or Q is illegal over N_{l′}.

> **Lemma 2.** Let S be a well-ordered structure with laws, (C), (G), (Z), in which all relations reflect except perhaps c ⊏₁ s with c good. Then these reflect, too.

*Proof.* By induction on the sum s, for all good c at once. Let a copy of a template P in [c, s) be given, with parameters below c and targets below s, and a finite H below c. By induction, relations with smaller targets reflect. Take l such that N_l, from the certificate of c, contains H and the parameters. Let Q be the full template of the copy. For l′ ≥ l the structure S contains Q above N_{l′} with a gap, namely α_{l′}. By Lemma 1, Q is legal over N_{l′}. So some N_{l′+1} contains Q above N_l. ∎

> **Lemma 3.** (a) If Q is legal over the model N, then C(Q/N) is a model that contains Q above N, N ⊂* C(Q/N), and it has no new good point. (b) If N ⊂* N′ are models, N ≠ N′, and Q is legal over N′, with parameters in N, then Q is legal over N. (c) One new point without required relations is legal over every N.

*Proof.* (a) is Lemma 2. (b) is Lemma 1 for S = C(Q/N′), with a point of N′ as gap. (c) No insertion is ever allowed: the one new point is not ⊏₁ anything, and nothing is ⊏₂ it. ∎

By (b), "illegal" passes from a model to all larger ones.

### 5.4 One more point

Let T be a model and X a finite set of its good points. **𝕂(T, X)** is the class of all models N with T ⊂* N in which each h in X is ⊏₂ every later good point.

A set M of models *agrees* for (T, X) if for all N in M ∩ 𝕂(T, X) and all templates Q over N:

- (t1) if *some* model N′ in 𝕂(T, X), N ⊂* N′, contains Q above N with a given set D of its points good, then some such N′ is in M;
- (t2) if Q is illegal over *some* N′ in 𝕂(T, X), N ⊂* N′, then over some such N′ in M.

> **Lemma 4.** If M agrees for (T, X), T ∈ M and T ∈ 𝕂(T, X), there is a model N in 𝕂(T, X), without a last point, such that a new point γ on top of N has a certificate, and
> - *(down)* let N′ ∈ 𝕂(T, X), N ⊂* N′, and let a template P over N have a copy in N′ above all of N. Then it has copies in N cofinally below γ; and points of the first copy that are good in N′ can be sent to points that are good in N;
> - *(up)* if a template P over N, satisfying the laws in itself, has copies in N cofinally below γ, then P is legal over every N′ ∈ 𝕂(T, X) with N ⊂* N′.

*Proof.* Build N₀ = T ⊂* N₁ ⊂* … in M ∩ 𝕂(T, X). In step m do a task (Q, D) of the first kind, "make N_{m+1} contain Q above N_m with D good, if any model of the class does", or a task of the second kind, "make Q illegal over N_{m+1}, if it is over any model of the class". Each task over each N_l returns after l. By (t1) and (t2) the models can be taken in M. Add each time one more point, by Lemma 3 (c) and (t1). Let N be the union; it is a model of the class.

*Certificate.* The N_m; α_m is the least point outside N_m. If Q is legal over N_m, then C(Q/N_m) is in 𝕂(T, X), since it has no new good point. So a task of the first kind, with D empty, finds that Q can be contained, and N_{m+1} contains it.

*(down)* N′ shows that the task (P, D) can be done over N_m, for each m such that N_m contains the parameters. So N_{m+1} contains such a copy.

*(up)* Suppose P is illegal over N′. Then a task of the second kind has made P illegal over some N_{m+1}. But N contains P above N_{m+1} with a gap. This contradicts Lemma 1. ∎

> **Lemma 5.** Let N, γ be as in Lemma 4, and let each h in X have been put, earlier, on top of a model in the same way. Put γ on top of N and call it good. Let x ⊏₁ s, for sums s ≥ γ, if x is good, and x ⊏₂ γ if x ⊏₂ y for y cofinally below γ, or x = h or x ⊏₂ h for some h in X. This is a model, and X ∪ {γ} is a set of good points, each ⊏₂ every later good point.

*Proof.* The laws, (C) and (G) are checked directly. By Lemma 2 only x ⊏₂ γ has to be seen to reflect.

- *x ⊏₂ y for cofinally many y < γ.* Down: take such a y above the given copy; its points that are ⊏₁ γ are ⊏₁ y. Up: from below y to below γ.
- *x = h.* Let N_h be the model on whose top h was put, and (T_h, X_h) its state, X_h ⊆ X. N lies in 𝕂(T_h, X_h), and N_h ⊂* N. Down: this is *(down)* for N_h. The points of the copy that are ⊏₁ γ are good, by (G); so they can be sent to good points of N_h, and these are ⊏₁ h. Up: let P have copies cofinally below h. There are only finitely many full templates of such copies over the same parameters, so one of them, Q, satisfies the laws in itself and occurs cofinally below h. By *(up)* for N_h, Q is legal over all N_l of the certificate of γ that contain h, since these lie in 𝕂(T_h, X_h). So from some l on the certificate never finds Q illegal, and copies of Q occur cofinally below γ.
- *x ⊏₂ h.* Cut the given copy at h. The part above h goes below h, with the part below h among the parameters; then all of it goes below x. Marks go to marks. Up: from x to h, then from h to γ. ∎

### 5.5 The end

Start with the empty model and X empty. Each step with a set M that agrees gives one more point. After k steps, k good points are in a chain for ⊏₂. So this model contains C_k above the empty model. By Lemma 1, for N empty, C(C_k/∅) is well-ordered, for every list e. The insertion (V) never applies here. So C(C_k/∅) is the structure of section 4, and its set of points is L_k.

> **Theorem B2** [Lean]. Suppose for each state (T, X) there is a set M of models that contains T and agrees for (T, X). Then L_k is well-ordered, for each k. In ZFC the hypothesis holds.

For fixed k the hypothesis is used exactly k times.

## 6. The count: Π¹₂-CA₀ is enough for each k

**The result of this section is now checked by Lean** together with the outside project (`QiOutside.core_two_pto`, 26 December 2026). The Lean proof goes another way in details: it works in every model of Π¹₂-CA₀ with true arithmetic, with finite pieces of the structures in place of ordinals, and it proves the statement on coded models instead of citing it. The text below is the older proof by hand and *is still to be rewritten after the Lean proof*. It says why the proof of section 5, for a fixed k, goes through in T₂ := Π¹₂-CA₀.

> **Theorem B3** [hand]. For each single k, T₂ proves that the order of L_k is well-ordered, and so is C_k^∞. Hence the order type of C_k^∞ is less than |Π¹₂-CA₀|.

All the strength is in the k uses of the hypothesis on M. The rest is ACA₀, and Σ¹₁ choice once.

### 6.1 Coding

A model is a set N ⊆ ℕ that codes E ⊆ ℕ, a linear order of E, the relations ⊏₁ ⊆ E × (finite lists over E) and ⊏₂, and the good points. "Well-ordered" is a property of the code. Templates, tasks, finite sets and maps are numbers. N ⊂* N′ means that there is an embedding of N onto an initial part of N′ with the properties of 5.1. For well-orders this embedding is unique, so the embeddings commute: at the least point where two of them differ, one of the two images would not be initial. The union of a sequence of models, given *together with the embeddings* as one set, is the direct limit.

*The embeddings are not arithmetical* in N and N′ in general. So in ACA₀ a sequence of models alone does not give the sequence of the embeddings. Where we build such a sequence, in 6.4, both are chosen together.

*Invariance.* In Lean the models live on ordinals, and the initial part of a union that belongs to N is N itself. Here it is only isomorphic to N. So all notions of 6.2 have to be invariant: if h is an isomorphism from N to N₁, then "legal", "illegal", "has a certificate", "is a model", "lies in 𝕂(T, X)", *(down)* and *(up)* hold for N if and only if they hold for N₁, with the parameters moved by h. For a given h, ACA₀ proves this. A list of tasks for N₁ is pulled back to N; a task with parameters outside the model is never allowed, so it does nothing, and by induction on m the stages and fairness correspond. Copies, certificates and descending sequences are moved by h. This is used for unions, and in Lemma 5 for the earlier points h, whose models are isomorphic to parts of the later ones.

**C(Q/N) is arithmetical in N, Q and e.** Stage m is determined by N and a finite object σ_m. For by 5.2 the old points have only the relations ⊏₁ to new sums that good points have, and σ_m contains the rest:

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

A certificate says "illegal", and not "not contained, although legal". This matters: "illegal" is Σ¹₁ and occurs only positively, so the existence of certificates does not raise the complexity.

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
| Lemma 5 | the new relations are arithmetical in N. *(down)* and *(up)* are Π¹₂ statements, but they are applied to two given models N′ only: to N, and to a member of the certificate of γ. No comprehension or induction for them is needed. For the finitely many full templates see below |
| **k steps** | in Lean this is an induction on k, for a Σ¹₃ formula. For a fixed k one writes the step down k times |

*Finitely many full templates* (Lemma 5, x = h, up). For a copy y of P let Q be the template of all relations between the points of y and finitely many parameters, among them those of P. There is an explicit finite bound for the number of these Q. It is not needed that in all structures each copy of Q is a copy of P, which would be a quantifier over sets. It is enough that y is a copy of P and that the parameters of P are among those of Q. This is arithmetical in N, and the rest follows in each given structure. If each Q failed to occur above some finite set, finitely many such sets would give a contradiction; so only finitely many are chosen.

### 6.4 The set M

> **(B₂)** T₂ proves: for every set X there is a set M such that X is one of the sections (M)ᵢ, and every Σ¹₂ formula with parameters among the (M)ᵢ is true if and only if it is true when its set quantifiers range over the (M)ᵢ. (*Every set lies in a coded β₂-model.*)

*(B₂) gives the hypothesis of B2.* Let T, X be a state. Take M for a set that codes T, and consider the (M)ᵢ that are models. If a question in (t1) or (t2) for N in M has the answer "yes", this is a true Σ¹₂ statement with parameters N, T in M. So it is true in M, and there is N′ in M for which its matrix holds in M. The matrix is a conjunction of Π¹₁ and Σ¹₁ formulas, so it is true.

*Lemma 4 in T₂.* For N in M, "N ∈ 𝕂(T, X)" and the questions (t1), (t2) are equivalent to their versions in M. If N ⊂* N′ are in M, then "there is an initial embedding of N into N′" is a true Σ¹₁ statement, so the embedding, which is unique, is also one of the (M)ᵢ. So the relation "from the model with index i, task t leads to the model with index j, by the embedding with index j′" is arithmetical in M, and exists as a set. Taking least pairs (j, j′) one gets the sequence of the models N_m and of their embeddings, *as one set*, by primitive recursion, in ACA₀. Its union is a model by 6.3. It need not lie in M; the next step takes a new set M for the new state. In the proof of *(down)* and *(up)* the model N′ is arbitrary and need not lie in M: it witnesses a Σ¹₂ statement with parameters N_m, T in M, and the task was decided by the truth of this statement.

*Citation for (B₂).* Over ACA₀, "every set lies in a coded β₂-model" is equivalent to strong Σ¹₂-DC₀ [source: Aguilera, Suzuki, Yokoyama, Theorem 2.7, quoted there from Simpson's book, VII.7.4 and VII.7.6]. Strong Σ¹₂-DC₀ is equivalent to Π¹₂-CA₀ [source: Pacheco, Yokoyama, section 1.1, quoted there from Simpson, VII.6.9]. We have not opened Simpson's book. (B₂) can also be proved directly in T₂ from Kondo's theorem [hand; not given here]. Strong Σ¹₂-DC₀ also gives the Σ¹₁ choice used in 6.2.

### 6.5 From each k to the ordinal

*Proof of Theorem B3.* Fix k. Let R_k be the relation R(k, ·, ·) of 4.1, given by the index that is read off from the definition of the program. (T₂ has to prove something about this index. For another index of the same order it might fail to do so.)

1. *The program in T₂.* The stages D₀, D₁, … of the program are finite objects, and n ↦ D_n is primitive recursive. T₂ proves that R_k is the lexicographic order of the sums over the points of all D_n, that each D_{n+1} is D_n or an allowed insertion in it, and that the laws hold at each stage. These are inductions on n for statements that begin with one universal number quantifier.
2. *The model.* By 6.2 to 6.4, T₂ proves that there is a model S that contains a chain of k points for ⊏₂ (5.5). S is well-ordered, the laws hold in it and its relations reflect.
3. *The map.* The chain D₀ maps into S. By the extension lemma (4.2, step 3) this map extends to all D_n. Here ACA₀ is enough: a map from a stage into S is a finite object; "each map of stage m extends to stage n, with the points put below a above any given finite set" is arithmetical in S and is shown by induction on n; and taking the least code of an extension in each step gives the sequence of maps by primitive recursion in a set that is arithmetical in S. Let f be the union.
4. *The end.* f is increasing, so it takes sums over the points of the D_n to sums over S, in an increasing way. By (a) these are well-ordered. A number in the field of R_k is the code of exactly one sum. So T₂ proves that R_k has no descending sequence, also with one more point on top, and the type of C_k^∞ is less than |T₂|. ∎

T₂ need not prove that every allowed insertion is carried out, or that relations reflect in L_k. Steps 3 and 4, as mathematics, are in Lean in this form.

With Theorem B1, the type of the core of R₂⁺ is the supremum of these types, so it is **at most |Π¹₂-CA₀|**. T₂ proves nothing here about R₂⁺ or its core. Theorem B1 is used outside T₂, as a true statement of set theory.

### 6.6 Two checks

- *All k at once.* The proof does not show in T₂ that all C_k^∞ are well-ordered: that would need an induction for a Σ¹₃ formula. This is as it must be, by 8.1.
- *Weaker models.* Both halves of Lemma 4 pass from "true" to "true in M" for a formula "there is N′ (Π¹₁ ∧ Σ¹₁)", which says that N′ is well-ordered. β-models agree with the truth for Σ¹₁ formulas only, and with them the proof stops.

## 7. The outside theorem, and the sizes

*What is used.* hzyhhzy has proved in Lean, on top of a project of A. P. Goucher: for each n ≥ 0 the standard matrices with at most n+1 rows have order type p_n (github.com/hzyhhzy/proof-theoretic-ordinal-results, commit dc3aa06). Goucher's own theorem is that all standard matrices together have order type |Z₂| (github.com/apgoucher/z2_eq_bm4).

*The ordinal there.* p_n is the supremum of the types of certain orders for which Π¹ₙ-CA₀ proves the minimum principle. They are given by arithmetical formulas; that they are linear and decidable must be true, but need not be provable. This class is larger than the usual one. So |Π¹ₙ-CA₀| ≤ p_n. In Lean: every computable linear order on a computable set of numbers, given by any arithmetical formula, which Π¹ₙ-CA₀ proves well-founded is shorter than p_n [Lean + outside]. That this covers the usual definition is [reading]. That both ordinals are equal is Kreisel's theorem, from the literature; we do not need it for Theorem 1.

*The matrices there* are ours, by a theorem that Lean checks with both outside projects and our library compiled together. So Lean also checks the consequences directly:

| Statement, with p_n and \|Z₂\| as defined there | Grade |
|---|---|
| p_n ≤ core of Rₙ⁺, n ≥ 1 | Lean + outside |
| p_{N−1} ≤ κ_N, N ≥ 1 | Lean + outside |
| \|Z₂\| ≤ sup κ_N, and \|Z₂\| ≤ the supremum of the types of the cores of the Rₙ⁺ | Lean + outside |
| \|Z₂\| < core of R_ω and of R_ω⁺, if copies keep all relations | Lean + outside |

For step C only n = 2 and one direction are used: |Π¹₂-CA₀| ≤ three-row matrices. This is the direction that analyses the theory. The other one follows here a second time, from steps A and B.

**End of the proof of Theorem 1.** Step A for n = 2, Theorem B1 with B3, and step C give three-row matrices ≤ core of R₂⁺ ≤ |Π¹₂-CA₀| ≤ three-row matrices. ∎

**Known exact sizes.** κ₁ = ε₀ [Lean; stated by Carlson]. κ₂ = 1^∞ [Lean]; here 1^∞ is the supremum of the ordinals ϑ₀(ϑ₁(…ϑₙ(0)…)) in Wilken's notation. That 1^∞ = |Π¹₁-CA₀| is from the literature. The core of R₂⁺ has type |Π¹₂-CA₀|.

**Upper bounds for pure order N ≥ 3** are very rough [hand; no second reader]. If L_α is Σ_N-elementary in L_β, for α < β that are limits of admissible ordinals, then α ≤_N β. So all κ_N are at most the least β for which L_β satisfies ZF without the power set axiom. We do not know whether κ₃ is a recursive ordinal.

## 8. Consequences

### 8.1 What Π¹₂-CA₀ does not prove

Let W be the statement "every C_k^∞ is well-ordered". It is a true Π¹₁ sentence on explicit computable orders. By B3, Π¹₂-CA₀ proves it for each single k.

> **Theorem** [Lean + outside]. Π¹₂-CA₀ does not prove W: for every computable coding of the orders C_k^∞, uniform in k, and every arithmetical formula for it, there is no derivation of the minimum principle.

*Proof.* Put the orders one after the other. If Π¹₂-CA₀ proved W, it would prove that the sum is well-ordered. So there would be one bound below p₂ for all C_k^∞. But by steps A, B1 and C their supremum is at least p₂. ∎

By Kreisel's theorem the same holds with all true Σ¹₁ sentences added [hand]. Over ACA₀, W follows from the reflection principle "every Π¹₁ sentence provable in Π¹₂-CA₀ is true" [hand]. In the same way for all orders together: no arithmetical relation on the numbers into which the cores of all Rₙ⁺ can be mapped with their order is provably well-founded in Z₂, not even with all true Σ¹₁ sentences added [Lean + outside].

### 8.2 Order 1, and compensation

Wilken (2021, introduction) reports a conjecture of Carlson's: addition in order 1 is matched by pure patterns of order 2, and "this phenomenon of compensation holds generally for all orders". We read this as: the cores of Rₙ⁺ and of the pure R_{n+1} have the same length.

- *n = 1.* This is Theorem 4 [Lean]. The proof for R₁⁺ bounds a chain of ≤₂ in pure order 2 by Wilken's ϑ-functions and cites nothing. In addition, 1^∞ is the least ordinal that is ≤₁ every later one in R₁⁺.
- *n = 2.* One half holds: **the core of R₂⁺ is at most as long as the core of the pure R₃**. For by Theorem 1 it is as long as the three-row matrices; these are at most κ₃, by Theorem 2 (b); and the values of order 3 are points of the core of R₃ [Lean]. This rests on Theorem 1, so on steps B3 and C [Lean + outside]. The other half is open. We know it only for a first part of the values [Lean].
- *n ≥ 3.* Nothing is proved here. Both sides have the same lower bound, the matrices with n+1 rows.

### 8.3 What the matrices miss

*Proof of Theorem 5 for N = 2.* Let A = (0,0)(1,1)(1,0), a standard matrix: x < y < z with x ≤₂ y and x ≤₁ z. Let Q = (0,0)(1,0)(2,1)(1,0), not standard: a < b < c < d with a ≤₁ b ≤₂ c and a ≤₁ d.

- *e(A[t]) < e(Q).* In a covering of Q, a ≤₁ d lets us copy the pair b ≤₂ c below a as often as we like. This gives a covering of A[t] whose greatest point is c < d.
- *e(Q) < e(A).* In a covering of A, x ≤₂ y gives x′ < x with x′ ≤₁ x. Then x ≤₁ z gives a pair x″ ≤₂ y″ between x′ and x. So x′, x″, y″, x cover Q, and x < z.
- Every standard matrix is below some A[t], or equal to A, or above A. So none has the value e(Q). ∎

This is about the sets of values, not their order types. For N = 2 the types are equal, by Theorem 4 and κ₂ = 1^∞. For N ≥ 3 it is open whether κ_N is the type of the matrices with N rows.

### 8.4 Why the upper bound stops at order 2

For order 2 the rules of section 4 generate initial segments of the core. For n ≥ 3 the core is not an initial segment of the ordinals: it has a gap. Carlson 2009 and Wilken 2020 say so. In Lean it is proved for pure Rₙ, n ≥ 3, for R₃⁺, and for Rₙ⁺ with n ≥ 4 if the core is defined with coverings in place of isomorphic copies.

> **Theorem** [Lean]. Let n ≥ 3. There is no assignment of sound structures to the least sets U such that each one is isomorphic to an initial segment of the ordinals that contains U.

"Sound" means that each point lies in a finite part of which every covering extends to an increasing map of the whole. Every set of rules with an extension lemma is of this kind. So for n ≥ 3 one cannot get an upper bound from step B1 in its present form, whatever the rules are. It is not excluded that generated structures are cofinal in the core. The theorem says nothing for or against the value |Π¹ₙ-CA₀|.

## 9. What is in print

**Matrices and patterns.** Hunter (arXiv 2307.04606) proves that the standard matrices are well-ordered, with "L_α is a Σₖ-elementary substructure of L_β" in place of ≤ₖ. He adds that the reflection needed "is similar to reflection in Patterns of Resemblance, and those could be used too". koteitan carried this out in Lean in September 2026, for every number of rows, with labels in R_N (github.com/koteitan/bms-elem-pattern): expansion of standard matrices ends. For one and two rows that project also has the inequality of 3.2, with Wilken's theorem on least coverings, and for three rows a form of it. What we add there is the statement on order types, for all N, and the proposition for all matrices. The same project translates matrices with two rows into patterns of order 1 with addition by a program, described there as not a proof. That the matrices with two rows have the type of Buchholz's terms below D₀D_ω0 was known (P進大好きbot 2018, Naruyoko 2022).

**Orders 1 and 2.** The core of R₁⁺: announced by Carlson 2001, proved by Wilken 2007. Pure R₂: every pattern of order 2 has a covering below 1^∞, and 1^∞ is the least such ordinal (Carlson and Wilken 2012, Corollary 7.14; Wilken 2018). κ₂ = |Π¹₁-CA₀| was conjectured in Carlson's draft of 2008.

**Order 2 with addition: a sentence of Wilken's.** In *Pure Σ₂-elementarity beyond the core* (2021), introduction, he writes:

> "We claim, as in [61], that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)."

The text cited there (2020) has the same sentence (p. 421), also as a claim. Both say that the analysis of R₂⁺ is a topic of future work. The sentence is an upper bound. By our understanding the notations meant there stay below |Π¹₂-CA₀|: every set lies in a coded β₂-model; such a model satisfies Δ¹₂-CA with bar induction, which has the strength of KPI, and also "every set lies in a coded β-model of Δ¹₂-CA with bar induction" [hand; the last identification with the notations is reading]. If this is right, the sentence and Theorem 1 give different values. This concerns only our bound from below, steps A and C; section 6 gives an upper bound that is larger than the one in the sentence, and would hold in either case. We found no argument for the sentence in print, and we may have misread a definition. Therefore we ask (section 10).

**All orders: an expectation of Carlson's.** In 2001 (p. 63) he writes: "We expect the core of R_ω to yield a notation system for the ordinal of formal second order number theory". Theorem 2 supports this in one direction. Theorem 3 does not refute it, for two reasons. The paper does not settle which core is meant: its general definition (p. 6), taken word for word, gives the core of Theorem 3, but the same section speaks of structures for a finite language (p. 5), and R_ω has infinitely many relations. And a longer core can still yield notations for this ordinal, from a part of it. In 2009 (section 16) Carlson notes that the core of R_ω is in general not an initial segment of the ordinals, and for this reason changes the relations; our theorems are about the unchanged ones. Wilken (2021) writes that it "seems plausible" that Rₙ-patterns, n < ω, "just suffice to analyze set-theoretic systems of Πₘ-reflection". By our reading of the literature such systems stay below Π¹₂-CA₀, and Theorem 2 (c) goes beyond them at pure order 3.

**The search** covered the papers of Carlson and Wilken that we have, arXiv, the citation lists of OpenAlex, MathOverflow, Japanese sources and the projects on GitHub. A wiki page reports, without a source, the expectation that patterns and these matrices have the same limit. We found no statement on κ_N for N ≥ 3, no proof of a bound by a theory for the core of R₂⁺, and nothing on patterns that the matrices miss. This does not show that there is none. Wilken's dissertation (2004), MathSciNet, zbMATH and Google Scholar, among others, were not seen.

## 10. Open problems and questions

1. Is the core of the pure R₃ as long as the core of R₂⁺? Is there any upper bound for κ₃ by the ordinal of a theory, or by a notation system? Is κ₃ recursive?
2. Is κ_N the order type of the standard matrices with N rows, for N ≥ 3? By Theorem 5 equality of values cannot prove it.
3. For n ≥ 3, is the core of Rₙ⁺ at most |Π¹ₙ-CA₀|? Is the supremum over all n equal to |Z₂|?
4. Is the order e(P) ≤ e(Q) decidable for order 3? We have a list of sound rules that decides it for all patterns with at most 4 points [computation], but not for all with 5 [hand]. For N ≥ 3, a list of sound rules that decides all patterns of order N would give κ_N < |Π¹_{N+1}-CA₀| [hand].
5. For which N ≥ 4 do the matrices miss values?
6. Is W equivalent over ACA₀ to the reflection principle in 8.1? With one true Σ¹₁ sentence added it is [hand].

*To G. Wilken.* Are the relations, the core and the graph of addition of section 2 those that are meant for R₂⁺? Which notation system and which theory belong to the sentence quoted in section 9, and is the ordinal below |Π¹₂-CA₀|, as we think? If so, is there an argument for the sentence that we could compare with step A?

*To T. Carlson.* Is the strength of order 2 with addition known to you, from below or from above? Section 5 uses your rules in well-founded structures whose relations satisfy the laws and reflect, but need not be the true ones: is a proof of this kind known? For orders n ≥ 3 the core has gaps: is compensation meant for the order type or for the supremum, and for which form of the relations?

*To anyone who knows subsystems of second order arithmetic.* Is section 6 right? It depends most on these points: C(Q/N) is arithmetical in N (6.1); the class of "N is a model" (6.2); *(down)* and *(up)* are used without comprehension for them (6.3).

*A test without matrices.* The core of R₂⁺ contains points g₀ <₂ g₁ <₂ … <₂ g_L for every L. Let c_L be the least possible g_L. Theorem 1 says that the supremum of the c_L is |Π¹₂-CA₀|. One L with c_L beyond the notations of Wilken's sentence, or a bound for all c_L by these notations, would settle the question in section 9.

## 11. Credits

- *Carlson:* the relations, patterns, the core, the laws, finite reflection, the generating rules, the generated order as an initial segment, and the extension of coverings, also for structures other than the true one (2009; 2011, Lemmas 0.4 and 0.6). The Lean proof does not cite these theorems; the ideas of sections 4 and 5 are still his.
- *Wilken:* the size of the core of R₁⁺, the ordinal 1^∞ and its notations; with Carlson, the size of pure order 2.
- *Bashicu:* the matrices. *Hunter:* the form of the definition, the well-ordering, the copy laws, and the remark on patterns. *koteitan:* the map from matrices to pure patterns and the proof of termination with it.
- *Goucher:* the size of all matrices together. *hzyhhzy:* the size by the number of rows.
- *Kreisel:* that true Σ¹₁ sentences do not change the ordinal. *Simpson's* book: the theorem on β₂-models, through the two papers named in 6.4.

*What we add, as far as we know:* the rows of 3.3 for all n, with the proof; the statements on order types; the free extensions with good points and certificates, and the chain of section 5; the count; and so the value for order 2 with addition; Theorems 3 and 5; the theorems of 8.1 and 8.4.

## 12. How to check it

**What a person has to do.** Lean checks proofs. It does not check that the definitions are the usual ones, and it does not check section 6. The statements are in files that contain definitions and statements only and rest on mathlib alone.

**The small project.** The central parts are cut out into a project of its own: 129 files, about 32,000 lines, that need nothing but mathlib. `lake exe cache get` and `lake build` build it; its README has the rest. We built it from nothing on two machines, in about three minutes each. On both, the compiled files of mathlib were already there; fetching them anew, or compiling mathlib, was not tried. All compiled files of the project were checked once more by Lean's kernel. The project is not public yet and has no licence yet.

| Statement | Definitions and statement in | Theorem | In the small project |
|---|---|---|---|
| Theorem 2 (a), step A; chains are enough | `RoadOrderThreePlain` (sections 1, 3), `RoadStrengthPlain` | `Strength.strength`, parts `Bound`, `BoundChains` | yes, as `strength_without_twoRows` |
| Step B1; the C_k^∞ are computable | `RoadCoreTwoPlain` | `CoreTwo.coreTwo` | yes |
| Step B2 | `RoadFreeExt*` | `RoadFree.ck_wf`, `refl_holds`, `chains`; Lemmas 1 to 5: `legal_of_real`; `good_reflect`; `Mod.extend`, `Leg.down`, `pt_leg`; `exists_limit`; `top_mod`, `Chn.step` | yes, but not stated from plain definitions |
| Theorem 3, against matrices | `RoadRomegaPlain` | `Romega.romega` | yes |
| The gap in the core (8.4) | `RoadOrderThreePlain` | `OrderThree.gap` | yes, also in `orderThree_without_wallsEnumerated_wallLaw` |
| Steps 3 and 4 of 6.5 | `RoadCoreTwoPlainCount` | `CoreTwo.points_wf` | yes |
| Theorem 4 | `RoadCompensOnePlain`, `RoadStrengthPlain` (section 3) | `CompensOne.compensOne` | **no** |
| Theorem 2 (b) | `RoadPatMat*` | `PatMat.val_lt`, `type_std_le` | only `val_lt`, the proposition of 3.2 |
| Theorem 5 | `RoadPatMatGap` | `PatMat.gap_two`, `gap_three` | **no** |
| κ₂ = 1^∞; the first part in 8.2 | – | `HeightChainUpper.answer`; `RoadPatMatAddTwo.below_H` | **no** |
| No generation for n ≥ 3 (8.4) | `RoadRulesGap` | `RoadRulesGap.no_generation` | **no** |
| Step C; section 7; 8.1 | outside projects | `QiOutside.pto_matrices`, `pto_le_core`, `pto_le_value`, `pto_two_le_sup`, `order_lt_pto`, `not_derivable`; `z2_le_orders`, `z2_le_values`, `z2_lt_romega`, `no_proof` | **no** |
| Step B3 (section 6) | outside project | `QiOutside.core_two_pto`, `core_two_three_rows` | **no** |

What is marked "no" is in our library, or, for the last two lines, in files that also need the outside projects. The library is private and has more than 10,000 modules; it can be made available. Lean 4.32.0-rc1, mathlib commit 360da6f. The outside projects are cited, not copied; we found no licence for them as a whole. They are made for a newer Lean; with ours they compile after small changes that we made in proofs, none in statements or definitions. The files for step C that join them to our library were replayed by the kernel with everything they import; for those of step B3 see `count-test/NOTE.md`.

**Limits.** The proofs were found, written and checked by sessions of a language model, mainly Claude (Opus 5.6); some older modules of the library are by other models. Lean is the only independent check. For section 6 there is none. The count had a second reader, with the aim to refute it. This was a session of the same model, the one that had written the modules that are counted, so a common blind spot is possible. It read the notes on which section 6 rests, not this text. It found that the count holds, with one repair, in the proof of tool (a) in 6.3, and some additions; all are included here.

## References

*Opened, at the places used.*
- T. J. Carlson, *Elementary patterns of resemblance*, Ann. Pure Appl. Logic 108 (2001).
- T. J. Carlson, *Generalizing Kruskal's theorem to pairs of cohabitating trees*, author's draft of 6 October 2008; journal version 2016.
- T. J. Carlson, *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009); author's version of 2008.
- T. J. Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686 (2011).
- T. J. Carlson, G. Wilken, *Tracking chains of Σ₂-elementarity*, Ann. Pure Appl. Logic 163 (2012).
- G. Wilken, *Σ₁-elementarity and Skolem hull operators*, Ann. Pure Appl. Logic 145 (2007); *Pure patterns of order 2*, Ann. Pure Appl. Logic 169 (2018), arXiv 1608.08421; *A glimpse of Σ₃-elementarity*, in: The Legacy of Kurt Schütte, Springer 2020, 415–441; *Pure Σ₂-elementarity beyond the core*, Ann. Pure Appl. Logic 172 (2021), arXiv 1710.01870.
- R. Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606.
- L. Pacheco, K. Yokoyama, *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082. J. P. Aguilera, Y. Suzuki, K. Yokoyama, *On some subtheories of strong dependent choice*, arXiv 2411.17415.
- The Lean projects of koteitan, Goucher (commit fd800ecc) and hzyhhzy (commit dc3aa06) named above.

*Not opened:* S. G. Simpson, *Subsystems of second order arithmetic*; G. Kreisel's own texts; the texts of P進大好きbot and Naruyoko (seen only in part or as cited).
