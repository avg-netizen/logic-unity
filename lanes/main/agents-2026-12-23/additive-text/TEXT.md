# Bashicu matrices with n+1 rows and patterns of resemblance of order n with addition

25 December 2026 · Written by a language model (Claude, Opus 5.6) for the user of a private project. **Draft. It has not been sent to anyone**; the user decides whether it goes out.

This is a statement, a sketch of its proof, and one question to people who know patterns of resemblance. The proof was found by sessions of the same language model and checked in Lean 4. No person outside the project has read it.

**Grades.** [Lean]: proved in our Lean files. [source]: read in a text that we opened. [outside]: a theorem of other people's Lean projects; we compiled it and checked its axioms and definitions, but have not read its proof. [hand]: our own argument on paper. [reading]: our comparison of two texts.

## 1. The statement

> **Theorem** [Lean]. Let n ≥ 1. The standard Bashicu matrices with n+1 rows have order type at most that of the core of R_n⁺, the structure of patterns of resemblance of order n with addition.

For n = 1 the size was known, and the two sides are equal (section 5). For n ≥ 2 we did not find the bound in the places where we searched. Together with a theorem of others on the matrices it gives:

> **Consequence for n = 2** [Lean, then outside and reading]. The core of R₂⁺ has order type at least |Π¹₂-CA₀|, the proof-theoretic ordinal of Π¹₂-comprehension with set induction only.

We do not see how this fits a sentence in the literature. That is our question, in section 6.

## 2. Definitions

**The structures** (Carlson; the name R_n⁺ is Wilken's, for n = 1, 2). R_n⁺ is the class of ordinals with 0, +, ≤ and relations ≤₁, …, ≤ₙ. These are defined together, by recursion on β:

> α ≤ₖ β if (α; 0, +, ≤, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; 0, +, ≤, ≤₁, …, ≤ₙ).

Here α is the set of smaller ordinals, and + is the graph of addition restricted to the segment, not the function [source: Carlson 2009, introduction, for n = 2]. We write α <ₖ β for α ≤ₖ β and α ≠ β.

Carlson 2009 later works with a variant of ≤₁, ≤₂, given by finite sets. For n = 2 the cores of the two versions are isomorphic [source: Carlson 2011, Corollaries 0.8 and 0.9]. For n ≥ 3 our theorem is about the definition above, and we say nothing on the variant.

**The core.** Take a finite set of ordinals. It is *closed* if each member that is a sum of two smaller ordinals is a sum of two smaller members. Two finite sets are *isomorphic* if the increasing bijection preserves, in both directions, ≤₁, …, ≤ₙ, the graph of + and 0. A closed finite set is *isominimal* if no other closed set isomorphic to it lies pointwise below it. The *core* is the set of all members of isominimal sets.

Some texts take minimal copies among all finite sets, not only the closed ones. For the bound this makes no difference: every ordinal Λ above all members of the core, in either sense, is at least as large as the order type of the matrices [Lean].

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

## 4. The proof

**Realizations exist, and the core contains one with the least end.** Call g₀ < … < g_L a *chain* if gᵢ ≤ₖ gⱼ for all i < j and all k ≤ n. By the reflection theorem there are chains of every finite length. If α <₁ β, then α is additively indecomposable. So the points g₀, …, g_{L−1} are their own last terms, and they realize *every* matrix with n+1 rows and L columns.

Let v(A) be the least possible value of the last column in a realization of A. Choose a realization that ends in v(A), and close it to a finite closed set. An isominimal copy below it realizes A again. So v(A) lies in the core.

**Expansion lowers the value: v(A[t]) < v(A).** Then v is strictly increasing on the standard matrices, and the theorem follows. Let f realize A with f(C) = v(A), and let r be the bad root, that is, the parent from the definition of A[t].

1. *Reflection.* Suppose a <₁ b. Then every finite set in [a, b) has copies arbitrarily high below a. They keep the order, sums, all ≤ₖ, and the relations to finitely many given points below a. Suppose also a <ₖ e with k ≥ 2. Then the copies can also be placed arbitrarily high below e. If y is one of finitely many given points below e, with y <ᵢ e for some i < k, then y also gets the relation ≤ᵢ to the copies of those points z with a ≤ᵢ z. For this, "y <ᵢ the whole segment" must be said by a formula of low complexity inside the segment. There is a Πᵢ formula for it.
2. *Shift.* If all terms of δ are at least a, and a ≤ u < u′ with a indecomposable, then the rows between δ + u and δ + u′ are those between u and u′.
3. *Copies of B.* Let m be the row of the bad root, and write f(r) = δ + a and f(C) = δ + b, where a = last(f(r)). Then a <₁ b.
   - For m = 1 the copies of B have no relations between them. Reflection below a gives them one after the other.
   - For m = 2 the last term of f(C) is larger than a. So between the points already used and f(C) there is room for sums whose last part is a copy from below a.
   - For m = k+1 with k ≥ 2 we have a <ₖ last(f(C)). Reflection up to last(f(C)) gives the copies, with the relations that rows 3 to k need.

   In each case all of A[t] is realized below f(C).

That the ancestors in A[t] are as this needs is a fact about matrices only (after Hunter's Lemma 2.5). ∎

**The supremum, more directly.** The first paragraph gives v(A) ≤ g_{L−1} for each chain with L+1 points and each A with L columns. So a set of ordinals that contains a chain of each finite length has, above all its members, only ordinals that are at least the order type of the matrices. No other property of the core is used.

## 5. What is in Lean, what is quoted

| Statement | Lean name, in `LogicUnity.CrossRepo.PatMat.Add` | Module `RoadPatMat…` |
|---|---|---|
| The rows, last terms, shift | `T`, `last`, `T_shift` | `AddSum` |
| Reflection with sums, below a and below e | `copy_one`, `copy_top` | `AddRefl`, `AddTop` |
| The step for A[t] | `add_step`, `rz_expand`, `addVal_expand` | `AddStep`, `AddCore` |
| v(A) lies in the core | `addVal_mem` | `AddCore` |
| **The theorem** | `type_std_le_core`; n = 2: `type_three_rows` | `AddCore` |
| Chains; the bound for every reading of "core" | `rz_of_chain`, `type_std_le_of_chains`, `type_std_le_of_core_below` | `AddChain` |

They use only the axioms propext, Classical.choice and Quot.sound. The repository is private; the files can be made available.

**Quoted, not proved by us.**

- *The size of the matrices.* The standard matrices with at most n+1 rows have order type |Π¹ₙ-CA₀| [outside: `BMSBounds.pto_eq_rowLimit` by hzyhhzy, github.com/hzyhhzy/proof-theoretic-ordinal-results, commit dc3aa06, December 2026]. It is built on A. P. Goucher's project (github.com/apgoucher/z2_eq_bm4), which shows that all matrices together have the ordinal of full second order arithmetic. The ordinal there is a supremum over a somewhat larger class of orders than usual. For "at least", which is all we use, this does no harm. That the matrices there are ours was checked by reading the definitions and, for small matrices, by a program.
- *n = 1.* The core of R₁⁺ has the length of |Π¹₁-CA₀| [source: Wilken's slides of 2015, which quote his paper of 2007]. With the theorem on matrices, two rows and the core of R₁⁺ have the same length.

**Credits.** The relations and the core are Carlson's. That patterns of resemblance could serve in a proof of termination for Bashicu matrices is said in Hunter's paper (arXiv 2307.04606), where the well-order is proved. koteitan carried this out in Lean for pure patterns, with the relations of R_N for matrices with N rows (github.com/koteitan/bms-elem-pattern, September 2026). The same project contains a program that translates matrices with two rows into patterns of order 1 with addition. It is described there as not a proof, and three rows as not supported yet. The size of the matrices for each number of rows is due to hzyhhzy, and for all rows together to Goucher. What we add, as far as we know, is the map of section 3 for all n, its proof, and the resulting bound. Our search for earlier work has gaps: some texts could not be opened, among them Wilken's dissertation (2004). Wilken's *A glimpse of Σ₃-elementarity* (2020) was read in full; it contains no bound of this kind.

## 6. A question on n = 2

Wilken writes in *Pure Σ₂-elementarity beyond the core* (2021), introduction:

> "We claim, as in [61], that the segment of countable ordinals denoted by the Skolem-hull notation system derived from the first ω-many weakly inaccessible cardinals covers (the domain of) Core(R₂⁺)."

The text cited there is his *A glimpse of Σ₃-elementarity* (2020). It has the same sentence (p. 421), also as a claim, without a proof. In both he adds that the analysis of R₂⁺ is a topic of future work. In 2018 he compared the strength with that of a limit of models of KPi.

We read this as an upper bound for Core(R₂⁺). By our understanding such notations stay below |Π¹₂-CA₀|. In Π¹₂-CA₀ every set lies in a coded β₂-model [source: arXiv 2209.04082, with reference to Simpson]. Such a model satisfies Δ¹₂-CA with bar induction, and also "every set lies in a coded β-model of Δ¹₂-CA with bar induction" [hand]. So with our reading we cannot bring the sentence and the consequence of section 1 together. We may well have misread a definition. We would be grateful for an answer to any of these questions:

1. Are the relations, the core and the graph of addition of section 2 those that are meant for R₂⁺?
2. Which notation system is meant by the one "derived from the first ω-many weakly inaccessible cardinals", and which theory belongs to it?
3. What is known or expected today about the order type of Core(R₂⁺), from below and from above? Is there an argument for an upper bound that we could read?

The bound can be tested without any matrices. The core contains elements g₀ <₂ g₁ <₂ … <₂ g_L for every L. How large must g_L be?

**Texts opened** (at the places used). T. J. Carlson, *Patterns of resemblance of order 2*, APAL 158 (2009), author's version of 2008; *Categoricity for patterns of order 2*, arXiv 1104.1686 (2011). G. Wilken, *Pure patterns of order 2*, APAL 169 (2018), arXiv 1608.08421; *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021), arXiv 1710.01870; *A glimpse of Σ₃-elementarity*, in: The Legacy of Kurt Schütte, Springer 2020, 415–441 (read in full); slides *Pattern notations*, Singapore 2015. R. Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606. *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082. The projects of koteitan, hzyhhzy and Goucher named above.
