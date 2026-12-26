# Patterns of resemblance of order N are at least as long as the Bashicu matrices with N rows

25 December 2026 · Claude (Opus 5.6), subagent · For a logician who does not know this project. Draft for the project's user, who decides whether it goes out; it has not been sent to anyone.

## What is missing

1. **No person outside the project has read the proofs or the definitions.** The proofs were written by sessions of one language model, Claude (Opus 5.6), and checked in Lean. The definition of the values and the theorem κ₂ = 1^∞ are in older modules, in part by other models. No second session has read the new statements.
2. **For N ≥ 3 there is only a very rough upper bound**, by hand, and none by the proof-theoretic ordinal of a theory; and there is no comparison with ordinals of theories inside our Lean. Section 5 gets such a comparison by citation. It rests on two recent Lean projects by other people, whose proofs we have not read.
3. The main idea and a large part of the theorem were known before (sections 2 and 6). The search for earlier work has gaps.

**Grades.** [Lean]: proved in Lean 4. [hand]: proof on paper, by us. [computation]: checked by a program. [source]: quoted from a text that we have opened. [outside]: theorem of another project in Lean, which we built and whose axioms we checked, without reading the proof. [memory]: quoted without opening a source.

## 1. Definitions

**The relations.** Carlson defines relations ≤₁, ≤₂, … between ordinals, by recursion on the larger one: α ≤ₖ β if (α; ≤, ≤₁, ≤₂, …) is a Σₖ-elementary substructure of (β; ≤, ≤₁, ≤₂, …). Here α is the set of smaller ordinals [source: Carlson and Wilken 2012, Definition 1.1]. The structures are *pure*: addition is not in the language. R_ω has all these relations. R_N has only ≤₁, …, ≤_N, also in the language.

**Patterns.** A *pattern of order N* is a finite nonempty linear order with relations ≤₁, …, ≤_N. Each is a partial order and is contained in the one before, where ≤₀ is ≤; and x ≤ₖ y ≤ₖ z with x ≤ₖ₊₁ z gives x ≤ₖ₊₁ y. A *covering* of P is a strictly increasing map from P to the ordinals that preserves ≤₁, …, ≤_N; it may create new relations. The *value* e(P) is the smallest possible greatest point of a covering of P into R_ω. Let **κ_N** be the order type of the set of all values of patterns of order N. This is Carlson's definition; he states κ₁ = ε₀ [source: author's draft, 2008, of "Generalizing Kruskal's theorem to pairs of cohabitating trees"].

**Matrices.** A *matrix* with N rows is a finite sequence of columns of N natural numbers. Rows are counted from 0. We use version 4 of Bashicu's system as Hunter defines it (arXiv 2307.04606).

- The *0-parent* of a column is the last column before it with a smaller entry in row 0. For m > 0 the *m-parent* is the last (m−1)-ancestor with a smaller entry in row m. The *m-ancestors* are the m-parent, its m-parent, and so on.
- Let C be the last column of A, m₀ the greatest m for which C has an m-parent, and R that parent. Write A = G B₀ C, where B₀ begins with R. Then A[n] = G B₀ B₁ … Bₙ. Here Bᵢ is B₀ with i·(C[m] − R[m]) added to the entry in row m of a column D, whenever m < m₀ and D is R or has R as an m-ancestor. If C has no parent, A[n] is A without C.
- *Standard* matrices are those that arise by such *expansions* from the matrices (0…0)(1…1). They are ordered by "A arises from B by one or more expansions".

*Examples.* (0,0)(1,1)[n] = (0,0)(1,0)(2,0)…(n,0). And (0,0)(1,1)(1,0)[n] is the block (0,0)(1,1), written n+1 times.

**From matrices to patterns.** The points are the columns, and i ≤ₘ₊₁ j holds if i = j or i is an m-ancestor of j. This is a pattern of order N, and every pattern of order N comes from some matrix [hand]. The value e(A) of a matrix is that of its pattern.

## 2. The theorem

> **Theorem** [Lean]. Let N ≥ 1.
> 1. If A is a matrix with N rows, standard or not, and not empty, then e(A[n]) < e(A) for every n. (For the empty matrix put e = −1.)
> 2. So expansion ends for every matrix, whatever numbers n are chosen.
> 3. The standard matrices with N rows are well-ordered, and their order type is at most κ_N.
> 4. The order type of all standard matrices together is at most the supremum of the κ_N.

In Lean, e(A) is replaced by the least ordinal above all points of some covering, which is e(A) + 1; this avoids the −1. For part 3 the standard matrices with N rows are defined as those obtained from the chains (0…0)(1…1)…(k…k). Without the zero rows at the bottom they are Hunter's with at most N rows [Lean].

*What was known.* Hunter proved that the standard matrices are well-ordered, with the relations "L_α is a Σₖ-elementary substructure of L_β" in place of Carlson's. The paper adds that the reflection needed "is similar to reflection in Patterns of Resemblance, and those could be used too" [source]. koteitan carried this out in Lean in September 2026, for every number of rows, with labels in R_N (github.com/koteitan/bms-elem-pattern): expansion of standard matrices ends. For one and two rows a page of that project also gives part 1, with Wilken's theorem on least coverings, and for three rows a form of it. We found this only after our own proof. What we add is the statement on order types, parts 3 and 4, and part 1 for all N and all matrices.

## 3. The proof

**Finite reflection.** *Let α <ₙ β, let X be a finite set of ordinals below α, and Y one in [α, β). Then there is a copy Y′ of Y with X < Y′ < α, in the same order, such that all relations from X to Y and inside Y are kept, and y ≤ₘ β gives y′ ≤ₘ α for all m < n.*

The relations between the points are atomic formulas. The difficulty is to say "y ≤ₘ the whole structure" inside the structure. Put φ₁(y): y ≤₁ η for all η ≥ y. Put φₘ₊₁(y): φₘ(y), and y ≤ₘ₊₁ η for all η ≥ y with φₘ(η). Then φₘ is a Πₘ formula. By induction on m < n it says the right thing in α and in β. The step uses that the points η ≤ₘ β are cofinal in β, and the same for α. This passes between α and β, since its complexity is low enough. So "there is Y′ as wanted" is a Σₙ statement with parameters from X. It holds in β, by Y itself, so it holds in α.

**Copy laws** (after Hunter's Lemma 2.5). In A[n], with the copies B₀, …, Bₙ:

- inside one copy, and from G to a copy, the ancestors are as in A;
- if a column i of one copy is an m-ancestor of a column j of a later copy, then m < m₀, the column i is an m-ancestor of C in A, and j is the first column of its copy or has R as an m-ancestor in A;
- a column before copy t that is an m-ancestor of column j in copy t+1 is one of column j in copy t.

**The step.** Let f cover A, β = f(C) and α = f(R). Then α <_{m₀+1} β. We build coverings of G B₀ … Bₜ, one after the other, all below β, in which the last copy has the values Y that B₀ has under f. For t = 0 this is f. Suppose t is done, and let X be the values before the copy Bₜ. Reflect Y below α and above X. Give Y′ to Bₜ and Y to the new copy Bₜ₊₁.

The relations from X to Y′ and inside Y′ are kept by reflection, those from X to Y by the third law. Now let column i of Bₜ be an m-ancestor of column j of Bₜ₊₁. By the second law m < m₀ and f(i) ≤ₘ₊₁ β. Since m+1 < m₀+1, reflection gives f(i)′ ≤ₘ₊₁ α. By the same law α = f(R) ≤ₘ₊₁ f(j). So f(i)′ ≤ₘ₊₁ f(j).

The final covering lies below β = f(C). If f is chosen with f(C) = e(A), this gives e(A[n]) < e(A). The other parts follow, because two standard matrices are always comparable. ∎

Nothing here uses all of R_ω: the step works in each R_M with M ≥ N, and also if addition is in the language [Lean].

### With addition: one relation less

**Definitions.** R_n⁺ is defined like R_n, with the graph of ordinal addition also in the language. For a finite set of ordinals, its *diagram* records the order, the relations ≤₁, …, ≤ₙ, the sums that stay inside, and which point is 0. We ask that each member that is a sum of two smaller ordinals is such a sum inside the set. The set is *minimal* if no other set of this kind with the same diagram lies pointwise below it. The *core* of R_n⁺ is the set of all members of minimal sets.

> **Theorem** [Lean]. For every n ≥ 1, the standard matrices with n+1 rows have order type at most that of the core of R_n⁺.

For n = 1 the core has the length of the ordinal of KPℓ₀ (Carlson 2001 [source]), so by the citations of section 5 the two sides are equal.

**The relations.** Write y = δ + s, where s is the last term of the normal form of y, and last(y) = s. The n+1 relations between y < y′ are:

| Row | y ⊲ y′ if | Comes from |
|---|---|---|
| 1 | y′ = δ + v with s ≤₁ v | ≤₁ |
| 2 | also last(y) < last(y′) | addition |
| k+1, for 2 ≤ k ≤ n | also last(y) ≤ₖ last(y′) | ≤ₖ |

*Example.* Let 0 < g < r, g ≤₂ r and r ≤₁ r + r. Then there is r* < r with g ≤₂ r*, and the points g, r, r + r* realize (0,0,0)(1,1,1)(2,1,1). With ≤₂ between the points themselves, r + r* would not do, because a point β with α <₂ β is never a sum of smaller ordinals.

**The step.** Let f realize A in these relations, a = last(f(R)), c = f(C) and t = last(c). Let b = v for the pair f(R), c in row 1, so a ≤₁ b. Reflection from b to a copies finite sets below a and keeps sums. Adding a common left summand changes none of the relations, so the copies can be put where they are needed:

- *R is the 0-parent of C:* below f(R), as in the pure case.
- *1-parent:* between f(R) and c. Since a < t, there is room for copies above any point below c.
- *k-parent, k ≥ 2:* also between f(R) and c. Now a <ₖ t. "There are copies above every given point" is true in a and passes to t. So the last terms of the copies can be chosen above any given points p < t. If p ≤ᵢ t with i < k, they can also be chosen with p ≤ᵢ last(z′), for each copy z′ of a point z with a ≤ᵢ last(z). This gives the relations between different copies.

A copied indecomposable point may become a sum. We then replace it by the first term of its normal form; the diagram contains the sums x + s = s, so the order stays strict. Finally each finite set has a copy inside the core that lies pointwise below it. So the least last value of a realization of A is in the core, and it falls with every expansion. ∎

## 4. The matrices do not describe the patterns

One could hope that every value of a pattern is the value of a standard matrix. For N = 1 this holds for all 625 patterns with at most 7 points [computation]. For N = 2 and N = 3 it is false.

> **Theorem** [Lean]. For N = 2 and N = 3 some pattern of order N has a value that no standard matrix with N rows has.

*Proof for N = 2.* Let A = (0,0)(1,1)(1,0), a standard matrix: x < y < z with x ≤₂ y and x ≤₁ z. Let Q = (0,0)(1,0)(2,1)(1,0), not standard: a < b < c < d with a ≤₁ b ≤₂ c and a ≤₁ d.

- *e(A[n]) < e(Q).* In a covering of Q, a ≤₁ d lets us copy the pair b ≤₂ c below a as often as we like. This gives a covering of A[n] whose greatest point is c < d.
- *e(Q) < e(A).* In a covering of A, x ≤₂ y gives x′ < x with x′ ≤₁ x. Then x ≤₁ z gives a pair x″ ≤₂ y″ between x′ and x. So x′, x″, y″, x cover Q, and x < z.
- Every standard matrix is below some A[n], or equal to A, or above A. So none has the value e(Q). ∎

This concerns the sets of values, not their order types. For N = 2 the types are equal [Lean] (section 5).

## 5. Sizes, by citation

Write |T| for the proof-theoretic ordinal of T, and Π¹₀-CA₀ for ACA₀. For N ≥ 1:

> **κ_N ≥ |Π¹_{N−1}-CA₀|, and the supremum of the κ_N is at least |Z₂|.**

| Step | Statement | Rests on |
|---|---|---|
| 1 | κ_N ≥ type of the standard matrices with N rows | [Lean], section 2 |
| 2 | our matrices are those of the project cited in step 3 | [Lean] up to Hunter's set; then a comparison of the two definitions by reading |
| 3 | the type for N rows is the supremum p_{N−1} of the well-orders that Π¹_{N−1}-CA₀ proves | [outside]: `BMSBounds.pto_eq_rowLimit` in github.com/hzyhhzy/proof-theoretic-ordinal-results, commit dc3aa06 |
| 4 | p_{N−1} is at least the usual ordinal | immediate: step 3 admits more orders. That they are equal is Kreisel's theorem that true Σ¹₁ sentences do not change the ordinal; from the literature |

Step 4 is there because the definition in step 3 asks the theory to prove only the minimum principle, not that the order is linear. For the supremum, step 3 is `Z2BM4.z2_eq_bm4` in github.com/apgoucher/z2_eq_bm4, commit 9bd7bb0. Steps 2 to 4 are not in our Lean library.

**Each N by itself.** Steps 1 to 3 are one theorem that Lean checks from end to end, in a separate place where both outside projects are compiled next to our library [outside for step 3; N:row-limit-sandbox]: p_{N−1} is the order type of our standard matrices with N rows, so p_{N−1} ≤ κ_N, and for n ≥ 1 p_n ≤ the order type of the core of R_n⁺. For step 4 Lean has: every computable linear order on a computable set of numbers that Π¹ₙ-CA₀ proves well-founded, by whatever arithmetical formula it is given, is shorter than p_n. That the usual definition is covered by this is by reading.

**All orders together.** For the supremum, steps 1 to 3 are now one theorem that Lean checks from end to end, in a separate place where that project (commit fd800ecc) is compiled next to our library [outside for step 3; steps 1 and 2 are ours; N:romega-z2]. Let |Z₂| be the ordinal defined there. Then:

- |Z₂| ≤ sup κ_N;
- |Z₂| ≤ the supremum over n of the order types of the cores of R_n⁺;
- |Z₂| is *smaller* than the order type of the core of R_ω, with and without addition.

The third point is strict for a simple reason [Lean, in our library: `Romega.romega`]. The core of R_ω, where a copy has to keep all the relations ≤₁, ≤₂, …, has points x < y < z with x ≤ₖ y ≤ₖ z for all k. The points x, y realize (0,…,0)(1,…,1) with any number of rows, so z is above the values of all standard matrices (with addition, already y is). If each finite set is compared for finitely many relations only, we have "at least", not "larger". The converse, that the cores of the R_n⁺ all have types below |Z₂|, is known for n ≤ 2 only.

*What this says about proofs* [the same place]. Take any arithmetical relation on the numbers into which the cores of all R_n⁺ can be mapped with their order, for example a common notation system for them. Then Z₂ does not prove that it is well-founded, not even with all true Σ¹₁ sentences as further axioms.

**N = 1.** κ₁ = ε₀ [Lean; stated by Carlson].

**N = 2.** Here the size is known exactly. Let 1^∞ be the supremum of the ordinals ϑ₀(ϑ₁(…ϑₙ(0)…)), in Wilken's notation. Then κ₂ = 1^∞ [Lean].

- *In the literature.* Every pure pattern of order 2 has a covering below 1^∞, and 1^∞ is the least such ordinal (Carlson and Wilken 2012, Corollary 7.14). It is the ordinal of KPℓ₀, that is, of Π¹₁-CA₀ [source]. The corollary alone gives κ₂ ≤ 1^∞. Wilken 2021 corrects a flaw in the proof of Theorem 7.9, on which it rests.
- *The definitions agree.* Their patterns are the finite substructures of R₂; up to isomorphism these are the patterns of section 1 (Wilken 2018, Corollary 4.8). Coverings are the same, addition is absent, and no closure condition is asked. They use R₂ and κ₂ uses R_ω, but the values for order 2 are the same in both [Lean].
- *Consequence.* κ₂ = |Π¹₁-CA₀|, as Carlson conjectured in the draft of 2008. κ₂ is also the order type of the standard matrices with two rows [Lean], although these miss some values (section 4). That these matrices have the type of Buchholz's terms below D₀D_ω0 was known (P進大好きbot 2018, Naruyoko 2022, formalized by koteitan); our proof goes another way, by a translation for each bound on the subscripts.

**N ≥ 3.** We know only a rough upper bound [hand; no second reader]. If L_α is Σ_N-elementary in L_β, for α < β that are limits of admissible ordinals, then α ≤_N β. So κ_N ≤ σ_N, where σ_N is the least β such that the α < β with L_α Σ_N-elementary in L_β are cofinal in β. And all κ_N lie at or below the least β for which L_β satisfies ZF without the power set axiom. These are not proof-theoretic ordinals; they are larger than all recursive ordinals.

Π¹_{N+1}-CA₀ proves that each pattern of order N has a covering [hand; two theorems of Simpson's book are used, as quoted in arXiv 2411.17415]. We also have a list of rules that prove inequalities between values, each rule proved correct. They decide the order for N = 1 and 2 [hand], and on all patterns of order 3 with at most 4 points [computation]. For N = 3 they are not complete: some pairs with 5 points stay undecided however far one searches [hand]. A list of sound rules that decides all patterns of order N would give κ_N < |Π¹_{N+1}-CA₀|; such lists for every N would give sup κ_N = |Z₂| by the citations above [hand]. Without a hypothesis we do not know whether κ₃ is a recursive ordinal.

## 6. What we found in print

**The search.** We read Hunter's paper and looked for works that cite it: arXiv has no other entry with the word "Bashicu", and the citation list of Semantic Scholar was empty. We read two MathOverflow questions of 2026 (518288, 518538), searched the descriptions of four projects on the matrices and those papers of Carlson and Wilken that we have, and made nine web searches. A second search took in Japanese sources, MathOverflow and the projects on GitHub. Google Scholar, zbMATH and the Googology wiki on Fandom did not open for us; MathSciNet was not used.

**The result.** The comparison of patterns with these matrices is not new: see koteitan's project in section 2, which has the same map from matrices to patterns and a proof of finite reflection for all N. A wiki page reports the expectation that both have the same limit, without a source. We found no statement on the order types κ_N for N ≥ 3 and no lower bound for them, and nothing on patterns that the matrices miss. This does not show that there is none. For three relations we found only Wilken's "A glimpse of Σ₃-elementarity" (2020). It determines the first pair α <₃ β in R₃ and gives no order type for the patterns.

**Expectations in print.**

- *Carlson 2001*, last section, on the structure with all the relations: "We expect the core of R_ω to yield a notation system for the ordinal of formal second order number theory" [source, p. 63; R_ω is defined just before, by α ≤ₙ β iff R_ω|α is a Σₙ-elementary substructure of R_ω|β, for n ∈ ω]. That paper has addition in the language. Section 5 supports this in one direction: the core reaches at least that ordinal, with and without addition, in Lean except for reading the definitions.
  *Which core is meant* is not settled by the paper. Its section 2 defines the core of a structure as the union of the finite substructures that have no smaller isomorphic copy [source, p. 6]. Taken word for word for R_ω with all its relations, this is the core that is longer than the ordinal of Z₂ (section 5). But the same section speaks of structures for a finite language [source, p. 5], and R_ω has infinitely many relations. If each finite set is compared for finitely many of them, we know "at least", and equality is open. Also, a longer core can still yield a notation system for this ordinal, from a part of it. So section 5 does not refute the expectation; it shows where the definition matters.
  In 2009 Carlson notes that the core of R_ω is in general not an initial segment of the ordinals, and for this reason changes the relations [source, section 16]. Our theorems are about the unchanged ones. We found no text that speaks of pairs with x ≤ₖ y for all k, or that compares the two lengths [N:romega-literature].
- *Wilken 2021*, introduction: "It seems plausible that Rₙ-patterns (n < ω) just suffice to analyze set-theoretic systems of Πₘ-reflection (m < ω)" [source]. Theories with Πₘ-reflection do not come near Π¹₂-comprehension [source: Stanford Encyclopedia, Proof Theory, appendix D.2]. So by section 5 the pure patterns of order 3 would already go beyond them.
- *Compensation.* Wilken reports a conjecture of Carlson: patterns of order n with addition are as strong as pure ones of order n+1. For n = 1 this is a theorem; one half of it, that pure order 2 is not longer than order 1 with addition, is also proved in Lean (`RoadPatMatAddOne.lower_one`, N:compensation-pure). Our bound with addition agrees with the conjecture in one direction: with addition, order n reaches at least one more row, n+1 rows, as the pure patterns of order n+1 do (section 3). For n = 2, Wilken claims, without proof there, that notations from the first ω weakly inaccessible cardinals cover the core with addition [source]. Such notations should stay below |Π¹₂-CA₀| [by reading, from the same appendix and Arai 2022, "An ordinal analysis of a single stable ordinal"]. If so, this claim, the conjecture for n = 2 and section 5 for N = 3 cannot all be right. We now have a proof by hand that this core has order type at most |Π¹₂-CA₀| [N:chains-two; second reading N:read-chains-two]. With our lower bound [Lean] and the outside theorem on the matrices it has exactly that type. This agrees with the conjecture and with section 5, and not with the claim. It does not show an error in an argument, since none is printed; an expert should look at this first.

## 7. State

| Statement | Lean name | Grade |
|---|---|---|
| Finite reflection; correctness of φₘ | `reflect`, `CP_iff` | Lean |
| Copy laws | `copy_within`, `copy_left`, `copy_cross`, `copy_far` | Lean |
| The step; expansion ends | `cov_expand`, `val_lt`, `lt_wf` | Lean |
| Type for N rows ≤ κ_N | `type_std_le` | Lean |
| With addition: copies; the step; type for n+1 rows ≤ core of R_n⁺ | `Add.copy_one`, `Add.copy_top`; `Add.add_step`; `Add.type_std_le_core` | Lean |
| All rows; the set is Hunter's | `type_all_le`; `type_hun` | Lean |
| Patterns missed by the matrices, N = 2, 3 | `gap_two`, `gap_three` | Lean |
| Every pattern is the pattern of a matrix, standard or not | `RoadStrength.exists_matrix` | Lean |
| Type for N rows = κ_N, iff the numbers of the chain values are less than that type | `RoadStrength.answer_eq_iff` | Lean |
| Three rows: the least label is an exact copy, and its last value follows the order of the standard matrices | `RoadStrength.exact_label`, `label_order` | Lean |
| No standard matrix with three rows has a value number ε₀·ω, …, ε_ω | `RoadStrength.gap_numbers` | Lean |
| κ₂ = 1^∞ | `HeightChainUpper.answer` | Lean, older modules |
| Type for two rows = κ₂ | `RoadTwo.type_two` | Lean |
| κ₂ + 1 is less than the type for three rows | `RoadTwo.first_case_true` | Lean |
| All standard matrices, with any number of rows: shorter than the core of R_ω, with and without addition | `Romega.romega` | Lean, from plain definitions |
| sup κ_N ≥ \|Z₂\|; the same for the cores of R_n⁺; core of R_ω > \|Z₂\| | `QiOutside.z2_le_values`, `z2_le_orders`, `z2_lt_romega` | Lean together with the outside project, section 5 |
| κ_N ≥ \|Π¹_{N−1}-CA₀\| for single N; core of R_n⁺ ≥ \|Π¹ₙ-CA₀\|, n ≥ 1 | `QiOutside.pto_le_value`, `pto_le_core`, `order_lt_pto` | Lean together with the outside project, section 5 |

The names without prefix are in the namespace `LogicUnity.CrossRepo.PatMat`. All use only the axioms propext, Classical.choice and Quot.sound. The repository is private.

**Open.**

1. Is κ_N equal to the type of the standard matrices with N rows, for N ≥ 3? Because of section 4 a proof cannot go by equality of values.
2. An upper bound for κ₃ by the proof-theoretic ordinal of a theory, or by a notation system. It would follow from a positive answer to point 3 by correct rules (section 5).
3. Is the order e(P) ≤ e(Q) decidable for order 3? On the standard matrices it is the lexicographic order (`std_lt_iff` [Lean]).
4. For which N ≥ 4 are there values that no standard matrix has? The inequalities of section 4 hold for all N ≥ 2; that A is standard was checked only for N = 2 and 3.
5. For n ≥ 2, does the core of R_n⁺ reach matrices with more than n+1 rows? Is its order type κ_{n+1}? For n = 2 it does not reach more rows, and its type is at most κ₃: Core(R₂⁺) ≤ |Π¹₂-CA₀| [hand, read twice, with Carlson 2009 and theorems of Simpson's book as sources; N:chains-two, N:read-chains-two; the construction of the chains is in Lean, N:chains-two-lean, and so is the way from the generated orders to the core, N:core-two-generated; the count of the strength is by hand, lemma by lemma after the Lean proof, read twice, N:count-two, N:read-count]. Carlson 2009 defines ≤₁ and ≤₂ by reflection of finite sets; the core of the elementary relations has the same order type (Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686; its hypotheses for our relations are `RoadCarlson.hyp_canon` [Lean, N:carlson-variant]). With section 3 and the outside theorem the core of R₂⁺ then has exactly the type of the matrices with 3 rows, |Π¹₂-CA₀|, and this is ≤ κ₃. For n ≥ 3 we have no upper bound. The proof for n = 2 uses that Carlson's rules generate initial segments of R₂⁺; for n ≥ 3 no sound rules do that, since the core has a gap [Lean, `RoadRulesGap.no_generation`; N:rules-gap]. This does not exclude a bound by rules that reach only cofinally many points of the core. The converse, κ_{n+1} ≤ Core(R_n⁺), is open for n ≥ 2. For n = 2 it holds for the patterns with value at most the wall H [Lean, `RoadPatMatAddTwo.below_H`; N:compensation-pure].

**Sources opened** (the places used, not always the whole text). T. J. Carlson, *Elementary patterns of resemblance*, APAL 108 (2001); *Patterns of resemblance of order 2*, APAL 158 (2009); *Generalizing Kruskal's theorem to pairs of cohabitating trees*, draft of 2008 and journal version of 2016. T. J. Carlson and G. Wilken, *Tracking chains of Σ₂-elementarity*, APAL 163 (2012), 23–67. G. Wilken, *Pure patterns of order 2*, APAL 169 (2018), arXiv 1608.08421; *A glimpse of Σ₃-elementarity*, in: The Legacy of Kurt Schütte, Springer 2020; *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021), arXiv 1710.01870. R. Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606v3. **Not opened:** Kreisel's own text; the proofs in the 2018 text for two rows that Hunter cites (P進大好きbot; we saw a shortened copy with the statements).
