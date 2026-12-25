# additive-general (lane D, 25 December 2026)

Question: lane B proved by hand (`../additive-rows/NOTE.md`, sections 2, 3) that for n = 1, 2 the standard matrices with n+1 rows embed into the core of Rₙ with addition. Does this hold for all n?

**Answer: yes [hand].** With the candidate as asked: rows 1, 2 as there, and row k+1 for k = 2, …, n is "<ₖ between the last terms". So the standard matrices with n+1 rows have order type at most that of Core(Rₙ⁺), for every n ≥ 1.

## Weak points first

* The theorem is by hand, one reader (the author). In Lean are only the facts on ancestors and the copying lemma (section 6). The programs test only the facts on matrices, not the reflection.
* For n ≤ 2 this is lane B's proof; I read it for this and found no error. What is new is section 3, the case of a bad root in row ≥ 4, and that the other parts do not use n ≤ 2.
* Relations and core are those of our Lean: ≤ₖ is Σₖ-elementarity in the language 0, +, ≤, ≤₁, …, ≤ₙ with the graph of + on the segment, for all n (`presents (· ≤ n) true`); the core is `canonicalCore n true`. For n ≥ 3 the paper used for n = 2 (Carlson 2009) is not enough, and it is not used here.
* Nothing is said about outside sizes for four or more rows.

## 1. The map

y = δ + s in normal form with last term s = last(y). For y < y′:

* y ⊲₁ y′: y′ = δ + v with s <₁ v; y ⊲₂ y′: also last(y) < last(y′);
* **y ⊲ₖ₊₁ y′ (2 ≤ k ≤ n): y ⊲₁ y′ and last(y) <ₖ last(y′).**

⊲ₖ₊₁ ⊆ ⊲ₖ. A realization of a matrix with n+1 rows is an increasing map of the columns into the ordinals > 0 that sends k-ancestors to ⊲ₖ. v(A) = least value of the last column.

**Why <₁ is left out between the last terms.** It is no new row: if y ⊲₂ y′, then s < t = last(y′) ≤ v and s <₁ v, so s <₁ t by the interval law. So "last <₁ last" is the same as row 2.

> **Theorem** [hand]. For all n ≥ 1 and each nonempty matrix A with n+1 rows, standard or not: A has a realization; v(A) ∈ Core(Rₙ⁺); if A[k] is nonempty, then v(A[k]) < v(A). So type(standard matrices with n+1 rows) ≤ type(Core(Rₙ⁺)).

## 2. What does not depend on n

**Matrices.** Rows from 1, C the last column, r its parent in the greatest possible row m, B = [r, C), G the columns before r.

* (F1) r is a 1-ancestor of all other columns of B. (F2) If g ∈ G is a j-ancestor of y ∈ B, then a 1-ancestor of r and of C; if j ≥ 2, then a 2-ancestor of r. (F3) In A[k] the ancestors inside a copy and from G are those of A; if i in one copy is a j-ancestor of z in a later one, then j < m, i is a j-ancestor of C in A, and z is r or has r as a j-ancestor in A.
* (F4) For j < m, r in an earlier copy is a j-ancestor of the columns z of (F3) in each later copy.

These hold for all numbers of rows. (F3) is `copy_within`, `copy_left`, `copy_cross`; (F4) follows from `Laws.chain` and `copy_within` (`RoadPatMatCopy`) [Lean laws, the deductions by hand]. (F1): r is a 1-ancestor of C, so of each column between. (F2): g and r are both 1-ancestors of y, so g is one of r; and a 2-ancestor of y is one of each later 1-ancestor of y (`Anc.lin`, `Anc.of_prev`). No further fact is needed for m ≥ 4.
[computation] `scratch/check_rows4.py`: (F1)–(F4) for all standard matrices reached from the chains with 2 to 5 columns: 13,965 with 4 rows and at most 7 columns, 8,949 with 5 rows and at most 6 columns; and for 160,000 random matrices with 4 or 5 rows, 13,061 with 4 rows and a bad root in row 4, 16,776 with 5 rows and one in row 4 or 5. No exception.

**(I), (S)** of lane B are about sums and hold for all k.

**(R1) for all n.** Let a <₁ b, X finite below a, Y finite in [a, b), X ∪ Y closed under the terms and the partial sums of normal forms, η < a. Then Y has a copy Y* in (η, a) that keeps <, the graph of +, all ≤ₖ, indecomposability, and all this towards X; X ∪ Y* is closed under terms.
*Proof.* "There are Y* > η with these atomic relations" is an existential statement, true in b, so in a. Indecomposability: put the terms of η into X too (they are < a ≤ all of Y, so η + s = s for the terms s ≥ a). For an indecomposable s ∈ Y let s° be the first term of the normal form of s*; extend by sums. From s < s′ indecomposable follows s + s′ = s′, so s* + s′* = s′*, so s° < s′°. So Y° has the same order and sums, and it is above η. If x <ₖ y in X ∪ Y, then x is indecomposable, and so is x*, because x* <₁ y*; so x° = x*. If k = 1, x* < y° ≤ y* gives x* <₁ y°. If k ≥ 2, then y is indecomposable and so is y* (x* <₂ y*: "each two points have a sum" is Π₂, true below x*, so below y*), so y° = y*. ∎

**Realizations exist** for all n: ordinals whose segments are Σₙ-elementary in the whole structure, as in lane B's note.

**The core** for all n: a finite closed set that contains a realization with last value v(A) and the v's has below it, pointwise, a minimal copy (`exists_signed_minimal_below` [Lean], every n). It again realizes A, so its last value is v(A).

**The cases** "C has no parent", m = 1, m = 2 are as in lane B's note: from B to a later copy only j = 1 occurs, which is (I); rows ≥ 3 inside a copy and from G are kept by (R1), since last(g) < a is in X by (F2).

## 3. The bad root in row m = k+1, 2 ≤ k ≤ n

f realizes A, c = f(C) = v(A), f(r) = δ + a, c = δ + b = c₀ + t, a, t the last terms. So a <₁ b and **a <ₖ t**. As in lane B's note it is enough to show, for the set P of the points made so far (it contains B):

> (U) For each η < c there is a copy P′ of P in (η, c) that keeps all ⊲ⱼ inside P, with y ⊲ⱼ z′ for all j < m, y ∈ P with y ⊲ⱼ c, and z ∈ P with z = f(r) or f(r) ⊲ⱼ z.

By (F3), (F4) this gives all relations from B to the later copies.

For j = 1 this is (I), for j = 2 it needs last(z′) > last(y). For j = i+1 with 2 ≤ i < k it needs **last(y) <ᵢ last(z′)**, where last(y) <ᵢ t and a ≤ᵢ last(z). Here last(y) may lie above a, so it is not a parameter below a. This is the only new point; it first occurs for n = 3, m = 4, i = 2. Example: (0,0,0,0)(1,1,1,1)(2,2,2,1), where y is the second column, r the first, and the copy of r must get a last term s with last(y) <₂ s < t.

**(E) "p <ᵢ top" by one formula.** Put T₁(p): p ≤₁ z for all z > p; Tᵢ(p): p ≤ᵢ z for all z > p with Tᵢ₋₁(z). Tᵢ is Πᵢ. *If a <ₖ t, then for 1 ≤ i < k and α = a or t: Tᵢ(p) holds in α exactly if p <ᵢ α.* This is `CP_iff` in `RoadPatMatRefl`, proved in Lean for every presentation, with addition or without.
*Proof, for reading.* i = 1: α is a limit. i > 1: if p <ᵢ α and z <ᵢ₋₁ α, p < z, then a Σᵢ statement true in z is true in α, so in p. For the converse the z <ᵢ₋₁ α must be cofinal in α. Below a: for η < a the statement "there is z > η with Tᵢ₋₁(z)" is true in t by z = a; it is Σᵢ, so true in a. Below t: "for all η there is such z" is Πᵢ₊₁, i+1 ≤ k, true in a, so in t. ∎

**(R2) for all k.** Let a <₁ b, a <ₖ t, X and D ⊆ [a, b) as in (R1). Let η < t, and let finitely many p_l < t be given with p_l <_{i_l} t, 1 ≤ i_l < k. Then D has a copy D* in (η, t) as in (R1), over X, with **p_l <_{i_l} s* for each l and each indecomposable s ∈ D with a ≤_{i_l} s and p_l < s\***; and D* can be taken above all p_l.
*Proof.* Consider the statement

  Φ: for all η and all p₁, …, p_q: some T_{i_l}(p_l) fails, or there is a copy D* of D over X above η and all p_l, with p_l ≤_{i_l} s* for all l and all s ∈ D with a ≤_{i_l} s.

*Φ is true in a:* let η, p_l < a with T_{i_l}(p_l) in a, so p_l <_{i_l} a by (E), so p_l <_{i_l} s for the s in question. Apply (R1) with X ∪ {η, p₁, …}. *Φ is Πₖ:* the first alternatives are Σ_{i_l} with i_l ≤ k−1, the last is Σ₁, and k ≥ 2; the parameters X are below a. *So Φ is true in t*, by a <ₖ t. By (E) the given p_l satisfy T_{i_l} in t. This gives D*. Indecomposability of the s*: as in (R1), now with the terms of η and of the p_l named in Φ and "e + s* = s*" asked for each such term e and each indecomposable s ∈ D, s ≥ a; passing to first terms keeps p_l <_{i_l} s* (i_l = 1 by the interval law; i_l ≥ 2 since then s* is indecomposable). ∎

**Proof of (U).** Let D be the closure of {u : δ + u ∈ P} and the needed v's, without the terms < a, which go into X; also last(g) ∈ X for the g ∈ G with a k′-ancestor relation, k′ ≥ 2, to B. The p_l are the last(y) with y ∈ P, y ⊲_{i+1} c, 2 ≤ i < k, with this i; they are < t. Enlarge η so that c₀ + η is above the given bound, and above all last(y) < t with y ∈ P. Take D* from (R2) and P′ = c₀ + D*. All of it is below c₀ + t = c. By (S), all terms of c₀ being ≥ t, the relations inside P and from G are kept. If z = f(r) or f(r) ⊲ᵢ₊₁ z, then a ≤ᵢ last(z), so last(z) ∈ D and last(z′) = last(z)*. So last(y) <ᵢ last(z′); y ⊲₁ z′ by (I). ∎

So the theorem holds for all n.

## 4. The question whether <₃ needs sums of its own

No. a <₂ b makes b indecomposable, and <₃ ⊆ <₂, so all rows from 3 on speak about last terms, and one use of addition (rows 1 and 2) serves all of them. The proof uses about <ₖ, k ≥ 3, only (E) and Φ, in which sums occur only in the type of D. There is no matrix that shows trouble.

What would fail: with a <ₖ₋₁ t only, Φ is one quantifier too strong. This is why each row above the second costs one relation.

## 5. More than n+1 rows in Rₙ⁺? Only looked at

* n = 1: no, by the known size, as the order says. Section 1 shows it for the nearest idea: "last <₁ last" is row 2 again.
* n = 2: open. A fourth row ρ ⊆ ⊲₃ would need in the step, for a = last(f(r)) and t = last(c): for all η, p < t with p <₂ t there is a copy D* of D in (η, t) with p <₂ s* whenever a ≤₂ s. In a this is true by (R1). To pass it to t is Π₃, while a <₂ t gives only Π₂. So the exact demand on ρ is that it passes this one kind of Π₃ statements from a to t. I found no relation definable from ≤₁, ≤₂ and + that does so and that is present in the core; the iteration of last terms (last term of the exponent, and so on) gives no elementarity, and I do not see how it could help. That there is none is not shown.

## 6. What is in Lean

* `RoadPatMatAddF4` [Lean]: (F1) `anc_bad`, (F2) `anc_bad_left`, (F4) `copy_first`, for all numbers of rows.
* `RoadPatMatAddTop` [Lean], on lane F's `RoadPatMatAddDiag` and `RoadPatMatAddRefl`: (R2) for all k ≥ 2, `dg_top` for finite diagrams with sums and `copy_top` for the relations `T R q`. The clause with the points p <_q c, q < k, is the one of section 3.
* Not in Lean at this commit: the step and the theorem. They belong to `../additive-lean` (lane B; the step is stated for all N there). Target: `Ordinal.type (PatMat.StdLt (n+1)) ≤ canonicalCoreType n true` for n ≥ 1.

## 7. Files

`scratch/check_rows4.py`, `scratch/check_rows4.log`, `scratch/run.sh`.
