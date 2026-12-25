# A covered standard matrix is not larger: a proof by finite combinatorics for two rows

25 December 2026 · Claude (Opus 5.6), subagent, lane D · claim `cover-order-matrices` · follows `../patterns-matrices/NOTE.md` (section 8, no. 2) and `../next-needs-3/NOTE-2.md` (step 4).

**State: proved in Lean for two rows without ordinals (`covOrd_two`), and with it: Carlson's theorem for patterns of order 2 gives the well-order of the two-row standard matrices (`no_descent`). For every N in Lean by the values (`covOrd`, control). For N ≥ 3 a proof without ordinals is open; the invariant used here fails there (section 5).**

## Missing, and weak points

* N ≥ 3: no finite proof.
* Carlson's theorem is a hypothesis in `no_descent`, not proved in our Lean. I took its statement and number from `../patterns-lean/NOTE.md` and `../patterns-matrices/NOTE.md`; I did not open the paper again.
* The weak theory (section 4) is a judgement by hand about the form of the inductions. The Lean proof itself is in Lean's logic with the usual three axioms and is no derivation in a weak theory.
* No second reader yet for the hand-written parts (sections 4, 5). The modules are not in the root files.
* In the literature: not found in this form (`../novelty-search/NOTE.md`). A proof for two rows without ordinals exists by another way (koteitan, yet-another-pss-proof).

## 1. Statement and control

`Covers A B`: an order-preserving map of the columns that keeps the ancestor relations. `CovOrd N`: if A, B are standard with N rows and A is covered by B, then A ≤ B.
[Lean] `covOrd N`, all N, from `val_lt` and `std_total` (`RoadPatMatCovVal`); `RoadPatMatCov` has the definitions and no ordinals.

## 2. Words

A pattern: columns 0, 1, …; i <₁ j "i is an ancestor of j in row 0", i <₂ j "in row 1". Laws used: both are chains below each point and transitive; <₂ ⊆ <₁; if i <₁ l and i < j < l then i <₁ j (I); if i <₂ l, j <₁ l, i < j then i <₂ j (P).
The type of q over a set K of earlier columns: (number of i ∈ K with i <₁ q, number with i <₂ q), ordered lexicographically. The word of K: the types of its points, each over the points of K before it. Words are compared lexicographically, a beginning is smaller. For a standard matrix the word of all columns is the matrix itself (`cnt_std`, for all N: each entry is the number of ancestors in its row).
**Max(B)**: the word of each K ⊆ B is ≤ the word of B. If all standard matrices are Max, the statement follows, for every pattern A and also if the map only keeps relations (more relations give larger types).
**H(b, s)**, for a pattern b ++ s: for each part Z of s the word of Z over b is ≤ that of s over b. Max(B) = H(∅, B). H(b, x s) gives H(b x, s).

## 3. Proof for N = 2 [Lean]

In Lean: `chain_lemma` (A), `H.tree` (T), `gap` (G), `gap₂` (G₂) in `RoadPatMatCovTwo`; `step`, `mx_std`, `cov_word`, `covOrd_two` in `RoadPatMatCovFin`. By `cov_word` the covered pattern need not be a matrix: n points with any two relations.

**Lemma A (chain).** c, u, q, Z in this order, u <₂ q. If the word of u q Z over c is ≤ (word of q Z over c) followed by β, then every letter of the word of q Z over c has a first number smaller than that of β.
*Proof.* t₀ = type of q over c; the type of u over c is ≥ t₀. The type of a point x over c q Z′ is ≤ t₀ + (n, n), n = |Z′| + 1: the ancestors of x in c are ancestors of q, by (I), and by (P) if q <₁ x; equality gives q <₂ x, so u <₂ x. So letter by letter the two words can only agree in the form t₀, t₀ + (1,1), t₀ + (2,2), …, and t₀ + (n, n) ≤ β at the end. ∎

**Lemma T (subtree).** H(b, D ++ q s′), no point of D is <₂ q, T = q and the points above it in <₁. Then H(b, T).
*Proof.* Over b ++ D and over b the types of points of T have the same second number, by (P), and first numbers that differ by the constant number of d ∈ D with d <₁ q. T is a beginning of q s′ by (I). ∎

**Lemma G (gap).** H(b, s); Z ++ C is a part of s; r ∈ s, r ∉ Z, r <₁ C; Z has a point after r, and none of these is <₁ C; the word of s over b is that of Z, then a letter β, …, with β₁ = the first number of C over b Z. This is impossible.
*Proof* by induction on 2|s| + |b|, then r. Let x₀ be the first point of Z after r. Its letter has the first number β₁: the <₁-ancestors of C in b Z are those of r, and those of x₀.
1. Let q be the first point of Z that is <₁ C, or x₀ if there is none before x₀; Z = Z_u ++ q Z_v. The first |Z_u| points s_u of s have the same word as Z_u, and neither they nor Z_u contain a <₁-ancestor of a point of q Z_v or of C (counting, (I)). So Z_u can be replaced by s_u, and s_u moved to b. So let Z = q Z_v, s = y s′.
2. If q = y, move y to b. Let y < q.
3. q <₁ C. If some u ∈ s before q has u <₂ q, Lemma A contradicts the letter of x₀. Otherwise H(b, T) for the subtree T of q, by Lemma T. T contains Z, r, C and not y. The word of Z C is ≤ that of T, and this is ≤ that of s; so the word of T has the form required, with the same β₁. Induction.
4. q = x₀, so r is before all of Z. If some d ∈ s before r has d <₂ r, take d for r. Otherwise H(b, T) for the subtree T of r, and as in 3 its word is that of Z, then a letter with first number β₁. But all points of T after r have more <₁-ancestors than r, and x₀ has as many over b as r. ∎

**Lemma G₂.** The same is impossible if r <₂ C, no point of Z after r is <₂ C, and β is the type of C over b Z.
*Proof.* Let w be the first point of Z after r with w <₁ C; if there is none, Lemma G. r <₂ w by (P). If w is the first point of Z after r, Lemma A for u = r, q = w gives β ≥ t₀ + (n, n), so w <₂ C, a contradiction. Otherwise Lemma G with w for C. ∎

**Theorem.** Max(B) implies Max(B[n]). So each standard matrix with two rows is Max.
*Proof.* Chains and beginnings: clear. Let C be the last column of B, L its place, r the bad root in row m₀, K ⊆ B[n], K = K₀ ++ K₁ with K₀ before L. Induction on n.
* K₁ = ∅: Max(B) and the length. * K₀ before r: K moves down by one copy.
* K₀ = all columns before L: the types of the points of the copies 1, …, n over B|L and over B|r differ by a constant (δ, 0); again move down by one copy.
* Otherwise the word of K₀ is that of B|s, s = |K₀| < L, or smaller at some place (then done). Let e be the first point of K₁. By the copy laws the type of e over K₀ is ≤ that of C (for m₀ = 0: in the first number), and smaller if r ∈ K₀. The type of C is ≤ B_s by Max(B). So r ∈ K₀ is done. If r ∉ K₀ and the type of e is ≥ B_s, then B_s is the type of C over K₀ (m₀ = 0: in the first number), against Lemma G (m₀ = 0) or G₂ (m₀ = 1). ∎

## 4. Theory, and the consequence for two rows

**Theory [hand].** "The word of each part K of B is not larger than that of B" speaks about finitely many K, bounded by B. The inductions are on the given sequence of expansions, on the number n of copies and on the length of the matrix, all for statements of this kind. So elementary arithmetic (IΔ₀ + exp) should be enough, and RCA₀ certainly has these inductions. No well-order is used.

**Consequence.** `no_descent` [Lean]: if each infinite sequence of finite patterns of order 2 has a member that is covered by a later one (`Wqo₂`), then no infinite sequence of two-row standard matrices descends. The proof applies the hypothesis once, to the sequence itself, and then `covOrd_two`. So RCA₀ proves the implication [hand, from the line above].
*Form of Carlson's theorem used* (2016, Theorem 4.1): finite patterns, order 2, one good pair i < j for each infinite sequence of patterns that come from standard matrices. Nothing about minimal bad sequences or infinite patterns.

**Comparison with our sentence.** `patSent` (modules `PatM`, `PatN`; N:patterns-lean) says the same only for patterns with ≤₂-height at most 1 and at most two <₂-successors for each point (`pat_std`). It gives the statement only for the matrices with such patterns (`no_descent_small`). (0,0)(1,1)(2,2) is not one of them (`chain_not_small`). So `patSent` in place of Carlson's theorem does not give the whole well-order by this proof.

For order 3 this way is closed: the patterns of order 3 are not well-quasi-ordered (Carlson 2016, Corollary 5.2). `CovOrd 3` itself is not touched by that; it is true (`covOrd`).

## 5. What fails, with the smallest examples [computation]

All patterns whose entries are numbers of ancestors, in the ranges of the logs in `scratch/`. (The first line of `max.log`, `step.log`, `cand.log`, `term.log`, `stem.log`, `hered.log`, `tree.log`, `gap.log` prints "standard k": there k is the number of all patterns, not of the standard ones.)

| statement | result | program |
|---|---|---|
| standard ⟺ Max, N = 1, 2 | no exception up to 9 and 8 columns | `max` |
| standard ⟺ Max, N = 3 | false: (0,0,0)(1,1,1)(2,0,0)(1,1,0)(2,2,1)(3,1,0) is Max and not standard; the only one up to 6 columns. N = 4: none up to 5 columns | `max` |
| Max(B) ⟹ Max(B[n]), N = 3 | false for the same pattern, n = 1. For N = 2 this is the theorem of section 3 | `hered` |
| B standard ⟹ B[n] Max, N = 3 (up to 6 columns), N = 4 (up to 4), n = 1, 2, B[n] up to 11 columns | no exception. Not proved: `covOrd` by the values speaks only about covered matrices that are standard | `hered` |
| a covering can be taken as the identity on the common beginning | false: (0)(1)(1)(1) in (0)(1)(2)(0)(1)(1)(1) | `inv` |
| coverings are closed under minima | false: (0,0)(1,1) in (0,0)(1,1)(2,0)(3,1)(1,1) | `inv` |
| a part of B[n] that is not smaller than B is covered by B | false: (0)(1)(1)(1), B = (0)(1)(1)(0)(1)(2), n = 2 | `step` |
| Max over every stem S below p | false: (0)(1)(0)(1); inside the subtree of p: (0,0)(1,1)(2,0)(3,1) with S = ∅ | `hered`, `tree` |
| B before p, then the subtree of a later q of the same type, is standard | false: (0,0)(1,1)(2,0)(3,1), p = 0, q = 1 | `clos` |
| the same if no column in [p, q) is a row-1 ancestor of q, N = 2, property H | no exception up to 7 columns; it is Lemma T | `gap` |
| Lemmas A and G, N = 2 | no exception up to 7 columns | `gap` |

**N ≥ 3.** Open is also whether each standard matrix is Max (computed only). In the Theorem of section 3 the step to e uses that the type of e is at most that of C. For N ≥ 3 this holds only in the rows ≤ m₀: C has no ancestors in the rows above m₀, a copy of r can have some. In the example C = (3,1,0), its copy starts with (3,0,0), and the columns (1,1,0)(2,2,1)(3,0,0)(4,1,1) of B[1] form (0,0,0)(1,1,1)(2,0,0)(3,1,1), larger than B[1]. So for N ≥ 3 the induction needs a property of standard matrices that this pattern does not have. I did not find one.

A term for each pattern (`term.cpp`), found on the way: each tree gets the largest value over its points y of "type of y, then the terms of the points after y"; terms are compared lexicographically. Covering does not decrease it (computed for all pairs in the ranges of `term.log`), and it grows strictly along the standard matrices there, N = 1, …, 4. It is the word of the largest part of the pattern, so it is Max in another form.

For lane A (`walls3-matrices`): `cnt_std` holds for all N; `cov_word` bounds all patterns covered by a two-row standard matrix, not only matrices.

## 6. Files

`lean/LogicUnity/CrossRepo/RoadPatMatCov.lean` (definitions), `…CovVal` (all N by the values), `…CovTwo` (two relations, the lemmas), `…CovFin` (`cnt_std`, `covOrd_two`), `…CovWqo` (Carlson's theorem as hypothesis). Official builds on the main machine, exit 0; axioms of the end theorems: `propext`, `Classical.choice`, `Quot.sound`. `scratch/`: programs and logs. `texts.py`: suggested page texts.
