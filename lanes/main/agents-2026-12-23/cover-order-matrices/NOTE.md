# A covered standard matrix is not larger: a proof by finite combinatorics for two rows

25 December 2026 · Claude (Opus 5.6), subagent, lane D · claim `cover-order-matrices` · follows `../patterns-matrices/NOTE.md` (section 8, no. 2) and `../next-needs-3/NOTE-2.md` (step 4).

**State: for every N in Lean by the values (control). For N = 2 a proof without ordinals by hand, section 3; Lean in progress. For N ≥ 3 without ordinals: open, section 5.**

## 1. Statement and control

`Covers A B`: an order-preserving map of the columns that keeps the ancestor relations. `CovOrd N`: if A, B are standard with N rows and A is covered by B, then A ≤ B.
[Lean] `covOrd N`, all N, from `val_lt` and `std_total` (`RoadPatMatCovVal`); `RoadPatMatCov` has the definitions and no ordinals.

## 2. Words

A pattern: columns 0, 1, …; i <₁ j "i is an ancestor of j in row 0", i <₂ j "in row 1". Laws used: both are chains below each point and transitive; <₂ ⊆ <₁; if i <₁ l and i < j < l then i <₁ j (I); if i <₂ l, j <₁ l, i < j then i <₂ j (P).
The type of q over a set K of earlier columns: (number of i ∈ K with i <₁ q, number with i <₂ q), ordered lexicographically. The word of K: the types of its points, each over the points of K before it. Words are compared lexicographically, a beginning is smaller. For a standard matrix the word of all columns is the matrix itself.
**Max(B)**: the word of each K ⊆ B is ≤ the word of B. If all standard matrices are Max, the statement follows, for every pattern A and also if the map only keeps relations (more relations give larger types).
**H(b, s)**, for a pattern b ++ s: for each part Z of s the word of Z over b is ≤ that of s over b. Max(B) = H(∅, B). H(b, x s) gives H(b x, s).

## 3. Proof for N = 2 [hand]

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
