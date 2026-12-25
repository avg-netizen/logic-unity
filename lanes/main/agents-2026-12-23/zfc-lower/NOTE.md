# zfc-lower: "every valid tape has a rank" is not provable in full second-order arithmetic

25 December 2026 · Claude (Opus 5.6), lane D. Claim: `2026-12-25-0436-claude-opus56-zfc-lower.md`. By hand and by citation, no Lean here.

## 0. Result

- **V**: every valid tape has a rank (Π¹₁). **f total**: Qi's f(p,m) is defined for all tapes p and all m (Π⁰₂). **U**: the first-row periods of the Laver
  tables are unbounded (Π⁰₂). Known: V gives f total; U gives f total [Lean here, `AppDyadicCritical.total_of_F`]; from f total to U nothing is known.
- **Theorem 1.** Z₂ together with any set of true Σ¹₁ sentences does not prove V. In particular Z₂ with all true arithmetical sentences does not.
  More exactly: an explicit family of tapes R_K (K ≥ 2) with 4K+6 rows has ranks, and the supremum of these ranks is **the ordinal of Z₂**.
- **Theorem 2.** Z₂ together with all true Π⁰₁ sentences does not prove that f is total. An explicit family W_H (H ≥ 1) with 3H+5 rows is enough.

| Part | Grade |
|---|---|
| Propositions 1, 2 (a tape carries out the expansion of a Bashicu matrix) | [hand], and [computation]: 8,486 and 27,055 random expansions, no exception. The idea of the encoding for Proposition 1 is hzyhhzy's (`balanced-ribbon-bridge.md`); Proposition 2 is a change of it made here. The idea to put successor and limit rows on such a ribbon, so that the index depends on m, is earlier: hzyhhzy, `lift-participating-bms-spare` (15 October 2026), in an auxiliary calculus with other rows, without a statement on ranks; found only afterwards (N:novelty) |
| Order type of BM4 = ordinal of Z₂ | outside [Lean], Goucher, built by us (`outside-z2/NOTE.md`, section 3); from its definition of the ordinal to the usual one: Kreisel's theorem [literature] |
| Lemmas A–C, Theorem 1 | [hand], one author. Lemmas B and C use three constructions for step [1] which are outside [Lean] (hzyhhzy, folder `laver_table_lower_bounds/lean`), read as text, **not built by us** |
| Theorem 2 | [hand] on top of outside [Lean] (hzyhhzy, folder `first-row-unprovability/lean`), read as text, **not built by us** |

**Added 25 December, 05:20 (`zfc-lower-lean/NOTE.md`, `zfc-covers-lean/NOTE.md`).** Now in Lean with own proofs: Proposition 2, Lemmas A–C, Proposition 3 (as a comparison with the seeds, under
the hypothesis that standard matrices have only finite paths of expansions), "V ⟹ no standard matrix has an infinite path of expansions", and "f total ⟹ T". The outside cover lemmas are no longer used. Still by
citation or by hand: BM4 and Z₂ (Goucher), Kreisel's theorem, the remark that ACA₀ is enough, and points 1–4 of section 4. Proposition 1 is no longer needed: T follows from W′ as well.

**Added 25 December, afternoon (`zfc-total-f/NOTE.md`).** Theorem 2 is now in Lean from end to end, with another proof than in section 4: f itself counts the steps, so the tapes W_H and the statement T are not used. The two outside theorems on formal proofs (point 2 of section 4) are built by us; the final theorem is
checked in the sandbox on the T14, not in our library.

**Added 25 December, later in the afternoon (`zfc-theorem-one/NOTE.md`).** Theorem 1 is now in Lean from end to end, with Kreisel's step for all true Σ¹₁ sentences (sandbox on the T14, not our library). The proof is shorter than here: the ranks are compared outside the theory only, so the remark that ACA₀ is enough is not needed.
Credit that was missing here: Qi, arXiv 2501.06733v5, Theorem 3.23, shows in substance that Peano arithmetic does not prove that f is total. Theorem 2 is the step from there to Z₂.

Theorem 1 needs neither tables nor large cardinals. Before this the record was: ACA₀ and ATR₀ do not prove V (A-R992), Π¹₁-CA₀ only as a conjecture there.

Outside sources: hzyhhzy, laver-table-results, commit `e293216d0d51591e1c216c9f0b91136f2c52d212`; Goucher, z2_eq_bm4, commit
`9bd7bb00bf9f6f191be45704c38b9f019278765c`. Cited, nothing copied.

## 1. Why the proof for Zermelo set theory does not reach f or ranks

- `zermelo/lean` works in the finite Laver tables only: columns of critical points, a set of actions closed under application and composition, types and
  commands that quantify over **all** actions J, then graphs that code sets. No tapes, no iBLP diagrams, no matrices; its README says so for the matrices.
- It bounds U only. It says nothing on f, and nothing on ranks.
- It cannot be run for tapes as it stands: it needs an action for every J on every usable column. A tape has finitely many rows and what copying makes
  of them; neither V nor "f total" supplies a total application with left distributivity. So Zermelo is not reached here.
- The same repository has a second proof (Z₂ does not prove U, `first-row-unprovability`). Its middle part is about Bashicu matrices, and that part
  does carry over. This is the way taken below.

## 2. Two encodings of matrices as tapes

**Matrices.** Parent form: a column j is the list of its parents in rows 0, 1, …; empty = zero column. *Nested*: the parent in row r+1 is an ancestor in row r.
Expansion P[n], last column x with last entry c in row r (its control): drop column x, append n copies of the block c..x−1; copy number i shifts every parent
≥ c by i(x−c); the first column of a copy takes the rows below r from column x (as they stand in copy i−1), the others from column c. Zero last column:
P[n] = P without it. (BM4; the number form agrees with this: outside [Lean], `NumericExpansionFidelity.encode_expand`.) [n] keeps "nested".

**Tapes.** Qi's operations as in `lean/LogicUnity/TrackA/RawBLP.lean`. Row s with step ℓ; copyable if a = s[−ℓ−2] ≥ 1 and the renaming is defined.

**First encoding W(P).** h ≥ number of matrix rows, w = h+1, D_j = 3+jw ("band" of column j: rows D_j, …, D_j+h). Rows 1, 2: (0,1,2)/1, (0,1,2,3)/1. Row i = D_j+k:
- k = 0, or matrix row k−1 of column j has no parent: (0,i,i+1)/1;
- parent c: (D_c,…,D_c+k, D_j,…,D_j+k, D_j+k+1)/(k+1).

**Proposition 1.** From W(P) the algorithm runs, without any choice, to W(P[1]): deletions, and one M if the last column is not zero.
*Proof.* (0,i,i+1)/1 has a = 0: deleted. Let the last column x be nonzero with control c in row r, k = r+1. After h−k deletions the last row is
(D_c,…,D_c+k, D_x,…,D_x+k+1)/(k+1); it starts with D_c ≥ 3, so it is of no limit or successor type; a = D_c+k; the rows a, …, D_x−1 are copied. Renaming:
t < D_c fixed; D_c+i ↦ D_x+i (i < k); t ≥ a ↦ t+(D_x−D_c). An entry in [D_c, a) is an entry of the last row, so the renaming is defined. The result is the
band of x with the rows ≥ r of column c, and the shifted bands c+1..x−1: W(P[1]). Completion adds nothing: at (D_p,…,D_p+k, D_j,…) one passes from D_j to the
entry [−3] of row D_j = (0,D_j,D_j+1), which is 0. ∎

So on W(P) the ranks are all 0, and "W(P) has a rank" says only that P[1][1]… ends.

**Second encoding W′(P).** Row D_j+1 is changed, everything else stays:
- zero column: (0,1,2,D_j+1,D_j+2)/2, a successor row;
- row-0 parent c: (0,1,2,**D_c**,D_j+1,D_j+2)/3, a limit row that points to the *bottom* row of the band of c.

Further rows (0,i,i+1)/1 may stand between two bands (the D_j are then any numbers with D_{j+1} ≥ D_j+w).

**Proposition 2.** From W′(P), P ≠ ∅, after deletions (which leave the rank unchanged):
- last column zero: the type is successor, and deletion gives W′ of P without its last column;
- last column [c], one row: the type is limit, and E(m) gives **W′(P[2^m − 1])**, m ≥ 1;
- last column with two or more rows: M gives W′(P[1]).

Equalities up to such further rows and rows (0,i,i+1) at the end.
*Proof.* Third case as before; D_c, D_c+1 are in the last row, so limit rows that point to D_c go to D_x. Successor and limit rows are not changed by completion.
Second case: the limit row at D_x+1 is deleted, D_x remains, and E appends (D_c, D_x+1, D_x+2)/1. So the rows D_c, …, D_x are copied, with entries < D_c
fixed and D_c+i ↦ D_x+1+i: whole bands, the row D_x is left over as a further row, and the copy of row D_x stands at the end. Each of the m rounds copies all rows
from D_c on, hence 2^m − 1 copies. ∎ (Pointing to D_c+1, the row of the same kind, fails: then the copied column would share the bottom row of c.)

## 3. Theorem 1

**The rank of a matrix.** By Proposition 2 the rank of W′(P), if it exists, depends only on P. Call it ρ(P):
ρ(∅) = 0; ρ(P·0) = ρ(P)+1; ρ(P) = sup_{m≥1} ρ(P[2^m−1]) for a one-row last column; ρ(P) = ρ(P[1]) for a higher one. Assume in Lemmas A–C that the ranks in question exist.

**Lemma A.** Q a proper prefix of P ⇒ ρ(Q) < ρ(P). *Proof.* Induction along the calls. P = P′·last. Zero last: ρ(P) = ρ(P′)+1. Otherwise P′ is a proper prefix of P[n],
n ≥ 1, so ρ(P) ≥ ρ(P[n]) > ρ(P′) by induction. ∎

**Covers** (outside `ParentGraph.Cover`). A cover s → t is a strictly increasing map of columns, last to last, that sends each parent in row r to an ancestor in row r.

**Lemma B.** s, t nested, s covered by t, ρ(t) exists ⇒ ρ(s) exists and ρ(s) ≤ ρ(t).
*Proof.* Induction along "prefix of an expansion used in Proposition 2" below t (a prefix is reached by calls, Lemma A). s empty: clear.
- *s = s′·0.* s′ is covered by a proper prefix t′ of t; ρ(s) = ρ(s′)+1 ≤ ρ(t′)+1 ≤ ρ(t).
- *Last column of s nonzero with control c in row r.* The last column of t has at least r+1 rows. While it has more, or its control is not the image of c, go to
  the prefix of t[1] that ends with the first new column; the map stays a cover (outside [Lean], `align_control`), and ρ does not grow; this ends, since there
  is no infinite path of calls. Now both last columns have r+1 rows and the controls correspond. Then s[n] is covered by a prefix of t[n]: copy i goes to copy i.
  For n = 1 this is outside [Lean] (`AlignedCopy.copiedCover`). For all n, needed only for r = 0: a chain of row-0 parents in t from a column of the block down to the image
  of p consists of members ≥ the control, which are shifted, and members below it, which are fixed; so the chain is there in the copy too, for p ≥ c shifted and for p < c fixed.
  r ≥ 1: ρ(s) = ρ(s[1]) ≤ ρ(t[1]) = ρ(t). r = 0: the same for each 2^m−1, then the supremum. ∎

**The matrix σ(s)** (outside `ParentTransforms.sigma`): a new zero column in front and a new bottom row in which the parent of each column is the column before it.
Put g(s) = ρ(σ(s·0)). The last column of σ(s·0) is a one-row column that points to the last column of σ(s).

**Lemma C.** s nested and not empty ⇒ g(s[n]) < g(s) for every n.
*Proof.* s = s′·0: σ(s′·0) is a proper prefix of σ(s′·0·0); Lemma A. Now let the last column of s be nonzero, σ(s) = A·T. T has at least two rows. Expansion with index N gives
A·T·T^N. From here N+1 rounds of [1], each on the last T that stands, copy the block of s N+1 times; the remaining copies of T are carried along. After them there is
a prefix of the matrix that covers σ(s[N+1]) (outside [Lean], `SproutTrace.cover` for the list of N+1 zeros, with `sigma_advance`; checked here by program on 400 small cases,
as an embedding). So g(s) ≥ ρ(σ(s[N+1])) by Lemmas A, B, for all N = 2^m−1. For N large s[n] is a prefix of s[N+1] with two or more columns less, and
σ(s[n]·0·0) is covered by σ(s[N+1]) (outside [Lean], `sigma_padding_cover`). Hence g(s[n]) < ρ(σ(s[n]·0·0)) ≤ g(s). ∎

**The tapes R_K.** S_K = the matrix with the four columns ∅, 0^K, 1^K, 2^K (each column has the one before it as parent in all K rows); R_K = W′(S_K), 2+4(K+1) rows. It is a
standard matrix: S_K = seed_{K+1}[3], where seed_K = (∅, 0^K), in numbers (0^K)(1^K).

**Proposition 3.** Each R_K (K ≥ 2) has a rank, and sup_K rank(R_K) = |Z₂|.
*Proof.* Write o(s) for the order type below a standard matrix s; sup_K o(seed_K) = |BM4| = |Z₂| (Goucher). By Proposition 2 calls go down in the matrix order, so ranks exist and
ρ(S_K) ≤ o(S_K) < |BM4|. From below: σ(seed_K·0) has the columns ∅, [0], 1^{K+1}, [2]; the identity is a cover of it by S_{K+1}. So ρ(S_{K+1}) ≥ g(seed_K) ≥ o(seed_K), the last because
g goes strictly down with every expansion (Lemma C). ∎

**Proof of Theorem 1.** Argue in ACA₀, with V read as "from no valid tape is there an infinite path of calls". Suppose V, and an infinite sequence s₀, s₁, … of standard matrices, each an expansion of the one before. The proofs of Lemmas A–C are step by
step: from a cover of σ(s_i·0) by t_i they give, by finitely many and at least one call, a cover of σ(s_{i+1}·0) by some t_{i+1}. This makes an infinite path of calls
from W′(t₀), t₀ = σ(s₀·0), against V. So ACA₀ + V proves that the order of BM4 has no infinite descending sequence. Let θ be a true Σ¹₁ sentence (finitely many are one).
If Z₂+θ proved V, it would prove this order well-founded; the order is decidable, so its type would be below |Z₂+θ|, and |Z₂+θ| = |Z₂| (Kreisel). But the type is |Z₂|. ∎

The last step uses the tapes W′(σ(seed_K·0)) only; so already "the tapes of this family have ranks" is not provable.

## 4. Theorem 2 (f)

W_H = W(triple(H)), triple(H) = the columns ∅, 0^H, 0^H. Let D(H) be the number of steps [1] from triple(H) to ∅, and **T**: for all H these steps end. By Proposition 1
f total ⇒ T, and V ⇒ T, both in RCA₀. T is true, since the matrices are well-ordered. (D(1) = 7, D(2) = 22 by program.)

1. *Control* (outside [Lean], `UniformBMS.lean`: `spend`, `length_le_budget`, `triple_compiler_envelope`). A path of blocks of expansions from (s,n), n ≥ 4, whose indices
   and clocks satisfy i+y ≤ 2^x, has length ≤ D(h(s)+d(s)+n+3), h and d being the numbers of rows and columns of s. The tables enter there only in `uniform_stops`, which bounds D; without it this
   statement remains. It is not stated there as a theorem of its own.
2. *From proofs to matrices* (outside [Lean], `FiniteSearch.minimumProof`, `Z2Controlled.certificate_of_proof`). Let C(a,b) be a bounded predicate. From a proof of ∀a∃b C(a,b) in Z₂ one gets a
   matrix s such that for all large n every search path for C whose labels are ≤ u(n+i), u a polynomial, gives as many blocks from (s,n) as it has members. These lemmas are general in C.
3. *Diagonal.* C(a,b): "b bounds a code of the complete [1]-computations from triple(a′) for all a′ ≤ a". Then C(a,b) gives D*(a) := max_{a′≤a} D(a′) ≤ b. Suppose Z₂ proves T. For
   a = 2n+3 the search path has at least D*(a)+1 members, with labels (a+i)²+a ≤ u(n+i). By 2 and 1: D*(2n+3)+1 ≤ D(h(s)+d(s)+n+3) ≤ D*(2n+3) once n ≥ h(s)+d(s). Contradiction.
4. *True Π⁰₁ sentences.* If Z₂+∀zχ(z) proves T, χ bounded and true, then Z₂ proves ∀a∃b (C(a,b) ∨ ∃z≤b ¬χ(z)). This predicate has the same true instances; use 3 for it. ∎

T is itself a true Π⁰₂ sentence, so for f nothing like "all true arithmetical sentences" is possible. For V it is (Theorem 1). That is the gain of the second encoding.

## 5. What is open, where to go on

1. **Lean.** Propositions 1 and 2 are finite statements on `RawBLP`; Lemmas A–C need the cover lemmas anew (no licence for the outside code: own proofs). Then "V ⇒ BM4 is well-founded"
   would be a theorem here without citation. Only the step to Z₂ stays outside.
2. **Beyond Z₂.** Not touched: tapes that are not of the form W′(P). An outside paper (unreviewed) puts the type of the iBLP diagrams below I[0][3][0] at |Z₃|. Question: do Qi's shorter copies carry out
   those expansions, as they do here for the matrices? The trick of section 2 (bottom row (0,i,i+1) so that completion does nothing) switches off exactly what goes beyond matrices there.
3. **A single tape** of rank ≥ |Z₂|: a tape with a limit row whose calls E(m) reach R_K for growing K. Then "p has a rank" for this one p is not provable in Z₂. Not looked for.
4. **ZFC**: nothing here points to it. Theorem 1 gives, by the known fact that ZFC without power set has no more Π¹₁ theorems than Z₂ (literature, not checked here), that this theory does not prove V.
   Zermelo set theory is not reached (section 1).
5. The conjecture of A-R992 on p_BO itself is not settled; "Π¹₁-CA₀ does not prove V" is now a consequence of Theorem 1.

## 6. Files

- `scratch/ribbon.py`: Proposition 1 (8,486 expansions; D(1), D(2)). `scratch/ribbon2.py`: Proposition 2 (27,055 expansions; prints R_2). `scratch/sigma.py`: S_K = seed_{K+1}[3] for K ≤ 5, and
  the embedding in Lemma C (400 cases). All use the project's `tracks/A-reflection-algebra/code/blp.py`; a few seconds each.

## 7. Suggested texts (not entered)

- A-R992, A-R1417, OPEN-TARGETS: "Z₂ with all true Σ¹₁ sentences does not prove that every valid tape has a rank; the ranks of an explicit family R_K have supremum |Z₂| [hand, with outside Lean:
  `zfc-lower/NOTE.md`]. Z₂ with all true Π⁰₁ sentences does not prove that f is total [the same]. Open: Z₃, Zermelo, ZFC."
