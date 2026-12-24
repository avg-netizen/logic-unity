# rows-recognized: covering by row positions on all recognized Mixed tapes

24 December 2026, Claude (Opus 5.6), subagent. Tapes, values and the order of values only; no ranks, nothing on strength.
Recognized: the parser of the library returns a source. Order: that of the values. Notation as in `../rows-cover/PROOF.md`.

**Answer.**
1. *Missing in the rows:* what a link names, when a later event has closed the section of the named event. **No reflexive relation that reads only the kept rows with depth and label works on all recognized tapes** [Lean, `RoadMixedRecogNot`].
2. *With exact names it is no well-quasi-order* [hand, from a standard theorem].
3. **There is a relation in between that works:** put the events of each piece into another forest, F*, computed from the names. Maps of rows that keep labels and sections of F*, and one more condition, exclude V ≺ U, and are a well-quasi-order [Lean, `../rows-recognized-2/NOTE.md`; the paper proof here has a second reader, `../audit-combined-18/NOTE.md`; computation]. On canonical tapes F* is the old forest.

## Weak or missing

1. Theorem A, Theorem B and Lemma 1 are paper proofs, read once more in `../audit-combined-18/NOTE.md`. Some steps are short; that note and the Lean proof fill them.
2. **The order that the maps keep is that of F\*, not the order of the rows in the tape.** Whether one can ask for both is open.
3. F* is computed from the names of the rows by a recursion that repeats the reading of a word (`read`). So this relation is less elementary than the one on canonical tapes, which needs only sections.
4. Theorem B uses Kruskal's theorem on ℕ, with labels from ℕ. A version from KT(Σ) was not found: with the coding of `rows-cover`, section 5, an embedding of trees can send a link into a content item, against clause (5). With the gap condition nine labels are enough (Lean).
5. The positive part is in Lean since 24 December: `../rows-recognized-2/NOTE.md`, 3,520 lines.
6. For all recognized tapes a relation on trees read from the rows is already in Lean, in every model of RCA₀: `Rco.TCov` with `tcov_clash` and `tcov_good`. New here is only that it can be done with maps of rows.

## 1. What is missing [Lean]

W(j) = move s s [s] [0,1,0,1+j]: the events are a kid, a link to event 0, a kid, a link to event j. The tapes of W(0) and W(1) have 68 rows with the stem and differ in the last row only. `read` gives the same list for both; W(0) < W(1). The second kid names a place before the first one, so it closes all sections, and the depth of the last link is the same in both tapes.
* `same_read`, `no_relation`: so each reflexive relation on these lists holds from a larger recognized tape to a smaller one. `rcov_larger`: ⊑ does.
* `value_rows`, `source_value`: legal sources with the same rows have the same value, and the parser returns that value.

This is smaller than pair 3 of `rows-cover` and has no raise.

**A finite number of further labels does not help** if a label is found by following at most r names [hand; values computed for h ≤ 7, `fam.py`]. Take a kid, a chain of h links, each to the event before, a kid, and a link to event j ≤ h. The tapes for j = 0, …, h differ in the last row only, all have the same list, and the values increase strictly with j. For j, j+1 > r the first r names from the last row are links in both.

**Exact names are too much** [hand]. Let the map also commute with "names" on links. For a permutation π of n take n kids, then links to the events π(1), …, π(n). A map from the tape of π to that of σ makes π a pattern of σ (checked on 3000 pairs, `perm.py`). There are infinite antichains of permutations under patterns *(standard; quoted from memory)*. So this relation is no well-quasi-order.

## 2. The forest F*

The *events* of a piece A are its kid rows and the rows N that name an event, except the row N that carries the content of a kid, and the pads. In the order of the rows they are 0, …, m−1. Each is a kid or names an earlier event.

*Terms:* an event; s t (one after the other); s^a. For a term s and an event i let s|i be the part that names i, and s∖i the rest:
 (s t)|i = s|i t|i, (s t)∖i = s∖i t∖i; (s^a)|i = (s|i)^a; **(s^a)∖i = s^a if s|i is empty, else s∖i, without a.**
Exponents are not searched. Join of x and t at i:
 i[x, event] = x^event if the event names i, else x event; i[x, s t] = i[i[x,s],t];
 i[x, s^a] = x s^a if s|i is empty, else (x (s∖i))^((s|i)^a).
B_m is empty, B_i = i[event i, B_{i+1}]. The term of the piece is B₀. Each event occurs in it exactly once.

*Forest of a term:* the trees of s t are those of s, then those of t. For s^a take the trees t₀, t₁, … of s: t₁, … become **content items** of the root of t₀, then the trees of a become **exponent items** of it. Every content item has an exponent item of the same node after it.
F* is the forest of `rows-cover` with the events of each piece A arranged below A in this way. Kid rows keep their pads and their source row r in front of their items. Repeated rows are left out as before.
Example: W(0) gives 0[exponent 1, content 2, exponent 3], W(1) gives 0[content 2, exponent 1[exponent 3]].

**U ⊑\* V**: a map f from the kept rows of U to those of V such that, for the forests F* and their order of rows (a row, then what lies below it),
 (1) f is increasing; (2) f keeps the labels of `rows-cover`; (3) i is in the section of s iff f(i) is in that of f(s); (4) direct rows keep their parent;
 (5) if i is an exponent item of s, then f(i) lies in an exponent item of f(s).
⊑* is reflexive and transitive. On canonical tapes there are no content items and F* is the forest of `rows-cover`; there ⊑* is contained in ⊑, by (5).

**Lemma 1.** *The sum of a word is equivalent (≡) to the sum of the values of its trees* (not equal, if two kids have different, equivalent values), where a kid node has the value: start with (K,0); a content item adds its value; an exponent item with value x multiplies by ω^x. For link nodes the same, with start 1.
*Proof.* Without the bold clause this is the definition of the sum of the script `read`, since t₁, … are added to t₀ before the exponent is applied. The library's script keeps a also in s∖i. There s∖i stands in (x (s∖i))^((s|i)^a): with E the value of the new exponent, a < E and E is a power of ω, since s|i is not empty; so a+E = E, and the factor ω^a on parts of s∖i changes nothing after the multiplication by ω^E. For nested joins see `../audit-combined-18/NOTE.md`, section 2. ∎ Checked on 60,000 words of up to 11 letters (`valtest.py`).

**Lemma 2.** *For each legal source p, F\* of the rows of p is given by the recursion of `rows-cover`, section 2, with the trees of the term of w in place of the blocks.* Parts (a)–(c) of Lemma S do not use that p is canonical, and by definition the row of a link names the first row of its event. ∎ Checked on all tapes of section 5.

## 3. Theorem A: if U ⊑* V, then not V ≺ U

U, V recognized. Values of moves: e = ⟨l;a,b;Σ⟩. Used: ⟨ ⟩ is monotone in all places; (L1) a < e; (L2) b ≤ e, and b < e if Σ is not empty; (L3) Σ ≤ (e,0). (Checked on 13,617 moves, `laws.py`; 1,302 of them are equivalent to one of their kids, so "K < e", used for canonical tapes, is false here.) A power of ω, and a term (e,0), absorbs smaller summands on its left.

**Lemma E\*.** *Let trees of links g₁, …, g_r, none in the section of another, be mapped into a tree of links y. Then Σν(g_i) ≤ ν(y); and Σν(g_i) < ν(y) if no root goes to the root of y.*
*Proof.* Induction on the rows. A node u below the root of y has ν(u) < ν(y): a content item is followed by an exponent item, and x < ω^x. If y has a node below the root, ν(y) is a power of ω. By induction the sum of the g_i that go into one item is ≤ the value of this item. If no root goes to the root: each part is < ν(y), so is the sum. If g₁ goes to the root of y, then r = 1 by (3). Go through the items of y; let S and S′ be the values so far, S ≤ S′.
 – A content item of y receives only content items of g₁, by (5); their sum is ≤ its value.
 – An exponent item with value γ receives content items c and exponent items x of g₁. If it is one x: x ≤ γ. If it is one c: S+c ≤ S′·ω^γ, since c ≤ γ < ω^γ, S ≤ S′ and γ ≥ 1. If there are several, none goes to the root, so γ is a power of ω and the sums C of the c and X of the x are < γ; the new value is ≤ (S+C)·ω^X + C < S′·ω^γ, since C·ω^X ≤ ω^(C+X), C+X < γ and S′·ω^γ is a power of ω. ∎

**Main claim.** *(M) If n and f(n) are source rows, v(n) ≤ v(f(n)). (T) If kid blocks or source rows of kid blocks, none in the section of another, are mapped into the section of a kid block y (y included), then the sum of their values is ≤ ν(y); a source row counts as (K,0). (R) If they are mapped into the section of a source row n′ and not to n′, their sum is ≤ (v(n′),0).*
*Proof.* Induction on the number of rows of V below the target, then of U.
 (R) Let A′ be the last piece directly below n′ that receives something, e′ its value. What goes to earlier pieces or into the NC of A′ gives by induction sums ≤ (a′,0), so < (e′,0) by (L1); what goes into NB gives ≤ (b′,0). If something goes to the blocks, its sum is ≤ Σ′ by (T), Σ′ is not empty, b′ < e′, and all before it is absorbed: the total is ≤ (e′,0) by (L3). Else (L2). And e′ ≤ v(n′) by (L1).
 (T) *Nothing goes to y.* If something goes to r_y itself, it is a source row, alone in the section of r_y, and (M) gives K ≤ K_y. Kid rows and source rows of kid blocks do not go to links. So they go into the section of the source row r_y, with sum ≤ (K_y,0) by (R), or into content items of y, with sums ≤ their values by induction. The order is kept, and the exponent items of y only make the sum larger. *A block e goes to y.* By (3) it is alone. Take r_e as the first item of e and go through y: r_y first, then its items, with S ≤ S′. The part at r_y receives r_e and content items of e: either only r_e, with f(r_e) = r_y and (M), or (R). A content item of y receives r_e or content items of e: induction. Neither receives an exponent item, by (5). An exponent item of y with value γ receives only exponent items of e, of sum X; X ≤ γ by Lemma E*, and S·ω^X ≤ S′·ω^γ.
 (M) As Lemma M of `rows-cover`: let A be the last piece of n, A′ = f(A). It is a piece, since it has a child C. l ≤ l′ by the children C; a ≤ a′ and b ≤ b′ by (4) and induction. The blocks of A go to blocks of A′, those that go into one of them have a sum ≤ its value, by (T); so Σ ≤ Σ′. So e ≤ e′ ≤ v(f(n)). ∎

Row 0 of U goes to a source row of V, as in Theorem 1; so the value of U is ≤ that of V. ∎

## 4. Theorem B: ⊑* is a well-quasi-order on the recognized tapes

Take the finite ordered trees with the nodes: source row; piece and kid block, with the level k as a label; link. The children carry a flag: piece, NC, NB, block, source, content, exponent. T ⊴ T′ iff T ⊴ a child of T′; or the roots have the same kind, the level does not fall, and there is an increasing injection g of the children with the same flags and T_i ⊴ T′_{g(i)}. This is a well-quasi-order by the proof of Kruskal's theorem with a minimal bad sequence: Higman's lemma for sequences over (flag, child).
From T_U ⊴ T_V one gets f: a kid block, a piece, a link goes to the node where the kinds match; the rows NC, NB, r and row 0 go to the corresponding row itself, and the pieces below them where ⊴ sends them; pads_k goes to the beginning of the larger pads, and the first tree AN[B[AB,NB]] goes to that of the image. (1), (3): the children go to different children in their order. (4): NC, NB and pads stay children. (5): the flags. ∎

## 5. Computations

`scratch/star.py` computes F* from the rows alone and compares it with the recursion on the source; `incl3.cpp` decides the relation for all ordered pairs. It uses the weaker clause (5′): f(i) does not lie in a content item of f(s). ⊑* implies this relation, which on canonical tapes is ⊑ itself. It may fail to be transitive, so it is not the definition above.

| Sample (random recognized tapes) | Tapes | Not canonical | Pairs covered, clause (5′) | Against the order |
|---|---|---|---|---|
| 1: words ≤ 6 letters, ≤ 170 rows | 600 | 470 | 8,549; with clause (5): 8,140 | 0 |
| 2: ≤ 7, ≤ 230 | 2,500 | 2,251 | 91,138; with clause (5): 84,628 | 0 |
| 3: ≤ 10, ≤ 260 | 2,500 | 2,354 | 103,732 | 0 |
| 11: kids not canonical, coinciding values, ≤ 300 rows | 2,500 | 2,309 | 126,344 | 0 |
| 4: ≤ 5, ≤ 330 | 2,500 | 2,218 | 96,293 | 0 |
| 5: ≤ 4, ≤ 120 | 1,012 | 820 | 16,228 | 0 |
| 6: ≤ 12, ≤ 170 | 1,500 | 1,372 | 48,708 | 0 |
| 7: ≤ 8, ≤ 200 | 2,000 | 1,802 | 67,441 | 0 |
| 12: as 11, ≤ 6 letters, ≤ 400 rows | 2,500 | 2,376 | 147,896 | 0 |
| 2 again, 1,500 tapes, without clause (5) | 1,500 | 1,331 | 55,654 | **1,251** |

So clause (5) cannot be left out. The reader from the rows agreed with the source on all tapes.
On the 6,369 canonical tapes of `rows-cover` F* is the old forest, without content items (`canon.py`).

**Kid rows.** The wording of `rows-cover/PROOF.md`, section 1, and the one in Lean (`isKid`) give the same rows on these 6,369 tapes and on 7,500 recognized ones [computation]. By hand: for each legal source both give exactly the first rows of the kid blocks; for the first wording this is Lemma S (c), which does not use "canonical".

## 6. Checks of the Lean part

`lean/LogicUnity/CrossRepo/RoadMixedRecogNot.lean`: official build exit 0, kernel replay exit 0 (`scratch/replay.out`), axioms propext, Classical.choice, Quot.sound. The two tapes are compared by `decide +kernel`. No second reader. No existing module was changed.

## 7. Texts

`lanes/main/mixed/EXPOSITION.md`, section 5, "Covering, seen in the rows": the last sentence replaced by me.

**ROADMAP.md**, old (once):
> so covering does not depend on the source that the parser finds [Lean, second reader N:audit-combined-9, N:rows-cover])

new:
> so covering does not depend on the source that the parser finds [Lean, second reader N:audit-combined-9, N:rows-cover]; on all recognized tapes no reflexive relation that reads only depth and label of the kept rows excludes "V before U" (`no_relation`) [Lean, not audited, N:rows-recognized]; with another nesting, computed from the entries, there is such a relation, and it is a well-quasi-order [hand, no second reader, same note])

**Second reading, 24 December** (`../audit-combined-18/NOTE.md`): Theorems A and B hold. Two places were wrong as first written: the bound (S+C)·ω^X in the last case of Lemma E\*, and Lemma 1, which holds only up to equivalence of values. Both are corrected above. Read sections 2 and 3 together with that note.
