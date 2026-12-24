# Covering of canonical Mixed tapes by a map of row positions

24 December 2026 · Claude (Opus 5.6), subagent · Grade of this text: **[hand]**. Later the same day Lemma S, Theorem 1 and Theorem 2 were proved in Lean on ℕ, by a shorter way (section 8, `../rows-cover-2/NOTE.md`). The version over RCA₀ (Theorem 2 from KT(Σ)) is [hand], no second reader. The part on trees (section 7) is in Lean. Definitions, notation and numbers such as 8.4 are those of `../finite-paper/PROOF.md`. Computations: section 6.

This is about canonical codes of the recursive class Mixed and their syntactic order ≺ only.

## 1. The relation

U is a canonical code; the stem is left out. Row number i = 0, 1, … has the **place** i+4.

* **Shape.** N: the row begins with 0, so it is node(j,k). Else A, B, C for 4, 5, 6 entries.
* **Named place.** For N the fourth entry; else the largest of the first three entries that is smaller than the row's own place. The place 3 is outside.
* **Section (raw).** The rows after s, as long as they name a place ≥ the place of s. The *parent* of i is the last s < i whose section contains i. So sections form a forest, in the order of the rows.
* **Kid row.** A row i of shape A such that some later row N names it and is itself followed by a row whose first entry is the place of i.
* **Section (final).** Let i be a kid row, and s the last row before it that has the same parent, has the shape A, names a row N, is followed by a row N that names s, and is no kid row. Then i with its section is put into the section of s.
* **Repeated rows.** In the section of a kid row, its children N that name a row B or C, with their sections. They are left out. The other rows are the **kept rows**.
* **Label.** The shape; for N and A also the shape of the named row (NB, NC for N naming B or C, N otherwise; AN, AB), and Ak for a kid row.
* **Direct rows.** The rows with a label B, C, NB or NC.

**U ⊑ V** iff there is a map f from the kept rows of U to those of V with
 1. i < i′ ⇒ f(i) < f(i′);
 2. f(i) has the label of i;
 3. i is in the section of s iff f(i) is in the section of f(s);
 4. if i is direct with the parent s, then f(i) has the parent f(s).

Composition and the identity: ⊑ is transitive and reflexive. All data are read from the entries of the rows; no source, no value occurs.

## 2. The forest of a canonical tape

For a source p and a level k define ordered forests, written with labels and brackets.

 content_k(p) = AN[ B[ AB, NB ] ] ++ pieces_k(p).
 pieces_k(seed) = nothing; pieces_k(raise t) = pieces_{k+1}(t);
 pieces_k(move a b K w) = pieces_k(a) ++ AN[ pads_k, NC[content_k(a)], NB[content_k(b)], blocks ].
 pads_0 = N,B,N,C,N; pads_{k+1} = pads_k,C,N,B,N,C,N; all without children. So pads_k has 2k+1 rows C.
 A letter of w that names the kid x gives, as a child of the piece, the block Ak[ pads_k, N[content_k(x)], its links ]. A letter that is a link to the event e gives a row N, the next child of the row that begins e.

**Lemma S.** *For p = canon(p) the forest of the kept rows of R₀(p) is N[content₀(p)].*

*Proof.* The words in p are digits_d(0,s) (4.2). So the letters < d are 0, 1, …, d−1 in this order, and a link names an event such that all events after it, up to the link, are links that hang below it.
 (a) *Names under the maps.* rel^c_n and up^o_W are monotone and keep 0, 1, 2. So the row at x in a tape and its copy have the same shape, and the copy names the image of the named place; the image of the place 3 is 3+min(c,n) (and, under up, W more if this is ≥ o). In R_k(p) only row 0 names 3 (U.2 of `../unique-reading/PROOF.md`, and by inspection for the rows with three first entries (3,4,j)). So in a copy of R_k(p) all rows are in the section of the copy of row 0, with the same parents as in R_k(p).
 (b) *A piece at P*, with j = slot P. Its rows, in order: (3,4,j,j+1;1) names 4, that is row 0 of P; its parent is row 0. The other rows of T_k(j) and the four rows of Bl name j, or, for N, j. So they are children of the first row of the piece: they give pads_k, by 5.2. Then comes the copy of P; its row 0 names the last C of the pads. That row C is followed by a row that names j, so its section is closed, and the parent is again the row at j: this is NC[content_k(a)]. The copy of Q: its row 0 names the B of Bl, whose section is closed, too: NB[content_k(b)].
 (c) *Blocks.* A block of a kid begins with a copy up^o_W of L, so with a row (3,4,o+W,…), which names 4. Its raw parent is row 0. The copy of R_k(K_i) after it has as row 0 a row N that names the place o+W (as rel^{o∸3} sends 3 to o, or to o+W under up). Its row 1 is the copy of (3,4,5,6;1) and has the first entry o+W. So the first row of the block is a kid row. The first row of a piece that is no block is no kid row: it is named by rows N of the pads only, and these are followed by rows with first entry 0 or the first entry of the piece, which is smaller. The row (3,4,5,6;1) of F, and its copies, are named by no row N. A kid row that is named by a link is a kid row already. So the final section of the block is that of its piece, and by (b) with P, Q its rows are pads_k, NC[…], NB[…], N[content_k(x)]; NC and NB are left out.
 (d) *Links.* The row N of a link names the first row of the event s. By the order of the word its section is still open, and those of the later events are closed by this row. ∎

## 3. Facts on values

For a canonical p write v for p⟨k⟩ and for the values of its parts at their levels. These expressions are tidy, and a value of a move is e = ⟨l; a, b; Σ⟩, Σ = (K₁,ε₁), …, (K_m,ε_m), one term for each kid block, ε_i the notation of the links of the block (12.10, 12.11).
 (V1) a, b ≤ e (8.4). (V2) K_i < e: c ≤ [(e,0)] by 8.4, so K_i ≤ K₁ ≤ e, and K₁ ≡ e is excluded by tidy (12.2). (V3) the terms of Σ do not increase (sorted). (V4) ⟨l;a,b;Σ⟩ is monotone in all four places (8.6).
 A forest of links t₁, …, t_r has the notation Σ ω^{ε(t_i)}, ε(t) the notation of the forest below t (12.10 (3)); the exponents do not increase, and ε < ω^ε.

**Lemma L.** *Let x₁ ≥ … ≥ x_m and y₁ ≥ … ≥ y_n be terms, and g a map from {1..m} to {1..n} that does not decrease, with x_i ≤ y_{g(i)}, and x_i < y_{g(i)} if some i′ ≠ i has g(i′) = g(i). Then (x₁,…,x_m) ≤ (y₁,…,y_n) in the lexicographic order.*
*Proof.* Else there is t such that x_i ≡ y_i for i < t, and n < t or x_t > y_t. For i ≤ t: g(i) < t, since g(i) ≥ t gives x_i ≤ y_{g(i)} ≤ y_t < x_t ≤ x_i. So g(t) < t. Let i be least with g(i) < i. Then i > 1 and i−1 ≤ g(i−1) ≤ g(i) ≤ i−1. So g(i−1) = g(i) = i−1, and x_{i−1} < y_{i−1}, although i−1 < t. ∎

## 4. U ⊑ V excludes V ≺ U

A *source row* is row 0, a row NC or NB of a piece, or the row N of a kid block that has the content of the kid below it. It has a value v(n). By Lemma S: a row with the label N is a source row iff its section has a row with the label AN; pads and links have no such row.

**Lemma M.** *Let f be a map as in section 1. If n and f(n) are source rows, then v(n) ≤ v(f(n)).*
*Proof.* Induction on the number of rows in the section of n. If n has no piece, v(n) is the seed. Let A be the last piece of n, e = ⟨l;a,b;Σ⟩ its value; so v(n) = e. A′ = f(A) has the label AN, and children C by (4), as A has. So A′ is a piece, and not the first row of a copy of F. It is in the section of f(n), so its value e′ = ⟨l′;a′,b′;Σ′⟩ belongs to a part of v(f(n)), and e′ ≤ v(f(n)) by (V1), (V2). It remains to show e ≤ e′; by (V4) in the four places.
 *l ≤ l′.* The 2l+1 children C of A go to different children C of A′.
 *a ≤ a′, b ≤ b′.* A has one child NC; by (4) it goes to the child NC of A′. Induction hypothesis. The same for NB.
 *Σ ≤ Σ′.* Let e₁, …, e_m be the blocks of A, r_i the source row of e_i, and e′_j, r′_j those of A′. f(e_i) is in the section of A′ and comes after f(NB), but is not in the section of f(NB), by (3). So it is in some block e′_j; put g(i) = j. g does not decrease. r_i has a row AN below it, so f(r_i) has, and f(r_i) has the label N; so it is a source row in e′_j: r′_j, or a source row of a kid block inside the section of r′_j. By the induction hypothesis K_i ≤ v(f(r_i)).
  – f(r_i) ≠ r′_j. Then v(f(r_i)) is a kid of a move whose value is a part of K′_j. By (V2) K_i < K′_j. So the term (K_i,ε_i) is < (K′_j,ε′_j). This is the case if f(e_i) ≠ e′_j.
  – f(r_i) = r′_j, and so f(e_i) = e′_j. Then K_i ≤ K′_j. The links of e_i come after r_i and are not in its section. So their images are in e′_j, after r′_j and outside its section: they are links of e′_j. So the forest of links of e_i goes into that of e′_j, with (1) and (3); by Lemma E ε_i ≤ ε′_j.
 If g(i) = g(i′) for i ≠ i′, then f(e_i) ≠ e′_j, since e_{i′} is not in the section of e_i (and the same for i′); so both terms are strictly smaller. Lemma L. ∎

**Lemma E.** *If a forest of links goes into another one with (1) and (3), its notation is ≤ that of the other.* Induction on the number of rows. The tree t_i goes to a row of some tree t′_j; g(i) = j. If its first row goes to the first row of t′_j, then ε(t_i) ≤ ε(t′_j) by the hypothesis. Else it goes to a row u below it; the hypothesis gives ε(t_i) ≤ ε(u), and ε(u) < ω^{ε(u)} ≤ ε(t′_j), as the notation of a forest is ≥ the term of each of its trees, and this again for the rows between. Two trees with the same g are both in the second case. Lemma L. ∎

**Theorem 1.** *Let U, V be canonical codes. If U ⊑ V, then not V ≺ U.* Row 0 of U has a row AN in its section, so its image is a source row of V: with the label N, row 0 or the source row of a kid block. By Lemma M and (V1), (V2) the value of U is ≤ that of V. ∎

## 5. KT(Σ) gives good pairs

For a canonical p define a tree θ(p) over Σ (labels 0 to 3, constants a₀, a₂):
 θ(seed) = a₂; θ(raise t) = b₃(a₀,a₀,θ(t)); θ(move a b K w) = b₂(θ(a),θ(b),β);
 β = a₀ for no block, else b₁(θ(K₁),λ₁,β′), λ₁ for the links of the first block, β′ for the other blocks;
 λ = a₀ for no link, else b₀(λ′,λ″,a₀): the links below the first one, and the links after it.

**Lemma G.** *Let k ≤ l and θ(p) ⊴ θ(q). Then there is a map from N[content_k(p)] to N[content_l(q)] with (1) to (4) that sends the first row to the first row and AN[B[AB,NB]] identically to AN[B[AB,NB]].*
*Proof.* Induction on the sum of the sizes of the two trees; at the same time: if the tree β of a list of blocks at the level k embeds in the tree β̂ of a list of blocks at the level l, then these blocks map into those; and if it embeds in θ(q), then they map into rows of pieces_l(q); and the same for λ and links.
 q = seed: p = seed. q = raise t: θ(p) ⊴ θ(t), and content_l(q) = content_{l+1}(t); or p = raise t₀ with θ(t₀) ⊴ θ(t), at the levels k+1 ≤ l+1.
 q = move a′ b′ …, θ(p) below a component. θ(p) ⊴ θ(a′): content_l(a′) is a beginning of content_l(q), as a list of trees. θ(p) ⊴ θ(b′): the pieces of p go to the pieces in the section of NB of the last piece of q. θ(p) ⊴ β̂: θ(p) has a label 2 or 3 at the root or is a₂, so it embeds in some θ(K′_j); the pieces go into the section of r′_j. In these cases the pieces are children of row 0, with the label AN and not direct, so (4) asks nothing; (3) holds because all of them stay below the first row.
 q = move a′ b′ …, p = move a b …, component by component. pieces_k(a) goes into pieces_l(a′) by the hypothesis; the last piece A of p to the last piece A′ of q; pads_k to the beginning pads_k of pads_l; NC to NC and NB to NB, with the maps for (a,a′) and (b,b′); the blocks by the claim on β.
 *β ⊴ β̂*, β = b₁(θ(K₁),λ₁,β′). If β ⊴ θ(K′_j): all blocks go into the section of r′_j. β does not embed in a tree of links, as this has no b₁. If the roots match: the first block to that block, pads to pads, r to r′ with the map for the kids, the links by the claim on λ, the other blocks to later blocks. In the blocks the rows NC, NB are not there; if they were kept, the case β ⊴ θ(K′_j) would fail (section 6, pair 4). *β ⊴ θ(q):* below a raise, a component, as above.
 *λ ⊴ λ̂:* in the first component, the links go below the first link; in the second, to later ones; matching roots: both. ∎

**Theorem 2.** *Over RCA₀, KT(Σ) implies: in each sequence U₀, U₁, … of canonical codes there are i < j with U_i ⊑ U_j.* Apply KT(Σ) to the trees θ(can(src U_n)), and Lemma G with k = l = 0, with Lemma S. ∎

With Theorem 1 this gives again that no sequence of canonical codes descends (as in section 11 of the finite paper). The inductions are over numbers, and speak about finite objects with bounded quantifiers; a formal check over RCA₀ has not been made.

## 6. Computations, and what cannot be left out

`scratch/skel.py`, `incl2.cpp`, `incl3.cpp`, `struct.py`, `facts.py`, `pairs.py`.
* Lemma S: 6369 canonical tapes with at most 330 rows, no difference (`struct.py`). (V1)–(V3) and the order of the words: the same tapes, 27,993 moves, no exception (`facts.py`).
* Theorem 1: all ordered pairs of these tapes; 400,271 pairs with U ⊑ V, U ≠ V; none against the order. Lemma G: 358,601 pairs with θ(p) ⊴ θ(q); a map of the rows in each case. So ⊑ holds for more pairs than the embedding of the trees θ.
* **Pair 1, clause (4) left out.** U = raise (move s s [] []), V = move s s [move s s [] []] [0]: 27 and 58 rows. A map with (1)–(3) exists, but U > V: the value of U is ⟨1;0,0;[]⟩, that of V begins with the level 0. The rows C of U, which show the level, go to rows of different depth.
* **Pair 2, kid blocks not put into the section of their piece.** U = move s e [s] [0], V = move s s [move s e [] [], e] [0,2,1], e = move s s [] []: 74 and 112 rows. A map exists, but U > V. In the raw sections a block is a sibling of its piece, not a part of it.
* **Pair 3, tapes that are not canonical.** U = raise (move s s [s] [0,1,0,2]), V = raise (move s s [s] [0,1,0,1]), 83 rows each. U ⊑ V, but U > V. Both are recognized, neither is canonical. The last link of U names the link before it, that of V the first event; between them stands a second kid, which closes the sections. So the forest of section 1 does not show what the link names. **So Theorem 1 is false for this relation on all recognized tapes.** This speaks about this relation only; it is not shown that no relation of this kind exists for them.
* Pair 4, the repeated rows of kid blocks kept: U = move s e [s,s] [0,1], V = move s e [move s s [s,s] [0,1]] [0]. Then θ(p) ⊴ θ(q), but no map: the blocks of U would have to go to blocks with another second piece. Theorem 1 had no exception in this variant; Lemma G fails.
* The kinds of A and N in the labels were not needed in the test: with the shape alone (and direct rows as before) there was no exception among 1311 tapes. The proof uses them.

## 7. The part on trees, for all recognized tapes [Lean]

`LogicUnity/CrossRepo/RoadWeakBaseRco{Form,Tree,Cov}`, namespace `WeakBase.Rco`, in every model of RCA₀.
`ts p` is sh p with the raises in front of a seed left out. **`tree_rows`**: legal sources with the same rows R_k have the same `ts`. The proof follows Theorem U: induction on p; `move_eq` gives the level, the pieces and the correspondence of the letters; `sA_eq` is the analogue of U.7 for the tree of a script, where the exponents must agree as scripts up to their letters and not only in value. `Tre k U t`: t is the tree of the rows U, a function (`tre_fun`) with clauses on rows (`tre_fac`, `tre_rai`, `tre_mov`). `TCov U V`: the trees of the rows embed. On recognized tapes `Cov U V` ⇔ `TCov U V` (`cov_tre`).

## 8. After a second look, and the proof in Lean on ℕ

Lemma S (c) and Lemma M were read again before the formalization. No error was found. Four remarks:
* **Kid rows.** In Lean a row i is a kid row iff it has shape A, names a row N, is followed by a row N, and its place is the first entry of some later row. This is another wording than in section 1; on the 6369 tapes both give the same kept rows, depths and labels. The final section is given by the depth: a kid row lies one deeper than its raw parent says.
* **Lemma L is not needed.** Take the block e₁ of A. If it goes to e′₁ itself, compare the terms and go on with the other blocks. If it goes deeper into e′₁, then K₁ < K′₁ and the sums are decided at the first term. If it goes to a later block, then Σ ≤ (Σ′ without its first term) ≤ Σ′. Only the last step uses that Σ′ is sorted.
* **Lemma E needs no order of the exponents.** For any forest let nt be the ordinal sum of ω^{nt(below t)} over its trees, in their order. Then nt is monotone for (1) and (3): induction, with ε ≤ ω^ε and the monotony of the sum.
* **What is used of "canonical".** Lemma S and Theorem 2 use only that the source is a printed expression with stages that do not decrease. Theorem 1 uses in addition that the sums are sorted and that no move is equivalent to the first atom of its sum.

Modules `LogicUnity/CrossRepo/RoadMixedRows{Def,Forest,Value,Kruskal,Map,Run,Label,Copy,Main,Prog}`: `read_code` (Lemma S), `not_before` (Theorem 1), `rcov_wqo` (Theorem 2, from `Four.wqo`), `rcovB_iff` (a program decides ⊑ on canonical codes).
