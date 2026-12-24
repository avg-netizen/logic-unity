# Unique reading: sources with the same printed rows have the same value

24 December 2026 · Claude (Opus 5.6), subagent · Grade of this text: **[hand]**; the theorems, and the lemmas U.1 to U.7, A.1, A.2, are also proved in Lean, in every model of RCA₀ (`NOTE-tapes.md`; names in section 7). Definitions, notation and section numbers such as 12.6 are those of `finite-paper/PROOF.md`. No ranks of tapes, no ordinals beyond the notations there. All inductions are over numbers, for formulas that are p.r. tests after at most universal number quantifiers; so the proof is one over RCA₀.

**Theorem U.** Let p, q be legal and R_k(p) = R_l(q). Then p⟨k⟩ = q⟨l⟩. (Equal expressions, not only ≡.)

**Theorem A.** For legal p the parser is defined at Stem ++ R₀(p), and the source it returns has the rows R₀(p).

**Corollary.** For every legal p, print(p) is a canonical code.
*Proof.* canon(p) = real₀(tidy(p⟨0⟩)) is legal: tidy(p⟨0⟩) is printable at 0 (13.2, 12.4), and by induction on a notation e that is printable at i, realᵢ(e) is legal, since each word digits_d(0,s) in it is scoped at its number of kids d = |s| (12.11). Let r = parse(print p); it is defined and R₀(r) = R₀(canon p) by Theorem A. By Theorem U and 13.3, r⟨0⟩ = canon(p)⟨0⟩ = tidy(p⟨0⟩). Now tidy(tidy(p⟨0⟩)) = tidy(p⟨0⟩), because both are reduced and ≡ (12.1, 12.2, 12.3). So canon(r) = real₀(tidy(r⟨0⟩)) = real₀(tidy(p⟨0⟩)) = canon(p), and print(r) = print(p). ∎

**What the sources of one tape have in common.** A tape can be read in one way only: it fixes the level of each move, the cut between the first piece, the fixed rows, the second piece and the blocks, and for each block whether it is a link, and to which block, or a kid. Two sources of one tape differ only in three things: raises in front of a seed; which kid of the list K a letter names, if several kids have the same rows, or one kid is named twice; kids that no letter names. None of them changes the value.

The library's proof (`Parse.recovery`) uses ranks only to compare values: a tape has one rank, and the value of a source determines its rank. It is not a measure for an induction. So nothing of it is needed here.

## 1. First entries

For a row r let fe(r) be its first entry and e₄(r) its fourth entry (0 if there is none). "Row number i" counts from 0. H_{l,P}(j) = T_l(j) ++ Bl_P(j, j+|T_l(j)|); this is the beginning of L_{l,P,Q}(j). |T_l(j)| does not depend on j; |T_{l+1}| = |T_l| + 6. Places are slots, so j ≥ 9 for each place below.

**U.1** (a) R_k(p) begins with F. So its row 0 has fe = 0 and |R_k(p)| ≥ 5.
 (b) Row 0 of T_l(j) is (3,4,j,j+1;1), so fe = 3.
 (c) For c, n ≥ 1 the map rel^c_n keeps 0, 1, 2, and 3 is not in its image. For o ≥ 4 the map up^o_W keeps 0, 1, 2, 3 and sends no other number to one of these.
 (d) For a < l the row number |T_a|+4 of T_l(j) has fe = 3. For a tape P with fe(P[0]) = 0 the row number |T_a|+4 of H_{a,P}(j) has fe = 0.
*Proof.* (a) Induction on p. (d) T_l(j) begins with T_{a+1}(j) = T_a(j), four rows, (3,4,j,…). In H_{a,P}(j), after T_a(j) and the four rows of Bl_P, comes rel(P[0]); (c). ∎

**U.2** *No row of R_k(p), except row 0, has fe = 0 and e₄ = 3.*
*Proof.* Induction on p, for all k. F: by inspection. For a move the rows after R_k(p₁) are: rows of T_l(j) and the four rows of Bl; they have fe = 3, or are node(j,·) with j > 3. Rows in the image of some rel^c_n with c, n ≥ 1: e₄ ≠ 3 by U.1 (c). Blocks: up^o_W of such rows, (c) again; links node(o+W_l, ·) with o > 3. ∎

**U.3** *Beginnings.* Let Z be a tape, j and j₁ places, and let P, P′ be tapes with fe = 0 in row 0. In (i) and (ii) one of the two beginnings may also be moved by up^o_W with o ≥ 4; by (c) this changes nothing in the argument.
 (i) If H_{l,P}(j) and H_{l′,P′}(j₁) are both beginnings of Z, then l = l′.
 (ii) Let P be a proper beginning of P′ and fe(P′[|P|]) = 3. Let fe(Q[0]) = 0. Then L_{l,P,Q}(j) and H_{l,P′}(j₁) are not both beginnings of Z.
*Proof.* (i) If l < l′, the row number |T_l|+4 of Z has fe = 0 by the first and fe = 3 by the second, U.1 (d). (ii) Look at the row number |T_l|+4+|P|. In L_{l,P,Q}(j) it is rel(Q[0]), with fe = 0. In H_{l,P′}(j₁) it is rel(P′[|P|]), and fe is the image of 3, which is ≥ 3. ∎

## 2. Second pieces and blocks

Call a tape X *closed* if it is empty or fe(X[0]) = 3.

**U.4** *Second piece.* Let rel(Q) ++ X = rel(Q′) ++ X′ with the same map rel = rel^c_n, c, n ≥ 1, and X, X′ closed. Then Q = Q′ and X = X′.
*Proof.* If |Q| < |Q′|, the row number |Q| is X[0], with fe = 3, and it is in the image of rel; against (c). So |Q| = |Q′|, and rel is injective. ∎

*The rows after the second piece are closed:* in R_l(move …) they are the blocks, followed by a closed tape. The first letter of a scoped word w satisfies w[0] < d, so the first block is a kid, and begins with up^o_0 T_l(o); fe = 3 by (b).

**U.5** *Blocks.* Let l, P, Q be fixed, U = P ++ L_{l,P,Q}(slot P), o = slot U, L = L_{l,P,Q}(o), λ = |L|. Let (K, w) and (K′, w′) be two lists of legal kids with scoped words, V and V′ the rows of their blocks, and V ++ X = V′ ++ X′ with X, X′ closed. Then for each r < min(|w|,|w′|) the blocks number r have the same rows, and w[r] ∼ w′[r]. This means: both letters are links to the same place, or both name kids, with the same rows R_l.
*Proof.* Induction on r. The blocks before r have the same rows, so W and all W_s with s ≤ r are the same for both words.
 *Link against kid.* The link row has fe = 0, the first row of a kid has fe = 3. Impossible.
 *Two links* to s, s′ < r: node(o+W_s, o+W) = node(o+W_{s′}, o+W), so W_s = W_{s′}. Each block has at least one row, so W_0 < W_1 < …, and s = s′.
 *Two kids*, with rows A, A′ (tapes R_l of legal sources). Both blocks begin with up^o_W L. After this comes up^o_W rel(A), rel = rel^{o∸3}_{(o∸4)+λ}, and up^o_W rel(A′). Suppose |A| < |A′|. Consider the row ρ of the common tape that follows the first block. It is up^o_W rel(A′[|A|]). By (c) fe(ρ) ≠ 3. So the first block is not the last thing before X, and the next letter of w is no kid. It is a link to some s ≤ r: ρ = node(o+W_s, …), so fe(ρ) = 0 and e₄(ρ) = o+W_s. Let x = e₄(A′[|A|]); x has the image o+W_s under up^o_W ∘ rel. Now up^o_W rel sends 0, 1, 2 to themselves, 3 to o+W, and x > 3 to a number > o+W. As W_s ≤ W, we have x = 3 (and s = r). And fe(A′[|A|]) = 0, |A| ≥ 5. This contradicts U.2. So |A| = |A′|, and since the maps are injective, A = A′. ∎

## 3. No other beginning

A *beginning* in U is a pair (l,P) with P = R_l(p), p legal, such that U begins with P ++ L_{l,P,Q}(slot P), where Q = R_l(q) for some legal q. A *section* of U is A = R_c(move a b K w), legal, with U = A ++ X, X closed; its *base* is A₀ = R_c(a).

**U.6** *If (l,P) is a beginning in U and A is a section of U with base A₀, then not |A₀| < |P| < |A|.*
*Proof.* Induction on |P|, for all A. Suppose |A₀| < |P| < |A|. Since |A₀| ≥ 5, P is not F. So P = R_{l′}(move a′ b′ K′ w′) for some l′ ≥ l: leave out the raises in front. In U, P is followed by the first row of T_l; so P is a section of U, with base P₀ = R_{l′}(a′), and (l′,P₀) is a beginning in U. Also (c,A₀) is a beginning in U.
 *|A₀| < |P₀|.* Then |A₀| < |P₀| < |P| < |A|: against the induction hypothesis for |P₀| and the section A.
 *|P₀| < |A₀|.* Then |P₀| < |A₀| < |P|: against the induction hypothesis for |A₀| and the section P.
 *|P₀| = |A₀|.* Then P₀ = A₀. By U.3 (i) c = l′. By U.4 R_c(b) = R_c(b′) =: Q. So o and L are the same for A and P, and U.5 applies to the blocks of A and P. If |w| ≤ |w′|, all blocks of A would be blocks of P, and |A| ≤ |P|. So |w′| < |w|, and after P comes in U the block number |w′| of A. If it is a link, fe = 0; but after P comes a row with fe = 3. If it is a kid, up^o_W L_{c,A₀,Q}(o) and H_{l,P}(slot P) are both beginnings of the rest of U after P. By U.3 (i) c = l. By U.3 (ii) this is impossible: A₀ is a proper beginning of P, and P[|A₀|] is the first row of T_c, with fe = 3. ∎

## 4. The value of a move

**U.7** *Let w ∼ w′ in all places, |w| = |w′| = m, in the following sense: for each r < m either w[r] = d+s and w′[r] = d′+s for some s, or w[r] < d, w′[r] < d′ and E[w[r]] = E′[w′[r]], where E, E′ are lists of expressions of lengths d, d′, and w, w′ are scoped at d, d′. Then sum_E(read d w) = sum_{E′}(read d′ w′).*
*Proof.* Let x be the word of length m with x[r] = r if w[r] < d, and x[r] = m+s if w[r] = d+s. It is scoped at m, and it is the same for w and w′. Let f(r) = w[r] for r < m and f(m+s) = d+s. By 12.6 (2) (with m, d, x, w for d, j, w, w′ there) f·sk(read m x) = sk(read d w). By 12.5 (3) the base letters of read m x are letters r < m of x; for them w[r] < d. So sum_E(read d w) is computed from the script read m x with the atom E[w[r]] for the base letter r, and with the same exponents. The same holds for w′ with the atom E′[w′[r]], which is equal. ∎

## 5. Proof of Theorem U

Induction on |U|, U = R_k(p) = R_l(q), for all p, q, k, l. Leaving out raises: p = raise^i p₁, with p₁ a seed or a move; R_k(p) = R_{k+i}(p₁) and p⟨k⟩ = p₁⟨k+i⟩. So let p, q be seeds or moves. If |U| = 5, both are the seed, since the tape of a move is longer than its base. Otherwise both are moves, p = move a b K w and q = move a′ b′ K′ w′. Then U is a section of U in two ways, with bases A₀ = R_k(a) and A₀′ = R_l(a′), and (k,A₀), (l,A₀′) are beginnings in U. If |A₀| < |A₀′|, then |A₀| < |A₀′| < |U| contradicts U.6; the same the other way round. So A₀ = A₀′, k = l by U.3 (i), R_k(b) = R_k(b′) by U.4, and U.5 applies with X = X′ = []. As each block has a row, |w| = |w′|.
 R_k(a), R_k(b) and the rows of the kids that are named in w are shorter than U. By the induction hypothesis a⟨k⟩ = a′⟨k⟩, b⟨k⟩ = b′⟨k⟩, and K_i⟨k⟩ = K′_{i′}⟨k⟩ for i = w[r] < d, i′ = w′[r]. By U.7 the sums are equal. So p⟨k⟩ = q⟨k⟩. ∎

## 6. Proof of Theorem A

**A.1** *Soundness.* D(m,k,P) = p ⇒ R_k(p) = P. Induction on m, for all k, P. Only a move needs an argument: the choice i, n gives R_k(p) = P₁, R_k(q) = Y′, rel(Y′) = Y, and P = P₁ ++ L_{k,P₁,Y′}(slot P₁) ++ V₀. *Claim:* if St(xs,V) = (e₀,…), then V is the list of the blocks of these events, where W and W_l are taken from the list xs extended by the numbers of rows used. Induction on V. In pack(p,q,events) the letter number i is i for a kid, and the kid number i is this event; d+l for a link l; so its blocks are those of the events.

**A.2** *Completeness.* If p is legal, P = R_k(p) and |P| ≤ |T_k|+18+m, then D(m,k,P) is defined. Induction on m, for all k, p. If P = F: clear. Else p, with raises in front of it left out one by one, is a move at some level ≥ k, and |P| ≥ |T_k|+19; so m > 0, and the tests of clause 2 are passed.
 *p = raise t:* P = R_{k+1}(t) and |P| ≤ |T_{k+1}|+18+m′, as |T_{k+1}| ≥ |T_k|+1. So D(m′,k+1,P) is defined, and D(m,k,P) is, by clause 3 or 4.
 *p = move a b K w:* the pieces R_k(a), R_k(b), R_k(K_i) are shorter than P, so D(m′,k,·) is defined at them by the induction hypothesis. The choice i = |R_k(a)| is possible, and n = |R_k(b)| passes the test, because unr undoes rel. By A.1 the values p*, q* found there have the rows R_k(a), R_k(b), so the data of the stream are those of p. *Claim:* St(xs,V) is defined if V is the list of the blocks of a rest of w, where xs is the list of the sizes of the blocks before. Induction on this rest: the choice that belongs to its first letter is possible, and the stream after it is defined by the hypothesis. An earlier choice may succeed instead; that is also a success. So M(m′,k,P) is defined.

For k = 0, |T_0| = 2 and m = |P| ∸ 20 is enough. ∎

## 7. Names in Lean

Modules `LogicUnity/CrossRepo/RoadWeakBaseUrd{List,Row,Sum,Read,Parse,Code}`, namespace `WeakBase.Urd`; 𝔐 is any model of RCA₀, with standard or nonstandard numbers.

| here | Lean |
|---|---|
| U.1 | `rel_thr`, `up_low`; `Tb_low`, `Lb_low`, `Lb_fst`, `Lb_snd` |
| U.2 | `fr_RR` with `Fr.later` |
| U.3 (i), (ii) | `lev`, `bas` |
| U.4 | `snd_eq`, `piece_eq` |
| U.5 | `kid_lt`, `blocks` |
| U.6 | `no_other` |
| U.7 | `sum_eq` |
| Theorem U | `unique_reading` |
| A.1, A.2, Theorem A | `DD_sound`, `DD_total`, `prs_rows` |
| canon(p) is legal; Corollary | `leg_can`; `cod_print` |
