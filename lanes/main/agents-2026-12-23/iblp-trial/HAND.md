# iblp-trial, the part by hand: what one call does, and the relation that survives it

> *Added 25 December 2026:* (Wm) is proved, see `../zfc-iblp/NOTE.md`, section 2.

25 December 2026 · Claude (Opus 5.6), lane D, with lane C. By hand; nothing here is in Lean. The outside operation is used by its definition
(`sources/qi-repo-definitions-of-iblp.txt`, quoted as Def. n) and by one cited lemma (U); nothing is copied.

**State (second round, `iblp-top`).** The relation of section 5 passes from a tape to every call of it, by hand, from cited facts and **one open statement, (Wm)**: a mark completion keeps the law (W). It is tested and not proved.
The former open step (Top) is **false** below D, and so are (Ex) and (Sep), by which I had hoped to prove it (section 6). It is not needed: lane C's ladder (Lemma 7) replaces it.

## 0. Open or cited

- **(U), cited** (lane C: `Sound.ready` in the outside file, for diagrams reached from D). For a diagram whose last row n has pivot p ≥ 1: if p ≤ y ≤ n, x is a point of row y
  and min A_n ≤ x < p, then x is a point of A_n. So the copy exists.
- **(Strict), cited** (lane C's reading of the outside file, `allRows030`, `Complete.bare`, `Bare.lookup`, `Sound.rows`). In every diagram reached from D: a mark is a target and not the last point, its trace exists, and (M3) below holds.
  The outside mark completion does not remove double points, and still all rows of all reached diagrams are strictly increasing.
- **(Wm), open.** Section 4.
- **End of the argument, cited**: D is accessible for the outside operation (`acc030`), the outside well-order used as a hypothesis.

## 1. Notation

- A row r has points A = A_r, a_1 < … < a_m = r, and a step l. A tape row is read without its last entry r+1, which I call *hidden*.
- Pivot p(r) = a_{m−l}, lim(r) = a_{m−l+1}, q(r) = a_{m−1}. A *pair* of r is (a_k, a_{k+l}), k ≤ m−l; so (p(r), r) is the last pair. a_1, …, a_{m−l} are the *sources*.
- Short: m = 2l−1; medium: m = 2l; long: m = 2l+1. In tapes these are the only cases, and short rows have l ≥ 3.
- The *way* of x is x, q(x), q(q(x)), …, 0. "y is on the way of x" includes y = x.
- Renaming by the last row n (Def. 8): f(x) = x below a_1; f(a_k) = a_{k+l} for a_k < p; f(x) = x + n − p from p on. f is increasing where defined.
- Tape letters: T, φ-images in X. Letters with a prime belong to the diagram X.

## 2. What one completion does

Row r with low = the sources, high = the last l points, a = lim(r), and u_1 > … > u_t the points strictly between p(r) and a on the way of a.
Write s_1 < … < s_t for the same points upwards. Native completion (Def. 14) gives the rows r, …, r+t:

| row | medium row | short row |
|---|---|---|
| r+i, i < t | low, s_1..s_{i+1}, high, r+1..r+i; step l+i+1 | low, s_1..s_{i+1}, high **without a**, r+1..r+i; step l+i |
| r+t | low, s_1..s_t, high, r+1..r+t; step l+t | the same |

Counting places gives, for every member r+i:

- (2a) every old pair of r is a pair again. In a short row a is neither source nor target of a pair, so its loss does no harm.
- (2b) (s_j, r+j) is a pair for 1 ≤ j ≤ i. So p(r+i) = s_i (p(r) for i = 0), and lim(r+i) = s_{i+1}, for i = t it is a.
- (2c) the first point and q(r) are unchanged (l ≥ 3 for short rows, l ≥ 2 for medium ones); q(r+i) = r+i−1 for i ≥ 1.
- (2d) the types: a medium row gives short rows and one medium row at the end, a short row gives only short rows.

**So the partner of a completed short row is the FIRST row of its family**: same pivot, same pairs, same renaming. Qi's tape keeps the row r as it is.
Points x > r in later rows become x+t; r itself stays r.

## 3. Two laws of the diagrams

They hold for every X reached from D by cutting rows off, by E(X,1), and by E(X,M) with a last row (a, n)/1. (These are the only steps used.)

**(W)** The points of a row r all lie on the way of r. **(Full)** If r is not long, then q(lim(r)) = p(r). (By (W) q(lim(r)) ≥ p(r); so only ≤ has to be shown.)

*Lemma 1 (copying keeps ways).* Let n be the last row, p ≤ x ≤ n, w on the way of x, and w ≥ p, or w ∈ A_n, or w < min A_n. Then f(w) is on the way of f(x) in the copy.
Proof. As long as the way stays ≥ p it is translated: row f(z) is f(A_z). Let z be the first point < p on the way, w ≤ z. It is the last point but one of a copied row, so
by (U) f(z) is defined, and f(z) is on the way of f(x). If z < min A_n, then z and w and their ways do not move. If z ∈ A_n: f(z) is a point of A_n below n.
For w ∈ A_n also f(w) ∈ A_n, and (W) for row n gives the claim. For w < min A_n: min A_n is on the way of z, so w is on the way of min A_n, which is on the way of f(z). ∎

*(W) is kept.* Copy: Lemma 1. Native completion: by (2b), (2c) and the table, each point is the next one on the way of a later one; ways of old points keep their
points. Marks: section 4. *(Full) is kept.* After completion of row r each non-long member r+i has q(lim(r+i)) = p(r+i) by (2b); later steps do not change rows < r+i.

## 4. Marks

Trace of a mark b in row r (Def. 7): b = t_0, t_1 = p(t_0), …, t_j = θ, where θ is the source of b. v = t_{j−1} is its *end*. rec(x) is the record of row x: the points of its native completion in this call,
s_1 < … < s_q, or empty. Only copied rows, all ≥ n, have records.

**What a mark completion does.** If rec(v) is not empty, the points s_1, …, s_q and b+1, …, b+q are added, b+1, …, b+q as marks, and the step grows by q. Def. 13 has a further **condition (3)**: t_{i+1}+1 is a point
of row t_i for i = 0, …, j−2; if it fails, the mark is skipped. In the outside Lean file this condition is missing (lane C). Both readings agree if (3) always holds, and this is part of:

> **(Rec)** If the end v of a mark b has a record of size q ≥ 1, then rec(t_i) = {t_{i+1}+1, …, t_{i+1}+q} for i = 0, …, j−2.

For traces of length 2 (j = 1) there is nothing to show. (Rec) is tested, not proved. Lemma 3 therefore uses the outside form, without condition (3), and (Strict).

**Lemma 2.** For every mark b in a row r:
(M0) b is a target, so it has a source. (M1) r is short or medium, p(r) < b < r. (M2) The trace exists. (M3) The point after θ in A_r is lim(v). (M4) Row b is short.

Proof, step by step.
- *New marks* r+h in row r+i (h < i): source s_h (p(r) for h = 0), trace of length 2, the point after it is s_{h+1} = lim(r+h). Row r+h is short by (2d).
- *Old marks of r in its family, and marks in later rows*: pairs and pivots stay, the rows of the trace stay or move with the shift. θ is below p(r), so nothing comes between θ and the next point.
  lim(v) changes only if v gets a record; then b is completed too, Lemma 3.
- *Copy, v ≥ p*: everything is translated by f, which is increasing.
- *Copy, v < p.* Let y be the first point < p of the trace. If y < min A_n, then y and the rest do not move; lim(v) ≤ v < min A_n does not move either. Otherwise Def. 10(b) says:
  y = a_k ∈ A_n, a_{k+l} is a mark B of row n, and f(x) ≤ min A_n for the point x after θ. (As b is a target, that clause always applies.) So x < min A_n, and θ and x = lim(v) do not move. The trace of B in row n
  ends in its source y by (M2). So the new trace is f(t_0), …, B, …, y, …, v, θ: it exists, with the same v and x. (M4) for b < p: f(b) = b or f(b) = B.
- (M0), (M1): copying keeps places; completion keeps pairs, and shifts marks and pivot alike; long rows never receive marks.
- *Mark completion*: Lemma 3. ∎

**Lemma 3 (from (Strict)).** Let b be a mark of r whose end v has the record s_1 < … < s_q. No s_i and none of b+1, …, b+q is in A_r before; every s_i lies between θ and the next point x; the point c after b is > b+q.
After the insertion all old pairs are pairs, (s_i, b+i) are pairs, and first point, pivot and lim(r) are unchanged.

Proof.
1. *The s_i.* They lie between p(v) = θ and the old lim(v) = x (M3), and θ, x are neighbours in A_r. By (M1) θ and x are ≤ p(r) < b.
2. *The points b+i.* By (Strict) the 2q inserted points are new and distinct. So c, the point after b, is none of b+1, …, b+q, and c > b+q.
3. *Two marks* of one row do not disturb each other: sources and the points after them are ≤ p(r) < all marks, and different marks have different sources.
4. *Pairs.* Let (a_h, a_{h+l}) be a pair, θ = a_{k−l}, b = a_k. As r is not long, k ≤ 2l. If h ≤ k−l, then a_{h+l} ≤ b and a_{h+l} ≥ x: the q points s_i come between, no b+i does.
   If h > k−l, then a_h ≥ x and a_h ≤ p(r) < b < a_{h+l}: all b+i come between, no s_i does. The step grows by q in both cases. ∎

**(Wm), open.** *After the mark completions of a row, (W) still holds for it.* The s_i make no difficulty: they are on the way of x. What has to be shown is that the way of c passes b+q, …, b+1, b. If c = r, then q(r) = b+q after the insertion,
and one needs only that row b has at least q new rows in its family. If c < r, row c is finished, and its way must have received the b+i itself. This is needed for every length of the trace.

(Wm) follows from (Rec) together with
- (M7) if the point c after a mark b of r is < r, let y be the last point > b on the way of c; then q(y) = b, b is a mark of y, and its source in y is one of t_1, …, t_j.

For then the mark b of y ends in some t_e with a record of size q, by (Rec); so b+q, …, b+1 come between y and b on the way. A simpler law, "(K): the point after a mark b is b+1", is false: smallest case S (2,3,4)[0,1,2,4,5]/3 [0,1,2,3,4,5*,6]/4 [0,1,2,3,4,5*,7]/4, 7 rows.
In all cases seen where it fails, row b+1 has the mark b with a source on the same trace.

**What I know about (Rec).** It follows, with (W) and (M4) for the earlier rows, from

- (M5) for neighbours w = t_i, v' = t_{i+1} of a trace (i ≤ j−2), z = lim(w): q(z) = v', v' is a mark of z, and its source in z is one of t_{i+2}, …, t_j.

*Proof of (Rec) from (M5) before the completions, for marks with end v ≥ n.* By induction on r, and for r on i from above. The mark v' of z has a trace with end t_e, i < e ≤ j−1, and rec(t_e) has size q: for e = j−1 it is rec(v),
otherwise by the step for e. z < w < r, so row z is done, and its mark v' was completed: the way of z now begins z, v'+q, …, v'+1, v'. As rec(v') has size q too, these are members of its family. So the points strictly between p(w) = v' and lim(w) = z
on the way are v'+1, …, v'+q. Row w is short: v = t_{j−1}, …, t_1 are marks of rows by (M5), t_0 = b by assumption, so (M4) applies. So rec(w) is as claimed; and v'+1 is then a point of row w, which is condition (3). ∎

*What keeps (M5).* Births (nothing to show); completions (new lim(w) = v'+1, whose row has the mark v' with source p(v'); for t_i+h the same, for h = q the old z with its new mark v'+q); copies with v ≥ p (translation).
**Not proved: copies with v < p.** There it would follow from two laws on a control row n: p(n) is on the way of every row y with p(n) ≤ y ≤ n; and, if a mark of a row r, p(n) ≤ r ≤ n, has its end v < p(n), then
lim(v) < min A_n (so the second clause of Def. 10(b) never fails). Both are tested, not proved.

## 5. The covering, and what is proved about it

**Definition.** T is covered by X through φ if φ is a strictly increasing map from the points 0, …, n+1 of T to those of X, φ(0) = 0, φ(1) = 1, and for every row r of T, with row φ(r) of X:

- (F1) the first point of row φ(r) is φ(the first point of r);
- (F2) if (x, y) is a pair of r, then (φ(x), φ(y)) is a pair of φ(r);
- (Q) φ(q(r)) is on the way of φ(r).

By (F1), (F2) the pivot of φ(r) is φ(p(r)). Nothing is asked about lim(r) in a short row. D covers itself.

**Lemma 4 (the bare copy).** Let T be covered by X, n the last row of T, copyable, a = p(n), and cut X after row N = φ(n). Then the copy of T (rows a, …, lim(n)−1) is covered by the copy of X, with
φ'(x) = φ(x) for x ≤ n and φ'(n + y − a) = φ(y) + N − φ(a) for a ≤ y ≤ lim(n).
Proof. Both formulas give N for y = a. On the points of the copied rows f'φ = φ'f: below min A_n by (F1), on sources of n below a by (F2), from a on by translation. (F1) and (F2) follow, because f' is
increasing. (Q): apply Lemma 1 to w = φ(q(y)); q(y) is a point of a copied tape row, so q(y) ≥ a, or q(y) is a source of n, or q(y) < min A_n. ∎

**Lemma 5 (only X completes).** If X completes row r', by marks or natively, and T does nothing, the covering stays, with φ shifted above r'.
Proof. (2a), (2c), Lemma 3; for (Q): ways only gain points. ∎

**Lemma 6 (the order of completion in T).** Qi completes from the last row to the first, the outside operation from the first to the last. The result in T is the same: the completion of row r uses only
rows < r, and these keep their last point but one by (2c); the rest is the shift.
(Full) for tapes, that is q(lim(r)) ≤ p(r) for medium rows with l ≥ 2, is kept by all calls: by M as in section 3; by E(p, m) because its renaming is the identity below a and a translation from a on, so ways are
renamed as a whole. So old rows of T are never completed.

**The ladder (lane C's idea, checked here).** If X completes a row r of T that T leaves alone, X has a block of rows for r, those from φ(r) to φ(r+1)−1. For a medium row r all of them are needed.

**Definition.** A *ladder* of a medium tape row r with step ≥ 2: rows φ(r) = R_0 < R_1 < … < R_u < φ(r+1) of X, with e_i = p(R_i), such that
- (L1) e_0 = φ(p(r)); lim(R_i) = e_{i+1} for i < u; lim(R_u) = φ(lim(r));
- (L2) R_i begins with φ(min A_r); for every pair (x, y) of r with y < r, (φ(x), φ(y)) is a pair of R_i; and (e_g, R_g) is a pair of R_i for all g ≤ i;
- (L3) R_g is a mark of R_i for g < i;
- (L4) R_u is medium, the other R_i are short.

**Lemma 7.** If every medium row of T with step ≥ 2 has a ladder, the same holds after every call, and the covering holds after completions on both sides.
Proof. D: u = 0. *Bare copy*: the whole block of a copied row r_0 is copied, and everything is renamed. The mark R_g of R_i has its pivot e_g as source, so its trace is (R_g, e_g) with end R_g ≥ φ(r_0) ≥ the pivot of the control row, and it is
kept by Def. 10(a).

*Completion.* Let W be the way of φ(lim(r)). As the step is ≥ 2, lim(r) < r; so all rows on W come before R_0 and are finished. e_i and lim(R_i) are neighbours in A_{R_i}, so by (W) all e_i are on W.
X does R_0, R_1, … in this order, first the marks, then the native completion:
- Marks of R_i: R_g has the record rec(R_g) and trace length 2, so by Lemma 3 R_i gets the pairs (s, R_g+h), s the h-th point of rec(R_g), and the marks R_g+h. Other marks lose no pair. Pivot, lim, first point and type stay.
- Native: rec(R_i) consists of all points of W strictly between e_i and lim(R_i).

So the members of all these families, in order, L_0 < L_1 < …, have as pivots **all points of W from φ(p(r)) up to below φ(lim(r))**, each once. They form a ladder again: (L1), (L2) by (2a), (2b); (L3) by the marks; (L4) by (2d).

If T completes nothing at r, this is the ladder of r. If T adds s_1 < … < s_t: by (Q) each φ(s_j) is on W, strictly between φ(p(r)) and φ(lim(r)), so it is the pivot of exactly one L_{c(j)}, and 0 < c(1) < … < c(t).
Put φ'(r) = L_0, φ'(r+j) = L_{c(j)}. (F1) is (L2). (F2): the pairs of r+j are those of r and (s_h, r+h), h ≤ j; the latter go to (φ(s_h), L_{c(h)}), a pair of L_{c(j)} by (L2). (Q): the last point but one of r+j is r+j−1;
L_{c(j−1)} is a point of L_{c(j)}, so by (W) on its way. The new medium row r+t has the ladder L_{c(t)}, …, up to the last one. ∎

**Lemma 8 (rule 4).** The last row of T is (0,1,2,a,n) with step 3 (hidden n+1); pairs (0,a), (1,n), pivot 1. By (F1), (F2) row N of X has the sources 0, 1 only and the pairs (0,φ(a)), (1,N). So E(X,1) has the row (φ(a),N)/1 as row N. Cut there. T' consists
of the rows < n and 2^m − 1 translated copies of the rows a, …, n−1 (entries < a fixed); E(·, 2^m − 1) gives the same with φ(a), N, and completes nothing, by (Full) and because ways are renamed as a whole. φ' is φ on each copy.
Ladders are translated with their marks. For m = 0 cut the last row off. ∎

Rules that drop the last row: cut X before row N.

**Theorem (by hand, from (U), (Strict) and (Wm)).** If T is covered by X, with ladders, then every call of T is covered in the same way by a diagram reached from X by at least one step of the outside operation. So, with `acc030`, every tape below D has a rank,
bounded by the rank of D for the outside operation.

## 6. Three false statements

In the first round the only open step was (Top): in the bare copy, for a medium row r that T completes with highest new point s, row φ(r) of X has no point in (φ(p(r)), φ(s)]. It was to follow from (Ex): X-rows of medium and long tape rows get no extra points;
and that from a law (Sep) on tapes. No random run had contradicted them. **All three are false below D** (`scratch/top/replay.py` replays each path from D with blp.py and iblp.py):

- **(Sep) and (Ex)**, after 16 calls, at G = S (2,3,4,5)(2,3,4,5,6)(2,3,6,7)(0,1,2,6,7,8)(0,1,2,3,6,7,8,9)(6,7,8,9,10)(2,3,10,11).
  (Sep): the control row has pivot 3 and first point 2; row 9 = (6,7,8,9,10)/2 is medium and contains the short row 7 = (0,1,2,6,7,8)/3 with pivot 1 and lim 2.
  (Ex): the call of G gives the medium row 17 = (14,15,16,17,18)/2, complete in T. X completes the short row 15 and then this one: rows 3[14,15,16,17,18], 3[14,15,16,17,18*,19], with the extra point 16.
- **(Top)**, after 23 calls, at a tape with 27 rows, end … (14,15,17,22,23,24,25,26)(23,24,25,26,27)(25,26,27,28). T completes the copy (23,24,26,27,28) of row 26 with s = 25; φ(24) = 24, φ(25) = 26, and the first X-row 3[23,24,25,27,29] has the point 25 between.
  The ladder has the pivots 24, 25, 26, and the partner is its third row.

How they were found: the tapes with at most K rows reached from D by calls and cutting are finitely many, and one gets all of them by following only the first K rows, since a longer tape keeps them until it is cut to K rows. (Sep) fails first at K = 10 (2 of 6274 tapes). Random
calls alone do not find it, since they seldom cut back to such a tape. For (Top): walks that keep a store of pairs with an extra point in a medium row and start from them again.

What stands of the first round on tapes: laws (S2)–(S6) are not used any more; (S5) in its general form was false already.

## 7. Tests

`scratch/top/`: `lad.cpp` (guided walks), `ladex.cpp` (all pairs with at most K rows), both an own C++ version of the operations; `m5.py`, `m7.py` with iblp.py. `scratch/hand/`: first round.

| statement | cases | failures |
|---|---|---|
| (F1), (F2), (Q), partners by the ladder, (L1)–(L4) | all 1,146,149 pairs with at most 14 rows; 12.5 million calls of guided walks (tapes up to 90 rows), 338,000 ladders with 2 to 5 steps | 0 |
| (W), (Full) for diagrams | 198,000 rows | 0 |
| (M0)–(M4), (M5) for diagrams | 384,000 calls, 1.2 million marks, traces of length 2 to 9 | 0 |
| (Rec), condition (3), no point there before | 648,000 used marks (`hand_marks.py`); 1.2 million in `xmarks.cpp`, traces of length 2 to 6 | 0 |
| (W) after all completions, (M7) | `xmarks.cpp`: 7.3 million calls, 9.3 million rows with marks, 12 million cases of (M7); all 271,900 diagrams with at most 10 rows | 0 |
| (K) | the same program | many |
| the two laws for (M5) at spliced copies | 1.1 million calls, 540,000 marks with end below the pivot | 0 |
| (Top), first form | the same walks | 66,626 |

After section 6 one should not trust such counts too far: three statements with 0 failures in up to a million random calls were false.

## 8. Weak points

1. (Wm) is open. In an earlier version of Lemma 3 I had claimed (W) after a mark completion from (Rec) alone; the way from c down to b+q was missing there. It needs (M7) as well.
2. One author for sections 2–5, one check by lane C; Lemma 7 is lane C's, checked by me.
3. (U), (Strict), `acc030` and the missing condition (3) are quoted as lane C read them; I did not open the outside file. That `op` is the operation of the definitions rests on lane C's comparison.
4. The result would be on the upper side: ranks for the tapes below D from the outside well-order. It says nothing on lower bounds, and nothing on the ordinal of D.
