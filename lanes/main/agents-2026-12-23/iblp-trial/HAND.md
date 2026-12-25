# iblp-trial, the part by hand: what one call does, and the relation that survives it

25 December 2026 · Claude (Opus 5.6), lane D, with lane C. By hand; nothing here is in Lean. The outside operation is used by its definition
(`sources/qi-repo-definitions-of-iblp.txt`, quoted as Def. n) and by one cited lemma (U); nothing is copied.

**State.** The relation below passes from a tape to every call of it, **if one statement (Top) holds**. (Top) is open by hand; no failure in the
programs (section 8). Everything else is proved here from (U).

## 0. Open or cited

- **(U), cited** (lane C: `Sound.ready` in the outside file, for diagrams reached from D). For a diagram whose last row n has pivot p ≥ 1: if p ≤ y ≤ n, x is a point of row y
  and min A_n ≤ x < p, then x is a point of A_n. So the copy exists.
- **(Top), open.** Section 6.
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

Trace of a mark b in row r (Def. 7): b = t_0, t_1 = p(t_0), …, t_j = θ, where θ is the source of b. Marks that are no targets have no trace and do nothing.
Let v = t_{j−1}, and rec(x) the record of row x (the points s of its native completion in this call, or empty).

**Lemma 2.** For every mark b with a source θ in a row r:
(M1) r is short or medium, b > p(r), b < r. (M2) The trace exists. (M3) lim(v) ≤ x, where x is the point after θ in A_r. (M4) Row b is short.

Proof, step by step.
- *New marks* r+h in row r+i (h < i): source s_h (p(r) for h = 0), trace of length 2, x = s_{h+1} = lim(r+h). Row r+h is short by (2d).
- *Old marks of r in its family, and marks in later rows*: pairs and pivots stay, the rows of the trace stay or move with the shift, lim can only fall (2b).
- *Copy, v ≥ p*: everything is translated by f, which is increasing.
- *Copy, v < p.* Let y be the first point < p of the trace. If y < min A_n, then y and the rest do not move, lim(v) ≤ v < min A_n, and f(x) ≥ x. Otherwise Def. 10(b) says:
  y = a_k ∈ A_n, a_{k+l} is a mark B of row n, and f(x) ≤ min A_n. The last means x < min A_n, so θ and x do not move. The trace of B in row n ends in its source y
  by (M2). So the new trace is f(t_0), …, B, …, y, …, v, θ: it exists, with the same v and the same x. (M4) for b < p: f(b) = b or f(b) = B.
- (M1): copying keeps places; completion shifts marks and pivot alike; long rows never receive marks.
- *Mark completion*: Lemma 3. ∎

**Lemma 3 (what a mark completion does).** Let b be a mark of r with rec(v) = {s_1 < … < s_q} not empty, and let condition (3) of Def. 13 hold. Then rec(t_i) = {t_{i+1}+1, …, t_{i+1}+q}
for all i < j−1; no s_i and none of b+1, …, b+q is in A_r before; every s_i lies between θ and x; the point after b is > b+q. After the insertion:
all old pairs are pairs; (s_i, b+i) are pairs; first point, pivot and lim(r) are unchanged; (W), (M1)–(M4) hold. If condition (3) fails, nothing happens and nothing is lost.

Proof.
1. *The s_i.* s_q < old lim(v) ≤ x by (M3). By (M1) θ and x are ≤ p(r) < b.
2. *The record of w = t_i, if v' = t_{i+1} has a record {…} of size q.* So p(w) = v'. Condition (3) says v'+1 ∈ A_w. After the completion of v' no later row had points in (v', v'+q];
   v'+1 did not come into A_w by a mark of w (these are > p(w) = v', and what is inserted at θ' is < x' ≤ p(w)). So w was completed and v'+1 ∈ rec(w).
   Let w = f(w_0) before completion. As v' ≥ n has a record, p(w_0) ≥ p, and by (Full) for w_0 and translation the last point but one of row z = f(lim(w_0)) was v'. Since the way of z now goes
   through v'+1, the mark v' in row z was completed; by induction (z < w) with a record of the same size as rec(v'). So the way of z is z, v'+q, …, v'+1, v', and rec(w) is as claimed.
3. *The points b+i.* rec(b) has size q (b = v or by 2.), so all points > b of later rows were shifted by q. Two marks of one row do not disturb each other: their θ and x are ≤ p(r).
4. *Pairs.* Let (a_h, a_{h+l}) be a pair, θ = a_{k−l}, b = a_k. As r is not long, k ≤ 2l. If h ≤ k−l, then a_{h+l} ≤ b and a_{h+l} ≥ x: the q points s_i come between, no b+i does.
   If h > k−l, then a_h ≥ x and a_h ≤ p(r) < b < a_{h+l}: all b+i come between, no s_i does. The step grows by q in both cases.
5. *Traces.* p(t_i + h) = t_{i+1}+h for h ≤ q by 2. and (2b), and p(v+h) = s_h. So the trace of b+h exists; its lim is s_{h+1}, for h = q the old lim(v) ≤ x. For b itself the point after θ is now s_1 = lim(v).
   The rows b+h are short: b is short, so its family is.
6. *(W)*: s_q is followed by the old lim(v); lim(v) and x are both on the way of b, so lim(v) is on the way of x. And b+q, …, b is a way. ∎

Also: ways only gain points in a completion. q(r) changes only if q(r) = b is a mark; then it becomes b+q, whose way passes b.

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

**Lemma 7 (both complete).** Let r be a medium row of T with l ≥ 2 that is completed, with s_1 < … < s_t, t ≥ 1. Let row R = φ(r) of X be taken after its mark completion, λ = lim(R). **Assume (Top): φ(s_t) < λ.**
Then every φ(s_j) is in the record of R, say as number i_j, and the covering holds after both completions with φ'(r) = R, φ'(r+j) = R + i_j.
Proof. (min A_r, lim(r)) is a pair, as r is medium. So φ(lim(r)) ∈ A_R at place 1+l', and the pivot φ(p(r)) comes earlier; so R is not long, its step is ≥ l ≥ 2, and λ ≤ φ(lim(r)).
By (W) λ is on the way of φ(lim(r)). By (Q) so are all φ(s_j). They are < λ and > φ(p(r)), so they are in the record. Now compare the tables of section 2:
the pairs of r+j are the old ones and (s_h, r+h), h ≤ j; those of R + i_j are the old ones and (number i_h, R + i_h). (Q): the way of R + i_j goes down by one to R. ∎

**Lemma 8 (rule 4).** The last row of T is (0,1,2,a,n) with step 3 (hidden n+1); pairs (0,a), (1,n), pivot 1. By (F1), (F2) row N of X has the sources 0, 1 only and the pairs (0,φ(a)), (1,N). So E(X,1) has the row (φ(a),N)/1 as row N. Cut there. T' consists
of the rows < n and 2^m − 1 translated copies of the rows a, …, n−1 (entries < a fixed); E(·, 2^m − 1) gives the same with φ(a), N, and completes nothing, by (Full) and because ways are renamed as a whole. φ' is φ on each copy.
For m = 0 cut the last row off. ∎

Rules that drop the last row: cut X before row N.

**Theorem (by hand, from (U) and (Top)).** If T is covered by X, then every call of T is covered by a diagram reached from X by at least one step of the outside operation. So from (Top) at all calls below D, every tape below D has a rank, bounded by the
rank of D for the outside operation.

## 6. The open step (Top)

r is a medium row (l ≥ 2) of the bare copy of T with q(lim(r)) = s_t > p(r). **Claim:** X has no point of row φ(r) in (φ(p(r)), φ(s_t)].

*What would give it.* (Ex): for a medium or long row r of T, row φ(r) of X has the points φ(A_r) and the same step. Then lim(φ(r)) = φ(lim(r)), and (Top) is trivial. (Ex) passes to the bare copy
(Lemma 4: f'φ = φ'f). It can break only in a completion, in two ways: a mark of row φ(r) has a record; or X has more points than T on the way from lim(r) down to p(r).
In both cases there is a point b of r whose partner is a marked, so short, row that X completes and T, by Qi's rules, does not.

*What seems to be the reason*, on tapes alone, y a short row, I(y) = (p(y), lim(y)]:

- (Sep) n the control row, p(n) ≤ y1 < lim(n), y1 medium or long with step ≥ 2, y ≥ p(n) a point of row y1: min A_n is not in I(y).

Then the renaming either leaves p(y) and lim(y) fixed, or both are sources of n. So the smallest source does not come between them, and in the tapes only that made a short row open
(710,000 cases of an open short row, all with lim(y) = min A_n; none with p(y) and lim(y) both ≥ min A_n, but this kind of row is rare in the runs). **I have not proved (Sep) ⟹ (Ex)**: the same would be needed for the rows of X.

## 7. How far the proof of (Sep) went

Under a copy with control row N, (Sep) for a new row whose pivot was ≥ p(N) is translated. For a pivot < p(N) it asks for laws on old rows. The ones that came up, none of them with an exception in the programs:

- (S2) y a point of a medium or long row y1 (step ≥ 2), y1 < n: no target of n is in I(y).
- (S3) y a point of n (any kind): no target of n is in I(y). (Lane C's (N) says for targets y a little more: p(y) is no target either.)
- (S5) n1, y1 with p(n) ≤ n1 < lim(n), n1 ≤ y1 < n, y a point of y1 as in (S2), c < min A_n a target or the first point of n1: c is not in I(y).
- (S6) the same with y1 = n of any kind, y a target of n.

With them the copy step of (S2), (S3) and most of (Sep) closes. **(S5) does not close**: for a new control row it asks for the same statement with (p(n), min A_n) replaced by (g(π), g(c)), where g moves the sources of n and
π, c are pivot and first point of a copied row. For g(c) < g(π) this held in all cases; for g(c) = g(π), without the condition that such a copied row (π, n2)/1 exists, it is **false**
(smallest: S (0,1,2,3,4,5)/2 (0,1,2,4,5,6) (0,1,2,3,4,5,6,7), for (S6): n = 6, n1 = 4, y = 5, c = 2, g(π) = 4; there are also cases with y1 < n). So the condition must be carried along, and each round asks for one more. I stopped there.

## 8. Tests (`scratch/hand/`; the covering itself: lane C, `scratch/inv.py`)

| statement | cases | failures |
|---|---|---|
| (W), (Full) for diagrams reached from D | 198,000 rows | 0 |
| (M1)–(M4), Lemma 3: records of equal size, no point there before, new traces; marks with a record | 648,000 marks, traces of length 2 to 5; (M4) on 283,000 of them | 0 |
| condition (3) of Def. 13 fails for a mark with a record | the same | never |
| (Ex), medium and long rows | 566,000 rows in 483,000 calls: type, step, number of points, lim; all points on 258,000 of them (lane C: 727,523 rows) | 0 |
| (Sep) | tables of all pairs in 3.6 million calls (lane C: 859,513 calls) | 0 |
| (S2), (S3), (S5), (S6) | random tapes with at most 100 rows, a share of 1 to 3 % of 2 to 4 million calls | 0 |

Random runs from D (tapes also from p_start), so no proof. (Top) is contained in lane C's check of every call: its program stops when a point φ(s_j) is not in the record.

## 9. Weak points

1. (Top) is open. Without it Lemma 7 fails, and with it the theorem.
2. One author, no second reader; Lemma 3, step 2 (the records along a trace) is the most delicate place.
3. (U) and `acc030` are quoted as lane C read them; I did not open the outside file. That `op` is the operation of the definitions rests on lane C's comparison.
4. The result would be on the upper side: ranks for the tapes below D from the outside well-order. It says nothing on lower bounds, and nothing on the ordinal of D.
