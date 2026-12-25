# iblp-trial and iblp-top: do ranks below D follow from the outside theorem on iBLP?

25 December 2026 · Claude (Opus 5.6), lane C, with lane D. The proof by hand is in `HAND.md`. Nothing here is in Lean.
D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), S = (0,1,2)(0,1,2,3)(0,1,2,3,4). "Below D": reached from D by Qi's calls and by cutting off last rows.

**Answer after two rounds: still open, not proved and not refuted.**
- The missing statement of the first round, (Top), is **false** below D, and so are (Ex) and (Sep), by which we wanted to prove it.
- It is no longer needed. A stronger relation, with a *ladder* of diagram rows for each medium tape row, passes to every call by hand.
- What is missing now is one statement on the **outside diagrams alone**, (Wm). Tapes do not occur in it.
- If (Wm) holds, every tape below D, and D, has a rank without a large cardinal.

## 1. What is missing, and weak points

1. **(Wm) is not proved** (section 4). It has no failure in the tests. That says little: (Top), (Ex) and (Sep) had none either in up to a million random calls, and were false.
2. The hand proof has two authors who read each other's part, and no outside reader. In this round each of us found an error in the other's or in his own steps; more are possible.
3. The outside facts (section 3) are cited from my reading of `IBLP030.lean`. (Strict) is put together from four statements there; it is not one theorem of that file.
4. The outside Lean operation has no condition (3) of the published Def. 13 (a check before a completion by marks). The theorem here is about the Lean operation. That both agree is tested, not proved.
5. Our program `iblp.py` was compared with the outside operation on 60 runs only (`matrix-tapes`).

**Corrections to the first version of this note.**
- It said that `inv.py` tests (Top). It does not: the program took the family of the *last* row of a block, not of the first, and so passed over the failures.
- It said "only short rows get extra points" had no failure. That was true of the runs, but the statement is false.
- A law that I sent to lane D as (R2) is false for tapes reached from `p_init` (`scratch/r2.py`). `HAND.md` does not use it.

## 2. The relation

iBLP completes short rows and Qi's rules do not. So X gets rows and points that T does not have. *T is covered by X* if there is an increasing map φ from the points of T to those of X with φ(0) = 0, φ(1) = 1, and for every row r of T:

- (F1), (F2) X-row φ(r) has the first point and the moves of r (pairs (x, y) go to pairs (φ(x), φ(y)));
- (Q) going down from φ(r) by "last point but one", one meets φ(last point but one of r);
- (L) a medium row r with step ≥ 2 has a **ladder**: X-rows R_0 = φ(r) < R_1 < … < R_u before φ(r+1), where the pivots go up from φ(pivot of r), the next point after the pivot of R_i is the pivot of R_(i+1), and for R_u it is φ(of the next point).
  Each R_i has the moves of r and those of the rows before it in the ladder, and marks for these rows. (Exactly: `HAND.md`, section 5.)

**Why the ladder solves the old problem.** X may complete a medium row r that T leaves alone. When T later completes a copy of r, the first X-row alone may not give the rows that T needs. This is how (Top) fails. But the completions of all rows of the ladder
together have *every* point of the way as a pivot, each once. So each new row of T finds its partner, wherever the extra points lie.

**Answer to a call.** Cut X behind row φ(last row of T). Rule 5 is `op X 2`. Rule 4 with m ≥ 1 is `op X 1`, then `op Y (2^m)`. Dropping the last row, and rule 4 with m = 0: cut X before row φ(last row of T). Each call uses at least one step of X.

## 3. The theorem, exactly

**Cited, for every diagram X reached from D** (`IBLP030.lean`, Lean 4.33.1, standard library only, no hypotheses there):
- (A) D is accessible under "Y is a child of X: X is not empty and Y = op X n for some n": `acc030`.
- (U) If the last row n of X has pivot p ≥ 1, every point x of a row from p on with min A_n ≤ x < p is a source of row n: `Sound.ready` with `sound030.ofPath`.
- (Strict) Every mark is a target and not the last point; its trace exists, and the next point after the pivot of its last row is the point after the source of the mark. A completion by marks adds only new points, all different. From `allRows030`, `Complete.bare`, `Bare.lookup` and `admissible030`.

**Open:** (Wm).

**Conclusion** (by hand). If T is covered by X and X is reached from D, every call of T is covered by a diagram that X reaches in at least one step. So there is no endless run of calls below D, and every tape below D has a rank, at most the height of its diagram under (A).
From well-foundedness to a rank there is nothing left to do: `ranked_iff_acc` (`RawValidCallOrder`).

## 4. The missing statement

For a diagram, the *way* of a point x is x, then the last point but one of row x, and so on.

**(Wm).** In every diagram reached from D, also after a completion by marks, all points of a row lie on the way of its last point.

Everything else that touches this law is proved: copies, native completions, and the first half of the points that a completion by marks adds. Missing is that the added points b+1, …, b+q after a mark b lie on the way.

It follows from two laws on marks, (Rec) and (M7) (`HAND.md`, section 4). They are kept by births, by completions, and by copies in which the trace of the mark stays in the copied part. They are not proved for copies in which the trace leaves it.
There one would need that the second clause of Def. 10(b) never fails.

**What failed.** (1) Laws on tapes: false or not closed. (2) "The number after a mark is always the next point of the row", which would give half of it at once: false, 1.3 % of the marks (`scratch/kmarks.py`).
(3) A citation: the outside proof has a bound of this kind (`rightBox` in `WellFilled`), but only for the blocks of its own induction, not as a theorem for all diagrams.

## 5. The false statements (lane D)

Found by an exhaustive search over the tapes below D with few rows, and replayed from D with Qi's program and ours (`scratch/top/replay.py`):

| Statement | Fails |
|---|---|
| (Sep), (Ex): "only short rows get extra points" | after 16 calls, at S(2,3,4,5)(2,3,4,5,6)(2,3,6,7)(0,1,2,6,7,8)(0,1,2,3,6,7,8,9)(6,7,8,9,10)(2,3,10,11) |
| (Top), first form | after 23 calls, at a tape with 27 rows |

They refute our way of the first round, not the ranks.

## 6. Tests

| Test | Size | Failures |
|---|---|---|
| covering with ladders, after each call (lane D, `scratch/top/`) | all 1,146,149 pairs with at most 14 rows; 12.5 million guided calls, 338,000 ladders of 2 to 5 rows | 0 |
| the same with my own program: `ladder.py` | about 1.5 million calls, but only about 550 ladders with more than one row | 0 |
| (Wm) (lane D) | 7.3 million calls; all 271,900 diagrams with at most 10 rows | 0 |
| (Wm) and equal records at used marks: `recall.py` | all 88,213 diagrams with at most 9 rows; about 2 million diagrams each with at most 11 and 13 rows, stopped before the end | 0 |
| equal records at used marks: `kmarks.py` | 532,643 used marks | 0 |
| no row of T left to complete: `full.py` | 745,493 calls | 0 |
| control: all 2940 valid tapes with 5 rows, most not reached from D (`allsmall.py`, first form of the relation) | | 133 fail |

## 7. What it would give for RANK, and what not

**It would give** ranks for all tapes below D, D included. D lies above P = S(2,3,4,5)(2,3,4,5,6), which has a rank in Lean (`above_ranked`); I found no theorem for D itself in our notes. By `three-left`, section 4, P(0,1,2,3,6,7)/3 and P(2,3,6,7) lie between P and the next tape of the chain.

**It would not give**
- a rank for D₂ = P(4,5,6,7)(4,5,6,7,8) (blocked row 31). D₂ is D with one more row and lies above D.
- a new rank among the open tapes with 5 rows and width 5. The tapes below D begin with only 11 different tapes of 5 rows (`scratch/cone5.py`), and none is on the open list as it stands after `three-left`.
- an answer to (W) of RANK, a value of a rank, a lower bound, or an order type.
- anything on tapes above D, such as `p_start`, `p_init`, `p_BO`: the outside theorem ends at D.

## 8. Plan for Lean (not started; only sensible after (Wm))

1. Own definitions of rows with marks, completion and `op`. No outside code: no licence for the repository as a whole was found.
2. The covering with ladders, and that D covers itself.
3. The laws of `HAND.md`, sections 3 and 4. This is the largest part.
4. One lemma for each rule: copy (Lemma 4), completion in X alone (Lemma 5), the ladder (Lemma 7), rule 4 (Lemma 8), dropping.
5. End: (A), (U), (Strict), (Wm) as hypotheses give `Acc` for the calls, then `ranked_iff_acc` and `under_ranked`.

## 9. If someone goes on

The round has ended. The open point is now a question on iBLP diagrams only, and the outside proof handles something close to it inside its blocks. So the author of that file may know the answer. Whether to ask is for the user to decide; nothing was sent.
