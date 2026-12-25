# iblp-trial: do ranks below D follow from the outside theorem on iBLP?

25 December 2026 · Claude (Opus 5.6), lane C, with lane D (`HAND.md`, the proof by hand). Nothing here is in Lean.
D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), S = (0,1,2)(0,1,2,3)(0,1,2,3,4). "Below D": reached from D by Qi's calls and by cutting off last rows.

**Answer: open. The short rows can be handled; one statement, (Top), is missing.** If (Top) holds at all calls below D, every tape below D, and D, has a rank without a large cardinal. No counterexample was found, neither to (Top) nor to the relation as a whole.

## 1. What is missing, and weak points

1. **(Top) is not proved.** It is a statement on the pair (tape, diagram), section 4. The laws on tapes that seem to be behind it do not close under calls (`HAND.md`, sections 6 and 7).
2. All tests are random runs or a search with a bound. They are no proof, and rare kinds of rows are seen rarely.
3. `HAND.md` has one author and no second reader. Its most delicate place is Lemma 3, step 2.
4. The outside theorem is used as a hypothesis. That our program `iblp.py` is the outside operation was compared on 60 runs only (`matrix-tapes`); that the outside `op` is the operation of the published definitions was not proved by us.
5. A law that I sent to lane D as (R2) on 25 December is **false** for tapes reached from `p_init`: 1086 of 153,126 (`scratch/r2.py`). It had no exception below D and `p_start` (798,362 tapes). `HAND.md` does not use it.

## 2. The relation that is kept

The first idea, "the tape is a beginning of the diagram", fails: iBLP completes short rows and Qi's rules do not. A completed short row becomes a family of rows. **Its first row has the pivot and the moves of the old row**; the last one does not. So a tape row is compared with the first row of its family.

*T is covered by X* if there is an increasing map φ from the points of T to those of X with φ(0) = 0, φ(1) = 1, and for every row r of T:
- (F1) X-row φ(r) begins with φ(first point of r);
- (F2) pairs (x, y) of r (x moves to y) go to pairs (φ(x), φ(y)) of X-row φ(r);
- (Q) going down from φ(r) by "last point but one", one meets φ(last point but one of r).

X may have more rows and more points. D covers itself.

**Answer to a call.** Cut X behind row φ(last row of T). Then, with the outside `op`: rule 5 is `op X 2`. Rule 4 with m ≥ 1 is `op X 1`, then `op Y (2^m)`. Dropping the last row, and rule 4 with m = 0: cut X before row φ(last row of T). So every call uses at least one step of X.

## 3. The theorem, exactly

**Hypotheses.**
- (A) D is accessible under "Y is a child of X: X is not empty and Y = op X n for some n". Outside: `acc030`, no hypotheses there (`IBLP030.lean`, Lean 4.33.1, standard library only).
- (U) In a diagram X reached from D whose last row n has pivot p ≥ 1, every point x of a row from p on with min A_n ≤ x < p is a source of row n. Outside: `Sound.ready` with `sound030.ofPath`.
- (Top) at every call below D that completes a row.

**Conclusion** (by hand). If T is covered by X and X is reached from D, every call of T is covered by a diagram that X reaches in at least one step. So there is no endless run of calls below D, and every tape below D has a rank, at most the height of its diagram in the order of (A).

From well-foundedness to a rank there is nothing left to do: `ranked_iff_acc` (`RawValidCallOrder`) says that a valid tape has a rank exactly if it is accessible under calls.

## 4. The missing statement

r is a medium row (length without the last entry = 2 · step, step ≥ 2) of the tape after the copy, before completion; Qi's rule 5 completes it, with s the highest new point. **(Top): X-row φ(r) has no point above φ(pivot of r) and up to φ(s).**

It would follow from **(Ex)**: for a medium or long row r of T (step ≥ 2), X-row φ(r) is exactly the image of r, with the same step. In words: only short rows get extra points. (Ex) passes to a copy; it could break only in a completion.

If (Top) failed at a call, X would have no row for one of the new rows of T, and this relation would end there. That would not refute the ranks.

## 5. Tests

All with `scratch/`; start tapes D, `p_start`, `p_init` (the last two lie above D, outside the theorem).

| Test | Size | Failures |
|---|---|---|
| (F1), (F2), (Q) after each call; copy exists; chain points present (contains (Top)): `inv.py`, `hunt.py`, `marks.py`, `allsmall.py` | about 300,000 calls, runs up to 3000 calls, tapes up to 260 rows, diagrams up to 3122 rows longer than the tape | 0 |
| (Ex): `sep.py … ex` | 1,499,574 rows, 217,879 calls | 0 |
| no row of T left to complete: `full.py` | 745,493 calls | 0 |
| what a completion by marks inserts: `marks.py` | 120,408 changed rows | 0 for pivot, pairs, first and last point; the last point but one changes in 17,394 |
| control: all 2940 valid tapes with 5 rows as start, most not reached from D | | 133 fail, so the test can fail |

In the control, 74 fail because the copy does not exist in X, 59 because an old row of T is not complete. So the relation is not true for all tapes.

## 6. What it would give for RANK, and what not

**It would give** ranks for all tapes below D, D included. D lies above P = S(2,3,4,5)(2,3,4,5,6), which has a rank in Lean (`above_ranked`); I found no theorem for D itself in our notes. By `three-left`, section 4, P(0,1,2,3,6,7)/3 and P(2,3,6,7) lie between P and the next tape of the chain.

**It would not give**
- a rank for D₂ = P(4,5,6,7)(4,5,6,7,8) (blocked row 31). D₂ is D with one more row and lies above D.
- a new rank among the open tapes with 5 rows and width 5. The tapes below D begin with only 11 different tapes of 5 rows (`scratch/cone5.py`); all of them begin with S and a row (0,1,2,3,4,5), (0,1,2,4,5) or (2,3,4,5), and none is on the open list as it stands after `three-left`.
- an answer to (W), a value of a rank, a lower bound, or an order type.
- anything on tapes above D, such as `p_start`, `p_init`, `p_BO`: the outside theorem ends at D. That the relation held there in the tests is no result on ranks.

## 7. Plan for Lean (not started; only sensible after (Top))

1. Own definitions of rows with marks, completion and `op`, written from the published definitions. No outside code: no licence for the repository as a whole was found.
2. `Covers T X φ`, and `Covers D D`.
3. The laws of `HAND.md`, sections 3 and 4: (W), (Full), the marks. This is the largest part.
4. One lemma for each rule: the copy (Lemma 4), completion in X alone (Lemma 5), in both (Lemma 7), rule 4 (Lemma 8), dropping.
5. End: `Acc Child D → (U) → Ranked D`, with (A) and (U) as hypotheses, through `ranked_iff_acc` and `under_ranked`.

To remove the hypotheses one would have to prove (A) ourselves or use the outside file with its author's leave. That is a question for the user.

## 8. If someone goes on

The open point is small and can be stated without the outside theorem: prove (Ex), or find a call where it fails. `HAND.md`, section 7, says which laws were tried and where they stop. A proof that treats tape and diagram together looks better than laws on tapes alone, since (Ex) needs them for the rows of X too.
