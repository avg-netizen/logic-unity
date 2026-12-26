# Region Q, ninth climb: the list (1), proved

General copying system, one row of letters, changed at the end only; kinds 0 and 1 (jumps 1 and 2). A last leaf of kind 1 passes over at most one point. No tapes.

## 1. Verdict

**[Lean] The rank of a word with the limit 1 is the rank of its translation without limits**, for every word that begins with 0 and has jumps at most 2. Both halves: "at most" and "nothing left out".
Module `RoadFootLimitOne`: `rank_o` (forests), `word_rank_o` (words, `RoadFootWords.call` with the limit 1 for the jump 2 on one side, no limits on the other). Official build, in no root file; axioms propext, Classical.choice, Quot.sound.

Without limits the order of single words is [Lean] (`RoadFootRowAll.word_le_iff`), and so is the rank itself (lane D, `RoadFootTermRank.word_rank_eq`). So for the list (1) the rank of each single word is settled.

## 2. The translation for this list

Three translations of a row, in one recursion. S = what stands before the last point.

| last point | **o** (contents of a point of kind 0; also whole words) | **t** (contents of a point of kind 1) | **n** (closed) |
|---|---|---|---|
| 0(X) | o S · 0(o X) | t S · 0(o X) | n S · 0(o X) |
| 1(X) | o S · 1(t X) | t S · 1(v) | n S · 0(o(S 1(X))) |

v = o X, if X has no point of kind 1 at the top; otherwise v = n(S 1(X)). Example: 0 2 4 6 → 0 2 4 5 7 9, while 0 2 4 stays as it is.

## 3. The proof

*Values.* Without limits each row X has a value v_j X on each level j, and the calls of X rise to it (`RoadFootRowAll`). A point 0(X) shows of X only v_0 X; so where X stands in a point of kind 0, only v_0 (o X) matters.

*Claim* (`IR`), for a row X and its calls X_0, X_1, … with the limit 1, seen from the row outwards:
(o) v_0 (o X_i) rises to v_0 (o X); (t), (n) t X_i rises to t X and n X_i to n X, on all levels; whether there is a point of kind 1 at the top does not change; if there is none, o X_i rises to o X on all levels.
"Rises" = all are smaller, and each smaller normal term is passed.

*Going outwards* (`wrap0`, `wrap1`): the claim passes from X to S 0(X) and to S 1(X). For S 1(X) with v = n(S 1(X)): o(S 1(X)) = o S · 1(t X) rises by (t), so its v_0 rises, so the closed point 0(o(S 1(X))) rises.

*The four last leaves:*
1. **Falls away** (0 on the ground, `top`): clear.
2. **Copies** (0 in a point P, `zero0`, `zero1`): for o and for t with v = o X the translation commutes with the call. For n, and for t with closed v, the copies become points beside each other with rising contents; of such points only the last one counts (`mg`, `sq_e`).
3. **Passes none** (1 in a point of kind 0, `stay`): commutes, it is the call without limits.
4. **Passes one** (1 in a point P 1(·), `pass`): for o it commutes and is again the call without limits, so v_0 rises (`RoadFootRowAll.go_i`). For t the leaf is worth the closed point n P · 0(o(P 1(S 1()))), and the calls are worth n P · 0(o(P 1(…))) or, if S has only points of kind 0, o S · 0(o(P 1(…))). The two beginnings n P and o S do not matter: all their points have smaller values than the last one (`lo_n`, `lo_o`, `lo_abs`).

From two points up on, nothing new happens: such a leaf is the leaf of case 4 at the place where it stands, and the claim carries it outwards. That is why one passed point makes a number and not more.

*Ranks:* by induction on the calls, as in `RoadFootRowAll.le_rank`, both directions at once.

## 4. What is left

* The other lists "none K times, then limits 0 and 1": the same claim, tested in NOTE-8, not proved. The plan above should carry over [guess]; new are the powers of W and, for a limit 0, "the lower part anew".
* The idea "of rising neighbours only the last counts" (`mg`, `sq_e`, `lo_abs`) is stated for kinds ≤ 1.
