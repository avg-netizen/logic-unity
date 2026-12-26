# Region Q, ninth climb: limits 0 and 1, proved

General copying system, one row of letters, changed at the end only; kinds 0 and 1 (jumps 1 and 2). A last leaf of kind 1 passes over at most one point. No tapes.

## 1. Verdict

**[Lean] For every list of limits 0 and 1, on any number of kinds, the rank of a word with the limits is the rank of its translation without limits.** Every word that begins with 0, any jumps. Module `RoadFootLimitSmall`: `rank_o` (forests), `word_rank_o` (words). Section 4. The list (1) was done first, by itself:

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

## 4. All lists of limits 0 and 1

*The translation* is shorter than that of NOTE-8: a closed row is always one point 0(o ·), and nothing is taken away any more. Program: `rows/translate2.py`; it agrees with the rule of NOTE-8 on 77,407 words in 17 lists. W = 1( ), c(i) = number of limits 1 among the kinds 1, …, i.

* base(1) = nothing. base(k+1) = 1(W^c(k)) if k has limit 1; base(k) 1(W^c(k)) if k has limit 0.
* **o**: 0(X) → 0(o X); j(X) → 1(tp_j X).
* **n_b**: begins with W^b; 0(X) → 0(o X); a point j(X), j ≥ 1, behind S → everything so far becomes W^b 0(o(S j(X))).
* **tp_k**: begins with base(k); 0(X) → 0(o X); j(X) behind S, with c = c(min(j, k)):
  * *open* (c > 0, j has limit 1, j ≤ k, and no child l ≥ 1 of X has c(min(l, j)) > 0): 1(n_(c−1) X);
  * *closed*, otherwise: 0(o(S j(X))) if c = 0, and 1(W^(c−1) 0(o(S j(X)))) if c > 0.

*Four bounds* carry the proof; v_0 is the value on the ground:
1. `tb`: tp_j X < base(j+1), as contents. Whatever stands in a point of kind j stays below the beginning of the next kind.
2. `cf`: all numbers seen in tp_k S are at most v_0(o S).
3. `os`: if tp_k S < r as contents, and all numbers seen in it are below τ, the collapse of r, then v_0(o S) < τ.
4. `col`: take the iteration x ↦ O 1(V Ω^c ω^x) and the same with a greater beginning V′ in place of V. If the numbers seen in V′ are below the values reached, the second passes everything that the first passes. The first is the call without limits.

*The calls.* A leaf of kind j+1 that stops at its own point (`stay`): the new points of kind j give the iteration with V′ = tp_j S; without limits it would be V = the part of base(j+1) before its last point. Bounds 1 and 2 give "at most", 4 gives "nothing left out". A leaf that passes one point (`pass`): the same with V = V′ = tp_k S; if j ≥ 1, one more number stands between, o(S j(…)), and bound 3 keeps it below. The rest is going outwards, as in section 3 (`climbs`), for all kinds at once.

*First calls.* With few copies the row may still be open where it is closed later, and the comparison is not needed there: a call with few copies comes from one with more copies by further calls (`it_down`).

*Checks.* Official builds, both modules in no root file; axioms propext, Classical.choice, Quot.sound; no sorry. The Lean file contains 0 4 → 0 2 4 6 6 for (1, 1), in agreement with lane B's `RoadFootOnesSize.one_one`.

## 5. What is left

* **Since proved, NOTE-10.** Lists "none K times, then limits 0 and 1", K > 0: the claim of NOTE-8, tested, not proved. New there: (a) a leaf without limit passes through closed points; there the translation should commute with the call, compared at the point where the leaf lands; (b) the bounds of section 4 are needed on level K in place of 0, together with what is seen on the levels below K [plan, not tried].
* Lists with 0 or 1 below a later "none", and limits ≥ 2: separate rules (NOTE-7, tested), no translation of words.
