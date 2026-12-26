# Region Q, eighth climb: limits 0 and 1 — words with limits translated into words without limits

A general copying system, one row of letters, changed at the end only (`RoadFootWords.call`). Kind = jump − 1. A list (l1, l2, …) gives the limits of the kinds 1, 2, …: a last leaf of kind i may pass over at most l_i points; *none* = no limit. No tapes.

## 1. Verdict

1. **[computed] One rule for all lists "none K times, then limits 0 and 1 in any order" (K = 0 allowed).** It covers the open cases (1, 1), (1, 0), (0, 1). In all tests every step goes down and nothing is left out.
2. **[computed] The rule is a translation.** `rows/translate.py` turns a word w into a word tr(w) by recursion, without normal forms or comparisons. *Claim: the rank of w with the limits is the rank of tr(w) without limits.* Examples for (1, 1): 0 3 → 0 2 4 6; 0 3 6 → 0 2 4 6 4 6; 0 2 4 6 → 0 2 4 5 7 9.
3. **Lane D's size for (1, 1), the rank of 0 2 4 6 6 without limits, agrees**, from above and below. The size itself is now [Lean] by lane B: `RoadFootOnesSize.size`, `one_one`, `none_one`. *Still open, only computed:* the rank of each single word (claim in 2).
4. **[computed] (0, none, 1) has at most the size of (none, 1)**, that is 0 3 6 9 without limits (asked by lane B; section 5).

## 2. The translation

H = K + 1, W = the point H( ). A row is the contents of a point. P = what stands before a child in its row. Let c(i) = number of limits 1 among the kinds K+1, …, i.

* **out**(row), contents of a point of kind ≤ K: a child k(Z) with k ≤ K → k(out Z); with k > K → H(top(k, Z) without a first W).
* **num**(row), the row closed on level K: k(Z) with k ≤ K → k(out Z); with k > K → K(out(row up to and with this child)).
* **top**(k, Z): first base(k) = (1 + e) times H(W, …, W), with c(k − 1) letters W, e = number of limits 0 between the last limit 1 below k and k. Then for each child j(S) of Z:
  * j ≤ K: j(out S);
  * j > K: v = low(P, j, S), if j has limit 1 and j ≤ k; otherwise v = num(Z up to and with this child). If c = c(min(j, k)) > 0, write H(W, …, W, v) with c − 1 letters W. If c = 0, all children of kind ≤ K written so far go, and v comes instead.
* **low**(P, j, S), the contents of a point two levels up: children l(U) with l ≤ K → l(out U). From the first l > K with c(min(l, j)) > 0 on, everything is num(P j(S up to here)). Before that, a child l > K gives num(S up to here).

In ordinals, with Ω for W: a point k(Z) on the ground is ω^top. Kind 1 begins with Ω, a limit 1 multiplies the beginning of the later kinds by Ω, a limit 0 adds one more. A child j in it is Ω^c · ω^v, with v below Ω. This is lane D's rule for reached words (`../R/NOTE.md`, section 5, and `../R/scratch/bounds.py`), now for all words. New are: `low` with everything taken anew from the first closed leaf on, and the insight that the normal form without limits does all the rest (seen contents, raising).

**Why one passed point only makes a number.** A leaf two points up that may pass one point lands on the first of the two. So it copies a part that lies wholly inside the row of the ground, and that row, cut at the leaf, is a smaller word of the same kind. Its value is a number below Ω. In NOTE-7 the same fact appears as "closing" (b) and "raising" (c).

## 3. Tests

"Not down" = a step whose value is not smaller. "Left out" = a smaller value not reached by the steps tried. Both 0 everywhere.

| lists | words |
|---|---|
| (1,1), (1,0), (0,1), (0,0), (none,1), (none,0) | all 62,040 with ≤ 7 letters |
| (1), (0) | all 52,787 with ≤ 8 letters |
| all eight lists of three limits 0/1; (none,x,y); (none,none,x) | all 26,607 with ≤ 6 letters |
| twelve lists of four kinds | all 6,045 with ≤ 5 letters |
| deep beginnings 0 3 6 9, 0 2 5 8, 0 3 5 8, 0 3 6 8, 0 4 8 12, 0 3 7 11 | up to 28,717 each |
| random words with ≤ 12 to 14 letters | 3,000 or 5,000 per list, 12 runs |
| tr(w) without limits has the value of w | 27 lists, 471,091 words (all with ≤ 5 to 7 letters), 0 differences; 16,000 random ones, 0 |

*What the tests say about the claim.* "Not down" and "left out" together give the order of the ranks among the tested words. That the ranks are the same numbers needs also that every normal term below the value of w is the value of some word; for K = 0 that is tested in section 4 (below the size of 0 N), for K > 0 not.

Programs in `rows/`: `limtwo.py` (first version, only (1,1)), `limsmall.py` (K = 0), `limtop.py` (all K), `translate.py`; `small.sh`, `small2.sh`, `top.sh`, `translate.sh` with outputs in `results/`.

## 4. Size, both halves by program (K = 0)

* *Above:* no value reaches the claimed size (`smallonto.py`, `topsize.py`).
* *Below:* each normal term below the size with at most 9 points is the value of a word; 13 lists, up to 33,621 terms, 0 missing. The word is written down directly (`back`), with points of kind ≥ 1 at most two deep. On these words the limits are never felt.
* *Reached from 0 N* (`smallgreedy.py`): each normal term with ≤ 8 points (one kind and two kinds; ≤ 6 for four lists of three) is the value of a reached word, and greater terms have greater words. `back` itself is mostly reached; exceptions come from 0 2 4 5 7 9, whose value the reached words write as 0 2 4 6.

Sizes that came out: (1), (0,1), (0,0,1): 0 2 4 6. (1,1), (1,0,1), (0,1,1): 0 2 4 6 6. (1,0), (0,1,0): 0 2 4 6 4 6. (1,1,1): 0 2 4 6 6 6. (1,1,0): 0 2 4 6 6 4 6 6. (0,0): 0 2 4 4. All as in lane D's table.

## 5. A limit 0 below a later "none"

`rows/swallowlast.py`: the value of `limlast.py`, then the map of `swallow.py`. Images strictly increasing and below the bound, 0 failures:
(0,none,1), 8,963 ranks (≤ 6 letters) and 7,029 of random words, below 0 3 6 9; (0,0,none,1), 2,547 ranks, below 0 3 6 9; (none,0,none,1), 2,733 ranks, below 0 4 8 12.

## 6. Open

* **Outpost 27, for Lean:** rank of w with limits = rank of tr(w) without limits. Without limits the order of single words is [Lean] (`RoadFootRowAll.word_le_iff`, `rank_le_iff`), so this would settle all these lists at once. First case: the list (1), where tr has only the clauses for one kind.
* **Corrected in NOTE-11: `join` is local, and there is a tested rule.** One formula for lists with 0 or 1 below a later "none". My first guess is that `translate.py` cannot simply be continued there: points of the next kind without limit in one row join into one exponent (`limfirst.py`, `join`), which is not local in the word. For (1, none) and lists of 0 and none, separate programs exist (NOTE-7). (1, none, 1) has none.
* Limits ≥ 2 below a later "none" ((2, none): NOTE-7, unfinished).
