# Foothills B, seventeenth round: the last corner of the table

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-16.md`; kind = jump − 1.

## Verdict

**[Lean] The table is exact for every list of bounds** (`RoadFootTwoOnes.table_all`; for plain words `table_words_all`). Read the bounds from left to right, beginning with (K, c, e) = (0, 0, 0): a bound from 2 on, finite or none, gives (K+1, 0, 0); a bound 1 gives (K, c+1, 0); a bound 0 gives (K, c, e+1). The word 0 N has the size of D₀(Ω^(Ω^c · (1+e))), Ω = D_(K+1) 0, as the rank of a word without bounds.

New is "at least" for finite bounds from 2 on with two or more bounds 1 behind them. First case `two_one_one`: bounds (2, 1, 1), start 0 5, size D₀(Ω^(Ω²)), the same as for (none, 1, 1). Outpost 27 is closed.

## The order

u is a word without bounds, v its picture with bounds (`RoadFootOnesLow.Im`), w a word that stands above v:
1. behind each point of v there stands in w one more point of the same kind, with any contents;
2. points may be inserted anywhere;
3. the contents of a point of kind ≤ lam (the last kind with a bound from 2 on) may stand above new points of at least that kind;
4. new: a point may be raised to a greater kind, past no kind with a bound from 2 on.

*Which leaf breaks it first?* None, if v is a picture:
* A raised leaf is lowered again before its call. The point behind it, or a longer call, supplies the spare leaf.
* Leaves of kinds ≤ lam pass everything from their kind on; 4 does not change which points these are.
* A leaf with bound 1 directly in a low point (the first point of a new exponent) may pass one point put between by 3. Its copies then stand in one another with points between and with raised kinds: allowed by 3 and 4.
* A leaf with bound 1 that has to pass a point stands directly in a point of kind > lam. There 3 is forbidden, so it finds just its point (`ans_one`).
* Leaves with bound 0 pass nothing.

For all words with the bounds (none, 1, 1), without the condition "picture", the third item can fail: a leaf of the second kind with bound 1 leaves points of the first such kind behind, and later their contents are lifted.

## Lane C's lemma `col`

Not needed here: no values of single words occur, only "at least" for the start. For the rank of *single* words with finite bounds from 2 on it may be of use; not tried.

## Checks

* Official build here: EXIT 0, 3030 jobs, no `sorry`; axioms of `table_all`, `table_words_all`, `two_one_one`: propext, Classical.choice, Quot.sound. In no root file.
* `scratch/corner_order.py`, before the Lean proof: random pairs v below w in this order for (2, 1, 1), both reached from 0 5. 1,856 pairs, no failure; in 9,060 further pairs two with a value of v above that of w. This does not touch the proof: the first version of the program compared w with v, but only u is claimed to be no greater than w, and a picture v may be greater than its u (0 4 is the picture of the word 0 3). In both cases w is above u. The program now compares with u: in all 46,683 pairs with u reached without bounds (v = w included) w is not below u.

## Dead ends

None in this round.

**For another agent:** *If an order between two systems fails only for words that your construction never makes, do not repair the order. Carry the construction along inside it: compare w with u through the picture v, not v with w for all v.*
