# D₂ = P(4,5,6,7)(4,5,6,7,8): stopped by a safeguard

## Missing

* No rank for D₂. No Lean file was written. Points 2, 3, 4 and 5 of the order are not done, and no list of aims was found at which the step fails.
* Point 1 is tested by program only, not proved. Tested is the call of the row of P; the calls of the rows it writes were not tested on their own.
* The work was stopped by a safeguard during the planning of the replay lemma (point 2), after the frame modules had been read. It was not tried again. The target stays open for others.

## What is there

`scratch/stage.py` states the call of the row (b,i,a,a+1,a+2)/2 after the pair (b,i,a,a+1)/1, for a site h, b₀, c with m aims, base b (the last aim, or c), a root block at i and a list of units after it. Put k = a+1. The statement:

* The call writes, in place of the row, the root block at k over the list of aims made longer by i and a (so m+2 aims, m+3 rows).
* After it stand the units again, with b → a, i → k, and every address from the end of the old root block on raised by k-i+2.

Test: 6000 random runs with nested lists of aims; the units are of the two kinds "pair and row of P" and "pair and rows of the earlier frame". Every call agreed with the statement, and every tape before and after a call was stable. Number of calls tested by m:

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| calls | 6000 | 2963 | 3405 | 2518 | 2158 | 1613 | 1143 | 645 | 259 | 74 | 13 |

Run it with `python3 stage.py` in `scratch/`; the other programs there are copies from `three-left/scratch/`.
