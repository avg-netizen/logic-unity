# Foothills Q, fifth climb: loops from the literature on termination

50 loops: 46 are files of the public collection `sv-benchmarks` (folder `c/termination-crafted-lit`, which gives the paper for each), four come from papers on arXiv (1503.00193, 1703.07547, 1208.4041, 1504.05018). Loops on mathematical integers; the C files use `int`. Everything is in `loops/`: `collection.py` (translation and rank formulas), `run.py`, `ranks.py` (tables). **36 proved, 4 do not terminate, 10 not proved.**

How to read the table. *Rank* = exact length of the longest run (an ordinal if values are arbitrary). It is 0 where the loop has ended; only the other cases are listed. A formula marked † was found by me from the table of small cases and confirmed exactly by the program; without the mark: as computed or as described. *Lean*: R = rank formula proved for the original integer loop (`RoadFootLoops`), A = automaton certificate (`certs/LoopsA.lean`, `certs/LoopsB.lean`; checked, not in the library), – = program only. Lean covers 29 of the 36: 9 with R, 23 with A, three with both. *Sources* are quoted only where they say something about ranking functions; those statements are mostly about rational or real variables.

## 1. Proved

| loop | steps | rank | states | Lean | what the source says |
|---|---|---|---|---|---|
| LeikeHeizmann14-Ex9 | p,q > 0, p ≠ q: the smaller one −1 | min(p,q) † | 29 | R, A | "does not have a multiphase or lexicographic ranking function" (1503.00193, Ex. 4.15) |
| LeikeHeizmann15-Ex4.18 | a>0: b>5: b−1; or b>0: a−1, b := any > 0 | ω(a−1) + max(b−5,0); for a=1: max(b−4,1) † | 37 | A | no multiphase ranking function |
| LeikeHeizmann14-Ex7 | q>0: q += z−1, z := −z | z>0: 2⌈q/2⌉; z=0: q; z<0: 2⌊(q+z)/2⌋+1, at least 1 † | 83 | R | 2-phase function (2q+z, q); the paper had first claimed there was none (remark in the file) |
| LeikeHeizmann14-Ex8 | q>0: y>0: y:=0, q:=any; else both −1 | y>0: ω; else q † | 12 | A | 2-phase |
| LeikeHeizmann15-Ex4.21 | a−1 or b−1 | a+b † | 4 | A | 2-parallel |
| LeikeHeizmannWST14-Ex9 | x := ⌊x/2⌋ | number of binary digits of x | 2 | R, A | |
| BenAmramGenaim15-4paths | four paths on x,y,z | x+y (variables shifted by 1) † | 4 | A | no linear ranking function (1504.05018, introduction) |
| BenAmramGenaim17-Ex4 | x ≥ y, 4y ≥ x: x := 2x, y := 3y | how many of x≥y, 2x≥3y, 4x≥9y, 8x≥27y hold † | 19881 | – | multiphase of depth 3 |
| BenAmramGenaim14-Loop1 | y ≤ x, x+y ≥ 1: y := y−2x+1 | at most 2 in the table | 42 | A | linear over the integers; does not terminate over the rationals |
| PodelskiRybalchenko04-Fig2 (CHOICE) | x,y>0: (x−1,x) or (y−2,x+1) | max(2x−2, x+y−2, 2y−5), but 1 at (1,1) † | 123 | R | |
| PodelskiRybalchenko11-Fig4 | (x−1, any) or (x, y−1) | ω(x−1)+y−1; for x=1: y † | 20 | A | |
| PodelskiRybalchenkoVMCAI04-Ex2 | x ≥ 0: x := 10−2x | finite, small | 18 | A | |
| LeeJonesBenAmram01-Ex3 (Ackermann) | calls, inner value arbitrary | n>0, m>1: ω(m−1)+n−1; m=1: n+1; n=0: ω(m−2)+1, for m=2: 3 † | 21 | A | lexical order |
| LeeJonesBenAmram01-Ex4 (permuted) | (m,r−1,n) if r>0, else (r,n−1,m) | m+n+r, but n+r if r = n or r = n+1 † | 82 | R | "seem to possess no natural lexical descent" (Ex. 4 and 5) |
| LeeJonesBenAmram01-Ex5 (discarded) | (y,y−1) if x=0, else (y,x−1) | min(2y, 2x−1); for x=0: 2y−1 † | 32 | R, A | the same |
| LeeJonesBenAmram01-Ex6 (late start) | two functions | f: a+2b+1, g: a † | 24 | A | |
| BenAmram10-Ex2.3 | see file | y ≤ x: z; y > x: ω+⌊(z−1)/2⌋ † | 176 | R | |
| CookSeeZuleger13-Fig1 | (x−1,y) or (any,y−1) | ω(y−1)+x−1; for y=1: x † | 20 | A | |
| CookSeeZuleger13-Fig7a | (x−1, y, any d) or (any, y−1, d−1) | ω(y−1)+x−1; y=1: x; x=d=1: 1 † | 147 | R | |
| CookSeeZuleger13-Fig7b | x−1; or y−1, z any; or z−1, x any | ω²(y−1)+ω(z−1)+x−1; for y=z=1: x † | 96 | – | |
| CookSeeZuleger13-Fig8a | x towards 0 | \|x\| † | 14 | A | |
| CookSeeZuleger13-Fig8b | x>M: x:=0; x<M: x+1 | x<M: M−x; x>M: M+1 † | 152 | – | |
| UrbanMine14-Fig3 | x>0: (x−1,any),(x,y−1); x<0: (x+1,y),(any,y−1) | x<0<y−1: **ω²+ω(y−2)+\|x\|−1**; x>1: ω(x−1)+y−1; x=1: y; y=1, x<0: \|x\| † | 73 | R | given as an example for ranking functions with ordinals |
| UrbanGurfinkelKahsai16-Fig3 | x≠0: x<10: x+1, else −x | \|x\|; 0<x<10: 21−x; x≥10: x+1 † | 85 | A | "3pieces" |
| ChenFlurMukhopadhyay12-Ex1.01, 1.05, 2.16, 2.20, 3.01 | see file | finite; 2.16: y+1; 2.20: x−1 (y=1), x−2 (y=2); 3.01: max(1, z−x); 1.05: digits of x | 15, 17, 8, 17, 28 | A | |
| ChenFlurMukhopadhyay12-Ex1.02 | 0<x<100, x ≥ 2·old+10 | 4, 3, 2, 1 for x<4, <18, <45, ≥45 † | 1931 | – | |
| ChenFlurMukhopadhyay12-Ex2.13 | x>y: (y−x, y+1) | x≥−1: 1; else min(2(x−y), −2x−1) † | 227 | – | |
| ChenFlurMukhopadhyay12-Ex2.21 | x>0: x += y, y := −y−1 | y≥0: 2x; else max(1, 2(x+y)+1) † | 58 | – | |
| min_rf | x,y>0: (min−1, x+y) or (x+y, min−1) | min(x,y) † | 14 | A | the name of the file |
| AliasDarteFeautrierGonnord10-wise | \|x−y\|>2: the smaller one +1 | \|x−y\|−2 † | 55 | A | |
| GulavaniGulwani08-Fig1a | x<y: z>x: x+1, else z+1 | (y−x)+max(0,y−z) † | 134 | – | |
| KroeningEtAl10-Fig1 | x<255: odd: x−1, even: x+2 | finite | 42 | A | |

Found without a formula: all except Ex4, Ex6 of LeeJonesBenAmram, GulavaniGulwani, BenAmramGenaim17-Ex4, ChenFlur-Ex1.02 (tried, not found in the time given), and BenAmram10 and ChenFlur-Ex2.13 (more than the 150 states allowed in the search).

## 2. Not terminating
ChenFlurMukhopadhyay12-Ex2.03 and 2.15 (y = 0), Velroyen (x = −5), UrbanWST13-Fig1 (x ≤ 6): a run comes back to the same state. A run that grows for ever is not recognised.

## 3. Not proved, and why
**Growth argument** (by hand). If a finite automaton reads a relation E(u,v) digit by digit and every v has only finitely many u, then u < c·(v+1) with a constant c: otherwise the part of u beyond the end of v could be pumped. Now take E = "rank of state u ≤ rank of state v".

| loop | E | largest u |
|---|---|---|
| LeikeHeizmann14-Ex1 (q −= \|y\|+1) | rank(q,y) = ⌈q/(y+1)⌉ ≤ rank(q′,0) = q′ | q′(y+1) |
| AliasDarte…-aaron2, speedpldi4, cousot9 | the same with division or product by a variable | a product |
| LeikeHeizmann14-Fig1, ChenFlur-Ex2.01 (x += y, y −= 1) | rank(x,0) ~ √(2x) ≤ rank(1,t) ~ 2t | ~ 2t² |
| ChenFlur-Ex2.18 (x += y−5, y := −2y) | rank(x,1) ~ log x ≤ rank(z,0) = ⌈z/5⌉ | exponential |

So for these no automaton exists in this coding (binary, lowest digit first, all variables side by side), however large the table.
* ChenFlur-Ex2.07 (x := 2x, y += 1): the rank is about the difference of the lengths of y and x; an automaton would have to compare two lengths beyond the end of the third number (pumping, sketch).
* BenAmramGenaim14-Case2 (x := about 2x/5): the smallest x of rank k grows like (5/2)^k. An automatic set with boundedly many elements of each length has growth factors that are powers of 2; (5/2)^j is never one (sketch).
* gcd by subtraction: not found; I have no argument.

**The reverse direction, then:** simple ranking functions exist and the method here cannot work. By the sources: Case2 (linear, x−1), LeikeHeizmann14-Fig1 (2-phase). By hand, at once: LeikeHeizmann14-Ex1 (q), aaron2 (x−y), speedpldi4 (i), cousot9 (lexicographic: i, j). A ranking function needs only an upper bound; the exact rank contains a division, a root or a logarithm. **Short:** ranks that are piecewise linear with constant coefficients (also with ω, with parity, and lengths of numbers) are in reach, products and quotients of variables are not.

## 4. What the exact rank gives beyond a ranking function
1. **Exact running time**, not a bound. CHOICE needs max(2x−2, x+y−2, 2y−5) passes at most, and that many occur; swing (Ex7) shows the parity; the permuted parameters show that (m, n, n) never uses m.
2. **Where the arbitrary choice counts.** BenAmram10-Ex2.3: only while y > x is one step free to choose any finite number; before that, two units of z are used up for each step gained: ω+⌊(z−1)/2⌋.
3. **Lower bounds: which ranking functions cannot exist, whatever their form.** The rank is the least of all ranking functions. UrbanMine14-Fig3 has rank ω² at (−1,2). So no function into pairs of natural numbers, linear or not, goes down lexicographically at every step (`fig3_no_pair`, in Lean); a third component is needed.
4. **Short proofs.** Once the formula is known, no automaton is needed: "every step goes down, and some step stays at or above any smaller value" is a statement about integers, and `omega` proves it (`rank_of_nat`, `rank_of_abc`). For a reader this is the better certificate; the automaton is the way to the formula and the check of it.

`choice`: the 123 states only say: compare two maxima of three linear terms, with one exception at (1,1).

## 5. Changes in the programs
* `proveorder.py` enlarges its table until the time is up (`--seconds`, default 120; `--bound` 70000). (x,y) → (x,y−1), (x,y−2), (x−1, ≤ y+5) needed numbers up to 127: proved in 4 s, 14 states.
* `order(...)` in a file is now checked first, as a candidate.
* `loopdsl.py`: loops with integer variables; `rank=[...]` for a formula.
* `leancert.py`: elements with a condition are allowed (all other tuples become end points); corrected: with arbitrary values the shortened sets for y could postpone acceptance for ever (the program stopped; no wrong file).

## 6. Limits
* The certificates in `LoopsB.lean` (three or four variables, many formulas) needed 330 s and 17 GB for two loops; the 21 of `LoopsA.lean` about 480 s and 10 GB together with these two at the first attempt, where the two ran out of Lean's budget for elaboration. The direct proofs of `RoadFootLoops` take 41 s for all nine.
* Translation by hand; variables marked N are cut off at 0 where all negative values behave alike. `aaron2` was wrong at first in just this point and was corrected; all others were read again. For the nine loops marked R the Lean statement is about the original integers or natural numbers.
* Four loops are treated only from natural starting values (see `collection.py`).
* No statement that a tool fails, except as quoted.
