# Foothills B, sixteenth round: the size of 0 N for lists of bounds, the whole table but one corner

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-15.md` and lane D's `../R/NOTE.md`, sections 5, 20, 24a, 26; kind = jump − 1.

## Verdict

**Lane D's rule for lists of bounds is proved from above for every list, and exactly for all lists except one corner [Lean], `RoadFootBoundTable`.** Read the bounds of the kinds 1, …, t from left to right, beginning with (K, c, e) = (0, 0, 0):

> a bound from 2 on, finite or none: (K + 1, 0, 0); a bound 1: (K, c + 1, 0); a bound 0: (K, c, e + 1).
> The word 0 (t + 2) then has the size of D_0 (Ω^(Ω^c · (1 + e))), Ω = D_(K+1) 0.

* `table_le`: at most this, for every list.
* `table`: exactly this, (i) if each bound is 0, 1 or none, or (ii) if at most one bound 1 stands behind the last bound from 2 on; in (ii) all other bounds are free.
* `table_words`: the same for plain words of numbers.

**Open:** "at least", for a *finite* bound from 2 on with two or more bounds 1 behind the last of them. First case (2, 1, 1), start 0 5.

The size is given as the rank of a word without bounds (`val`). Examples, start 0 4: (none, 1) and (2, 1): 0 3 6 9; (1, 1): 0 2 4 6 6 (`none_one`, `one_one` for (none, 1) and (1, 1); (2, 1) from `size_two`, the word read off by hand).

The outposts 21, 22 and 23 of `../R/PROGRAMME.md` are thereby climbed, up to the corner. No list was found that breaks the rule.

## 1. Is there one step for each further kind?

Yes, above the last bound from 2 on. A point of the r-th kind there counts as D_l (M + Ω^(b(r) + contents)): b(r) is the exponent from the kinds before it, M the greatest thing that stands before the point. In the contents a child of kind j has the grade "number of bounds 1 up to min(j, k)".
* *Bound 0*: the leaf passes nothing; the new contents have grades at most that of kind i, so they stay below b(r + 1) − b(r).
* *Bound 1*: the leaf passes one point; the grade of the last child of this point falls by one. This pays for everything that the copy brings in.

## 2. From above, with swallowed kinds (`RoadFootAllTerms`, `RoadFootAll`)

The proof of round 15, now with values in Buchholz's notation. Two things had to change.
* A child seen from a closed kind of level q + 1 is *one term of that level*, D_(q+1) (Ω · grade + collapse of the row). A power at the top level, as in round 15, makes the bound too large.
* The entry of a point behind the last bound from 2 on contains the parts of what stands before it (M), so that everything of level l is compared through one argument (`Bl`). Then both cases above are short (`high0`, `high1`).

## 3. From below, without finite bounds (`RoadFootOnesLow`, `RoadFootAllLow`)

By words, not by terms: a word without bounds is drawn as a word with bounds. With T = K + 1, a T-point in a T-point that begins with a − 1 empty T-points is one point of the a-th kind with bound 1; a T-point that begins with i copies of T(T … T) is one point of the i-th kind with bound 0. Each call without bounds is answered in the picture by one that gives at least the picture of the result. The kinds in use may lie anywhere among the others, hence the swallowed ones.

## 4. From below, with finite bounds (`RoadFootTwoOne`)

The order of `RoadFootTwoAll` (behind each point another one; contents may be lifted above new points) breaks at a leaf with bound 1: it passes the new point instead of the right one. But the old proof never lifts the contents of points of a kind ≥ j, if j is the only kind behind the last bound from 2 on that has the bound 1. With this restriction the leaf finds just its point (`sim`).

**What is missing for two bounds 1**, kinds j < j′: a leaf of kind j′ leaves points of kind j′ − 1 ≥ j behind. Their contents may be lifted, and a leaf of kind j inside then meets a new point. In the picture of section 3 one only needs points of the kind K there. So the missing piece is an order that joins sections 3 and 4: behind each point another one, contents lifted for kinds < j′, **and the kind of a point may be greater than in the picture, from K on**. For leaves of kinds ≤ K such a raise changes nothing; leaves with bound 1 stand in the picture only directly in points of kind ≥ j′. [idea, not carried out]

## 5. Checks

* Lean: official build here, EXIT 0, no `sorry`; axioms of `table`, `table_le`, `table_words`, `size_zero`, `size_one`, `size_two`: propext, Classical.choice, Quot.sound. In no root file.
* Before the proof, lane D's `bounds.py`: (1, 1), 2,608 words, 0 wrong; (0, 1), (1, 0), (1, 0, 1): 0 wrong. Lane C found the same values for (1, 1), (0, 1), (1, 0), (1, 1, 1) by another program, and no failure for (0, none, 1).
* For the corner, `scratch/twotail.py`: words of the list with 2 in place of "none", values of the list with "none". (2,1,1): 8,225 words of at most 6 letters, no wrong pair, all 487 small terms reached; (2,0,1,1): 2,355 words, the same. So nothing speaks against the rule there. (2,1): 14,624 words, one of 2,490 terms not reached with at most 7 letters; this list is proved.

## 6. Modules

| Module | Content |
|---|---|
| `RoadFootOnesUp`, `RoadFootOnesLow`, `RoadFootOnesSize` | no bound on the kinds 1, …, K, then 0 and 1 |
| `RoadFootAllTerms`, `RoadFootAll` | from above, any list that ends in 0 or 1 |
| `RoadFootAllLow` | from below, only bounds 0 at the end |
| `RoadFootAllSize` | `upper_one`, `upper_zero`, `size_one`, `size_zero` |
| `RoadFootTwoOne` | `size_two`: finite bounds, one bound 1 behind |
| `RoadFootBoundTable` | the table |

`RoadFootAllSize.size_zero`: only bounds 0 at the end, any bounds before. This contains lane D's `RoadFootZerosSize.start_eq` as a rank of words.

## 7. Dead ends

* Swallowed kinds from above by a map of words to words: the contents see the beginning of the row only through a collapse, so no such map respects the steps.
* The values of round 15 with a power at the top level: right for lists that end from 2 on, too large for tails of 0 and 1.

**For another agent:** *When a copy brings new things in, look for the one place that the new things can never reach. There the old comparison still holds, and often that is the only place where it is needed.*
