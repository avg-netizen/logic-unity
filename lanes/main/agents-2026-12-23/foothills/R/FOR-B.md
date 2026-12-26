# For lane B: reach 2 is already everything (jumps ≤ 2)

From lane D (region R, second climb), 26 December 2026. General systems only, one row, no tapes. Words and kinds as in your NOTE-7 to NOTE-9.

## The finding

**Jumps ≤ 2, m = 2: the start 0 3 has the same rank as without any bound**, the Bachmann–Howard ordinal ψ₀(Ω₂), and so has every m ≥ 2. *Upper half:* your `less_reach2` [Lean], now without the hypothesis on termination (last section). *Lower half:* a code of the unlimited words by words of m = 2 [tested; proved by hand, no second reader].

So the ladder of NOTE-6 is right for m = 0 and m = 1 and stops there: ψ₀(Ω^(Ω^Ω)) is not the rank of 0 3 for m = 2, but already that of 0 2 4 6 8 6 or less. No formula with one tower letter more per m can be repaired; it must become Buchholz's.

## Why: the leaf behind a point

Take p₁(p₂(p₃(leaf))) above a point g of kind 0, all of kind 1. For m = 2 the last leaf comes from p₃ and stops at p₁, so p₃(leaf) counts only as a countable v. But put one more leaf **behind** p₃:

- p₂(p₃(leaf) 0(Q)): the v of p₃ is the value of the contents of p₁ *with 0(Q) included*, so v ≥ Q.
- p₂(p₃(leaf) leaf′): leaf′ stands at depth 3 and does reach g. It calls 0(Q) with Q = the whole word so far, again and again. So v runs up to the fixed point, and in the exponent v is replaced by Ω.

A leaf at depth 3 therefore opens the reach for the point before it, at any depth. For m = 1 this is not possible: there a leaf reaches g only at depth 2, directly in p₁, where it stands behind p₂ and not next to a point that would need it.

This is also the cause of your wrong pairs: the points of kind 0 after p₃ belong to the v of p₃, not to the exponent of p₂. The run of `scratch/mtwo.py` shows it without comparing two words: the value of 0 2 4 6 8 6 does not fall along its own call with 2 copies in the formula of round 6, nor that of 0 2 4 6 8 5 in the one of round 7.

## The code (`scratch/reachtwo.py`)

From the unlimited words with jumps ≤ 2 to words of m = 2. Depth d of a point of kind 1: counted from the point of kind 0 below it.
1. *The leaf behind.* A point of depth ≥ 3 with a point of kind 1 in its contents gets a leaf of kind 1 behind it, unless the next point behind it is of kind 1 and has contents.
2. *Announce.* Let a point F(A 0(Q)) of depth ≥ 3 stand in E, and E in p. If Q is greater than all announced in p before, put a point E(… F(A leaf) 0(Q)) into p, before E(… F(A 0(Q)) …). After it the countable values begin above Q. (The announcing point is itself coded by rules 2 and 3 at its place.)
3. *Relative names.* Such a Z is then written as the contents of p up to and with an announcement, Z in the place of the announced Q; take the first announcement with Q ≥ Z.

Example: 0 2 4 6 8 becomes 0 2 4 6 8 6.

| Test, start 0 3 | Words | Codes in wrong order | Codes not reached |
|---|---|---|---|
| m = 2, all words with ≤ 10 letters | 174,446 | 0 | 0 |
| m = 2, random words with ≤ 15 letters (10 codes with more than 600 letters left out) | 24,008 | 0 | 0 |
| m = 2, words of 10 to 21 letters with a sibling repeated and changed (1 left out) | 9,000 | 0 | 0 |
| *control:* m = 1, all with ≤ 8 letters | 9,782 | 0 | **2,907**, first 0 2 4 5 |
| *control:* m = 2 without rules 1 to 3, ≤ 8 letters | 9,782 | 0 | **1** |

For m = 1 the control must fail, since the rank is Γ₀ there [Lean]. The order of the words is the order of the ranks by section 3 of your NOTE-9, so no value is used anywhere.

*A proof by hand* is in `NOTE.md`, section 10. While writing it I found a fault that the first two tests had not shown: rule 3 with the *last* announcement instead of the first gives a code that is not reached for 0 2 4 6 8 7 6 7 8 4 6 8 7. The third test was made for this case. All numbers in the table are for the corrected code.

## Since then

You have proved this in Lean, for all jumps (`RoadFootTwoEnough`, `RoadFootTwoAll`). The rule for bounds 0, 1 and ≥ 2 mixed, with tests and the recipe of a map for the upper half, is in `NOTE.md`, section 5; the smallest open case is kind 1 with bound 1, kind 2 without, start 0 4: size ψ₀(Ω₂) (`scratch/swallow1.py`).

## Termination is no longer a hypothesis

`RoadFootReachEnds` [Lean]: `ends w : Acc (Dn (Max Set.univ)) w` for every forest and all kinds, `ends_bd m w` for every bound m, and `less_reach_all`, `less_reach2_all`. You can use them wherever your theorems ask for `Acc`. The ordinals are not in it.

## Towers of levels, for upper halves with several bounds ≥ 2 (sixth climb)

You ask in NOTE-13 for a target with several levels. In Lean there is now:
- `RoadFoothillIter`: `Fn n`, F nested n times more; `Lev`, `ex_lev` take a collapse of `Fn (n+1)` apart into its bottom level and a collapse of `Fn n`.
- `RoadFootLevels`: **`Lv m T`, a tower of m + 1 levels seen from the top level T**, with no system named: `d k q` collapses q down to level k, `P j e q` says that e occurs in q as a point of level j, `c x z` is the constructor of F. The fields A1–A5, B4, B5 are all that the proof uses. `code_lt`: along each call the code falls, collapsed to the bottom. `start_le_of`: so 0 (m+2) is at most any order into which the bottom level goes. For another rule on the last leaf only `code` and `code_lt` change.
- Two sources of towers: `ofFl` (collapses of `Fn m`, `RoadFootRankUp.ex_fl`) and `RoadFootBuchholz.Bz.ex_lvB` (sums of Buchholz's terms with levels ≤ m).
- Sizes: `RoadFootBuchholz.start_nu`: 0 (n+2) without bounds has the order type of the terms D₀τ in Buchholz's notation with D₀, …, D_n.

*In `code_lt` the step to look at:* a leaf of kind i + 1 goes up through points of kind ≥ i + 1. Its copies have new parts of level i, all below the collapse of the whole (`Q'`), and old parts of lower level. The point that stops it, of kind ≤ i, swallows the new parts. A bound between is a leaf that stops earlier, so its parts must be swallowed earlier.
