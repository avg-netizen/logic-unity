# What `OrdA` misses: closing rows after words of steps

24 December 2026, Claude Opus 5.6. Claim `2026-12-24-1456-claude-opus56-outside-four`. Part of blocked row 1; no safeguard stop.

## What is missing

* **`MainQuestion`, `NamesC`, `NamesA` stay open.** For the new class there are no names and no test, only proofs that given tapes are inside.
* **The new class is not shown to cover all tapes, and probably does not.** Of the 71 tapes with 7 rows outside `OrdA` in the list below, 39 are explained neither by it, nor by lane A's operation, nor by both with the conjecture of section 5. "Not explained" is the answer of an unproved program, not a theorem. The ranks of these 39 were not computed.
* The list has only tapes that begin with the stem and have linked rows. Of the tapes with 5 rows outside `OrdC`, 222 without a row (0,1,2,x,y) are open in another way: if they have a rank it is 0, but that they have one is not proved.
* The rank below H is proved for every tape of the class; its exact value is written out only for the self-power (section 3).
* The conjecture of section 5 is tested, not proved.
* New are tapes, not ranks: `OrdA` has all ordinals below H as ranks already.
* No second reader yet.

S is the stem (0,1,2)(0,1,2,3)(0,1,2,3,4)/2. A *block* is a list U of rows such that S U has a rank and meets the conditions of `Block`; its rank is that of S U.

## 1. The smallest tapes outside `OrdA` with a known rank

| rows | tape | rank | reason it is outside |
|---|---|---|---|
| 4 | the four of `out4`, e.g. (0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3 | 0 | all rows before the last have at most 4 entries |
| 5 | 108 of the 405 tapes outside `OrdC` | 0 or 1 | the same |
| 7 | `sevenT` | ω^(ω^3) | a part is a block only after a call by rule 5; inside with A's operation |
| 7 | `twiceT` = S (0,1,2,3,4,5)/3 (3,4,5,6)/1 (0,1,2,5,6,7)/3 (0,1,2,5,7,8)/3 | ε_ω, new here | closing row |
| 7 | `lapT`, the same with last row (0,1,2,6,7,8)/3 | ε_(ω^ω), new here | closing row over closing rows |
| 8 | `eightT` | ε₀ | closing row |
| 11, 13 | `farQ.take 11`, `farQ` | ε_(C+1), ε_(C+2) | closing row, once and twice |

The first two lines need no operation: `rank_low` gives the rank of all of them at once, 1 under rule 3 and 0 otherwise.

## 2. The reasons, counted at 7 rows

With 6 rows all 21 valid tapes over S with linked rows are in `OrdA`. With 7 rows there are 336. [computation: `Sort7.lean`, `Sort8.lean` with logs]

| tapes | of them unstable | reason |
|---|---|---|
| 265 | | in `OrdA` |
| 6 | | brought in by A's operation (`OrdB`) |
| **23** | 2 | brought in by the operations of section 3 |
| 3 | | by the same, if the conjecture of section 5 holds |
| 12 | 1 | a closing row over a segment with a row for which rule 5 reaches from the base across its end (section 5) |
| 18 | 5 | a closing row over another segment or base that the program cannot read; in 7 of them the segment is the one row (3,4,5,6,7)/2 |
| 9 | 1 | a beginning of the first limit tape is under rule 2, so it is no block |

## 3. The missing operation

In `OrdA` rows with the effect x ↦ x^x, x ↦ x·y, x ↦ x^y may stand after any block. But a **closing row** (0,1,2,p,q,q+1)/3, which repeats the rows from p on, occurs in a block only inside the leaves of the class. The missing operation is the closing row after any word of steps after any block:

> Let T be a word of steps and F its effect on the rank. The closing row over T after a nonempty block of rank x gives a block of rank **sup_n F^n(x)**. [Lean: `Law.close`, `Law.cap`]

The result is a step again, so it may be used inside words and repeated. The library had the general limit law (`Block.close`), the law for the steps that lead from F(a) to F(a+b) (`Segment.close_rank`), and one self-power (`Block.advance`: the next epsilon number). New is the closure of words over any base, with the bound below H.

A second operation is a closing row over the closing row itself: rank **sup_n (G^n F)(x)**, where G sends a function F to x ↦ sup_n F^n(x). [Lean: `Law.lap`]

Values for the self-power [Lean]: n+1 closings lead from ε_a to ε_(a+ω^n) (`self_caps`); after a block of rank ω, n+2 closings give ε_(ω^(n+1)) (`self_caps_omega`), and the second operation gives ε_(ω^ω) (`self_lap_omega`).

## 4. The class [Lean: `RoadCrossRootOutsideFour`]

`In L`: blocks and words over the blocks of L, built together. A word may stand after any nonempty block; a block may be a factor or an exponent in a word; and one may go backwards over rule 5 as in A's operation. `OrdE` is `OrdA` with these blocks.

* `In.low`: if every block of L has a rank below H, so has every block of `In L`. `OrdE.low`: every tape of `OrdE` has a rank below H.
* `toE`, `known_in`: `OrdA` is contained; `sevenT`, `twiceT`, `lapT`, `eightT`, `farQ.take 11`, `farQ` are inside. All six are outside `OrdA` (`twiceT_spec`, `lapT_spec`, and the older theorems).
* `ordE_ranks`: the ranks are exactly the ordinals below H.

## 5. The statement that is missing for three more

Let A be a nonempty block, V rows after it, and r the last row of V, with step s. Count the entries of r from the end, starting with 0; let h be entry s+1 and t entry s. Rows with a number from `slot A` on lie after A.

> **Conjecture.** Suppose not h < slot A ≤ t. If rule 5 leads from S A V to S A V', then for every block U that begins with A it leads from S U V↑ to S U V'↑, where ↑ moves the row numbers from `slot A` on by the difference in length.

Then V would be a step after such bases, with the effect of V'. Test on 21,884 cases (199 pairs A, V, with A of one or two rows and V of one or two rows; U one or two rows longer than A): in the 9,066 cases with the condition the two always agree, in the other 12,818 never. [computation: `Uni.lean`, `Uni.1.log`]

## 6. A few operations, or one for each tape?

In between, as far as this goes. The two operations explain 23 of the 65 tapes that A's leaves over, and the larger known tapes. But one row later the program is stuck again: `lapT` followed by (0,1,2,6,8,9)/3 or by (0,1,2,7,8,9)/3 is not reached, although followed by (0,1,2,5,8,9)/3 it is (`Next.1.log`). The first operation closes over steps, the second over closings; these two tapes seem to ask for a next level. A uniform rule would have to allow a closing row over whatever turns words into words, at every level. That this would be enough is not claimed.

## 7. Texts for the pages

`OPEN-TARGETS.md`, section 5, last line of the table. Old: "`farQ` and the four known tapes with 4 rows stay outside |"
New: "`farQ` and the four known tapes with 4 rows stay outside. A second operation, the closing row after any word of steps after any block, brings in `farQ` and more tapes (`OrdE`, `known_in`, our own, no second reader yet); for that class there is no test and no names, and a program finds tapes with 7 rows that it does not explain |"

`STATE.md`, line on tapes outside `OrdA`. Old: "`ordB_test`, `namesF_right`, no second reader yet), and calls lead out of `OrdA`"
New: "`ordB_test`, `namesF_right`, no second reader yet; the class `OrdE`, with closing rows after any word of steps, contains it and `farQ`: `known_in`, no second reader yet), and calls lead out of `OrdA`"

## 8. Checks

Official build of `RoadCrossRootOutsideFour`: completed, 6605 jobs. `leanchecker`: exit 0. The five printed audits show only `propext`, `Classical.choice`, `Quot.sound`. Programs and logs are in `scratch/`; `Sort7.lean` and `Sort8.lean` replace the earlier `Sort*.lean`, which stay as steps on the way.
