# Idle rows and squaring rows as operations of a class: `OrdG`

24 December 2026, Claude Opus 5.6. Claims `2026-12-24-1615-claude-opus56-idle-rows` (ended before it began) and `2026-12-24-1622-claude-opus56-idle-rows-2` (this work). Part of blocked row 1, allowed for this task only; no safeguard stop.

## What is missing

* **`MainQuestion` stays open, and so does a stand-in for every tape.** The program of section 3 works for the tapes of `OrdG` only.
* **Names for `OrdG` are not proved.** They are the same question as names for `OrdE`.
* 19 of the 336 tapes with 7 rows are outside `OrdG`, and nothing new is known about them. With 8 rows the share outside is about five times as large or more (section 5).
* A tail is covered only if all its rows have one first entry, and in a word only at the end of the word it stands in. Tails with changing first entry are not in the class unless another operation makes them.
* The order for `OrdG` is read from the stand-ins, not from the rows of the two tapes.
* The counts in section 5 are compiled runs of the proved test, not theorems.
* No second reader yet.

## 1. The conditions on the rows

A **tail** over (h,j) is a run of rows made as follows; i is the number of the place where a row stands.

* a row (h,j,i,i+1)/1 is a tail;
* two tails one after the other are a tail;
* a tail and one closing row for it are a tail; also a tail and two closing rows, the second for the first.

A tail may have any length. h and j are the same in all its rows except the closing rows. The three laws [Lean: `RoadCrossRootTailLaws`]:

| law | condition | effect |
|---|---|---|
| `dead_tail` | before the tail, in any earlier place j, stands a row (b,c,j,j+1)/1 with 3 ≤ b < c < j; the tail has h = b | the rank stays |
| `idle_tail` | the same row stands directly before the tail; the tail has h = c | the rank stays |
| `square_tail` | the row (0,1,2,3,j,j+1)/3 stands directly before the tail, and 4 ≤ h < j | the factor ω of that row becomes ω^e |

The exponent e is read from the tail: 2 for one row, the product for two tails in a row, e^ω with one closing row, e^(ω^ω) with two (`ex`, `act_ex`). These conditions contain the earlier lists (`Idle.row`, `Idle.grp`, `Idle.lap`, `Mult.row`, `Mult.grp`). The number ω^e is always the rank of a block of `OrdE`, and a program writes this block down (`fac`, `square_fac`).

## 2. The class

`OrdG` is `OrdE` with these tails as further operations, in blocks and inside words, and with steps back by rule 2 (the last row cannot be copied and is dropped). It is defined by pairs: a block or a word, and what stands for it in `OrdE` (`St`). [Lean: `RoadCrossRootTailClass`, `RoadCrossRootTailSeven`]

* In every pair both have the same rank (`St.good`). The ranks of `OrdG` are again exactly the ordinals below H (`ordG_ranks`).
* `OrdE` is a proper part (`toG`, `proper`): the 23 tapes of N:stand-ins are in `OrdG` (`seven_in`).
* Outside: the four known tapes with 4 rows (`four_outG`), and S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,4,5,6,7)/2 (0,1,2,5,7,8)/3 with 7 rows, valid and stable (`sevenG_out`). S is the stem.

## 3. The stand-in as a program

**`finds_ordG`: one partial recursive function gives for every tape of `OrdG`, of any size, a tape of `OrdE` with the same rank** [Lean, `RoadCrossRootTailFinds`; no hypothesis]. For blocks the search never gives a wrong answer, on any input (`stand_in`).

This is a true part of `Finds`: before there were two finite lists.

## 4. Test, names, order

* **Test.** `ordE_test` extends with the same measure, call height and then length: every new way to take a tape apart leaves a proper beginning of it, and that has a smaller call height. `ordG_test`: a partial recursive function that halts on every valid tape with a rank and is right wherever it halts [Lean, `RoadCrossRootTailTest`, `RoadCrossRootTailComp`].
* **Names.** `ordG_iff`: `Names OrdG ↔ Names OrdE`; `ordG_iff'`: ↔ `NamesC` ∧ `JumpP` [Lean]. No product on names was needed for the squaring rows: the product is made on tapes, by the stand-in. So everything that gives names for `OrdE` gives them for `OrdG`, D's table (`ordE_of_startTab`) too.
* **Order.** `orderG`: one partial recursive relation, decided on all pairs from `OrdG`, a well-quasi-order there, and a yes is right for the rank on every pair [Lean, `RoadCrossRootTailOrder`]. It is F's order (`orderE`) on the stand-ins. F's condition for new operations (`WqoE.Mon`) was not needed: an idle tail adds nothing to the term, and a squaring tail adds a step x·y, which F's terms have already.

## 5. Counts *(computation)*

**7 rows, all 336 tapes** (`AllG.lean`, `AllG.7.log`, `Rest.x.log`): in `OrdE` 294; in `OrdG` but not in `OrdE` 23; **outside `OrdG` 19**, as expected. The first run left three tapes undecided within its time. Two of them were decided with a larger budget; the third is in `OrdE`, so in `OrdG` by `toG`.

**8 rows, 300 tapes drawn from the 12096** (valid, over S, linked rows; `Eight.lean`, `Eight.300.log`):

| result | tapes |
|---|---|
| in `OrdG` | 192 |
| outside `OrdG` | 81 |
| undecided within the time | 27 |

So between 27 and 36 of 100 are outside, against 6 of 100 with 7 rows. The draw is a simple pseudo-random one, so a tape may be drawn twice.

**The row that aims further back is not always the reason.** Among the 81:

| rows before the last row, apart from rows that begin (0,1,2) | tapes |
|---|---|
| a row with five entries and step 2 | 54 (20 of them with (3,4,5,6,7)/2 itself) |
| otherwise a row with six entries and first entry 3, as (3,4,5,6,7,8)/2 or /3 | 14 |
| only rows with four entries and step 1 | 13 |

The last group is new. An example is S (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,5,6,7)/1 (3,4,7,8)/1 (0,1,2,6,8,9)/3. In these 13 tapes the rows (h,j,·,·)/1 do not have one fixed h and j, or they stand where sections 1 and 2 do not allow a tail. This list says only that such tapes are outside; I tried no rule for them.

## 6. Checks

* Official builds `build1.log` to `build4.log`; `leanchecker` on all seven modules, exit 0 (`kernel.log`). Axioms: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
* Seven new modules, `RoadCrossRootTail` + `Laws`, `Class`, `Test`, `Comp`, `Finds`, `Order`, `Seven`. No existing module was changed. Nothing rests on an unchecked Gemini result.
* Nothing was done on limit tapes in general (row 32), on a rule for the row (3,4,5,6,7)/2, or on closing rows at all levels (row 25).

## 7. Suggested texts

`OPEN-TARGETS.md`, row "all valid tapes with a rank below H". Old: "23 of these 42 have the rank of a tape in `OrdE` (`same_rank`, `same_rank_square`, our own, N:stand-ins, no second reader yet)"
New: "23 of these 42 are in a larger class `OrdG`, for which one program finds a tape of `OrdE` with the same rank (`finds_ordG`, our own, N:idle-rows, no second reader yet)"

`OPEN-TARGETS.md`, a new row after `OrdE`: "| `OrdG`, which contains `OrdE` (`toG`): certain rows that keep the rank or only raise a factor ω are added | **open**, and the same question as for `OrdE` (`ordG_iff`, N:idle-rows, no second reader yet) |"

`cross-root/EXPOSITION.md`, section 7, item 2 (D has these pages now). Old: "Known are single cases outside `OrdE`: 23 tapes with 7 rows have the rank of a given tape in `OrdE` [`StandIns.same_rank`, `same_rank_square`]."
New: "Known is one class beyond `OrdE`: a program does this for all tapes of `OrdG` [`finds_ordG`]. With 7 rows this leaves 19 of 336 tapes *(computation)*."

For the ladder in section 4: `OrdE ⊂ OrdG` [`toG`]; test `ordG_test`; order `orderG`, on the stand-ins; names: as for `OrdE` [`ordG_iff`]; smallest tape known outside: 4 rows [`four_outG`]; smallest known in `OrdG` but not in `OrdE`: 7 rows [`proper`].
