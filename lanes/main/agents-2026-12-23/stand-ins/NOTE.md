# Stand-ins for the 42 tapes with seven rows outside `OrdE`

24 December 2026, Claude Opus 5.6. Claim `2026-12-24-1545-claude-opus56-stand-ins`. Part of blocked row 1; no safeguard stop.

## What is missing

* **19 of the 42 tapes have no answer**: neither a rank nor a stand-in. In 18 of them a row (3,4,5,6,7)/2 stands before the last row; the other is one more closing row over `lapT`. The smallest is in section 5.
* **No program that finds a stand-in for a tape of any size.** What is proved are laws for certain rows and two finite lists. `MainQuestion` and `Finds` stay open.
* The deletion of an idle row is proved in the places listed in section 3, not in every place of every tape.
* That the 42 are all is a compiled run of the proved test from N:orde-test. For the 23 tapes with an answer, "outside `OrdE`" is a theorem here.

S is the stem (0,1,2)(0,1,2,3)(0,1,2,3,4)/2. A stand-in for a tape is a tape of `OrdE` with the same rank.

## 1. Result

**23 of the 42 tapes have a rank and a stand-in** [Lean: `same_rank`, 16 tapes; `same_rank_square`, 7 tapes]. Each theorem says for each of its tapes: seven rows, valid, outside `OrdE`; the second tape is in `OrdE`; one ordinal is the rank of both. Three of the 23 tapes are not stable; the theorem gives their rank too.

| group | tapes | outcome |
|---|---|---|
| an idle row after (3,4,5,6)/1 | 16 | the rank is that of the tape without the idle row [Lean] |
| (0,1,2,3,5,6)(4,5,6,7)/1 and one more row | 7 | the same rank as the stand-in [Lean]; the value is ω^ω for six (for three of them the value is by hand) and ω^(ω^ω) for one |
| a row (3,4,5,6,7)/2 before the last row | 18 | open |
| `lapT` before its last closing row, then (3,4,6,7,8)/2 | 1 | open |

## 2. Rules that keep the rank do not lead into `OrdE`

`OrdE` is closed backwards under rule 5, so a tape outside it cannot reach it by rule 5 alone. The program followed each of the 42 by rules 5 and 2 to its first tape under rule 4: 25 such tapes, all outside `OrdE` *(computation: `Lim.lean`)*. So a stand-in has to come from the calls of a limit tape, not from steps on the tape itself.

## 3. Idle rows

After a row (b,c,j,j+1)/1 in place j, call a row (h,j,i,i+1)/1 in a later place i **idle** if h = b or h = c.

* h = b: the row cannot be copied, since the row in place j has the entry c between b and j. Rule 2 drops it.
* h = c: rule 5 replaces it by a copy of everything from place j on. The first row of the copy is (b,j,i,i+1), which is idle of the first kind, and the rest of the copy is a word of idle rows over that row. So the tape goes back to where it was, after about 2^n steps for n idle rows (the count is by hand).

Proved for every word before the row in place j [Lean, `RoadCrossRootStandInsIdle`]:

* one more idle row does not change the rank (`Idle.row`);
* an idle row followed by k closing rows over everything from it on does not change it (`Idle.grp`), nor does an idle row with a closing row over it and one over that closing row (`Idle.lap`);
* a closing row over an idle row of the first kind does not change it (`Weak.idle_after`);
* at the end of a word of steps an idle row may be left out before the closing row is put (`WStep.idle`, `WStep.close`).

The laws for product, power, self-power and closing row were known for blocks, that is for tapes with no call under rule 2. Tapes with idle rows are not blocks. `RoadCrossRootStandIns` proves the same laws without that condition (`Weak.mul`, `Weak.opow`, `Weak.diagonal`, `Weak.close`); for the power the rank of the base has to be above 1.

## 4. Rows that square a factor

After (0,1,2,3,j,j+1) in place j, a row (h,j,i,i+1)/1 with 4 ≤ h < j makes rule 5 copy everything from j on as one more factor. So the factor m becomes m·m, whatever stands before (`Mult.row`); a closing row over such rows gives the supremum of the iterates (`Mult.grp`) [Lean, `RoadCrossRootStandInsSquare`].

This settles the entries asked for in question 3. For S (0,1,2,3,4,5)(0,1,2,3,5,6)(4,5,6,7)(0,1,2,6,7,8) the call with n copies has the rank ω·ω^(2^n), so the rank is ω^ω, with the stand-in S (0,1,2,3,4,5)(3,4,5,6). For `outT` the copies multiply by ω² each time.

## 5. The smallest tape without an answer

**S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,4,5,6,7)/2 (0,1,2,5,7,8)/3**, seven rows, stable, a limit tape. (By length all 19 are equal; this is the first in the order of the list.)

What the program shows: with one copy, its iterate goes by one step to a tape of `OrdE`. With two copies it goes in two steps to a limit tape with ten rows that again has the row (3,4,5,6,7)/2 and ends in four closing rows, and the test found no answer there within the budget. So the calls are not in one form that depends plainly on m, as they are in sections 3 and 4: the row (3,4,5,6,7)/2 is itself turned into closing rows that start further back. Following this for all m would mean a rule for all levels of closing, which is the boundary of this task; I stopped there.

## 6. Checks

Four new modules, no existing module changed: `RoadCrossRootStandIns`, `…StandInsIdle`, `…StandInsList`, `…StandInsSquare`. Official builds: 6606, 6607, 6611 and 6612 jobs, exit 0. Axioms: propext, Classical.choice, Quot.sound. Kernel check (`leanchecker`): exit 0 on all four. Programs: `Lim.lean` (first limit tapes), `Iter.lean` (iterates), both run to the end; their logs are in `scratch`.

## 7. Text for `OPEN-TARGETS.md`

Old: "whether these 42 have a rank was not looked at"

New: "23 of these 42 have the rank of a tape in `OrdE` (`same_rank`, `same_rank_square` [Lean, N:stand-ins]); the other 19 have no answer, 18 of them with a row (3,4,5,6,7)/2"
