# A test for `OrdE`

24 December 2026, Claude Opus 5.6. Claim `2026-12-24-1536-claude-opus56-orde-test`. Part of blocked row 1; no safeguard stop.

## What is missing

* **No names.** `MainQuestion`, `NamesC`, `NamesA` stay open, and there is no program for names on `OrdE` or on a part of it. Section 4 says what one would need; it is by hand and not proved.
* The test says whether a tape is in the class, not what its rank is.
* On a valid tape without a rank the test may run on. No bound for the budget is known.
* Whether the 42 tapes with 7 rows outside `OrdE` have a rank was not looked at, nor for the two tapes of section 3.
* The count over all 336 tapes is a compiled run of the proved test. Only two of its "no" answers are theorems checked by the kernel (section 3).
* The conjecture of N:outside-four, section 5, stays open.
* No second reader yet.

S is the stem (0,1,2)(0,1,2,3)(0,1,2,3,4)/2.

## 1. `OrdB` lies in `OrdE`

Yes [Lean: `ordB_sub`]. A's blocks are `OrdE` blocks or empty (`of_blkX`), and the empty block is in the class (`nil_in`). The one case that needs a thought: going back over rule 5 to the empty block is impossible, since a nonempty block has a rank above 1. Lean checks strictness too: `eightT` is in `OrdE` (`known_in`) and not in `OrdB` (`still_out`).

## 2. The test

**It ends on every valid tape with a rank; a finished answer is right on every tape.** [Lean: `inE_halts`, `inE_yes`, `inE_no`; as one partial recursive function: `ordE_test`; `decOrdE`: decidable on valid tapes with a rank]

Two searches call each other: one for a block U, one for a word V after given rows A.

* A block is a leaf (a block of `OrdA`), or some beginning A that is a block with a word after it, or rule 5 leads from it to a block.
* A word after A is the self-power row, a product or a power with a block, a word with one closing row at the end, a word with two (`lap`), or one word after another.

**Is the reading unique?** Not needed, and not shown. A word is a function that gives rows for every place, but its rows at one place determine what the search has to look at: it only splits the rows that are there. So there are finitely many readings to try. [`tst_in`, `tst_cls`]

**Why it ends.** The measure is the height of the calls of the whole tape, then the length of A and V together, then the length of V.

* Taking a proper beginning lowers the height, because calls reach every proper beginning of a stable tape with a rank. This covers the closing rows, the first of two words, and the block before a word.
* The second of two words has the same total length and is itself shorter.
* The block inside a product or power is shorter than the total. It sits at the end under a left factor A, and there rule 5 at the part is rule 5 at the whole tape (A's `five_under`, `Sits`).
* Rule 5 is a call and lowers the height.

[`both_done`, `blk_halts`]. The level of whole tapes is A's `askP`, used unchanged.

## 3. What it says

| tapes | in `OrdE`? |
|---|---|
| all 21 with 6 rows (over S, linked rows) | yes, all in `OrdA` already [computation] |
| the 336 with 7 rows | 265 in `OrdA`; 29 more in `OrdE`; **42 not in `OrdE`** (7 of them unstable) [computation, `All7.lean`, `All7.7.log`] |
| the four with 4 rows (`out4`) | no [Lean: `four_outE`] |
| `outT` = S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (4,5,6,7)/1 (0,1,2,5,7,8)/3, 7 rows | no [Lean: `outT_spec`] |
| `nextT` = `lapT` with (0,1,2,6,8,9)/3 after it, 8 rows | no [Lean: `nextT_spec`] |

The test finished on all 336, with budgets up to 10, in at most 5.4 seconds a tape. The 29 and the 42 agree with the unproved program of N:outside-four (6 + 23 inside; 3 + 39 outside). So the 42 are really outside the class; before, that was only "not found".

## 4. What names would need, given `NamesC`

*By hand, except where a theorem is named.*

**Is the rank computed from the parts?** Yes. Each word has a function F on ranks that is built from the ranks of its coefficients and exponents alone, and the rank of the block is F of the rank before the word (`Law`). Nothing else of the tape enters.

**Is there a name of sup_n F^n(x), computable from a name of x?**

| word | sup_n F^n(x) | what is needed |
|---|---|---|
| product with y | x·y^ω | nothing more: `NamesC` gives product and power on names |
| power with y | x^(y^ω) | the same |
| self-power, x ≥ ω | the next epsilon number above x (`lim_self`) | the next epsilon number on names |
| the closing row over that, n times more, x = ε_a | ε_(a+ω^n) (`self_caps`) | the step from ε_a to ε_(a+ω^n) on names |
| two closing rows (`lap`) over the self-power, x = ε_a | ε_(a+ω^ω), only for a block of rank ω proved (`self_lap_omega`) | the same with ω^ω |
| mixed words | a closed form was not worked out | open |

In general, given `NamesC`, each F^n(x) has a name that can be computed from n and the names of x and the coefficients, as long as no closing row occurs inside F. That alone gives no name of the supremum: a computable increasing sequence of names need not have a limit whose name can be found. So the operation does not fit a theorem that asks only for "the rank is a function of the ranks". It needs one more condition: a program for x ↦ sup_n F^n(x) on names. For products and powers alone the condition holds; with the self-power it comes down to epsilon numbers and their indices. Whether `NamesC` gives those was not looked at.

## 5. Texts for the pages

`OPEN-TARGETS.md`, section 5, last line of the table. Old: "for that class there is no test and no names, and a program finds tapes with 7 rows that it does not explain |"
New: "that class contains `OrdB` (`ordB_sub`) and has a test that ends on valid tapes with a rank (`ordE_test`, our own, no second reader yet), but no names; by this test 42 of 336 tapes with 7 rows lie outside it, one of them checked in Lean (`outT_spec`) |"

`STATE.md`, line on tapes outside `OrdA`. Old: "contains this tape and `farQ`: `known_in`, no second reader yet)"
New: "contains `OrdB` and `farQ` and has a test too, but no names: `ordB_sub`, `known_in`, `ordE_test`, no second reader yet)"

## 6. Checks

Modules `RoadCrossRootOrdETest`, `…Comp`, `…Out`. Official builds completed (6608 and 6611 jobs), `leanchecker` exit 0 on all three. The printed audits show only `propext`, `Classical.choice`, `Quot.sound`.
