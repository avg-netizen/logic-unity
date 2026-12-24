# Blocks that go back over a call by rule 5: the class, its test, its names

24 December 2026, agent A (Opus 5.6). Claim `*back-blocks*`. Scoped trial on part of blocked row 1; no safeguard stop.

## What is missing

* **No new ranks.** The ranks of the larger class are those of `OrdA`: all ordinals below H. New are tapes.
* **`NamesC`, `NamesA`, `MainQuestion` stay open.** The program for names covers the old named class with the new operation, not all of the larger class: wide blocks as leaves, and products and powers whose ranks are not in the closure of the table, have no program here, as before.
* **The known tapes outside stay outside, except `sevenT`:** `eightT`, `farQ` and its first eleven rows, and the four tapes with 4 rows. For the 8 tapes of `open4` (4 rows) the test gave no answer up to depth 10, as for `OrdA`.
* On a valid tape without a rank the test may run on. The test is not made for speed.
* That a tape is new was checked for three tapes. There is no description of all new tapes.
* No second reader yet.

S is the stem (0,1,2)(0,1,2,3)(0,1,2,3,4)/2.

## 1. The definition

`BlkX L`: the blocks of `L`, their products, powers and self-powers, and

> U is a block if the rows of U are linked, S U is valid and stable, rule 5 leads from S U to S W, and W is a block.

The conditions of `block_back` stay in the rule (`Pre`). They can be tested, and every block has them, so they exclude nothing. The rule may be used inside products and powers too; used only on whole tapes it would give nothing, since `OrdA` goes back over calls of whole tapes already.

`BlkB` = `BlkX` over the leaves of `OrdA`; `OrdB` = `OrdA` with `BlkB` for `BlkA`. The rank of U is that of W, so the proofs that ranks exist and lie below H need one more line each. [Lean: `BlkX.block`, `OrdB.low`, `ordB_ranks`, `OrdA.toB`]

## 2. The test

**It still ends on every valid tape with a rank, and a finished answer is right on every tape.** [Lean: `inB_halts`, `inB_yes`, `inB_no`; as one partial recursive function: `ordB_test`]

Why it ends. The difficulty: when the test cuts U as V times W, or V to the power W, and then goes down by rule 5 from S W, one has to know that this stops, without knowing that S W has a rank. But rule 5 at the last factor W *is* rule 5 at the whole tape, for any valid stable V [`five_under`; no rank is used]. A left factor is a proper beginning of a stable tape with a rank, so calls reach it. So the height of the calls of the **whole** tape goes down in both cases, and if only the left factor is split off, the part gets shorter. [`blkT_halts`]

Which tapes:

| tape | in `OrdB`? |
|---|---|
| `sevenT`, 7 rows | **yes** [`seven_in`] |
| cubeU to the power cubeU, 9 rows; the self-power of `sevenT`'s block, 8 rows | **yes**, not in `OrdA` [`more_new`] |
| cubeU times cubeU | yes, but in `OrdA` already [`square_old`] |
| `eightT`, `farQ`, `farQ.take 11` | no [`still_out`]; they stand under rule 4, so the new operation says nothing about the whole tape |
| the four tapes with 4 rows (`out4`) | no [`four_outB`] |

**What is new, plainly:** tapes with a power, a self-power or a product in which the *base* or the *left factor* becomes a block of `OrdA` only after calls by rule 5. If only the right factor or the exponent is of this kind, the tape is in `OrdA` already [`right_old`].

## 3. The names

**The operation keeps both `names_named` and `names_right`**, for the class `NamedF tabS`: the blocks of `NamedC tabS` with the new operation. [Lean: `namesF`, `namesF_right`; `NamedC.toF`]

* The program gets one more line: the name of U is the name of W. It is right because the ranks are equal.
* Products and powers over U need nothing new. Their condition is that both ranks are in the closure of the table, and the rank of U is that of W.
* One change: the depth of the search was the length of the tape. Rule 5 makes tapes longer, so the depth is now the budget. That the answers settle uses that the names are canonical.
* `sevenT` is in the new class and not in the old one [`seven_named`]. So its name now comes from a program for a class, not from a search for one tape.

## 4. Whose results are used

All ours (`OpsNames`, `LeafCls`, `WqoYall`, `OpsReachEx`, `MainComp*`, `BOPathProduct*`). Nothing of Gemini or Dot. C's derivations in `read-seven-rows/scratch/Own.lean` were not needed; the message about them agrees with what is here.

## Checks

`RoadCrossRootBackBlocks`, `RoadCrossRootBackBlocksCls`, `RoadCrossRootBackBlocksNames`: official builds exit 0 (last one 6607 jobs), `leanchecker` exit 0 for each, printed axioms propext, Classical.choice, Quot.sound. Finished searches run in the kernel (`decide +kernel`), no `native_decide`. `scratch/Ev.lean`, `Ev2.lean` are evaluations; they prove nothing (their last lines have a wrong name and give errors).

## Texts, old and new

**`cross-root/STATE.md`**
Old: `the reason: `cube_only_tape`), and calls lead out`
New: `the reason: `cube_only_tape`; it is in the larger class `OrdB`, which has a test and, on a part, a program for names: `ordB_test`, `namesF_right`, no second reader yet), and calls lead out`

**`OPEN-TARGETS.md`, section 5, table**
Old: `that part becomes a block of the class only after a call (`cube_only_tape`) |`
New: `that part becomes a block of the class only after a call (`cube_only_tape`). With such blocks added, the class (`OrdB`) still has a test that ends on valid tapes with a rank, and the program for names carries over (`ordB_test`, `namesF_right`, our own, no second reader yet); `farQ` and the four known tapes with 4 rows stay outside |`

**`BLOCKED-OPUS56.md`, row `back-blocks`**
Old: `(`back-blocks`) | 1 | A | running since 14:53 |`
New: `(`back-blocks`) | 1 | A | no stop; yes to both: `ordB_test`, `namesF_right`; `sevenT` is inside, `eightT`, `farQ` and the four tapes with 4 rows are not; no new ranks |`
