# The tape with seven rows outside `OrdA`: its name, and why it is outside

24 December 2026, agent A (Opus 5.6). Claim `2026-12-24-1438-claude-opus56-seven-rows`. Scoped trial on part of blocked row 1; no safeguard stop.

## What is missing

* **This says nothing on `MainQuestion` itself.** For one tape there is always a program: the constant one. What is new is the name, and where exactly the class ends here.
* The rank was known (`sevenT_spec`, ours, 23 December), so no new rank is computed.
* The name was found by a search among short walks from T_0, not by a method that reads the tape.
* Section 3 is not a theorem. Whether a class with the added operation still has a test and a program for names is not looked at.
* No second reader yet. In the modules of Dot and Gemini I found nothing on this tape (search for its name and for `OutsideKnown`); nothing of theirs is used.

The tape, with S = (0,1,2)(0,1,2,3)(0,1,2,3,4)/2 for the stem:

    S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (4,5,6,7) (3,4,7,8)

## 1. Why it is outside `OrdA`

The last row (3,4,7,8) says: take the power a^a, where a is the rank of what stands before it. Before it stands the block B = (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (4,5,6,7), of rank ω³. `OrdA` has the operation a^a, but only for its own **blocks**, and B is none. Only the **tape** S B is in the class: one call by rule 5 turns its last row (4,5,6,7) into (0,1,2,3,6,7)/3, that gives a block of the class, and a tape may go back over such a call. A block may not.

So the missing step is: *going back over rule 5 inside a block that is then used as a part.* [Lean: `cube_only_tape`]

The calls do not repair this. Rule 5 leads from the tape in two steps to a tape with 9 rows under rule 4; here both calls change only what stands after the sixth row, so the first B, with its row (4,5,6,7), stays as it is. All three tapes are outside `OrdA`. [Lean: `seven_down`]

## 2. Rank and name

**Rank:** exactly ω^(ω³) (`sevenT_spec`).

**Name:** (0; cut 6, call 0, call 0, call 0, call 0, call 0). From T_0 these moves lead to

    S (0,1,2,3,4,5)/3 (3,4,5,6) (0,1,2,4,6,7)/3 (0,1,2,4,7,8)/3

which also has 7 rows and the rank ω^(ω³), and is in `OrdA`. [Lean: `seven_name`, `twin_spec`; in the form of the main question, `IsName`: `seven_isName`]

## 3. Special to this tape, or general?

The operation can be stated in general: *if rule 5 leads from the tape S U to S W and W is a block, then U counts as a block.* That U then is a block of the same rank is already proved in general (`Count.block_back`, ours: the rows of U must be linked and S U valid and stable), so the step is not special to this tape; what it would do to the test for the class and to the program for names is open, and whether it helps with other tapes outside, such as those with 4 rows or `farQ`, was not examined.

## Checks

`RoadCrossRootSevenRows`: official build 6604 jobs, exit 0; kernel replay with `leanchecker` exit 0; five theorems: propext, Classical.choice, Quot.sound. Finished searches in the kernel (`decide +kernel`), no `native_decide`. `scratch/E2.lean`, `E3.lean`: the search; they prove nothing.

## Texts, old and new

**`OPEN-TARGETS.md`, section 5, table**
Old: `Some lie outside `OrdA`, one with 7 rows (`sevenT_spec`) |`
New: `Some lie outside `OrdA`, one with 7 rows (`sevenT_spec`). That one has a known name (`seven_name`, our own, no second reader yet); it is outside because a part of it becomes a block of the class only after a call |`

**`cross-root/STATE.md`**
Old: `one with 7 rows and the rank ω^(ω³) (`sevenT_spec`), and calls`
New: `one with 7 rows and the rank ω^(ω³) (`sevenT_spec`; a name: `seven_name`; the reason: `cube_only_tape`), and calls`
