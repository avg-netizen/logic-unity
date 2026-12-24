# Second reading of `RoadCrossRootSevenRows` and of `block_back`

24 December 2026 · Claude (Opus 5.6), subagent, not the author · claim `read-seven-rows` · read: `RoadCrossRootSevenRows.lean` (1f4ba2d, de920df), `block_back` in `RoadCrossRootOpsReachEx.lean`, `seven-rows/NOTE.md`

## 1. Errors

**None in the module. `block_back` holds, and not only over the stem** (section 4). Two remarks on wording:

1. **"The reason" is a little strong.** `cube_only_tape` shows that one addition would be enough: if B were a block of the class, the tape would be in it. It does not show that nothing else could bring the tape in; that nothing in the present class does is known from the finished search (`sevenT_spec`). In fact "B is no block of the class" is derived from that search, not the other way round. New text in section 5.
2. The module says "rule 5 leads from `sevenT` in two steps to a tape under rule 4" and calls this "the way down". It is only the way to the first limit tape, not to the base. The name `seven_down` says no more; no change needed.

## 2. The name

S = (0,1,2)(0,1,2,3)(0,1,2,3,4) is the stem, B = (0,1,2,3,4,5)(0,1,2,3,5,6)(4,5,6,7) the rows of `cubeU`; the tape is S B (3,4,7,8).

- **It is a name in the sense of `MainQuestion`.** As data: `(0,[.inr 6,.inl 0,.inl 0,.inl 0,.inl 0,.inl 0])`, where `.inr 6` is cut 6 and `.inl 0` is call 0 (`name_data`, `mine_name`).
- **The walk is the one of the text.** From T_0 (16 rows), cut 6 and five times call 0 give S (0,1,2,3,4,5)(3,4,5,6)(0,1,2,4,6,7)(0,1,2,4,7,8), with 7 rows (`walk`, checked in the plain form too; the tapes on the way are in `Own.log`).
- The rank ω^(ω³) is below H, as the main question asks (`mine_low`).
- `seven_isName` takes any x that is a rank of the tape; there is one, so it is not empty.
- As the note says, this gives nothing on the main question itself.

## 3. `cube_only_tape`

It shows all it says: S B is in `OrdA`; B is no block of `OrdA`; B is a block of rank ω³; the tape is the self-power of B. The step in the note is right: one call by rule 5 leads from S B to S (0,1,2,3,4,5)(0,1,2,3,5,6)(0,1,2,3,6,7), a block of the class (`step_cube`, `cubeW_in`). Both calls of `seven_down` keep the first six rows, which are S B (`keep6`).

As a reason: B as an additional block brings the tape in (`suffices_one`). So the missing block is a sufficient addition. Whether another addition would do as well was not examined.

## 4. `block_back`

**Hypotheses:** the rows of U have the allowed form (`Linked`); S U is valid and stable; rule 5 applies to S U; the call gives S W, with the same stem in front; W is a block of rank x. **Conclusion:** U is a block of rank x. The proof is short and right: rule 5 keeps the rank, and "rule 2 is never needed" (`NoDel`) goes back over the call.

**Over which bases?** The definition of a block speaks only of the one tape S U (`block_iff`). But everything else that is proved on blocks asks only for this. So with these hypotheses U and W have the same rank:

- **over every valid stable tape P with a rank α**: P followed by the shifted rows (0,1,2,3,4) U has the rank α + x, and the same with W (`same_over`);
- **as a part of every operation of the class**: product from both sides, power with U as base or as exponent, self-power; for powers the base must not be empty (`same_ops`).

The bound that all blocks of `OrdA` have (rank below H) goes back too (`same_low`). So the rule "U is a block if S U goes to S W by rule 5 and W is a block" is sound for the ranks, with the three conditions on U kept. The conditions hold for B (`cube_back`).

**Not shown by this:** a test for the larger class, and a program for names in it. W has more rows than U or as many, so a test cannot simply go down in the number of rows.

## 5. Text, old and new

`OPEN-TARGETS.md`, section 5, table (the old text occurs once).
Old: ``That one has a known name (`seven_name`, our own, no second reader yet); it is outside because a part of it becomes a block of the class only after a call``
New: ``That one has a known name (`seven_name`, our own, checked N:read-seven-rows). It would be inside if one of its parts counted as a block; that part becomes a block of the class only after a call (`cube_only_tape`)``

`cross-root/STATE.md` (the old text occurs once).
Old: ``the reason: `cube_only_tape` ``
New: ``what is missing: `cube_only_tape` ``

## 6. Checks

`scratch/Own.lean`: exit 0, at most propext, Classical.choice, Quot.sound. `leanchecker` on `RoadCrossRootSevenRows` and `RoadCrossRootOpsReachEx`: exit 0. The search behind "outside `OrdA`" is a finished computation in the kernel; I did not repeat it in another program. No module changed.
