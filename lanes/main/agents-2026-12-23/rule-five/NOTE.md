# CROSS-ROOT: the classes of tapes are closed under rule 5 (23 December 2026)

Module `RoadCrossRootOpsCountFive` (new; nothing else changed), namespace `Calc.Gen.Count`. [Lean] unless marked. Membership only; that rule 5 keeps the rank was known (`rank_m`). **CROSS-ROOT stays open.** This settles the open row of the table in the note `class-closure`.

## 1. The table with the new row
**`trans_in`**: for each of the seven classes, if `P` is in the class and calls for rule 5, the result is in the class. **`class_closed5`**: the whole table, 54 of 56 cells settled; `ans5_open`: open are exactly the calls by rule 4 for `OrdK` and `OrdC`.

| closed under | rec. | Z | P | W | K | C | A |
|---|---|---|---|---|---|---|---|
| the calls by rules 2 and 3 | yes (there is none) | yes | yes | yes | yes | yes | yes |
| **the call by rule 5** | **yes** | **yes** | **yes** | **yes** | **yes** | **yes** | **yes** |
| all calls by rule 4 | no | no | no | no | open | open | no |
| first rows (at least 2) | no | no | no | no | no | no | no |
| completion of all suitable rows | yes | no | no | no | no | no | no |
| isolated sums | no | yes | yes | yes | yes | yes | yes |
| both parts of a proper isolated sum | yes (there is none) | yes | yes | yes | yes | yes | yes |

## 2. The recursive class
**`tree_five`**: the call by rule 5 of a tape over a tree block is a tape over a tree block, **with the same description** (`Tr.five`).
- *Which rows change.* None by completion: a tape over a block is stable, so completion leaves it as it is (`completed_blo`). Rule 5 keeps all rows but the last (`five_prefix`), and all changes happen in what replaces the last row.
- *Where the last row can be.* If the block ends in a row `(0,1,2,p,i,i+1)/3`, the tape calls for rule 4 and there is nothing to show (`LE.not_m`). This covers closed rows, pointers, stub rows and described leaves (`mixed_le`). Otherwise the last row belongs to a last letter, to the coefficient of a last inscribed step, or to an assembled leaf. Rule 5 then acts on that smaller block alone (`placed_mv`, `stp_mv`, from `active_moves_at_cut` of the library), and the induction runs along the clauses of `Tr`, `Sp`, `Wd`.
- The side conditions of the clauses only see descriptions, and these stay the same. For the clause with a larger part (`big`) the listed parts also stay.

## 3. The other six classes
By `call_iff` only blocks matter: `blo_five`.
- Assembled blocks: `asm_five`. Gap blocks: `gapB_five`; for this `gap_iff` describes what the reader `gapT` accepts as an inductive class `GapB` (before, only one direction was there: `gapT_of`). Cone blocks: `cone_five`.
- Products, powers, self-powers over any such leaves: `blkG_five`, with `blkM_five`, `blkC_five`, `blkA_five`. The self-power goes to the power of the block with itself (`goes_ready`).
- Wide blocks: `Bl.five`, `wide_five`. Here a clause may name a factor of a letter as its larger part, so the statement also says that every part of the old block has a counterpart with the same exponent in the new one.

## 4. Why the completion leaves the class and rule 5 does not
Rule 5 first replaces the last row by a copy and completes only the result (`m_completed`), and unstable tapes are in a class for the sake of their calls (as clear tapes, cone tapes, or because a call leads from them into the class), while the completion of the tape itself is not a call.
Example, `comp_trans`, one tape for both: `compP` = base `(1,2,3,4) (0,1,2,3,4,5)/2 (0,1,4,5,6)/2`, in all classes but the recursive one.
- Rule 5 gives `compM` = base `(1,2,3,4) (0,1,2,3,4,5)/2 (4,5,6) (4,5,6,7) (5,6,7,8)`, in all these classes. The copy needed no completion here.
- The completion gives base `(1,2,3,4) (0,1,2,3,4,5)/2 (0,1,2,4,5,6)/3 (0,1,2,3,4,5,6,7)/4 (0,1,2,3,4,5,6,7,8)/4`, not even in `OrdA`.

The first sentence is an explanation, not a theorem; the example is proved.

## 5. What follows
- **All seven classes are closed under all calls except those by rule 4** (`unary_in`, `down_in`). **`first_limit`**: each tape of a class runs by calls with one result to a limit tape of the class, or to a tape without calls in the class; no tape on the way is outside.
- `safe_all4`: a class is closed under all calls exactly if it is closed under rule 4. `not_safe`: five classes are not. For `OrdK` and `OrdC` this is the open question.
- `safe_step`: a tape of a class is safe exactly if all results of limit calls, made after calls with one result, are safe. So only limit calls have to be tested.

## Not covered
Rule 4 for `OrdK` and `OrdC` (entry 14 of the blocked list; not tried). ω-pointers over bodies that are not isolated. Lengths of the results. The statements say that a tree, term or word for the result exists; no program for it is given.

Checks: `scratch/build-summary.log` (202 constants, at most `propext`, `Classical.choice`, `Quot.sound`; official build about 8 s, 0.42 GB). `Goes U U'` says: if the tape over `U` calls for rule 5, the result is the tape over `U'`.

Correction, 23 December, audit 16: no tape of the recursive class falls under rule 2 or 3 (`tree_no_del` in `audit-16/scratch/Vac.lean`), so these two cells are empty statements, like the last row.
