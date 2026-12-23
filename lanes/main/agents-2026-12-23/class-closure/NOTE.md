# CROSS-ROOT: under which operations the classes of tapes are closed (23 December 2026)

Modules `RoadCrossRootOpsCountClosed`, `RoadCrossRootOpsCountNine` (new; nothing else changed), namespace `Calc.Gen.Count`. [Lean] unless marked. Membership only: **nothing is said on the ranks of the results, and CROSS-ROOT stays open.** The classes are those of `class_map` (note `class-map`).

**Added 23 December 10:26 CST:** the row "rule 5" is settled, yes for all seven classes (`trans_in` in `RoadCrossRootOpsCountFive`, note `rule-five`). Below, "open" in that row, the count 47 of 56 and the part on rule 5 in section 4 are out of date; open are only the two cells for rule 4.

## 1. The table
**`class_closed`**: for each class `c`, operation `o` and answer `ans c o = some b`: `o.Closed c.In ↔ b = true`. Of the 56 cells 47 are settled, 9 are open.

| closed under | rec. | Z | P | W | K | C | A |
|---|---|---|---|---|---|---|---|
| the call by rule 2 | yes (there is none) | yes | yes | yes | yes | yes | yes |
| the call by rule 3 | yes (there is none) | yes | yes | yes | yes | yes | yes |
| the call by rule 5 | open | open | open | open | open | open | open |
| all calls by rule 4 | no | no | no | no | open | open | no |
| first rows (at least 2) | no | no | no | no | no | no | no |
| completion of all suitable rows | yes | no | no | no | no | no | no |
| isolated sums | no | yes | yes | yes | yes | yes | yes |
| both parts of a proper isolated sum | yes (there is none) | yes | yes | yes | yes | yes | yes |

- **What was there**: isolated sums (constructor of each class). The failure for first rows for the six larger classes (`loose_spec`). New: the rest, with the parts of a sum as the main work.
- **One form for six classes** (`gen_iff`): each class but the recursive one is made from *leaves* by isolated sums, ω-pointers and unary calls backwards. The leaves: clear tapes, tapes of the chain cones (K, C, A only), tapes over the blocks of the class.
- **Rules 2 and 3** (`call_low`): a tape over a block never calls for rule 2, and rule 3 only when nothing stands over the stem.
- **Parts of a sum** (`parts_in`; `U` with more than 2 rows, valid, stable; right part not empty, valid, isolated). A tape over a block is no such sum (`linked_uncut`). For the chain cones this is **`cone_parts`**: if a sum is in a chain cone, both parts are in chain cones. The proof goes through the ranks: by the row count `rowsC` no right part absorbs a part of the left one (`cone_keeps`), then the longer sum with one more row is a tape of the cone and calls down to the given one.
- **The literal tapes** (`S` is `(0,1,2,3,4)/2 (0,1,2,3,4,5)/3`, after the base): rule 4 see section 2. Completion: `compP`, 5 rows, `(1,2,3,4) (0,1,2,3,4,5)/2 (0,1,4,5,6)/2`, in `OrdZ`; its completed form with 7 rows is outside `OrdA`. Sums in the recursive class: the tape `S (3,4,5,6) (0,1,2,5,6,7)/3` plus itself (`twice_spec`).

## 2. Where a call leads
A call can lead out of all classes, and not only to the next larger one.
- **`call_out`**: `farP`, 12 rows, is in `OrdW` (so in `OrdA`), and its limit call with index 0, `farQ` with 13 rows, **is not in `OrdA`**.
  `farP` = `S (0,1,2,3,5,6)/3 (3,5,6,7) (3,5,6,7,8)/2 (6,7,8,9) (0,1,2,7,9,10)/3 (3,4,10,11) (0,1,2,10,11,12)/3 (0,1,2,10,12,13)/3`.
- **`call_tree`**: `treeP` = `S (3,4,5,6) (3,4,5,6,7)/2 (5,6,7,8) (0,1,2,6,8,9)/3`, 8 rows, is in the recursive class; its call `treeQ`, 9 rows, is in `OrdK` and not in `OrdW`. So one tape settles rule 4 for the recursive class, `OrdZ`, `OrdP`, `OrdW`.
- **`call_mid`**: `mixP` (9 rows, `OrdP`) calls a tape of `OrdC` that is in none of `OrdP`, `OrdW`, `OrdK`.
- Not known: whether a call can lead from `OrdP`, `OrdK` or `OrdC` out of `OrdC`. If `OrdC` is closed under rule 4, none can.
- So membership in `OrdW` or `OrdA` cannot be tested by following the calls of a tape: a call may be outside although the tape is inside.

## 3. The largest part closed under all calls
`Safe c P`: every tape reached from `P` by calls is in `c`. This is the largest part of `c` closed under all calls (`safe_largest`).
- Recursive class: **empty** (`safe_tree`), since every tape of it runs down to the base.
- The six others, **`safe_iff`**: the safe tapes are exactly those made by sums, ω-pointers and unary calls backwards from *safe leaves*. All clear tapes are safe (`safe_clear`), in `OrdK`, `OrdC`, `OrdA` also all tapes of the chain cones (`safe_cone`). Which tapes over blocks are safe is not described; that is all that is missing.
- `safe_all`: a class is safe as a whole if and only if it is closed under rules 4 and 5.

## 4. The open cells
`call_iff`: for each of the six classes and each rule it is enough to look at tapes over blocks; for `OrdK` (`call_iff_k`) only at tree blocks, assembled blocks and gap blocks. No proof, no counterexample. [computation, by the Lean interpreter on tapes from my own lists, no bound for others]:
- **Rule 5**: in each of the 100 cases among the 391 leaves of the note `class-map`, and in 299 cases among 110 tapes and their extensions by one row (partly the same tapes), the call stays in every class of the tape. All 47 tapes of the recursive class with at most 8 rows: 11 call for rule 5, all results are in the recursive class. I expect "yes" for all seven [conj].
- **Rule 4**, one or two indices: 82 leaves of `OrdK` and 215 of `OrdC`: no call leaves the class. The same for the 36 recursive tapes with at most 8 rows that call for rule 4; all 36 calls leave the recursive class, one of them also `OrdW`. A proof would need the limit clauses over chain bases (entry 14 of the blocked list), so this was not tried.

## 5. The nine tapes of the note `outside-2`
**`nine_out`**: the nine unstable tapes with five rows that rested on a computation now pass in the kernel, with `leafAT` as leaf test (depth 12): over each of them every tape is outside `OrdA`. So 66 of the 79 are proved. The 13 others are as before: 3 have longer tapes in `OrdZ`, for 10 a search did not finish.

## Not covered
Ranks; ω-pointers over bodies that are not isolated; the 9 open cells; the parts of a sum whose left part is not stable; least lengths of the tapes shown.

Checks: `scratch/build-summary.log` (214 and 49 constants, at most `propext`, `Classical.choice`, `Quot.sound`; about 65 s and 4 GB, 50 s and 3 GB). Programs in `scratch/`: `Op.lean`, `Wk.lean`, `Mx.lean`, `Sx.lean`, `T9.lean`, `Cp.lean`; `Wk`, `Mx`, `Sx` and the 9-row run of `T9` were stopped before their lists ended. They only found the tapes; the proof is the kernel's.

Correction, 23 December, audit 16: no tape of the recursive class falls under rule 2 or 3 (`tree_no_del` in `audit-16/scratch/Vac.lean`), so these two cells are empty statements, like the last row.
