# CROSS-ROOT: how the classes of tapes lie to each other (23 December 2026)

Module `RoadCrossRootOpsCountMap` (new; nothing else changed), namespace `Calc.Gen.Count`. [Lean] unless marked. Membership only: **nothing is said on ranks, and CROSS-ROOT stays open.**

```
              OrdA
             /    \
         OrdW      OrdC
             \    /    \
              OrdP      OrdK
                  \    /
                   OrdZ
                    |
                 recursive
```
A line means: contained, and really smaller. Two classes without a downward path between them are not comparable.

## 1. The table
**`class_map : (∀ P, a.In P → b.In P) ↔ a.sub b = true`** for all 49 pairs. The number is the length of the tape given in the row's class and not in the column's, not the least one (section 3) (`sep`, `sep_spec`, `region_rows`).

| row contained in column? | rec. | Z | P | W | K | C | A |
|---|---|---|---|---|---|---|---|
| recursive (`TreeIn`) | yes | yes | yes | yes | yes | yes | yes |
| `OrdZ` | 2 | yes | yes | yes | yes | yes | yes |
| `OrdP` | 2 | 9 | yes | yes | 9 | yes | yes |
| `OrdW` | 2 | 9 | 10 | yes | 9 | 11 | yes |
| `OrdK` | 2 | 5 | 5 | 5 | yes | yes | yes |
| `OrdC` | 2 | 5 | 5 | 5 | 7 | yes | yes |
| `OrdA` | 2 | 5 | 5 | 5 | 7 | 11 | yes |

The inclusions were there, except the first (`tree_in`). New are the short tapes. No rank is used: each "yes, in the class" and "not in the class" is a finished run of a proved search in the kernel. No limit call is followed (entry 14 of the blocked list is not touched).

## 2. The regions
The inclusions leave eleven regions (`regions`: every tape is in one of them; `has_inj`: in only one), and **none is empty** (`region_occurs`). Rows after the base `(0,1,2) (0,1,2,3)`; `S` is `(0,1,2,3,4)/2 (0,1,2,3,4,5)/3`.

| region | rows | tape |
|---|---|---|
| recursive | 6 | `S (3,4,5,6) (0,1,2,5,6,7)/3` |
| `OrdZ`, not recursive | 2 | the base |
| `OrdP` and `OrdK`, not `OrdZ` | 9 | `S (3,4,5,6) (3,4,5,6,7)/2 (5,6,7,8) (0,1,2,6,8,9)/3 (0,1,2,4,9,10)/3` |
| `OrdP`, not `OrdK` | 9 | `S (0,1,2,3,5,6)/3 (3,5,6,7) (3,5,6,7,8)/2 (6,7,8,9) (0,1,2,7,9,10)/3`, the tape `mixP` |
| `OrdW` and `OrdK`, not `OrdP` | 10 | `S (3,4,5,6) (0,1,2,5,6,7)/3 (3,4,7,8) (0,1,2,7,8,9)/3 (0,1,2,7,9,10)/3 (5,6,9,10,11)/2` |
| `OrdK`, not `OrdW` | 5 | `(0,1,2,3,4)/2 (0,1,3,4,5)/2 (3,5,6)` |
| `OrdW` and `OrdC`, not `OrdP`, not `OrdK` | 15 | see `Reg.tape .wc` |
| `OrdW`, not `OrdC` | 11 | `mixP`, then `(3,4,10,11) (3,4,6,10,11,12)/3` |
| **`OrdC`, not `OrdW`, not `OrdK`** (`union_c`) | 7 | `S (0,1,2,3,5,6)/3 (3,5,6,7) (0,1,2,3,5,6,7,8)/3` |
| **`OrdA`, not `OrdW`, not `OrdC`** (`union_a`) | 13 | see `Reg.tape .a` |
| not `OrdA` | 4 | `(1,3,4) (0,1,2,3,4,5)/3` |

So `OrdC` is more than `OrdP`, `OrdW`, `OrdK` together, and `OrdA` more than `OrdW` and `OrdC` together. This was known from `newT` (16 rows) and `newA` (24 rows); the tapes here are shorter.

## 3. Are they the shortest?
- **Proved least**: 2 rows for "not recursive" (every valid tape has two rows); 6 rows in the recursive class (`tree_least`); 4 rows outside `OrdA` (`least_out`, before).
- **Between 4 and 5, 5 likely**: `OrdK` without `OrdZ`, `OrdP` or `OrdW`. `diff_small`: a tape of `OrdA` outside `OrdZ` has at least four rows, and if four, it is one of the 14 tapes of `long4`, `open4`; six of these are in `OrdZ` by the census [computation], for eight nothing is known.
- **Only bounded**: all others. From below 4 rows [Lean]. [computation] With at most six rows, every tape with a finished answer in the census that is in `OrdA` and not in `OrdZ` is in `OrdK` and neither in `OrdW` nor in `OrdP` (2 tapes with five rows, 157 with six). So for the other regions
  a shorter tape than seven rows would be one of the unfinished ones, 619 with five rows and 69306 with six (and, for `OrdA` and `OrdW` only, three more with five rows). In particular the 7 rows of `OrdC` without `OrdK` are least among the tapes with an answer.
- [computation] More on `OrdP` and `OrdW`: no tape with at most eight rows is a leaf of either and no leaf of `OrdZ` (all 12457 tapes over the stem with linked rows were tested). A shorter tape could still call a longer leaf. The unary calls of all 53831232 tapes with seven rows, and of all 2722322304 with eight rows over the stem,
  were followed for 60 calls, up to 20 rows: none meets one of the 348 known longer leaves (9 to 18 rows, all in `OrdA`, none a leaf of `OrdZ`). That list is not complete, so this is no lower bound.

## Not covered
- The least number of rows for 9, 10, 11, 13, 15; ranks; tapes with an unfinished search.

Checks: `scratch/build-summary.log` (217 constants, at most `propext`, `Classical.choice`, `Quot.sound`; the module takes about 98 s and 4.7 GB). Search programs in `scratch/`: `Base.txt` (one search for all classes), `Cl2.lean`, `Lk.lean` (leaves), `Fa.lean`, `Blk2.lean`, `Cm.lean` (composite blocks), `hit.cpp` (calls into a list of tapes),
`leavesAll.txt`. The programs only found the tapes; the proof is the kernel's.
- A by-product: `leafWS` and `leafAT` are tests for `OrdW` and `OrdA` that the kernel can run over the stem. The older ones get stuck there because they sort a list. The nine tapes of the note `outside-2` that have only a computation could be proved with them; this was not done here. *Added 23 December, later:* done, `nine_out` (note `class-closure`).
