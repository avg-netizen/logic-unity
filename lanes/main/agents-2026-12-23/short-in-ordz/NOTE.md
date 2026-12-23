# The joint class has shorter tapes than the recursive class

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-*-claude-opus56-short-in-ordz`. **CROSS-ROOT itself stays open.**

## Module `RoadCrossRootUniqBack` [Lean], commit 8eb4eb0
`OrdZ` is the joint class, `TreeIn` the recursive class. The short tape ends in a row that copies everything from a given row on; one unary call leads to the
long tape, so the short tape is in `OrdZ` by `back`.
- `copies_joint`: `Block (U ++ C) a`, where `C` is `j+2m` copies of a nonempty `W`, `m > 0`, and `stem ++ (U ++ C)` in `OrdZ`. Then a stable tape of `OrdZ` has
  the same rank `a` and `m|W| - 1` rows fewer.
- `digit_joint`: `f < ω^ω`, last digit of `f` is `(X,k)`, `m > 0`, `2m ≤ k`. A stable tape of `OrdZ` of rank `ε_f`, outside the recursive class, with
  `m(2+|X|) - 1` rows fewer than `stem ++ tapeS (.low f)`; by `class_floor` no tape of the recursive class of this rank is shorter than the latter.
- `eps_joint`: `m > 0`, `2m ≤ n+1`: a stable tape of `OrdZ` of rank `ε_n` with `2n+7-2m` rows, outside the recursive class; the class needs `2n+6`.
  So `2m+7` rows for `ε_(2m)` (class `4m+6`) and `2m+5` rows for `ε_(2m-1)` (class `4m+4`).
- `seed_joint`: `RankWidth.seed` (rank `ε₀`, 5 rows) is in `OrdZ` and not in the recursive class; the class needs 6 rows.
- `joint_gap`: for every `n` there is a rank at which `OrdZ` has a stable tape at least `n` rows shorter than every tape of the recursive class. The statement does not say that the recursive class has a tape of this rank, and without that it is empty: it holds
  already at rank 1 (`gap_empty`). With such a tape it is `joint_gap_both`, from `eps_joint` and `class_ranks` (both in `RoadCrossRootUniqGap`).

The Lean theorem gives a tape of the length of `half_nat` and `half_tape` with the stated properties. It does not say that the tape chosen inside the proofs of those two
theorems is this one (they only state that a tape exists).

Official build 6310 jobs, EXIT 0; 11 theorems audited, only propext, Classical.choice, Quot.sound (`scratch/build-summary.log`, `BackAxioms.log`).

## Search for still shorter tapes of `OrdZ` [computation], reduction [hand]
`near.cpp` lists valid tapes and follows deletion and M calls to a limit tape. Tapes over a cap are **undecided**: 7 % of the tapes with 4 rows, 17 % with 5, 20 % with 6, 21 % with 7, 16 % of the list with 8.
The caps (rows, steps) are not the same in all lines of the table: 4 rows 60000, 100000; 5 rows 200, 5000; 6 and 7 rows 90, 400 (the default); 8 rows 60, 200. The last part of the limit tape is read by the library's leaf readers (`NearPart.lean`).
[hand]: a tape of `OrdZ` with an epsilon rank settles to a leaf or a sum whose last part is a leaf; the reading of the last part is the rank only if the part before it
is stable and has a smaller rank. Hits at `ε₁` and above were therefore put to the tape tool as whole tapes. The settling was compared with the Lean functions on all 5-row tapes: 1993 equal, 732 at the caps in both, 0 different.

| rows | tapes | at the caps | epsilon ranks |
|---|---|---|---|
| 4 | all 112 | 8 (also with 60000 rows) | none |
| 5 | all 4032 | 671 | `ε₀` (the seed, and one more tape) |
| 6 | all 318528 | 65118 | `ε₀` |
| 7 | all 53831232 | 11321143 | `ε₀`, `ε₁`; one undecided candidate, see below |
| 8 | the 2722322304 tapes with row 3 = (0,1,2,3,4) | 445629003 (60 rows, 200 steps) | `ε₀`, `ε₁`, `ε_(ω^ω)`; not `ε₂`, `ε₃`, `ε₄` |
| 7, 8, 9 | beginning with the 6-row class tape of `ε₀` | 13, 5423, 4103431 | 8 rows: `ε_(ω^ω)`; 9 rows: also `ε₂`, `ε₃` |
| 9, 10 | beginning with the 8-row class tape of `ε₁` | 43, 68000 | 10 rows: `ε_(ω+1)`, `ε_(ω·2)`, `ε_(ω^3)`, `ε_(ω^ω·2)`, `ε_(ω^(ω^ω))`; no `ε₄` |

Fewest rows known (class → `OrdZ`): `ε₀` 6 → 5, `ε₁` 8 → 7, `ε₂` 10 → 9, `ε₃` 12 → 9, `ε₄` 14 → 11 (all five are the theorems above). No shorter tape was found at these ranks. For `ε₀` and `ε₁` all shorter tapes were listed: no decided one is in `OrdZ` with this rank. This does not show that 5 and 7 are least, since 8 of the 112 tapes with 4 rows, 17 % with 5 rows and 20 % with 6 rows are undecided.
For `ε₂` to `ε₄` all tapes up to 7 rows and the restricted lists from 8 rows on were searched.

New kind of saving, not by copying a segment [computation, tape tool: in `OrdZ`, rank read as a term]:
- `ε_(ω^ω)`: 8 rows, class 9: `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(0,1,2,5,6,7)/3(3,4,7,8)(3,4,6,7,8,9)/3`
- `ε_(ω^(ω^ω))`: 10 rows, class 11; `ε_(ω·2)`: 10 rows, class 12; `ε_(ω^ω·2)`: 10 rows, class 12; `ε_(ω+1)` and `ε_(ω^3)`: 10 rows, class 11 (`scratch/hits.log`, `settled.log`).

Undecided candidate: `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,4,5)(0,1,3,4,5,6)/3(0,1,2,6,7)(2,6,7,8)`, 7 rows. Its last part reads `ε_(ω^ω)`, but the part before it,
`(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,4,5)(0,1,3,4,5,6)/3`, passes every cap tried (20000 rows) and the tool does not decide it in 60 s. No rank is claimed.
A second 7-row tape whose last part reads `ε₁` is not in `OrdZ` (`scratch/ew.txt`).

## Later (23 December)
`digit_joint`, `eps_joint` and `seed_joint` do not say themselves that the recursive class has a tape of the rank; `class_least` and `class_eps` (`RoadCrossRootUniqGap`) do. A lower bound for tapes that lead to the
class by calls is in `../lower-bound/NOTE.md`: the `2m+5` rows for `ε_(2m-1)` are least among valid tapes of this rank that are stable without their last row and one call away from a flat tape of the class (`one_exact`).

## Not covered
No lower bound for `OrdZ` is proved. The capped tapes are not decided. Tapes outside `OrdZ` are not considered.

Programs: `near.cpp`, `nearp.cpp` (with a fixed beginning), `parts.py`, `parts.sh`, `NearPart.lean`, `NearSame.lean`; the lists themselves are not committed.
