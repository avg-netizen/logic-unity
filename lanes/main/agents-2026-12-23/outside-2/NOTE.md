# CROSS-ROOT: outside beginnings that are not stable (23 December 2026)

Modules `RoadCrossRootOpsCountForm` (theory and test) and `RoadCrossRootOpsCountLoose` (tapes with five rows); both new, nothing else changed; namespace `Calc.Gen.Count`. [Lean] unless marked. Continues the note `outside`. Membership only: **nothing is said on ranks of outside tapes, and CROSS-ROOT stays open.**

## 1. Which beginnings can occur: only two
`completed H` is `H` with all its suitable rows completed, from the last to the first, by the function `fullcomp` that a transient call uses. It is computed from `H` alone. For valid `H`:
- **`fold_split`**: completing all rows of `H ++ D` gives a tape that begins with `completed H`, whatever `D` is. The chain walk of a row of `H` only reads rows of `H`; the rows behind only move.
- `M_begin`: so a transient call of a tape longer than `H` leads to a tape that begins with `completed H`. All rows are completed in one call, never only some of them.
- **`kept_or`**: after one unary call the tape begins with `H` (del, successor) or with `completed H` (transient).
- `completed_stable`: `completed H` is stable. So it stays from then on: **`forms`**, for chains of unary calls whose callers are longer than both `H` and `completed H`. `completed_eq`: for stable `H` the two are the same.

## 2. The test
**`holds_out : holds k n H = true → H <+: P → ¬ OrdA P`** (`holds_take` for the first `m` rows of `P`). `holds k n H` is a program on `H` alone; it asks the conditions 1, 3 and 4 of `stays` for `H` (in 4 the right part has to pass `holds`), and in place of stability:
- 2'. `H` is stable, or `completed H` passes `stays`, so it is outside `OrdA` by a finished search, not the stem with linked rows, and good at its isolated cuts.

The proof is the induction of `stays_out`; only the unary calls change: by `kept_or` the target begins with `H`, or with `completed H`, where `stays_out` applies. No limit call is followed, so entry 14 of the blocked list is not touched.
`stays_holds`: the test extends `stays`. It is sufficient; it is not claimed that it is necessary.

## 3. Why the three covered beginnings fail
**`holds_completed`**: an unstable `H` that passes has `completed H` outside `OrdA`. So the test fails whenever `H` is not stable and `completed H` is in `OrdA`.
**`three_spec`, `three_fail`**: that is the case for the three beginnings of the note `outside`, third to fifth row
`(0,2,3,4) (0,1,2,3,4,5)/3 (0,1,3,5,6)/2`, the same with `(0,1,4,5,6)/2`, and `(0,2,3,4) (0,1,3,4,5)/2 (2,3,5,6)`. Each is valid, outside `OrdA`, not stable; one more row gives a tape in `OrdZ`; the completed form (6, 7 and 6 rows) is in `OrdZ`. The test fails for them for all `k`, `n`, at condition 2'.

So no counterexample to the idea was found (item 4 of the task is empty). Whether every `H` with a covered completed form has a covered longer tape is not claimed.

## 4. The unstable tapes with five rows
- **[Lean] `loose_out`**: for 57 of the 79 the test succeeds in the kernel (lists `loose6`, `loose10`, `loose17`, by search depth): each is valid and not stable, and no longer tape over it is in `OrdA`.
- [computation] 9 more, all with third row `(0,1,2,3,4)/2`, pass when the program runs (depth at most 17). For the six of them that pass at depth 6 the kernel gets stuck in evaluating the search; the other three were not tried there.
  *Added 23 December, later:* all nine are proved now, `nine_out` in `RoadCrossRootOpsCountNine` (note `class-closure`, section 5).
- [computation] The 13 others: the three of section 3; 8 where the search for `H` did not finish within the limits (for 5 of them `completed H` passes); 2 where the search for `completed H` did not finish. Limits: depth 24 with 90 s for each tape; one of the 8 reached the time limit there, its answer is from depth 17.
- [computation] Of the 326 stable ones 321 pass now (312 in the note `outside`; the difference is search depth only). For 5 the search did not finish within the limits.

## 5. The census [the theorem, applied by a computation]
387 of the 405 outside beginnings with five rows pass. Covered / outside / not known:

| rows | tapes | before (note `outside`) | now |
|---|---|---|---|
| 5 | 4032 | 2996 / 417 / 619 | the same |
| 6 | 318528 | 198732 / 49575 / 70221 | 198732 / 50490 / 69306 |

The 915 tapes that are new come from the unstable beginnings (816) and from the nine stable ones that pass at greater depth (99). No covered tape of the census begins with a tape that passes, as it must be.
What is a theorem here: `holds_out`, and the test itself for the 57 of `loose_out`. For the other beginnings the test was run by the Lean interpreter, and the count is a Python program over the census lists.

## Not covered
- The 15 beginnings with an unfinished search. Beginnings `stem ++ U` with linked `U`, as before.
- Tapes that do not begin with an outside tape: the test says nothing on them. Of the 69306 open ones with six rows 45054 have an open five-row beginning, 23714 a covered one, and only 538 one of the 18 outside beginnings that do not pass.
- The eight open tapes with four rows and their extensions: not looked at.

Checks: `scratch/build-summary.log` (43 and 25 constants, at most `propext`, `Classical.choice`, `Quot.sound`; `OpsCountLoose` takes about a minute and 2.6 GB). `scratch/Pass.lean` runs the test on `out5.in`; merged answers `final5.txt` (from `pass12.txt`, `rest17.txt`, `deep24.txt`); `count.py` makes the table.
