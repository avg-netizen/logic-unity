# CROSS-ROOT: the reader of the recursive class with a memory in every part (23 December 2026)

Modules `RoadCrossRootFast{Expo,Leafs,All}` (additive; nothing else changed). Everything is [Lean] unless marked. **CROSS-ROOT itself stays open.**

## 1. Result

- **`readD'_eq`**: `readD' U = descT U` for every tape `U`. No hypothesis. `readD' : Pat → Option Desc`.
- **`totalE_calls`**: `totalE U ≤ 508805*(rows+3)^21` for every tape, in the class or not. `totalE U` is the number of calls of the reader
  (`Mem.tk`, as in `readD_calls`) plus the calls of the leaf reading of every tape in the table of tapes and every block in the table of blocks.
  That the program reads a leaf exactly once for each entry of these two tables is read off the text of `memo` and `readM` [hand].
- **`expoT_eq`**: `expo` with a table is `expo`, for every leaf reader, every tape and every depth above the number of rows (`expo_fuel`: at these depths
  the depth does not matter). `expoT_calls`: at most `2*(rows+1)^3*(8*(rows+1)+C)+1` calls, if a leaf reading of a tape inside costs at most `C`.
- `pathF_eq`, `pathF_calls`: the leaf of `expo` (`pathLeaf epsStep n`), at most `17*(rows+3)^4+1` calls. It contains a second `expo`, on a digit block;
  `dloop_short`: every digit block found by the descent to the rank of a tape has fewer rows than that tape.
- `leafE_eq`, `blockE_eq`: the leaf readers `leafQ`, `smallQ` at every budget. `expoP_calls`: at most `53*(rows+3)^7` calls for one.

## 2. Correction to `fast-reader/NOTE.md`, section 4 [computation]

There I wrote that the readings double about every 6 rows because `expo` tries all cuts and reads the pieces again. **The cause was a different one.**
On that family `expo` makes one call and no cut succeeds. The time went into the leaf `pathQ`: it looks for the first chain root with more rows than the tape,
and `family epsStep r` is built with `lifted`, whose work as written doubles with every stage; one stage is 6 rows. At 113 rows: `rootFor` 3.4 s, `family` at the root found 5.1 s
(this includes the search), the same rows by `liftF` 1 ms. `famF`, `rootG`, `endF`, `digF` use `liftF`; each is proved equal to the old function.
The table for `expo` is still needed for the bound, but on the tapes measured it saves nothing.

## 3. What the bound does not cover

- **The loops inside one call are not counted in Lean.** Lists run over rows, slots, steps, letters, cuts and stages, so their number is polynomial [hand].
- **Two loops have no polynomial bound, not even by hand**, both inside a path leaf: the walk from the chain root to the tape (`navQ`) and the descent to its digits (`dloop`,
  whose tests also run along these walks). Proved earlier: at most `tapeFuel`, a count of all tapes of the given length, so exponential.
  What is polynomial in one step: `navQ` tries at most `rows+1` children.
  So **"polynomial" is proved for the calls, not for the running time of the whole program.**
- [computation] Steps of the navigator, the most over the tapes with 4, 5, ..., 10 rows: 2, 5, 9, 14, 18, 21, 24. The tapes are the 1095 with at most 10 rows
  reached from the root 2 by the calls 0, 1, 2, by dropping the last row, and by cutting to 10 rows. No sign of exponential growth; 10 rows is a small range.
  Digit descent: at most 22 steps on the 137 such tapes with at most 8 rows; the run for 10 rows was stopped at 60 s.
- `describe`, `srcG`, `pureAlt` (parts of a leaf reading) are used unchanged, and count as part of the call.
- The exponent 21 is crude; see the measured calls.

## 4. Times [computation], interpreter, one run each

Family: the first `n` rows of `mixT.rows` three times. None of these tapes is in the class. One leaf reading, new readers:

| rows | 46 | 92 | 95 | 101 | 107 | 110 | 113 | 138 |
|---|---|---|---|---|---|---|---|---|
| `blockE`, s | 0.03 | 0.08 | 0.08 | 0.09 | 0.10 | 0.11 | 0.11 | 0.18 |
| `leafE`, s | 0.06 | 0.48 | 0.52 | 0.64 | 0.78 | 0.87 | 0.94 | 1.85 |
| `smallQ 60` (from `fast-reader`), s | | | 0.75 | 1.4 | 2.6 | | 5.2 | |

Most of `leafE` is `describe`. The whole reader (`runE`; the time contains a second run of all leaf readings, made to count their calls):

| rows | 32 | 45 | 60 | 80 | 110 |
|---|---|---|---|---|---|
| time, s | 4.2 | 19 | 49 | 137 | 464 |
| calls, `Mem.tk` | 32566 | 143906 | 285779 | 603299 | 1524079 |
| all calls, `totalE` | 32709 | 144088 | 286008 | 603588 | 1524458 |

From 60 to 110 rows the time grows about like the power 3.7 of the rows. **At 110 rows the reader still needs almost 8 minutes**, and 4.5 GB of memory were in use.
Most of the time is the reading of words, not the leaves: at 45 rows all leaf readings together took 0.8 s of 18 s (not measured separately at 110). `readD` was not run at 60 rows or more, so there is no direct comparison for the whole reader.
The twelve short tapes of `fast-reader/NOTE.md`: `readD'` answers all, each in at most 1.1 s (`readD`: at most 1.2 s).

## 5. Files

`scratch/FastAxioms2.lean` (audit, 16 theorems: at most propext, Classical.choice, Quot.sound), `FastTime2.lean`, `FastTime3.lean` (times; the case is chosen by the variable `TAPE`),
`FastT1.lean`, `FastT2.lean` (where the time went), `FastWalk.lean` (steps), `build-summary.log`.
