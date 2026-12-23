# CROSS-ROOT: a reader of the recursive class with a memory (23 December 2026)

Modules `RoadCrossRootFast{Tab,Prog,Step,Pure,Word,Run,Form,Cut,Wd,Read,Use}` (additive; nothing else changed).
Everything is [Lean] unless marked. **CROSS-ROOT itself stays open.**

## 1. Result

- **`readD_eq`**: `readD U = descT U` for every tape `U`. No hypothesis.
- **`readD_calls`**: `readD U` makes at most `9251*(rows+1)^14` calls, for every tape, in the class or not.
  A call (`Mem.tk`) is one question to a table: a tape, a small block, a word, a word with a cut, a word with rows to a cut.
- `readD_class`, `fastTreeBase`: `TreeBase U` is decided by `readD`.
- `cmpR_eq`, `covR_eq`, `canonR_eq`, `pickR_eq`: `cmpT`, `cov`, `canonF`, `pickTr` with `readD` in place of `descT`; equal, so all theorems carry over.

## 2. Cause of the slow negative answers [computation]

The same segments are read again and again: every way to split a word reads both parts anew, for every candidate step and every prefix.
Structure only, without leaves, `descT`'s reader took 11, 21, 55, 196 ms on 6, 7, 8, 9 rows of the closing over one stage-0 step, factors of
1.9, 2.6 and 3.6 from row to row; every repetition also repeats leaf readings of 20 to 50 ms. The size of the budget is not the cause.

## 3. Design

`readM` has the text of the old reader with four changes:
1. Tables. Tapes and small blocks are kept for the whole run; words are kept for one row and one value `D`, by step number, slot and rows.
2. `stepL` finds the end of a step from its rows alone, so each slot has at most one candidate step (the old list had one for each
   stage and split). `Wd.step_at`, `Wd.in_steps`: no step of a word with an amount is lost.
3. The readers of cuts return the answers for all depths and numbers of rows at once.
4. `liftF`: the rows of the stages are passed on; `lifted epsStep i` as written does work exponential in `i`.

Proof: `bodyV_eq` (one level with the short lists, over exact answers, is exact), then `Run Y m P c`: value, invariant of the tables, frame and
cost in one statement. The potential is the calls made plus a price for every place still missing: `30*N^4` for a word, `4625*N^11` for a tape,
`N = rows+1`. There are at most `4*N^3+8*N^4` places for words in one row (`keys_card`) and `2*N^3` tapes (`fam_card`: a tape read from `U`
is a segment of `U` up to its labels).

## 4. What the bound does not cover

- **The work inside one call is not counted in Lean.** The loops of a call run over rows, slots, steps and letters, so their number is
  polynomial too [hand].
- **The leaf readers `leafQ`, `smallQ`: running time is not polynomial.** They are used unchanged, and one reading counts as one call. Their part
  `expo` (`ComposeRRead`) tries all cuts and reads the pieces again without a table. Family [computation]: the first `n` rows of `mixT.rows`
  three times; `smallQ 60` takes 0.75, 1.4, 2.6, 5.2 s at 95, 101, 107, 113 rows, so it doubles about every 6 rows; `leafQ (budget U)` did not finish in 20 s at 116.
  The budget does not matter (the same time at budget 60). The other part, `describe`, grows slowly on it (0.4 to 1.1 s from 92 to 128 rows).
  **Correction (23 December): the cause named here is wrong; the time goes into `rootFor`/`family`, which are built with `lifted`, not into `expo`: see `expo-table/NOTE.md`, section 2.**
  So **`readD_calls` bounds the calls, not the time**; at 50 rows a leaf still takes at most 0.1 s on the tapes measured. No lower bound is proved in Lean.
  A tape or block is given to the leaf readers at most once in a run (tables) [hand].
- The exponent 14 is crude. Measured calls are far fewer (section 5).
- `pickR` is quick only for the answer "no". On a tape of the class it searches as `pickTr` does, by enumeration if the first guess fails.
- Kernel runs (`decide +kernel`) need much memory: 5.3 GB at 6 rows, 7 GB at 8 rows, stopped at 20 GB at 12 rows [computation].
  So `readD` is a tool for the interpreter; `scratch/FastEx.lean` has the 6-row example and is not installed.

## 5. Times [computation], interpreter, one run each

**No list of "the 12 short tapes" was found.** `leaf-budget/NOTE.md` has one tape: the first 12 rows of the closing over one stage-0 step
(`cT`), without an answer in 60 s. The twelve tapes here are chosen by me: that one and eleven other short cuts. None is in the class.
`descT` was run on each of the twelve with a limit of 60 s (control: 1.3 s on 8 rows of `cT`).

| tape, first rows of | rows | `descT` | `readD` | calls |
|---|---|---|---|---|
| `cT` | 12, 13, 14 | none in 60 s | 0.5, 0.5, 0.8 s | 194, 255, 327 |
| `cT` | 15, 16, 18 | none in 60 s | 1.1, 1.2, 1.2 s | 407, 501, 728 |
| `mixT` | 12, 14, 16 | none in 60 s | 0.25, 0.27, 0.29 s | 186, 366, 632 |
| `letT` | 13, 14, 16 | none in 60 s | 0.5, 0.5, 0.9 s | 287, 479, 910 |

**Answered within a minute: `descT` 0 of 12, `readD` 12 of 12**, each in at most 1.2 s.

Longer: `mixT` 24, 32, 45 rows (not in the class) 0.7, 3.3, 19 s with 5852, 32566, 143906 calls; `letT` 20, 28 rows 1.0, 1.8 s.
In the class: `cT` (22 rows) 0.09 s, `mixT` (46 rows) 2.9 s; `descT` is quicker on `mixT` (0.3 s, from `leaf-budget`), because its first guess succeeds there.

## 6. Files

`scratch/FastAxioms.lean` (audit, 29 theorems: at most propext, Classical.choice, Quot.sound), `FastTime.lean`, `FastOld.lean` with `old.sh`, `FastLeaf.lean` (times),
`FastEx.lean`, `build-summary.log`.
