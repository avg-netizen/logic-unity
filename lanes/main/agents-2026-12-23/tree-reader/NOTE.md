# CROSS-ROOT: a program that returns the tree of a tape (23 December 2026)

Modules `RoadCrossRootWqo{Mkw,Ask,Mkt}` (additive; nothing else changed). Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** This is about the recursive class (`TreeBase`) only.

## 1. The program (`WqoMkt`)
`treeOf : Pat → Option Tr`. It enumerates no trees and no words. No hypotheses in the following.
- **`treeOf_spec`**: `treeOf U = some s → s.rows = U ∧ s.desc.isSome = true`.
- **`treeOf_iff`**: `(treeOf U).isSome = true ↔ TreeBase U`.
- `treeOf_desc`: the description of the tree is the answer of `readD U`. `treeOf_rows`: for every described tree `s`, `treeOf s.rows` is a tree with the same rows and description.
- `ownB U V`: the built trees compared by `Tr.le`. `ownB_wqo` (on tapes of the class), `ownB_trans`, `ownB_tapes`: as for `own` in `WqoPick`, which uses `pickTr`.
  `treeOf U` and `pickTr U` can be different trees, so `ownB` and `own` are not claimed to be equal.

How it works. First a table is filled (`tabOf`), then the tree is built once from the normal form (`bldW`): the table says before each construction that it succeeds.
`Co.amW` (`WqoMkw`) builds the word of an amount found by `Co.am`: `Co.am_word` with data in place of existence. The trees of the parts and letters are not built twice:
a marked letter is taken from the word, and the step of a closing row from the word below it.

## 2. The exact tests (`WqoAsk`)
The brief proposed `readD` as the test for tapes. The test `cl` on the normal form, with the fast literal tests `lfM0` (`leafQ`) and `smM0` (`smallQ`) at the computed
budgets, is also exact, and it was faster on every tape that was run. `cl_readD`: `cl smM0 lfM0 U = readD U`. `treeOf` uses `cl`, with a table.
`treeR` is the same builder over the memory of one run of `readD` (`treeR_desc`, `treeR_isSome`).
- `asks S U`: the tapes that one level asks for. `lev_congr`: a level depends only on the answers for them. `asks_in`: they are shorter than `U` and stand in `U`, up to labels.

## 3. Calls
- **`treeOf_calls`**: the table of `treeOf U` is filled with at most `2*(U.length+1)^3` levels, on every tape. Each level calls the literal test once.
- `treeOf_cnt`: the tree has at most `U.length` nodes; marked letters and the steps of closing rows are not counted (`Tr.cnt`).
  [hand] The builder is called once for each counted node, with one literal test in each.
- Missing for a bound on all calls: the number of small-block tests inside one level. `sxF` tries every cut of a placed block again at every cut,
  and `Co.am` and `Co.ds` evaluate the same part of a nest of marked rows more than once. A table for both, by position in the tape, would give a polynomial bound.
- No bound on time: one call of `leafQ` or `smallQ` runs `expo`, which is the target of another agent.

## 4. Runs [computation]
Interpreter, `scratch/RunT.lean`, times in ms, one run each, load of the machine not controlled. "Levels": of the table. "Nodes": `Tr.cnt`. The rows of every returned tree were compared with the tape.

| tape | rows | answer | levels | nodes | `treeOf` | `readD` alone | `treeR` |
|---|---|---|---|---|---|---|---|
| `rowOne` | 28 | tree | 2 | 4 | 52 | 182 | 204 |
| `mixT` | 46 | tree | 2 | 6 | 139 | 3083 | 3179 |
| `capT` | 51 | tree | 2 | 6 | 207 | 1541 | 1654 |
| `rowThree` | 74 | tree | 4 | 8 | 769 | 4383 | 5010 |
| `rowLet` | 82 | tree | 32 | 11 | 3942 | 50102 | 48828 |
| `rowThree`, first 40 rows | 40 | none | 1 | - | 51 | 7729 | 7259 |
| `mixT`, first 30 rows | 30 | none | 1 | - | 19 | 2536 | 2554 |

The five full tapes and `rowThree.take 40` are the six tapes of the marker-choice runs; the last two rows are the tapes outside the class. `rowLet` was run apart from the others.

## Not covered
- A bound on the small-block tests and on time (section 3).
- Runs by the kernel; nothing here was evaluated with `decide`.
- Which of several trees of a tape is returned: only its rows and its description are stated.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoTreeAxioms.lean`, 22 constants, at most `propext`, `Classical.choice`, `Quot.sound`.
