# CROSS-ROOT: a reader for wide blocks that follows the rows, and one class for `OrdW` and `OrdC` (23 December 2026)

Modules `RoadCrossRootWqoY{prog,wrd,cmp,blk,run,all}` (additive; nothing else changed), namespace `Calc.Gen.Wide`. Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** **Result: the wide blocks have a reader that runs, equal to `rdX` on every tape without a restriction. All programs of `OrdW` run with it. `OrdA` contains `OrdW` and `OrdC` and is decided on valid ranked tapes.**

## 1. The reader (`WqoYprog`, `WqoYwrd`, `WqoYcmp`, `WqoYblk`)
- `rdF U`: cuts `U` at each place as a product, a power, a self-power, a block with an inner closing (`stub`), or a base and a word; leaves go through `Tool.expPR` (equal to `expQ`). A word is cut into a shorter word and a step, a closing, a letter, rows to a cut, or a second word.
- **`rdF_iff`**: `rdF U = some t ↔ ∃ B : Bl, B.rows = U ∧ B.ex = some t`, for every list of rows. **`rdF_eq : rdF = rdX`**. `wideT_rdF`: `(rdF U).isSome = true ↔ WideT U`. No case was left out: `big` rows and rows to a cut (`mk`) are read too.
- How: for each word the program keeps its largest step, its amounts in the steps that occur, and its last step (`Ke`); readings with the same key are joined, and their notes (parts, letters, factors of epsilon rank; those that count for a closing; cuts with depths) are collected.
  `SndW`, `CmpW`: every answer and every note belongs to a word with these rows; every word has an answer with its key and all its notes. **`wdB_snd`, `wdB_cmp`, `blB_snd`, `blB_cmp`** pass this from shorter rows to longer ones.
- The proof does not use canonical forms of words, `top_unique` or `amount_unique`. It needs `ex_unique` for blocks and `wide_pw` for a quick test (`Co.pw`) that throws out rows that are no word.
- No word with two different cuts had to be decided: rows to a cut occur only as `mk` of `Ww`, with one cut.
- Tables with `Thunk` (`wtab`, `btab`) hold the answers for shorter rows. A row list missing from a table is read directly, so correctness does not depend on the list `allS` of expected rows. No bound on the running time is proved.

## 2. Programs for `OrdW` (`WqoYrun`)
- `valWF`, `termWF`, `canonWF`, `cmpWF`, `addWF`, `timWF`, `powWF`, `readWF`: the programs of `wide-class` with `rdF`; each is proved equal to the old one (`…_eq`). `decWF`: the decision with the new leaf test, which equals the old one (`leafWBF_eq`).
- **`runW k P`**: canonical tape by search to depth `k`, without a proof as an argument. `runW_sound`: an answer means `OrdW P` and is `canonW P`. `runW_found`: on `OrdW` all large depths answer. `runW_iff`. `valW_in`: an answer of the old search shows membership.

Runs [computation], interpreter (`scratch/WqoYx*.lean`):

| tape | rows | rank read | canonical tape | time |
|---|---|---|---|---|
| block of `lowT` | 12 | `ε_(ω^ω+1)` | itself | 0.03 s |
| `stubP` | 12 | `ε_(C+ω^ω)` | 17 rows | 0.04 s |
| `wideP` | 18 | `ε_(ω^(C·2))` | itself | 0.9 s |
| `newB 0` | 21 | `ε_(ω^(C·2+1))` | 19 rows | 1.2 s |

- These are the ranks of `low_new`, `stub_ex`, `wideP_in`, `newB_ex`. All 48 sums, products and powers of ordered pairs of the four were written (17 to 36 rows) and read back: each time the term is the one computed, as `opsW_canon` says; comparison agrees with the ranks. Slowest: 25 s (36 rows).
- `newB 1` (23 rows of the block): 3.7 s. A block with an inscribed step of stage 1 (54 rows): 8 s. `selfT 0`, `newT`, `newA`: no answer at depth 3, and they are not in `OrdW`.

## 3. The common class (`WqoYall`)
- `BlkA` = products, powers, self-powers of the blocks of `LeafC` and `WideT`. **`blkA_iff`**: decided on every tape.
- **`OrdA`** = `JointInput WideA`: the leaves of `OrdK` and all tapes over `BlkA`, closed under isolated sums, ω-pointers and unary calls backwards. **`OrdC.toA`, `OrdW.toA`**. **`decOrdA`**: decided for `Valid P`, `Ranked P`.
- **`ordA_ranks`**: the ranks are exactly the ordinals below the height. `ordA_closed`: closed under +, · and power. Both are existence statements. So there is no new rank, only new tapes.
- **`newA_spec`**: `newA` (24 rows, `stubB` times the cone block `pb epsStep 0`) is in `OrdA`, in neither `OrdC` nor `OrdW`; its rank is `zr εF 1`, the rank of `selfT 0` in `OrdK`.
- `cmpJ A f P Q`: by terms of `OrdW`, or by `cmpC`. `cmpJ_spec` (for `AtomsOk epsStep A`): every answer is right. `cmpJ_iff`: some budget answers exactly if both tapes are in `OrdW`, or `cmpC` answers for some budget.

## Not covered
- A name or canonical tape for every tape of `OrdA`; total comparison on `OrdA`, also between `OrdW` and the named tapes. Left out on purpose (entry 13 of `BLOCKED-OPUS56.md`).
- Rows whose base, letters or parts are blocks of `BlkA` that are neither wide nor in `LeafC` (for example a cone block as a letter in a word of `Ww`): not in the class by construction.
- Letters with exponent in `[ε₀, C)`, parts below `C`, two different cuts in one word, uninscribed steps.
- Bounds on running time or on the length of canonical tapes; that canonical tapes are shortest.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoYaudit.lean`, 215 constants, at most `propext`, `Classical.choice`, `Quot.sound`.
