# CROSS-ROOT: the corrections of the fifth audit, and `RoadCrossRootOpsFacts`

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0505-claude-opus56-audit-5-fixes`. The points W1 to W7, U1 to U12 and the overtaken places are those of `../audit-5/NOTE.md`.
**CROSS-ROOT itself stays open.**

## Module `RoadCrossRootOpsFacts` [Lean]
- **`rankP_is_least`**: `RankP` contains 0, ω and the rank of every well-formed attained description, is closed under sum and power, and lies in every such set.
- `mixP_rank : HasRankRaw mixP coreBound`. `mixP_named`: this rank has a name at the epsilon base. Existence; the tool computes no name for `mixP`.
- **`Tool.name_halts`**: for `P` in `OrdK` there is `N` with `(Tool.name f P).isSome` for all `f ≥ N`. No `N` is computed. With `name_sound` the name is right. Only about the existing search of the tool on `OrdK`.
  From `Joint.nameJ_halts` and the new `clauseT_settles`.

## The tool
- **Exit code (W1): the program was changed**, not the text. A tape that is not valid gives 1 with every option.
- Exit codes 0 and 3 (W2), accepted arguments of `--write` (W3), memory (U12): the program does the sensible thing, so README and `usage` were changed. For `--write`, accepting more than the printed form is harmless, since `read as:` shows the term.
- **`Look.Means`** of a tape of the recursive class now has `descT (P.drop 3) = some D`. So `answer_means` alone covers `--cover` (U6).
- Docstrings of `deepen` and of the module `Tool`: all three searches, and `name_halts` (U8).
- `RoadCrossRootToolTerm` needed no change.

## Texts
`scratch/fix.py` has every replacement (old and new text) for LOG.md, `cross-root/README.md`, the tool's README and the notes of product-class, product-table, tree-bound, exposition and tool-3. In the LOG, sentences that later
work has overtaken are kept as history ("at that time"), with the later theorem behind them. The claim file of product-table has one sentence corrected (U11). OpsArith:277 is the one docstring changed outside the tool (U10).

Different from the audit note:
- W1: program instead of text. U1, U2: the texts cite the new module instead of a scratch file. U8: a theorem instead of a sentence that it is missing.
- W2: code 0 is worded as "the question has its answer", with what that is for one tape, two tapes and `--write`.
- `cross-root/README.md`: besides the missing modules there are two new rows, on `OrdC` and on canonical names for `OrdK` (`OpsUnique`).

## Not changed (the docstrings of the first point were corrected later, 083ff69)
- Docstrings in other modules with the same unclear words, since only the tool and OpsArith:277 were released: header of `OpsClass` ("they are the least set", U1), header of `OpsTab` and docstring of `expY_calls` (U4),
  header of `WqoEv` ("visits every part ... once", U5), docstring of `Main.reader_tables` ("the quickest reader so far", U9). All are comments; no statement is concerned.
- The wrong label in `product-table/scratch/M3.lean` (named in the NOTE there). `EXPOSITION.md`. Not on the guide page: `Ops{Nam,Law,NamTape}` and the modules on wider letters `WqoW*`, whose lanes are recent.

## Checks
- `build.sh` of Main, `OpsFacts`, `ToolMain` and the modules over `OpsArith`: EXIT 0 (`scratch/build-summary.log`). No `sorry`, no `native_decide`.
- Axioms of every constant in 19 modules, `OpsFacts` and `OpsArith` included: at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/AxiomsFix.log`). `Reach.log` of the tool made again: nothing changes in its list (one constant more is reached in all).
- [computation] 59 cases, 0 failed, 321 s (`../tape-tool/scratch/tests.log`), nine cases new: `sum-notvalid`, `power-notvalid`, `two-notvalid`, `cover-notvalid`, `omega-N4`, `omega-big`, `sum-fin`, `write-arg`, `write-index`. Round trip: 30 ranks, 0 different.

The eleven corrections in LOG.md were taken into HEAD by the commit of another lane (92a6b7c), which committed the file while they were in the working tree. The replacement at `expY_calls` was reworded once more after `fix.py`.
