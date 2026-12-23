# The tape tool: arithmetic, canonical tapes, typed ranks; Main in three files

Usage, answers and their theorems, times, limits: `../tape-tool/README.md`. Modules: `RoadCrossRootToolTerm` (new), `RoadCrossRootTool`, `RoadCrossRootToolMain`,
`RoadCrossRootMain` with `RoadCrossRootMainClass`, `RoadCrossRootMainJoint`, `RoadCrossRootMainNames` (new).

- **Reader.** `fastD` is now `rdB` (`rdB_eq`), the quickest on my tapes (`scratch/probe1.log`, `probe2.log`). Speed is no aim any more, so nothing else was tuned.
- **New answers.** Canonical tape (`canon_spec`: `canonP`, and `canonZ` on `OrdZ`), `--sum`, `--product`, `--power` (`Op.spec`), `--write TERM` (`write_spec`), and the class `OrdP`
  (`inP_yes`, `inP_no`, `inP_halts`) with a term for the rank. All in `answer_means`.
- **`OrdP`** is asked after `OrdK`. Its reader in the tool is `valPR reader = valP` (`valPR_eq`). The tapes that are only in `OrdP` have no name, so they are not compared with those only in `OrdK`.
- **No limit is the default.** `--limit SECONDS` is an option. The questions run in a process of their own; past `--limit` or `--memory` (default 6 GB) it is ended, and a new one goes on.
- **Main**: 52 theorems (26, 17, 9). New: `shorter_outside`, `reader_all_calls`, `reader_tables`, `tree_of_tape`, `ordZ_rank_set`, `term_written`, `canonZ_sound`, `canonZ_unique`, `arithmetic`,
  `arithmetic_in`, `product_rank`, `power_rank`. `OrdP` is not in Main.
- **Fourth audit**: A1, A3, A6 in the tool and its README; A2, A6, A7, S7 in `lanes/main/cross-root/README.md`; A6, A11 in Main.
- **Not proved**: reading and writing text. `../tape-tool/tests/roundtrip.sh` types every printed rank again and gets the same tape (`../tape-tool/scratch/roundtrip.log`).
- **Double names** in the committed modules (`scratch/dups.txt`; names made by Lean itself left out): `slot4` (`WqoForm`, `UniqPat`), which does no harm, since Main imports both and compiles;
  and, new, the definition `rowE` (`WqoEv`, `SameRank`). Main has `WqoEv`, so `SameRank` and `SameLex` cannot be imported together with it (tried: "environment already contains") until one `rowE` is renamed. Both modules
  belong to other agents, so nothing was changed.

`scratch/`: `Probe*.lean` (times of single programs), `MainAxioms.lean`, `Sig.lean` (statements of the new theorems in Main), `long.log` (long tapes), `build-summary.log`, `edits/` (superseded copies, not committed).
