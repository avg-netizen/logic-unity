# The tape tool with the fast reader; later results in Main

Usage, answers and their theorems, times, limits: `../tape-tool/README.md`. Modules: `RoadCrossRootTool`, `RoadCrossRootToolMain` (new, no theorems), `RoadCrossRootMain`.

- **Reader.** `fastD` = class test on the normal form with budget 60, then `readD`; `fastD_eq : fastD U = descT U`. `readD` alone needs more than 6 s for `letT`; the class test
  alone is no complete "no". Following the definitions from the main program, `descT`, `canonF`, `canonS`, `cov`, `askF`, `leafK` are not reached (`../tape-tool/scratch/Reach.log`).
- **Shortest tape** of the class (`look_short`), `OrdZ` and `OrdK` after a "no" or a time limit, names and comparison by names (`names_spec`).
- **Main**: 40 theorems. New: shortest tape (3), reader (2), finer order (2), one normal form for all trees, forced markers, amounts. `ordZ_decided` and `ordK_decided` are replaced by
  statements about the searches: they end on valid ranked tapes, and "yes" and "no" are right on every tape.
- **Third audit**: A1, A5, A6 in Main; A2, A3, A8 to A11 in the tool (A8: `deepen` in `RoadCrossRootToolMain`; A11: the old sentence is gone, the source column names only
  `sum_is`, `sum_between`); A1, A6, S3, S5, S6 in `lanes/main/cross-root/README.md`.
- **Still slow** [computation, `scratch/long.log`]: first 33 rows of `mix`: `OrdZ` no after 36 s, `OrdK` not in 60 s; first 48 rows: 19, 19, 36 s; `big` (173 rows): nothing in 60 s each.

`scratch/`: `Probe.lean` (times of single programs), `MainAxioms.lean`, `Main.lean` (source), `batch.txt`, `dups*.txt`, `build-summary.log`.
