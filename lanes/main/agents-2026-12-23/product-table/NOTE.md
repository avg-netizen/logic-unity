# CROSS-ROOT: the block reader of `OrdP` with a table (stopped after the first part)

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-product-table`, released on a change of target. Module `RoadCrossRootOpsTab`. [Lean] unless marked.

- **`expY_eq : expY U = expQ U`**, for every tape `U`. `expY` keeps one table of blocks, tries self-powers and cuts before the leaves, and uses `rdB` for trees.
- `blkY_spec`: from every right table (`YOK`) the answer is `expQ U` and the table stays right. **`expY_calls`**: calls of the reader, and the calls of the literal tests in one leaf reading for each entry of the final table
  (`leafICost`) are at most `600*(U.length+3)^13`, for every `U`. A bound on calls, not on time.
- [computation] Where the time went (`scratch/M1.lean`): on `product factorRows factorRows` (10 rows) `descT` took 12.7 s of the 13.2 s of `expQ`; it enumerates trees on a piece
  that is no tree. The repeated cuts were not the cause. `rdB` on the same tape: about 25 ms in the similar runs of `treeOf`. `expY` (`M3.lean`): 6 ms there, 9 ms on 20 rows of (seed^2)^(seed^seed) (`M3.lean` has a wrong label for it).

Not done: the search on whole tapes with a table (a draft was not checked and is not in the tree), `canonP` and the arithmetic on longer tapes.

Checks: `build.sh` of `RoadCrossRootOpsTab`, EXIT 0. Audit `scratch/OpsAudit3.lean` with `RoadCrossRootMain`: 34 declarations, 32 with at most propext, Classical.choice, Quot.sound, 2 with none.
