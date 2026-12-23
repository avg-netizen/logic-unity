# CROSS-ROOT, thirteenth audit: runs, sequences at epsilon numbers, rows as a norm; exposition and main theorems

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-13`. Read: commits 194af89 (`run-index`), 2c567d9 (`eps-seq`), baa6de5 (`row-norm`), texts against Lean statements; b65b464 (`outside-2`), wording only.
**Result.** No statement is empty or false. Eight places in the texts said more than the Lean statement, or something else; they are corrected. One of them hid a real gap: the fixed points `z_m` are not all fixed points of ε. **CROSS-ROOT stays open.**

## 1. Sentences corrected
| Where | What it said | What is so |
|---|---|---|
| eps-seq, note, LOG, README: `fs_eps_up`, `walk_cover` | "above a fixed point of ε", up to the next one | only above `z_m = zr m`, `m` a natural number, `z_0 = C`. The next fixed point after `z_m` lies below `z_(m+1)`: `fix_between` [Lean, new, `RoadCrossRootWqoEgap`]. So the indices from it up to `z_(m+1)` are not covered; this is now in the list "Not covered" |
| eps-seq, LOG: `core_om`, `point_om` | the calls are "in `OrdW` and not in `OrdP`", "not in `OrdW`" | the statements are about their ranks: ranks that occur in `OrdW` and not in `OrdP`; ranks that do not occur in `OrdW`. That the calls themselves are in `OrdW` is not stated |
| eps-seq, note: `Frame.lim`, `Frame.succ` | one hypothesis on chain cones | a second one: the block with the letters lies in a chain cone too (`Frame.low`) |
| run-index, note: `e = 1` | `F_2 k` is larger than `k + 2^(k+1)` "for `k ≥ 2`" | for `k ≥ 1` (7 against 5). So nothing with the index `e+1` is proved from below at `e = 1` |
| run-index, LOG | "the largest rank below ε₀ with L rows", "the longest run over all tapes" | tapes of the chain cones; "run" is the counter at the end, with the start in it |
| row-norm, note: starting points | "the best ones that depend on `N(v)` only" | true of the bound in `lt_norm`, not of `log₂ N(v)` in `lt_log`: for `N(v) = 2^j`, `2^j+1` already `j-1` is enough |
| row-norm, note: `longest_norm` | `longest_name` and `longest_fast` hold | the first, and of the second the upper bound only |
| outside-2, note | the search "does not end" | it did not finish within the limits (depth 24, 90 s) |

## 2. The questions of the task
- **Which steps count.** `runK t d P r k` is the counter at the end, started with `k`: rule 3 adds 1, rule 4 adds `d`, the rules 2 and 5 add `t`. `run_index`: `runK 1 1`, six iterates of `F_(e+1)` at `max k |P|`, `e ≥ 1`. `run_index_low`: already `runK 0 0`, for `e ≥ 2`, all ranks with leading exponent `e`. `longest_tower`: `runK 1 1`. `longest_name`, `longest_norm`: `runK 0 0`.
- **Canonical tapes against `fs`.** `idx_*`, `seqE_call`, `seqD_call`, `seqZ_call` are about the calls of one tape, the canonical one; `fs_eps_*` about every limit tape of the rank in a chain cone. They differ at `ε_(ω^ω)`: `ε_(ω^N)` against `ε_(ω^(N-1))`. The texts keep them apart.
- **The thresholds.** `2^(n+1)+2` is for `v ≤ u[n]` (`norm_le`, sharp by `norm_sharp`), `2^(n+1)+1` for the strict order of the functions (`lt_norm`, sharp for each of the three; for `F` with `n ≥ 1`). `log₂` is rounded down (`Nat.log`).
- **Empty statements.** None. Every name has a tape (`leastT_rank`), so the statements on tapes of a rank and on `longest` speak of something; at every rank `ω^e` there are the literal tapes of `run_chainN`. `seed_out` gives a number by existence only, as the texts say.
- **outside-2.** The numbers agree with each other, and 50490 outside / 69306 not known come out again from the class files and `final5.txt` with a program of my own (`scratch/update2.py`, `update2.log`).

## 3. What was added
- `RoadCrossRootMainMore`: 15 theorems, now 32, in all 85. Sequences at ε₀, below ε_(ω^ω) and at it; the index of runs, the longest run; `rows_least_name`, `order_start`, `sequence_rows`; the numbers of valid tapes, the least tape outside, beginnings outside; `flat_least`, `lower_third`, `lower_one` with all hypotheses.
- `EXPOSITION.md`: sections 4, 5 and 7 rewritten in part, details in B.8, D, E, F. Section 5 still said that no number is known from which on the functions are ordered; `lt_log` gives one. Main text: about 4900 words without tables and examples, 5230 with them. Each open point of section 7 was compared with LOG and the open list; the points on least length, fundamental sequences and tapes outside are new or changed.
- `README.md`: rows for the lower bound, the norm, the runs; names in Main for eleven more rows; the list of modules that Main does not import computed again.

## Checks
`build.sh` on `RoadCrossRootMain`, `RoadCrossRootWqoEgap` and the seven `Plain*` modules that import Main: 6513 jobs, EXIT 0. `scratch/Axioms13.lean`: the 85 main theorems and `fix_between`, only propext, Classical.choice, Quot.sound. Every name in brackets in `EXPOSITION.md` was looked up; the two descriptions behind `core_om`, `point_om` are attained (`scratch/AttEx.lean`).

## Not covered
Proofs were not read. The computations of the four notes were not repeated, apart from the six-row counts. The lanes class-map, eps-seq-2, natural-sum, row-count: `EXPOSITION.md` does not use them.
