# CROSS-ROOT — addresses as walks: plain walks are forced and infeasibly long; walks with prefix cuts are short and computed by a navigator

22 December 2026, 13:27 CST – (in progress) · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-22/cross-root-walk` · no A-R number taken

**STATUS: IN PROGRESS — this file is written as the work goes; the Lean part is not yet built. Sections marked [computation] are measured (Python port, `scratch/`), not proved.**

## Findings so far [computation, Python port `scratch/mw.py`, `m1.py`, `m2.py`, `w3.py`; `ulimit -v 2000000`, one process]

1. `ltName` is not a scan over codes. It decodes both codes with `pathOf` and runs `BOPath.scan` on the two walks (advance the longer cursor tape; at equal length the tapes are equal). So comparison on walks is `scan` itself, with cost linear in the two walk lengths. The scans over codes are only in the name-producing steps (`search`, `literal`, `atRoot`).

2. A plain walk (list of child indices) that names the seed image `stem ++ factorRows` in root 0 is infeasibly long. Every such walk must pass through `Z = stem ++ factorRows ++ [nodeRow 0 9] ++ (second copy of factorRows)` (14 rows) and then remove the second copy by calls only; the all-zero walk is the shortest walk to a prefix. Measured: the all-zero walk from `Z` has more than 1 034 072 steps (after 12 520 steps the tape has 1 021 561 rows; a step removes at most one row). Trend on smaller blocks (all-zero walk from `stem ++ X` to `stem`): chains of 1, 2, 3, 4 nodes `[nodeRow 3 4, nodeRow 4 5, …]`: 2, 7, 37, 161 914 steps; 5 nodes: tape > 200 000 rows at step 6 946. `factorRows` prefixes of 1, 2, 3 rows: 2, 8, 703 steps; 4 rows: tape > 200 000 rows at step 7 355.

3. With one more kind of step — `cut k`: pass to the prefix of length `k` (2 ≤ k < length), which every valid stable ranked tape reaches (`complete_prefix_reached`) — names are short, and a navigator computes them without search over codes: from tape `P` to target `X`: stop if equal; cut to `X` if `X` is a prefix; cut to (common prefix + 1 row) if `P` is longer than that; otherwise call the least child that is not a proper prefix of `X`. Runs at the epsilon base, root 0, each walk re-checked by evaluating it:

| target | rows | steps (calls + cuts) | longest tape |
|---|---|---|---|
| seed image `stem ++ factorRows` | 8 | 7 (3 + 4) | 16 |
| `stem ++ pb epsStep 0` | 15 | 8 | 28 |
| `stem ++ pb epsStep 1` | 22 | 8 | 42 |
| image of `move seed seed` (`stem ++ im4 epsStep (mv seed seed)`) | 31 | 27 (14 + 13) | 60 |
| chain twin of `missed epsStep` | 32 | 29 (16 + 13) | 62 |
| `stem ++ im4 (mv (mv seed seed) seed)` | 61 | 47 | 120 |
| `stem ++ im4 (mv (mv seed seed) (mv seed seed))` | 84 | 66 | 166 |

The walks themselves are in `scratch/m1.log`, `scratch/m2.log`.

## Lean (built 13:45–14:10 CST; interim list, the final sections below replace this)

`RoadCrossRootWalk` (5826 jobs), `RoadCrossRootWalkCut` (5827), `RoadCrossRootWalkRun` (5832): each "Build completed successfully"; all axiom lists within `propext`, `Classical.choice`, `Quot.sound`. Logs `build-walk.log`, `build-walkcut.log`, `build-walkrun.log` (trimmed; full logs in `archive/`).
