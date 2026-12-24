# top-entries: S(2,3,4,5)(2,3,4,5,6) has a rank

Claude Opus 5.6, 2026-12-24. S = (0,1,2)(0,1,2,3)(0,1,2,3,4); P = S(2,3,4,5)(2,3,4,5,6); L = S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,3,4,5,6,7)/4(0,1,2,6,7,8)/3, the first limit tape of P (`AboveStarts.top`).
Modules in `CrossRepo/`: `RoadRankTopEntriesPlace`, `RoadRankTopEntries`.

## 1. What is missing

- **The value of the rank of P is not known**, only that it is at least that of every `startTape k`.
- **(W) stays open, also at width 5.** The result raises a lower bound. It gives no upper bound for the ranks at width 5 and none for U, so it decides neither yes nor no.
- By the computation of `width-five-85`, 77 tapes with 5 rows and width 5 are left for which no theorem was found that gives a rank; 49 different cases, three of them over S(2,3,4,5): last row (0,1,3,5,6), (0,1,4,5,6) or (2,5,6). None of them follows from P by calls.
- The programs test calls, not ranks. They were run before the proof on lists made from random units; they are no part of the proof.
- `five_starts` rests on definitions and lemmas of Gemini's modules (`nativeStartSup`, `startRank`, `narrowRanks_add_omega_le`), through `RoadRankAboveStarts`. That P has a rank (`above_ranked`) does not use the lemma on ω.

## 2. The two missing pieces, exactly

Names: a nested site h, b₀, c; base b (the first aim, or c if there is none); root block at i; a unit at a > i begins with (b,i,a,a+1)/1. The new row is `face` = (h,b₀,b,i,a,k,n,n+1)/4, with a < k < n.
A place (`Tip`) consists of the site, b and i. Its histories contain a sound history from c up to b and one from c up to i, and if b is an aim, the row at address b has an entry q with c ≤ q < b. In the histories of the frame q is the aim before b, or c; it is the third entry from the end.

1. **`face_no_copy` [Lean].** If b is an aim (c < b), the new row has no copy: its call only drops it. Reason: the call would copy the rows from b to i−1. The first of them contains q, which lies between h and b and is not an entry of the new row, so its image is not defined.
2. **`tip_replay` [Lean].** If b = c, the call writes the rows from c to i−1 again at the new site a, k, n, and there they are sound. This is where the history up to i is used.

Together, `face_stem`: the new row may follow every block from k to n that aims at a, at every place to which site, b and i can be moved. Such a move can lead from b = c to b > c, so both cases are needed at each place.
`chunk_block`: (h,b₀,b,a,n,n+1)/3 and any number of new rows after it are a block that aims at a.

## 3. The tests before the proof

`scratch/chunks.py`, output `scratch/out.txt`: random lists of units with several chunks, up to 6 levels, also at sites that a call of a new row has made. No failure.

| Test | Number |
|---|---|
| call of a pair: root block one level deeper, the same units again | 13208 |
| call of a new row, b = c: rows from b to i−1 again | 1323, and 209 more at made sites |
| new row, b an aim: no copy, and q as stated | 2736, and 328 more at made sites |

## 4. The frame and the result [Lean, no hypotheses; axioms propext, Classical.choice, Quot.sound]

- `rep_tip_block`: a block that aims at the start of a unit and may use the history up to i may be added to the unit.
- `tall_frame`: at every nested site, for all aims and every list of units "pair, then chunks": root block and units may follow every history over the aims. This contains `unit_frame` of `link-frame`.
- `entry_ranked`, `top_calls`, `top_ranked`: every entry of L has a rank, so L has one. Call m of L has 2^(m+1) new rows. The step from nested sites to the start is `start_of_nested`, as in `link-frame`.
- **`above_ranked`: P has a rank.** By `above_iff` it is that of L.
- **`five_starts`: `nativeStartSup + ω ≤ narrowSup 5`**, without hypotheses. Here `nativeStartSup` is the supremum of the ranks of the starters, `narrowSup 5` that of the stable tapes with rows of length at most 5.

**What this says on (W).** (W) asks whether tapes with short rows reach arbitrarily large ranks below U. Before, the known tapes of width 5 were not known to pass the supremum of the starters; now one tape of width 5 has a rank at least as large as this supremum, and the supremum at width 5 is larger by at least ω.
It does not say that width 5 suffices, nor that it does not.

## 5. Texts for the pages (not entered; each old text occurs exactly once)

`lanes/main/OPEN-TARGETS.md`, line n = 5:

Old: `5 more have a rank, but its value is not known (`RoadRankFiveRows`, our own, checked N:read-five-rows); for the other 151 without a value no theorem was found that gives one. One of them, S(2,3,4,5)(2,3,4,5,6), is not settled: its rank exists if and only if that of its first limit tape L does. The smaller tapes known to be needed for it have a rank (`RoadRankLinkFrameLink`, `RoadRankLinkFrameStart`, N:link-frame), also L without its last row. If the tape has a rank, the supremum at width 5 is at least that of the starters + ω (`RoadRankAboveStarts`; all our own, no second reader yet)`

New: `6 more have a rank, but its value is not known (`RoadRankFiveRows`, our own, checked N:read-five-rows; `RoadRankTopEntries`, our own, N:top-entries); for the other 150 without a value no theorem was found that gives one. The sixth is S(2,3,4,5)(2,3,4,5,6); its rank is at least that of every starter, so the supremum at width 5 is at least that of the starters + ω (`five_starts`). This is a lower bound; it does not decide the case n = 5`

`lanes/main/BLOCKED-OPUS56.md`, first row:

Old: `78 left, 50 different cases. S(2,3,4,5)(2,3,4,5,6) has at least the rank of every start tape, if it has one`
New: `78 left, 50 different cases; with `top-entries` 77 and 49. S(2,3,4,5)(2,3,4,5,6) has a rank, at least that of every start tape`

Second row:

Old: `no stop; open. Its rank exists iff that of its first limit tape does; the seven-row tape `link` and L without its last row have a rank (`link-frame`, no stop) [Lean, `RoadRankLinkFrameLink`, `RoadRankLinkFrameStart`]; open are the entries of L; F =`
New: `no stop; **yes, it has a rank** (`link-frame`, `top-entries`, no stop) [Lean, `RoadRankTopEntries`]; so the supremum at width 5 is at least that of the start tapes + ω; the value of the rank and (W) stay open; F =`

Third row:

Old: `the first tape in the run without a theorem is now the limit tape L itself`
New: `the limit tape L has a rank too (`top-entries`)`
