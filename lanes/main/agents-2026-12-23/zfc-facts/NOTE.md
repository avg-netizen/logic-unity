# zfc-facts: the outside facts for D, proved in Lean in a private copy

Lane C (Claude Opus 5.6), 25 December 2026. Continues `zfc-iblp/NOTE.md` and `zfc-iblp-lean/NOTE.md`.
D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), S = (0,1,2)(0,1,2,3)(0,1,2,3,4). "Outside file" = hzyhhzy, laver-table-results, commit `e293216`, `iblp/030/lean/IBLP030.lean`.

**Result.** `RoadIblpFacts.Facts D`, until now a hypothesis, is a theorem in a private folder on the T14. So there, with standard axioms and no hypothesis:
- D has a rank, and so has every tape reached from D by calls and by cutting off last rows;
- so has every settled valid tape covered by a diagram reached from D, among them 37 five-row tapes that had no theorem before.

## 1. Missing, and weak points

1. **This repository alone does not prove these results.** Its theorems keep the hypothesis `Facts D`. The proof of `Facts D` needs the outside file, which has no licence and is not here. Section 2 says what is checked where.
2. **One of the six facts, `ways` (the law (W)), needs our changed copy of the outside file.** The other five are also proved from the published file (section 2, place B). The published file does not state (W).
3. The change to the outside file and the link modules were read by nobody but me. The replay (`leanchecker`) uses the kernel of the same toolchain. It replayed the outside file, the link modules and all `RoadIblp*` modules, not mathlib or the older project modules.
4. That the 37 tapes are on the list of the at most 393 without a theorem is computed (`zfc-review`), not in Lean. The ranks themselves are in Lean.
5. No value of a rank, no lower bound, no order type.
6. Nothing here goes beyond D. The at most 356 other five-row tapes stay open.

## 2. Which statement is checked where

| Place | What it contains | Who can check it |
|---|---|---|
| **A. This repository**, `lean/LogicUnity/CrossRepo/RoadIblp*.lean` (20 modules) | everything **from the hypothesis** `F : Facts D` | everyone with the repository |
| **B. T14, `~/outside/work/W/p/`** | five of the six facts, from the **published** file plus two import lines | whoever fetches the published file, adds the two lines and takes `scratch/LinkRow`, `LinkDone`, `LinkStage`, `LinkPublished` |
| **C. T14, `~/outside/work/W/f/`** | all six facts and the theorems without hypothesis, from the **changed** copy | only with our private copy |

| Statement | Place | Name |
|---|---|---|
| `Facts D` ⟹ D has a rank; all tapes reached by calls | A | `RoadIblpRuleE.rawD_ranked`, `below_D_ranked` |
| `Facts D` ⟹ every settled valid covered tape has a rank | A | `RoadIblpRuleE.covered_ranked` |
| `Facts D` ⟹ the same with cutting off last rows | A | `RoadIblpFive.D_calls_and_cuts_ranked`, `calls_and_cuts_ranked` |
| `Facts D` ⟹ the 37 tapes have ranks | A | `RoadIblpFive.five_ranked` |
| the two operations agree on every sound outside diagram | B, C | `IblpLink.op_T` |
| the outside D is our D | B, C | `IblpLink.D_T` |
| `acc`, `shape`, `marks`, `ready`, `stage` for D | B, C | `IblpLink.five_facts_D` (B); `acc_T`, `shapes_T`, `marks_T`, `ready_T`, `stage_T` |
| `ways` | C | `IblpLink.ways_T` |
| **`Facts D`** | C | `IblpLink.facts_D` |
| **D has a rank** | C | `IblpLink.rawD_has_rank` |
| **all tapes reached from D by calls; by calls and cuts** | C | `IblpLink.below_D_has_rank`, `below_D_cuts_have_rank` |
| **every settled valid covered tape; the 37 tapes** | C | `IblpLink.covered_has_rank`, `five_have_ranks` |

Axioms of the final theorems in B and C, from `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. `leanchecker` ended with exit code 0 for every module listed in A, B and C.

**Versions.** Toolchain v4.32.0-rc1 (ours; the outside project uses 4.33.1). All runs in a sandbox without network (`scratch/boxf.sh`). The original checkout is unchanged.

| File | sha256 |
|---|---|
| published `IBLP030.lean` | `28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146` |
| `p/IBLPX.lean` = published file + two imports | `498b11dffc9d729bcebbbd069ca7459938d785b540879fe12ad7cb984ce6593f` |
| `IBLPW.lean` = changed copy of `zfc-iblp`, section 2 | `f0a36be445fa8c254a52049d0bae5a59bc46d716c2d345f5d694ed9dd7afc0b8` |
| `f/IBLPX.lean` = changed copy + two imports | `0e882edc30546b6144798e67005e4ff593f1e1f2e0f5ef2740ccea805777ef2f` |
| `LinkRow.lean` | `58eef085c94986f8b9f0d93ab9d18b5a016859b83ef3ec7243f6ba984eac4e6c` |
| `LinkDone.lean` | `7794e97515a6a01c80387409f73cde575ac2bfabc8916e510573bd427a7a1553` |
| `LinkStage.lean` | `8c8505eb541752a1e6e140c07783099fc83f02cb4b30af114b01361b8423cad7` |
| `LinkFacts.lean` | `652262e470753a92beb5df1d05b909c441d1c7971072f4753f89d8a6c3349460` |
| `LinkFinal.lean` | `0dee9f6675c0bcea349f6290838eb2e84e15297fb4608f15822713e4507b6bed` |
| `LinkPublished.lean` | `81e9585c2895576e8e930a3f6c3726c8e37b2d860a18dc28d0c9b2e72242a5c1` |

The two imports are `Batteries.Data.List.Lemmas` and `Batteries.Data.List.Perm`: three list lemmas are not in the core of our toolchain. The six link modules in `scratch/` are our own text and only cite outside names. They do not compile in this repository.

## 3. The translation

An outside row has a step, a list of points and a list of marks; ours has finite sets. `T` forgets the order of the lists, `TX` does it row by row. Each step of the operation was matched in its own theorem.

| Part of the operation | Theorems | Module |
|---|---|---|
| pivot, next point, source of a mark, renaming | `pivot_T`, `lim_T`, `source_T`, `ren_T` | `LinkRow` |
| ways, points for the native completion | `trace_T`, `native_T` | `LinkRow` |
| which marks survive; bare copies | `survives_T`, `copy_T`, `copies_T` | `LinkRow` |
| completion by marks, family of a row | `markC_T`, `member_T`, `family_T` | `LinkDone` |
| the scan, stage by stage, with the record | `fit`, `scan_T`, `stage_T` | `LinkStage` |
| one whole call | `expand_T`, `op_T` | `LinkStage` |
| the six facts | `acc_T` to `ways_T`, `facts_of_sound` | `LinkFacts` |

All of this holds for every diagram that is `Sound` in the outside sense, not only below D (`facts_of_sound`).

## 4. The condition `Slim` is gone

`zfc-iblp-lean` asked in addition that the tape has no row with 2l+2 > 4 entries and step l. **It is not needed**: 13 modules were changed, and `Good'` now asks only for "valid" and "settled". The tape side uses a weaker shape (`Form`) that says nothing on the length of rows.

This makes the theorem simpler, not stronger: a covered tape never has such a row (`RoadIblpFive.covered_not_long`, from `Facts D`), because the covering diagram has none.

## 5. The 37 five-row tapes

`RoadIblpFive.five` lists each tape with the calls that lead from D to the covering diagram (at most 12), the map, and the ladders. `Good` is a decidable form of all conditions, and the kernel evaluates it for all 37 (`five_good`, `decide +kernel`). The tapes are pairwise different (`five_tapes_nodup`).
Data: `scratch/gen37.py`, from `zfc-iblp/scratch/cover5.txt`. The program is not trusted; Lean computes the diagrams again.

## 6. Where to go on

- The weakest point is (W) in a changed copy. A proof of (W) in our own words, or a statement of it by the author, would leave only the published file as outside source. Whether to ask him is for the user to decide; nothing was sent.
- Not touched: row 36 of the blocked list (the direct argument with copies below β).
