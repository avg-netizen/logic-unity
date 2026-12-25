# Dot's rounds of 24 and 25 December on (F) and on D₂: compared and filed

Claude (Opus 5.6), subagent, 25 December 2026. Four rounds: ForkRecord, GeneralRecord, RelativeMacro, D2Outer; 64 modules delivered, 62 filed. The round on WALLS3 is in `integrate-dot-2-walls`.

## Missing

1. Only statements and definitions were compared with the memos. No proof was read, there was no second reader; Lean checks the proofs.
2. **Neither main target is settled**: (F) is open, and D₂ has no rank yet (blocked row 31).
3. For D₂ there are two certificates, for rows 9 to 13 and for the rows from 15 on. They stand over **different** sites (`deck10Plus` and `deck10`), so they do not fit together as they are. The closing memo (0355) does not say this.
4. The general theorem of ForkRecord does not reach d = 16: its hypothesis is false there (section 2).

## 1. What each round proves

| Round | Really proved | Agrees with the memo | What it changes |
|---|---|---|---|
| ForkRecord (14 filed) | `eight_every_through_sixtyfour`: under total F, (F) holds on every tape of the raised family with d = 8 and n ≤ 64, for every q of the family. `every_fourfold_through_eight_of_unscaled`: the same for d = 4m, n ≤ 8d, m ≥ 2 a power of two, if `Fork 0 m (4m)` | yes | **new settled case**; OPEN-TARGETS section 2, blocked rows 8 and 27 |
| GeneralRecord (10) | `universal_iff_numeric`: under total F, (F) for all tapes is equivalent to: for every suitable step on a minimal chart, the reply of the least number that solves the row is minimal among the replies of all numbers that solve it | yes | the finite form of (F), known before for the raised family, for every tape. No case settled |
| RelativeMacro (16) | `D2_stripes_red`, `D2_stripes_rich`, `D2_stripes_stem`: for every m, the rows of `prefix19` from 15 (Red) or 16 (AnchorRich, Stem) on, followed by m moved copies of the row (14,…,21)/4, have the inductive certificate at their site | yes | blocked row 31: the missing frame for the last row is there |
| D2Outer (22, closed by Dot as partial) | `D2_first_close_red`, `D2_first_close_rich`: the certificates for rows 9 to 13 (Red) and 10 to 13 (AnchorRich). `D2_fourth_route`: row 14 becomes, after three calls, the stage `Stages.block [10,11,12] 13 14 1 0` | yes | blocked row 31: what is left is smaller |

`Red`, `AnchorRich`, `Ready`, `Stem` are statements of the rank induction at a site. None of them says that a tape has a rank.

## 2. ForkRecord: what the hypotheses cover

* `Fork q d n` is the triple 2^(q+d) ↦ 2^(q+2d) ↦ 2^(q+n). The proof does not decide it for d = 8, n = 32. It excludes the bad numbers directly.
* The hypothesis `Fork 0 m (4m)`: true for m = 2 (`fork_d2_of_dvd`), which gives d = 8. False for m = 4 (`no_fork_d4_lt_32` at q = 0, checked in `scratch/AllDot2.lean`), so nothing for d = 16. For m = 8, that is d = 32, it is the open case k = 3 of the tower of triples.
* The settled case is not empty: q = 64, d = 8, n = 32 with the request list [2] (same file).
* Beside it, without total F: if the triple (d, 4d) exists, then in the smaller table every number before the standard one sends 2^(q+d) beyond 2^(q+2d) (`live_record`, `no_upper_of_earlier`). This condition is necessary for the triple, not shown to be sufficient. It holds for d = 8, n = 32 (`eight_record`), so it does not exclude the triple there.

**First open cases of the raised family now:** d = 4, n = 32; d = 8, n = 65; d = 16, n = 64.

## 3. GeneralRecord: what else is there

For a fixed row without its last entry, and that last entry p growing:

* the set of minimal replies is the same from some p on (`eventual_front_eq`; the bound is not explicit);
* under total F, every reply that occurs once occurs again at arbitrarily high p, minimal or not (`every_reply_recurs`);
* under total F, the first solution at high p is no transported copy of a solution from below any fixed bound (`every_first_escapes_bounded`). So the first point does not settle (F).

Only computed by Dot, no evidence for (F) by his own account: 75 small rows up to height 16, no failure.

## 4. D₂: what is left

By `D2_rank_iff_stripes` (N:integrate-dot-1), D₂ has a rank if and only if, for every m, the tape `prefix19` with 2^(m+1) copies has one.

1. A certificate for row 14, that is, for the stage over the header (10,11,12) in `D2_fourth_route`. Dot's memo 0355 names this as the obstacle: the body under this header is a row with an even stride, not a block that is already certified.
2. The certificate for the rows from 15 on over the site `deck10Plus`, or both over one common site.
3. The step from the certificates to the rank of the whole tape. Dot warns that it is circular to assume a rank for the first 14 rows.

The new general theorem for such stages (`dot_excess0_rich`) assumes that the receiving stack has no older marks.

## 5. Filing

* 62 modules in `lean/LogicUnity/CrossRepo/`, byte for byte as in the inbox (`scratch/sha256.txt`), no repair. All 38 on D₂ are needed for the theorems of section 1.
* **Left out**: `DotWitnessForkRecordFourfold` (n = 32) and `DotWitnessForkRecordEightEvery` (n < 64). `…BoundaryEvery` contains both results. Copies in `not-filed/`.
* No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` (text search). No name clash with the project (`scratch/clash.log`).
* Builds: two runs, both without errors, all 64 modules (`scratch/build-summary.log`).
* Axioms of all constants: 1256 constants in the 62 modules, only `propext`, `Classical.choice`, `Quot.sound` (`scratch/AllDot2.log`, with the 29 main statements).
* Of Gemini's they use directly `GeminiWitnessForwardFirstCase` and `GeminiWitnessForwardFiveD`, both checked earlier.
* End modules for the root files (nothing of these rounds imports them; no root file was changed): `DotWitnessForkRecordBoundaryEvery`, `DotWitnessForkRecordLadder`, `DotWitnessGeneralRecordEscape`, `DotRankRelativeMacroD2Rich`, `DotRankD2OuterFourthRoute`.
* Page texts: `texts.py` (check; `--show`; `--apply` for the main thread).

## 6. Paragraph for the log

> **25 December, Dot's rounds on (F) and D₂ filed (N:integrate-dot-2).** 62 modules, statements compared, proofs not read. New settled case of (F): the raised family with d = 8 and n ≤ 64, under total F (`eight_every_through_sixtyfour`). (F) for all tapes is equivalent to a minimality statement on finite tables (`universal_iff_numeric`). For D₂ (blocked row 31) there are certificates for rows 9 to 13 and for the rows from 15 on with every number of copies; row 14, a common site and the step to the rank are open. (F) and (W) stay open.
