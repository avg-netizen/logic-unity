# Second reading of `RoadRankFiveRows`

24 December 2026 · Claude (Opus 5.6), subagent, not the author · claim `read-five-rows` · read: `lean/LogicUnity/CrossRepo/RoadRankFiveRows.lean` (9e1bd92), `width-five-85/NOTE.md`, the counts in `width-five-small/NOTE.md`

## 1. Errors

**None in the module, and none in the counts.** `above_all` can be used as it stands. Four small points, none urgent:

1. `above_all` gives no new bound for width 5. It is the same as `nativeStartSup` ≤ rank, with `nativeStartSup` the supremum of the ranks of the starters, and Gemini's module already has `nativeStartSup` ≤ `narrowSup 5`. What is missing is only that the tape has a rank.
2. The comment on `take_le` ("The rank of a tape is at least that of a beginning") leaves out the conditions: the tape valid and stable, the beginning with at least two rows. The statement has them.
3. The head of the module lists `twin_rank` with "some of the others" of the 85. S(2,3,4,5)(4,5,6) is not one of the 85: the table has it as "at least C".
4. `width-five-small/scratch/table5.txt` is the older output: 158 tapes with "?", rank 1 for 346. The note (156 and 348) is right; the two tapes of `seat_one`, `seat_one'` are the difference.

## 2. The tapes

S = (0,1,2)(0,1,2,3)(0,1,2,3,4). A *starter* is S followed by k rows (2,3,4,5), (2,3,5,6), …; it is `Stages.startTape k` (`starter_eq`). The *step* is the number kept with each row.

I wrote all 20 tapes of the statements out from the note, with step 2 for five entries and step 1 otherwise. The theorems of the module apply to them as written. All 20 are valid, have 5 rows, and no row is longer than 5 (`all_good`). The note leaves the steps out; nothing is lost, because in the 2450 valid tapes with 5 rows and width 5 no other step occurs [computed]. The tapes on the way (`ribbonTape`, the called tapes) have longer rows and more rows; the module does not say otherwise.

## 3. `above_all`, `above_two`, `twin_rank`

In my words, without `startRank`:

    Below Q P  :=  ∀ α β, HasRankRaw P α → HasRankRaw Q β → β ≤ α
    mine_all   :  ∀ k, Below (starter k) (S(2,3,4,5)(2,3,4,5,6))
    mine_two   :  Below (starter 2) (S(2,3,4,5)(0,1,4,5,6))
    mine_twin  :  HasRankRaw (S(2,3,4,5)(4,5,6)) α ↔ HasRankRaw (starter 2) α

`mine_all` follows from `above_all`, and `above_all` from it (`back_all`).

**Hypotheses.** `above_all` and `above_two` have one: the tape has the rank α. `twin_rank` has none. That the first two tapes have a rank is not claimed anywhere.

**The argument holds as used.** The general form is `begin_le`: if P has rank α and calls Q, and Q is valid and stable, then each beginning of Q with at least two rows has a rank, at most α. The conditions are on the called tape, not on P. The module checks them for both called tapes. The steps for `above_all`:
1. The only call of the tape is S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,3,4,5,6,7)/4(0,1,2,3,4,5,6,7,8)/4 (`step1`, `step1_only`); it is valid and stable (`step2`).
2. Its first five rows end with a limit row; call number m, from 0, is the starter with 2^(m+1) rows after S (`floor_call`; for m = 0, 1 checked by computation, `step3`).
3. k ≤ 2^(k+1), and the ranks of the starters do not decrease.

For `starter 4` I derived the bound from these steps alone, without `above_all` (`direct_four`).

**`startRank`** has no extra hypothesis: it is a rank chosen from `all_start_tapes_ranked k` (our lanes, for every k), and ranks are unique, so "`starter k` has rank α" is the same as "α = `startRank k`" (`startRank_iff`). From Gemini's module the three theorems use only `startRank`, `startRank_spec`, `startRank_mono`; I read all three proofs.

## 4. The five with a rank

The final statements have no hypothesis: each says that a rank in the sense of `HasRankRaw` exists. So no condition is left that could be met trivially.

| Theorem | Rank from | Calls before | Conditions, and how they are met |
|---|---|---|---|
| `kept_ranked`, `node_ranked` | `script_ranked` | 1 | a derivation in `Script`, written out; valid, stable: by computation |
| `ribbon_ranked`, `ribbon_ranked'` | `script_ranked` | 2, the second one shared | the same; the rule `ribbon` also asks 2 < 3 and the right address |
| `paint_ranked` | `colored_ranked` | 2 | valid; `Clean`; a colouring, here all addresses in the one active colour |

`Script` is an inductive list of building rules, not a statement on ranks; `Script.sound` proves each rule used. The one-colour colouring is a real condition: in each row with head at least 3, every number below the cut must move exactly to the cut. Here it asks something of one row only, (4,5,6,7), where 4 must move to 5. All rows are checked. The step back over a call is `ranked_iff_child` (valid, rule 5).

## 5. The counts

My own list, from `Count.tapes` (proved to be all valid tapes with 5 rows), against the table [computed, `counts.py`]:

| | Tapes |
|---|---|
| valid, 5 rows, width 5 | 2450, the same set as in the table |
| rank by program (two only as "at least C") | 2294 |
| without a value | 156 |
| – of these with a rank, value not known | 5 |
| – of these no theorem found that gives a rank | 151 = 78 with a row (0,1,2,x,y) + 73 without |

If one of the 73 has a rank, it is 0 (Gemini's theorem, as the note says; not read here). `width-five-85`, `width-five-small`, `OPEN-TARGETS.md` and both lines of `BLOCKED-OPUS56.md` agree with this. Also right: 85 = 2 + 5 + 78, the 6 tapes that meet others are among the 78, and 50 cases are left in `low.txt`. I did not repeat the runs, the class tests or the lower bounds 3 and 4.

## 6. Text, old and new

`OPEN-TARGETS.md`, section 1, line n = 5 (the old text occurs once).
Old: ``5 more have a rank without a value (`RoadRankFiveRows`, our own, no second reader yet)``
New: ``5 more have a rank, but its value is not known (`RoadRankFiveRows`, our own, checked N:read-five-rows); for the other 151 without a value no theorem was found that gives one``

`width-five-small/NOTE.md`, section 6 (the old text occurs once).
Old: `` `table5.txt` (one line per tape: with such a row or not, rank, source, tape; `N7` is the name above)``
New: `` `table5.txt` (one line per tape: with such a row or not, rank, source, tape; `N7` is the name above; older than the correction, so the two tapes of `seat_one` still have `?`)``

`RoadRankFiveRows.lean`, at the next change of the module (each old text occurs once).
Old: `some of the others have equal ranks, or ranks that differ by 1.`
New: `some tapes have equal ranks, or ranks that differ by 1 (the tape of twin_rank is not one of the 85).`
Old: `/-- The rank of a tape is at least that of a beginning. -/`
New: `/-- The rank of a valid stable tape is at least that of a beginning with two or more rows. -/`

## 7. Checks

`scratch/Own.lean`: exit 0, axioms propext, Classical.choice, Quot.sound. `leanchecker` on `RoadRankFiveRows`: exit 0 (`kernel.log`). `scratch/counts.py`, output `counts.txt`; `tapes5.txt` is written by `Own.lean`. No module changed.
