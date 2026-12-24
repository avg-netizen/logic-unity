# above-starts: does S(2,3,4,5)(2,3,4,5,6) have a rank?

Claude Opus 5.6, 2026-12-24. S = (0,1,2)(0,1,2,3)(0,1,2,3,4); P = S(2,3,4,5)(2,3,4,5,6); F = S(2,3,4,5)(0,1,2,4,5,6)/3. Module: `CrossRepo/RoadRankAboveStarts.lean`.

## 1. What is missing

- **Whether P has a rank is still open.** No theorem was found that gives it one, and the attempt below does not reach it.
- Nothing new on `narrowSup 5` without hypotheses. That `nativeStartSup` ≤ `narrowSup 5` was known before (`GeminiRankWidthFiveCompression`).
- The class tests (`Script`, `Colored`, `Packed`) and the search for short tapes above F are programs of ours, not Lean. `Seated` was not tested. Tapes with more than five rows were not searched for one that has a rank and reaches F.
- The module rests on Gemini's `GeminiRankWidthFiveCompression` (`startRank`, `nativeStartSup`, `narrowRanks_add_omega_le`) and `GeminiRankWidthAllNarrowClosure` (the ε₀ part of `six_above` only).

## 2. The run of P (question 1)

Three calls by rule 5 lead to the first limit tape, L = F(0,1,2,3,4,5,6,7)/4(0,1,2,6,7,8)/3. P has a rank exactly if L has, and it is the same (`above_iff`).
The calls of L are F followed by 2^(m+1) rows (0,1,2,3,4,5,j,j+1)/4, j = 6, 7, … No theorem was found for one of them; the program puts none of the first three in the classes tested.

The prefix with (0,1,2,4,5,6) is F, and it **has a rank, without hypotheses**: its call m is `startTape (2^(m+1))`, so its rank is `nativeStartSup`, the supremum of all `startRank k` (`floor_rank`).
F has a row of length 6. So this supremum is a rank at width 6, and `nativeStartSup + ω ≤ narrowSup 6`, `nativeStartSup + ε₀ ≤ allNarrowSup 6` (`six_above`).

## 3. What would give a rank (question 2)

- Without hypotheses: nothing found. In the classes tested there is neither P nor a tape of its run. Among the tapes with four or five rows (a program, all row lengths) only P and F itself reach F, so no other short tape bounds P from above.
- With `BOPath.Interval.Bare.Available` (displays of every finite size): yes (`above_of_available`, an instance of `ranked_of_available`).
- With `MovingClosure` (`RawAffineTransient`): yes, by `complete_ranked'`, since P is valid and stable. Not restated in the module.

## 4. If P has a rank (question 3)

Then `nativeStartSup` is at most this rank and `nativeStartSup + ω ≤ narrowSup 5` (`five_above`). Without the rank only `nativeStartSup ≤ narrowSup 5` is known.

## 5. A smaller tape without a theorem

If P has a rank, so has `link` = F(0,1,2,6,7)/2(2,6,7,8)/1, with seven rows (`link_ranked`). Its last two rows are the last two of S(2,3,4,5), moved by 3, so it is F with `startTape 1` put after it.
F has a rank by section 2, and F(0,1,2,6,7)/2 has one by rule 3 (one more than F). For `link` no theorem was found. The way from P: F(0,1,2,3,4,5,6,7)/4, F(4,5,6,7), F(0,1,2,5,6,7)/3, F(0,1,2,4,6,7)/3, F(2,3,6,7), F(0,1,2,3,6,7)/3, `link`.
A proof for P therefore has to settle `link` first. It is the smallest tape on this way for which I found no theorem; that there is no smaller one was not proved.

## 6. Where the attempt stopped

The starters get their rank from `Anchored.all_native_frames`: a block `proposedStage l L i q` may follow every history at every site l. To put `startTape 1` after F in this way, the rows of F need the property `AnchorRich .start`, that is, they must be sound at every site, not only at the start.
At the start the row (0,1,2,4,5,6)/3 only copies the pair (2,3,4,5), and all copies are starters. At a nested site the moved row is no limit row: it starts the history again at a new site, and what grows there is copied together with the pair.
So one needs a frame for blocks made of units "pair, then d rows (0,1,2,k,·,·) that aim at this pair", for all lists of units at once.
`scratch/units.py` shows for 11 lists what one call does. If the last unit is a pair alone, the list before it comes back one level deeper, in the examples computed; if it ends in such a row, a unit with one row fewer is copied. This suggests an induction on the list of units.
What is missing is the step for these rows at levels with aims (rows such as (0,1,3,8,9,10)/3), which replay the history up to an aim: `Attach` has this only for blocks that begin at an aim, and the pair does not begin at one. I did not try to prove such a frame, and it would give at most the tapes F(0,1,2,5,6,7)/3 and below, not L.

No safeguard stop and no refused call.

## 7. Texts, old and new (each old text occurs once)

`OPEN-TARGETS.md`, line n = 5.
Old: `for the other 151 without a value no theorem was found that gives one |`
New: `for the other 151 without a value no theorem was found that gives one. One of them, S(2,3,4,5)(2,3,4,5,6), has a rank only if the seven-row tape `link` has one; if it has one, the supremum at width 5 is at least that of the starters + ω (`RoadRankAboveStarts`, our own, no second reader yet; N:above-starts) |`

`BLOCKED-OPUS56.md`, the line on `width-five-85`.
Old: `S(2,3,4,5)(2,3,4,5,6) has at least the rank of every start tape, if it has one |`
New: `S(2,3,4,5)(2,3,4,5,6) has at least the rank of every start tape, if it has one; whether it has one is open (`above-starts`, no stop): first the tape `link` = S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,6,7)(2,6,7,8) needs a rank |`

## 8. Checks

Official build of the module: exit 0. Axioms of the six main theorems: propext, Classical.choice, Quot.sound. `RoadRankFiveRows`: two comments changed as in section 6 of N:read-five-rows, built again.
Programs in `scratch/`: `run.py`, `path.py`, `units.py`, `first.py`, `other.py` (output `other.txt`).
