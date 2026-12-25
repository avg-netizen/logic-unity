# 2026-12-24 20:46 CST — exact rank and rank existence for arbitrary fixed-seam alias tails

**Lean-checked theorem**, not a bounded run or conditional termination claim. RANK W / D₂ claim 1936. This closes the isolated alias subproblem from the earlier hand memo.

For ANY ranked stable valid header ladder H ending in column header u, let p=H.length+1 and require its low header names < p. A valid extension P may contain arbitrarily many roots, native pointers, native relays, and node/face rows decorated by u. Every dynamic label must be at or above p. Replace the aliases by the native pointers/relays to form Q. Then there is an Allowed three-letter word w with Q=inflate H (rows 3 w), and there is an ordinal α satisfying:
- HasRankRaw (encode w) α,
- HasRankRaw H β ⇒ HasRankRaw P (β+α).
The final theorem `ladder_decorated_ranked` supplies w and α, not merely a bound conditional on existence of the normalized rank. The more general `ladder_rank_from_normalized` lifts any established normalized rank exactly. Rank induction uses the actual HasRankRaw derivation and handles neutral M edges, arbitrary E indices, and the full corrected completion.

Five new modules in order, in addition to prior checked Seam/SeamCopy/SeamGeneric/SeamTyped/SeamM:
1. `DotRankWidthFiveReplaySeamEnd.lean` (actual validity identifies canonical terminal shape).
2. `DotRankWidthFiveReplaySeamSync.lean` (same raw case; valid corresponding M/E children; local rank-neutral replacement).
3. `DotRankWidthFiveReplaySeamLift.lean` (full rank-derivation lifting).
4. `DotRankWidthFiveReplaySeamLadder.lean` (instantiate local equivalence for arbitrary header ladder).
5. `DotRankWidthFiveReplaySeamRanked.lean` (construct allowed word by induction, use existing unconditional pair-language rank and exact frozen suffix attachment).

All five compiled sequentially with prescribed Lean -j2, exit 0. Axiom output:
```
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.PairRel.end_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.aligned_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.native_case_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.native_M_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.native_E_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.typed_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.sync_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_local_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_rank_from_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.normalized_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_decorated_ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Scope: arbitrary fixed-seam decoration is genuinely rankable and normalizable, but the header itself remains fixed. D₂'s subsequent copies can activate/split one of its header donor intervals. That is not covered, and D₂ remains open. See companion 2045 root-mark-obstruction memo for the exact remaining marked-Good replay problem. No numeric ordinal calibration asserted here.
