# Working notes, RANK second round, Claude, started 2026-12-21 19:18 CST

19:18 Claim filed (`claims/2026-12-21-1920-claude-rank-width-2.md`). The earlier RANK claim (1840) was ABANDONED, so the target was free.
19:25 DONE [Lean] `stableSup_eq`: the unknown name was `BOPath.Projection.value_eq`; the lemma is `RawNumericLeaves.value_eq`. `ClaudeRank2Linked.lean` checks in full.
19:30 Read: ROADMAP RANK entry, rank-a, rank-b, rank-forest notes, A-R2047, A-R2057, the first round's two files.
      Re-derived that first M outputs of a tape have bounded row length and depth; it is A-R2057 already. Dropped.
19:37 Checked the definitions behind `closed`: `Block` needs `Root`, which needs `NoDel`. So first-round closure is for deletion-free linked tapes only.
19:45 DONE [Lean] `ClaudeRank2Sum.lean`, first part (sum_tape … calibrated_iff_stable).
19:48 DONE [Lean] second part (attach, stable_add_iso, iso_add, iso_principal, isoTop_eq). Both files re-checked, logs written.
19:50 Paused at the user's request (message relayed 19:46). No further target taken.

## Tools
- `work/chk.sh file.lean`: check one file that imports repository modules only.
- `work/mk.sh Module`: check `work/src/LogicUnity/CrossRepo/Module.lean` and write its olean into `/tmp/claude-rank2-farm`, a copy by symbolic links of `lean/.lake/build/lib/lean` (33852 links under `LogicUnity/CrossRepo`, the other entries linked whole). Needed because Lean takes all `LogicUnity.*` modules from one root. If `/tmp` is cleared, remake the farm and run `mk.sh ClaudeRank2Linked` before `mk.sh ClaudeRank2Sum`.
- `work/src/...` holds the copies that were compiled; `ClaudeRank2Linked.lean` and `ClaudeRank2Sum.lean` in this folder are identical to them. `work/src/.../OpusRankWidthMove.lean` is an unchanged copy of the first round's file.

## Where to go on (if the lane is resumed)
1. Decide `narrowSup n = blockSup n` (NOTE, Residual 2). First test: a linked stable tape with one row that cannot be copied where it stands but whose copies can; compare its rank with the tape without that row.
2. Unconditional closure beyond addition for isolated tapes: an isolated version of `Block.advance` (the next epsilon number) would make `isoSup n` a limit of epsilon numbers without `NoDel`.
3. (W) itself: no approach found that is shorter than a full simulation of a k-pointer copy by rows of length ≤ 6, or an ordinal analysis of the short rows.

## Tried and dropped
- Removing the stability hypothesis from `le_lam` (to reduce `Reaches n` to linked tapes): `Ge.pre` and the proof use that prefixes of a stable ranked tape are reached; false for unstable tapes. Not started.
- R = U by comparing a tape with its full completion: copying and completion do not commute when a copied row's ancestor chain passes through a replaced pointer. [hand] No statement proved.
