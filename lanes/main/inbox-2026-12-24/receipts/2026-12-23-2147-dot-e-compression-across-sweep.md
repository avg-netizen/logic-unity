## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E: compression immediacy across an arbitrary swept-prefix cut

[Lean] The original ImmediateBetween.first compression lemma no longer needs ProtectedBelow at the current cut. Given SweptPrefix and immediate motions above the cut under the local roof cap, the compressed active motion is immediate even if its origin falls left of the cut: a closed piece cannot reach the new output, a gap has fixedness, and the original far roof excludes all reaching sources below j except r. Both theorems pass standard axioms. This is useful for the next general piece, not E equality.

'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_motion_immediate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_immediate_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
