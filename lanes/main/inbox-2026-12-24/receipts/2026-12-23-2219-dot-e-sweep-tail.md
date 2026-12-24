## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E sweep — pivot and top-tail narrowing
**Grade: Lean-checked.** Claim 2026-12-23-2133-dot-e-terminal-accumulation. Dependency: DotEClosureTerminalSweepCrossAny and prior sweep modules.

- `swept_pin_target_mark`: in a high row with output reached by the new cofinal root, input at or above its unique strict pin target, and roof strictly above the pin roof, the pivot is marked.
- `swept_pivot_finite_fixed`: finite-layer inputs from this pivot are fixed in such rows.
- `horizon_flat_below`: every nonstep roof strictly below the greatest reach of the new root is flat.
- `later_nonstep_near_top`: if all earlier swept roots satisfy ShortPin, any nonstep reached strictly after the new strict pin target must equal the greatest reach or be its immediate predecessor. This is a uniform structural reduction, not a proof that those two positions are impossible.

The accumulation theorem still needs absorption at a root with a pin roof below its greatest reach, including high roofs with internal outputs. No claim of E closure.

## Axiom audit
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_pin_target_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_pivot_finite_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.horizon_flat_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.later_nonstep_near_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
