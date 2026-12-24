## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E: uniform swept-prefix spine and limit classification

Seven Lean-checked results with standard axioms. A single old nonimmediate pin and its Reach witness exclude the image of d from every reach-closed interval with only immediate marked motion, simultaneously (even arbitrary/infinite families). Add the old base pin to exclude all pin-free roots uniformly. A swept prefix therefore has a finite spine stop at an arbitrary new cofinal cut, independent of the number of earlier components. Its cofinal reaching predecessors cannot lie in the earlier closed pieces; the gap roots give a full GuardTail. At that limit every row is either guarded or has an immediate actual direct-pin exception, so no long pin originates there. No uniqueness/finite-multiplicity assumption is made, but construction of a new swept interval at a root with many pins remains open. The first absorbed component meets the closed-immediate certificate.

/tmp/dot-e-terminal-dec24/sweep-base.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.covered_base_exclusion' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-base.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-base.log- Quot.sound]
/tmp/dot-e-terminal-dec24/sweep-base.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.first_component_closed_immediate' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-base.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-base.log- Quot.sound]
--
/tmp/dot-e-terminal-dec24/sweep-limit.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_base_exclusion' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Quot.sound]
/tmp/dot-e-terminal-dec24/sweep-limit.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_spine_stop' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Quot.sound]
/tmp/dot-e-terminal-dec24/sweep-limit.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_guard_tail' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Quot.sound]
/tmp/dot-e-terminal-dec24/sweep-limit.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_cofinal_row' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Quot.sound]
/tmp/dot-e-terminal-dec24/sweep-limit.log:'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_no_long_pin' depends on axioms: [propext,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Classical.choice,
/tmp/dot-e-terminal-dec24/sweep-limit.log- Quot.sound]
