## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E: anchored swept prefix and geometry outside prior pieces

Eleven checked theorems. General cofinal pieces retain one finite block anchor in their earlier predecessors. Arbitrary cofinal unions preserve the invariant. A reaching ancestor of an uncovered point is uncovered; even an earlier first ReachParent child of a parent reaching that point cannot be inside a sealed component (reach cap, parent gap, cofinality of the component root). This yields actual FixedBelow at uncovered roots and genuine SourceRowsBefore / SourceGeometry there. This is a reusable continuation mechanism, not yet the full next-piece construction.

'LogicUnity.CrossRepo.DotEClosureTerminalSweep.AnchoredPrefix.swept' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_union' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_extend_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_extend_piece' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.uncovered_ancestor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.uncovered_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_fixed_at_uncovered' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.first_anchored_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.first_anchored_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_sourceRowsBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.anchored_sourceGeometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
