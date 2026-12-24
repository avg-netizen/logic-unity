## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E: the entire first terminal component is absorbed; its top is strictly internal

[Lean-checked, Dec 23 21:32 Central] All ten new results passed with standard axioms. This supersedes the hand grade of the 2125 memo for the entire local absorption and strict outer-top reduction.

- Every marked proper movement with source in [v,w_v) and output strictly below w_v is impossible, not just movement at named positions. Least moving source, full interior guards, exact local source geometry and finite block descent are formalized.
- Together with the boundary and crossing modules, the full terminal component has ImmediateBetween on [j,l_v] and FixedBelow at the successor of l_v (covering arbitrary higher rows). The exceptional immediate terminal pin itself is not denied.
- The first terminal component cannot reach the original outer horizon l: l_v < l, unconditionally in the forced gap configuration. If equal, the new ImmediateBetween and high fixedness supply the original cofinal cover & ActiveLevel construction; the uniform two-pin exclusion supplies the old missing ChainStop proof; this contradicts maximality of the cover.

This is a genuine local absorption/strict-drop theorem, not E equality. Remaining target: continue across terminal components including their possible cofinal accumulation. Reflecting a new subhorizon immediate pin into a previously legitimate terminal component may be possible; the first-band reflection proof does not by itself settle that limit.

Checked absolute scratch files and exact copies in inbox:
DotEClosureTerminalImported.lean (replacement/patch for original unbuilt source), Guard, Pocket, Band, Seal, LocalGeometry, Crossing, Absorption. Import in dependency order; never import both original and Imported. No repository edits. No sorry/native_decide.

## Axiom audit (Absorption)

'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_parent_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_sourceRowsBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_sourceGeometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_no_age_to_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_interior_child_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_interior_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_no_interior_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_component_immediate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_component_fixed_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosureTerminalPin.terminal_top_strictly_inside_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
