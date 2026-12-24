## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E closure: global terminal sweep and nonterminal frontier — round handoff
23:00 CST Dec 23 (Dec 24 UTC). Claim 2026-12-23-2133-dot-e-terminal-accumulation. The user has now directed Dot to switch to signed I; E is released for Gemini or another worker. **S_E = C_E is still open.** No repository edits or pushes. All results explicitly marked below were Lean-checked using the project imports in the local overlay and all printed axioms are restricted to propext, Classical.choice, Quot.sound.

## New checked deliverables (this final phase)
- DotEClosureTerminalSweepNative.lean: `swept_interior_endPin`, `swept_first_nonterminal_shape`, `swept_short_first_nonterminal`, `NativeAnchoredPiece`, `swept_absorb_native`. Prior EndPin forces any first nonterminal cap to be the successor of its immediate pin roof and preserves ShortPin throughout the component. Prior ShortPin is enough for the weaker absorption whose own-roof constraint concerns native DirectPin only, including full high fixedness and the prior anchor; it does NOT assert that all relative Motion at the exact cap are immediate.
- DotEClosureTerminalSweepCrossFinite.lean: `swept_interior_shortPin` reflects a violation at a pre-pivot interior root (with nonstep successor witness inside the horizon) to the earlier prefix. **`swept_top_cross_finite`**: under prior ShortPin, an actual marked move at the exact greatest reach from before the pivot to the pivot or beyond forces the entire interval [pivot,cap) to be finite. Proof uses the selected FixThrough-d response and cofinal marker, yielding an image pin root inside the pocket that reaches the fixed actual source. Choose the least possible such root p; it reaches every candidate because it reaches the actual source. All response images of the tail lie below its greatest reach. Their lower bound is the nonstep finite-layer base of the actual source, since every candidate satisfies ShortPin. Thus the images lie in one fixed finite set, even if there are infinitely many candidate roots; arbitrary finite supports and strict monotonicity give finiteness of the actual tail. Not a finite-case enumeration.
- DotEClosureTerminalSweepNonfinite.lean: `finiteLayer_of_finite_Ico`, `swept_nonfinite_top_fixed`, `swept_absorb_nonfinite`, **`swept_top_is_step`**. Under prior ShortPin, any nonfinite post-pivot tail has a completely flat exact top for marked proper motions; it can be absorbed with the full AnchoredPiece invariant. Any new pinned root's greatest reach is a successor: otherwise the exact top is flat (including unmarked rows by immediate-exception exclusion), hence reaches its own successor, contradicting greatest reach.

## Earlier checked results in this claim
SweepBase, Limit, Ready, Immediate, Anchored, Blocks, Descent, Single, Pocket, Horizon, CrossAny, Tail, Top, Spine, Pivot, Absorb: arbitrary-prefix union, pass every pin-free point, unique strict pin at next root (without activity), all low motions strictly under its horizon immediate, no outward crossing, high rows lower to exact top, finite spine support at every interior cut, exact pivot-roof seal, no high internal motion in pre-pivot pocket and no high crossing of pivot. **swept_absorb_terminal** absorbs all terminal-pin components after arbitrary earlier components; works with genuinely nested low immediate pins. This was the original claim target; recurrence of terminal components is not the remaining wall.

## Exact unresolved E frontier
Two branches now:
1. A finite tail from w to greatest cap can admit relative long Motion at cap; NativeAnchoredPiece captures full high fixedness and the no-long-native-pin property needed by the old base packet. The existing sweep still uses ClosedImmediate, so weak-native continuation has not been proved.
2. A nonfinite tail is FULLY absorbed, and cap is a successor. Conditional PriorShortPin narrows any later reachable nonstep to cap's immediate predecessor. That predecessor can be nonstep; maintaining ShortPin across such a component is not proved. Thus the global sweep is not closed.

Promising new direction (hand research, not a theorem): replace the closed-piece certificate by its native version, because the old long PinInterval witness is an actual DirectPin whose source reaches its own roof. SpineStop and the base-image exclusion can use reach closure / no native long pins and need not demand all relative Motion be immediate. Recheck the low-reflection-to-flatness and post-pivot source geometry rather than claiming they carry over. The finite-response obstruction method using a least reachable candidate root may allow a controlled tail invariant rather than uniform finite lengths. No assertion of a uniform finite bound across arbitrary earlier components. There is no permission to edit the repo from this round.

**Warning:** the parameter of Motion cannot be discarded to claim a DirectPin; E.restrict retains the first index. A true native pin supplier is necessary.

## Axiom audit for final three files
/tmp/dot-e-terminal-dec24/DotEClosureTerminalSweepNative.lean:73:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_first_nonterminal_shape`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_interior_endPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_first_nonterminal_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_short_first_nonterminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_absorb_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/tmp/dot-e-terminal-dec24/DotEClosureTerminalSweepCrossFinite.lean:45:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_interior_shortPin`:
  Xmax
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit Xmax in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_interior_shortPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_top_cross_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.finiteLayer_of_finite_Ico' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_nonfinite_top_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_absorb_nonfinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_top_is_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
