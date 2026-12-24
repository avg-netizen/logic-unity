## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E sweep — finite spine test and exact pivot-roof seal
**Grade: Lean-checked.** Active claim 2026-12-23-2133-dot-e-terminal-accumulation.

## DotEClosureTerminalSweepSpine.lean
- `horizon_spine_stop`: one finite support works at every cut from the new cofinal root through its greatest reachable interval, before interior absorption. The low motion reflection and the old nonimmediate packet suffice.
- `swept_pin_roof_le_top`: the literal roof of a strict pin lies within the root's greatest reach (for roof below δ), not necessarily equal to it.
- `swept_postpivot_fixed`: conditional on Earlier ShortPin, every proper marked row with source at/after the unique pivot, output strictly below the greatest reach, and roof above the pin roof is fixed. Uses nonstep bases of finite layers and the prior near-top theorem, not a finite bound.

## DotEClosureTerminalSweepPivot.lean
- `swept_pivot_roof_free`: no parameter-d Motion with source at/after the new root can have roof exactly the pivot w. Reflect through the actual strict pin u→w, with image of w equal to u. The mapped roof is the prior swept cut itself, so the earlier high-fixedness condition rules out the entire motion.
- `swept_inside_pocket_high_fixed`: every marked row with source ≥u, output strictly below w, and roof ≥w is fixed, independently of ShortPin and of nested low immediate pins. To lower the roof to w, use a FixThrough-d response and the marker at u; if the roof is above the literal pin roof, ReachParent u w and SinglePin u force f(w)≤w in any such response whose output is below w. At the immediate roof the response's own bound suffices. Restrict to arbitrary tests below w; the resulting genuine Motion at w contradicts the preceding seal.

The top case is now narrowed to a move from the pre-pivot pocket to the pivot or beyond; the post-pivot condition still uses Prior ShortPin. Neither equality nor absorption of arbitrary nonterminal components is proved.

## Axiom audits
/tmp/dot-e-terminal-dec24/DotEClosureTerminalSweepSpine.lean:118:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_postpivot_fixed`:
  Xmax
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit Xmax in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.horizon_spine_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_pin_roof_le_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_postpivot_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_pivot_roof_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_inside_pocket_high_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
