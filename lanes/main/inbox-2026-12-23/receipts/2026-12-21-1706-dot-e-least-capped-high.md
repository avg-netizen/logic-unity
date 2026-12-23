# E: minimal capped obstructions cannot be terminal or uncovered on the left

Checked in Lean and replayed at the absolute inbox paths. No repository edits.

The capped restart is now iterated, not left as a single transfer lemma. It propagates ordinary capped ancestors, a bounded outside guard, the real finite stops, and a strict child or equal-horizon restart. At a cofinal plateau, compression needs the earlier source rows only inside the visible cap: low finite repair tests stay below that cap, and the original higher roof uses just the capped row and actual marks. Thus the same least-upper-bound argument forces a real pin even for a capped defect.

The choice of least bad horizon is across **all visible caps**. If the left side does not have complete capped protection, the actual smaller capped restart contradicts that minimization. If the left side is covered and the pin's immediate roof is the exact horizon, the short band supplies the full capped shield, again a contradiction. Hence a smallest bad capped state has a genuine **high** pin and full left cover.

The result does not prove that a bad capped window exists, or rule out a high covered pin. The remaining central task is carrying the badness across the post-roof pinned/ordinary transition, or deriving a contradiction there. This is not E closure. There is no finite-depth search in the reduction.

```text
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedAncestry.lean:52:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry.PlainAnchor.to_capped`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedAncestry.lean:55:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry.CappedPrior.next`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedAncestry.lean:56:34: warning: Variable name `R` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedAncestry.lean:64:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry.capped_inside_shell_parent`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry.capped_ancestor_no_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry.capped_inside_shell_exact_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedWindow.lean:30:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow.CappedWindow.exists_max`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow.CappedWindow.exists_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow.capped_window_max_nonstep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow.capped_window_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindowBad.bad_capped_window_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCompress.compress_at_capped_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCompress.capped_frame_rise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCompress.capped_first_mark_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedLimit.capped_cofinal_row_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedLimit.capped_cofinal_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer.capped_plateau_pin_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer.no_exact_capped_plateau_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer.capped_plateau_shield_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedPlateau.lean:66:35: warning: Variable name `No` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateau.capped_frame_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateau.bad_capped_window_forces_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal.capped_row_or_literal_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal.capped_pinned_band_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationCappedNarrow.lean:32:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow.restrict_capped_ancestor`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow.no_cover_forces_narrow_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow.narrow_active_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationLeastCappedHigh.least_capped_bad_is_high_and_left_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
LEAST_CAPPED_HIGH_ABSOLUTE_OK
```
