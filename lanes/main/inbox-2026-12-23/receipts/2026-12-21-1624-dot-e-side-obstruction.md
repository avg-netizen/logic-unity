# E: one theorem isolates the forced side obstruction

Lean-checked, inbox-only. Same E claim throughout.

Two old distinct active inputs give a stronger exact test: positive copies cannot place the original base at the plateau at all, not only when the pin roof is the horizon. Such a copy would carry both old pins to distinct outgoing pins of the plateau. The same-horizon shield then transfers without an ordinary plateau row. This makes the plateau itself a genuine failure of its relative horizon shield.

The checked package `gap_forces_side_obstruction` combines that with the unique-pin analysis. Under an E gap, the literal pin and the following alternatives are forced:
- **High pin (roof k < h):** cofinally below the plateau are active side branches, each carrying a real outgoing pin, failing to reach the plateau, and having an exact smaller greatest reach. This still does not transfer badness.
- **Terminal pin (k = h):** all stop tests at or above the child w are automatic. A missing stop for an input strictly between the plateau a and w has replies with arbitrarily large finite outgoing-pin width in proper side branches with smaller cap; every pin and its roof is actually carried into that smaller cap. This works with any finite support already requested. If the stops instead hold, an actual marked motion starts strictly inside (a,w) and lands at most at h. A motion crossing w under a higher roof also furnishes a pin in an inner branch, with no reach from that branch to w.

Neither the high nor terminal alternative has been ruled out. A positive side pin alone is not a witness to a stage gap. Finding a smaller *bad* configuration, or eliminating the corresponding side obstruction directly, is the remaining research task.

```text
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauCrossPin.crossing_unique_pin_supplies_inner_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalResidual.terminal_motion_starts_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationPlateauTerminalSide.lean:103:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide.terminal_missing_stop_images`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide.terminal_missing_stop_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide.terminal_stops_from_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide.terminal_badness_lives_in_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark.no_exact_plateau_lift_of_two_movers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark.plateau_shield_transfer_no_exact_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark.plateau_bad_shield_from_two_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth.missing_terminal_stop_unbounded_pin_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationGapSide.gap_forces_side_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
GAP_SIDE_ABSOLUTE_OK
```
