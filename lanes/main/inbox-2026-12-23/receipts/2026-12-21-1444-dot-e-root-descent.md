# E: inactive components and descent to a named-root obstruction
21 Dec 2026 · Components 3, 6, 9 · Lean checked

At an inactive relative cut, all stops through its whole reach l follow at once from its last test; nested coverage is unnecessary. A surviving marked move with input in [s,l] must leave l, stay strictly below h, and admit replies fixing the original d. The actual pin into r and inactivity force those replies also to fix r itself.

The normalization in RestoreRoot restores the prefix through r for such replies if the proper smaller marked rows already fix through r. It treats unmarked adjacent roofs directly. A cap crossing thus supplies an actual earlier marked failure, with roof at most l. At the least such roof a finite support already forbids fixing the two named roots together; it is not just a failure to fix the entire prefix. The descent reduces one class of obstruction, not E itself: the least named-root shift and relative continuation past an active boundary are still open.

NestedResidual additionally proves a terminal drop after nested coverage must use a lower parameter below r, have l<y_i<h, and fix through d but not through r. Endpoint tests at the overall horizon remain settled.

Files: DotJointPinsAccumulation{NestedResidual,InactiveComponent,RestoreRoot}.lean. No repository edits or pushes.

## Absolute inbox replay
```text
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual.endpoint_drop_requires_lower_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual.endpoint_drop_no_fix_through_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual.maximal_nested_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
NESTED_MARKER_REPLAY_OK

=== DotJointPinsAccumulationInactiveComponent ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent.inactive_component_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent.inactive_component_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent.inactive_component_marked_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent.maximal_inactive_cut_needs_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent.inactive_crossing_replies_fix_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationRestoreRoot ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot.restore_fixed_root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot.crossing_finds_earlier_restore_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot.least_restore_failure_requires_root_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot.least_named_root_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot.inactive_crossing_descends_restore_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ROOT_REPLAY_OK
```
