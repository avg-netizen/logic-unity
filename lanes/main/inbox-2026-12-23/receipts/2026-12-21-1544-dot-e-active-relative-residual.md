# E: active relative-cut residual and its three concrete witnesses
21 Dec 2026 · Components 3, 6, 9 · Lean checked

A hypothetical gap forces a maximal relative cut s strictly inside the original horizon h. The cut cannot be a successor or inactive. It has its own greatest reach l≤h and exact first relative prefix level l. Its nested interval has a seed, but even a maximal nested cut falls strictly below l: full nested coverage would extend the relative cut when l<h, or contradict the original thin maximum when l=h.

For a proper child horizon l<h, the exact remaining interface is RelativeHorizonStops plus RelativeHorizonFixed. If both hold, the cut extends. A failure of the former admits a concrete family: for every finite support below l's second successor there is a positive copy with f(d) strictly beyond s's safe successor, still reaching one fixed input v≤l. Such copies expose nonordinary source rows, and the possible images have a least uniform ceiling (exactly realized on every finite test, or approached cofinally at a nonstep). With the stops in place, a marked failure is either an actual move at the immediate successor of l, or a motion at the inactive cap l obtained from replies fixing the cap. The same alternatives hold at l=h; if h=t the remaining roof is immediate.

Falsifiers of the proposed advancement lemma are therefore an actual persistent jump family with these quantifiers, a marked successor-roof row with source in [s,l], or an actual motion at the inactive cap. Producing one would refute the advancement claim in its stated configuration, not automatically exhibit a stage gap. Producing an unconditional equality or a realizable demand of least top ≥ S_E remains the roadmap's settling condition. No such witness or equality is claimed.

Filed sources start at DotJointPinsAccumulationActiveFrontier, NestedSeed and EqualHorizon; the standalone alternatives are in RelativeObstruction and ResidualInterface. No edits to the repository or GitHub pushes.

## Absolute inbox replay
```text

=== DotJointPinsAccumulationInactiveTerminal ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal.inactive_below_top_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal.inactive_at_top_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal.maximal_nonstep_relative_cut_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationRelativeSuccessor ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeSuccessor.extend_relative_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeSuccessor.maximal_relative_cut_nonstep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationActiveFrontier ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationActiveFrontier.gap_forces_active_relative_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationNestedSeed ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed.relative_cut_marked_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed.nested_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationEqualHorizon ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon.equal_horizon_cover_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon.nested_max_below_child_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ACTIVE_FRONTIER_REPLAY_OK

=== DotJointPinsAccumulationRelativeObstruction ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.relative_through_of_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.stop_floor' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.failed_relative_stop_jumps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.maximal_proper_relative_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.high_marker_failure_has_fixed_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.high_marker_failure_motion_at_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.jumps_expose_nonordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction.least_jump_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationResidualInterface ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationResidualInterface.proper_cut_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationResidualInterface.same_horizon_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
RESIDUAL_REPLAY_OK
```
