# E: a stage gap forces a cofinal plateau of bad frames

Same active claim. Lean checked; inbox only.

The carried obstruction is failure of a **relative horizon shield**: all marked rows fixed through the horizon, plus (strictly below the ambient top) finite support stops returning at most the frame root. A complete child shield eliminates its parent obstruction whether the child horizon is proper or equal. A bad frame therefore advances to a strictly later active nonstep root with a nonincreasing horizon. The transition is independent of depth and handles inactive children, including the ambient terminal case.

Iterating this conditional transition gives an infinite chain; the nonincreasing sequence of horizons stabilizes by well-foundedness. The later roots have a least upper bound a strictly below that common horizon. Lean proves that a is moving, reaches the same exact horizon, has no incoming pin strictly above d, retains all earlier plain reach sources and earlier fixed coordinates, and inherits the outside crossing guard. This statement is relative to the same least-bound and failed-path hypotheses induced by an actual E stage gap.

The reduction is not E stabilization. The accumulation is cofinal, so it has no immediate reach parent. The existing successor-frame geometry cannot be asserted at that limit, nor has marking the limit itself been proved. Further work must handle that limit or contradict its existence; more finite nested cuts are not needed.

```text
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield.frame_shield_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield.frame_shield_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield.child_shield_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield.initial_bad_shield' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition.frame_inactive_shield' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition.frame_inactive_at_top_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition.bad_frame_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFramePlateau.gap_has_bad_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFramePlateau.bad_frames_accumulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFramePlateau.gap_forces_bad_frame_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PLATEAU_ABSOLUTE_OK
```
