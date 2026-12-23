# E: a stage gap must remain inside one reach component
21 Dec 2026, 13:16 CST · Lean checked · components 3, 6, 9 · claim 1250

**New global reduction:** the first interior obstruction of a maximal protected cut cannot lie beyond that cut's greatest reach. In particular the outer branch of A-R2375 is now eliminated, not merely conditionally sealed.

The old open-interval invariant retained cofinal ActiveLevel tests. The new ThinProtectedBelow carries the other six geometric fields only. All repair, stop, no-actual-move, and first-interior extraction arguments still work. It is closed under arbitrary accumulating cuts. Its maximal cut cannot be a successor (test at the predecessor), and at a nonstep cut with greatest reach h it cannot have the first interior a above h (the fixed-base test at h and the source separator suffice). This is the checked theorem gap_stays_inside_first_horizon. It supplies a moving boundary r and moving interior a satisfying r<a≤h and Reach r a, and no age from r above h, all on the same hypothetical first unpassed path. It does not assert that a gap exists.

**Inside the component:** the exact long pin ends at a two-successor roof c≤h. There is a relative finite test through c once the image of r is at least r and d is fixed. Every root strictly above r and at most c has reach capped at c; r itself still reaches h. The matching pin-minimum and inner-input tests work as well when the image of d is active. A marked crossing from an active input x_i≤a to a<y_i≤h with row roof above c is impossible. These results are relative; they do not provide a d-level below h or yet seal the whole component.

**Next proof target:** extend the relative protection rooted at r across the nested pockets up to h, or identify a surviving inactive-image obstruction. The roof c is a true relative end even if c<h. Do not restart work on outer-horizon anchors. The original E equality remains unproved.

## Reproduction
DotJointPinsAccumulationThin{Base,Stops,Close,Rows,Geometry,Seal,Frontier}.lean then DotJointPinsAccumulation{Inner,InnerMin,InnerCross}.lean. All built individually from their absolute inbox paths, using scratch-only outputs and the existing read-only project dependencies. The logged first-image theorem has only an unused-section-variable warning; no proof uses sorry, native_decide or added axioms. No repository edits or pushes.

## Axiom audit output
```text

=== DotJointPinsAccumulationThinBase ===
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.of_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.of_limit' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.not_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.exists_max_of_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinStops ===
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_fix_from_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_parent_child_no_age' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_no_age_to_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_levels_to_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_geometry_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_origin_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinClose ===
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationThinClose.lean:1063:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.JointPinsClosure.thin_skip_first_image_unpinned`:
  Cap
  J
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit Cap J in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_actual_move_marks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_exact_parent_protects_landing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_no_exact_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_first_pass_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_no_actual_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinRows ===
'LogicUnity.CrossRepo.JointPinsClosure.ThinProtectedBelow.at_limit_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_unpassed_path_requires_interior_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.thin_skip_interior_roof_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinGeometry ===
'LogicUnity.CrossRepo.JointPinsClosure.ThinImmediateBetween.geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.ThinImmediateBetween.no_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.SealedInterior.thin_entry_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.JointPinsClosure.InnerFailure.thin_move_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinSeal ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal.successor_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal.horizon_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal.interior_sealed_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal.outer_protected_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationThinFrontier ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinFrontier.extend_thin_above_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationThinFrontier.gap_stays_inside_first_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationInner ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInner.inner_long_pin_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInner.inner_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInner.inner_roof_relative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
THIN_REPLAY_OK

=== DotJointPinsAccumulationInnerMin ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerMin.inner_pin_roof_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerMin.first_inner_roof_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationInnerCross ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerCross.inner_input_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerCross.no_active_crossing_of_inner_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
INNER_REPLAY_OK
```
