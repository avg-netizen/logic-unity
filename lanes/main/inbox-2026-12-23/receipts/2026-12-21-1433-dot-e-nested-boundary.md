# E: relative boundary geometry and nested endpoint glue
21 Dec 2026 · components 3, 6, 9 · Lean checked

At any relative cut s<h, r is the reach-parent of s; no proper pin enters s and it has its whole source row. If s is a nonstep, it has flat geometry and a greatest reach l≤h, which is exactly the first relative prefix level at or above s. This needs no hypothesis about which earlier individual pocket produced the cut.

A nested PocketBelow at l<h can be merged back into the original relative protection from r once its **single endpoint marker** is supplied. The relative stops glue without requiring s to be active: an earlier moving seed already rules out the image f d=s by transporting its direct pin to a forbidden marked pin from s. The remaining endpoint drop x_i=l must have output y_i≤h and admits responses fixing the original base d. The image of r is then only r or s; it must be r when there is room after y_i below both the enclosing horizon and row roof. Fixing r itself is not yet FixThrough r. We have not constructed a nested cover at l in general, or ruled out the terminal endpoint drop. E remains open.

Files: DotJointPinsAccumulationRelativeBoundary.lean and DotJointPinsAccumulationNestedGlue.lean. Inbox-only, no repository edits or pushes.

## Absolute inbox replay
```text

=== DotJointPinsAccumulationRelativeBoundary ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_not_cofinal' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.pin_shorten_to_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_no_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_exact_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary.relative_cut_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.no_lift_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.no_lift_plain_from_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.no_lift_plain_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.nested_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.nested_endpoint_fixes_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.nested_endpoint_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.nested_through_of_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue.nested_endpoint_room_fixes_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
NESTED_FINAL_OK
```
