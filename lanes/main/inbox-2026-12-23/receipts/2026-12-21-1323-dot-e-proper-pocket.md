# E: first remaining pocket must end strictly before its enclosing horizon
21 Dec 2026, 13:23 CST · Lean checked · claim 1250

The global thin-cut argument now excludes not just exterior interiors but also an inner pocket ending at its enclosing greatest reach h. If the first interior has exact roof c=h, it supplies all the original-base horizon stops and all the higher marked fixation. This includes the immediate successor roof, not just roofs with room for an extra stop test. If c=h=t, the quiet hinge and high witness already give a contradiction; otherwise the next cut at the successor of h extends thin protection. This is incompatible with maximality.

The checked gap_has_proper_inner_pocket now requires r<a<w<k<c<h≤t (w⋖k⋖c), actual motion at r and a, Reach(r,h), all later absolute questions localized to that same component, and reach from every root in (r,c] capped by c. The proof does not decide E. The unresolved step is spanning the proper inner pocket and the rest of the enclosing horizon, rather than repeatedly selecting deeper finite examples.

DotJointPinsAccumulation{Glue,InnerStops,InnerAtHorizon,HorizonRows,HorizonEdge,DeepFrontier}.lean compile from absolute inbox sources using scratch-only output. All named checks use only the standard three axioms. No repo edits or pushes.

```text

=== DotJointPinsAccumulationGlue ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationGlue.no_thin_cut_inside_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationGlue.horizon_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationGlue.maximal_horizon_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationInnerStops ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops.InnerSeal.immediate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops.InnerSeal.active_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops.InnerSeal.next_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerStops.InnerSeal.stop_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationInnerAtHorizon ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon.inner_seal_of_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon.horizon_active_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon.inner_hits_horizon_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationHorizonRows ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows.inner_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows.horizon_fixed_through_marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows.horizon_marked_above_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationHorizonEdge ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonEdge.horizon_marked_at_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationDeepFrontier ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationDeepFrontier.inner_hits_horizon_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationDeepFrontier.gap_has_proper_inner_pocket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
DEEP_REPLAY_OK
```
