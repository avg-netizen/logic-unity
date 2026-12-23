# E: motion at the accumulation and an outer seal without an active anchor
21 Dec 2026, 13:07 CST · Lean checked · components 3, 6, 9 · claim 1250

A-R2375 leaves a greatest protected boundary r on a hypothetical unpassed path, its greatest reach h, and a first interior a strictly above r.

1. **Moving limit.** Each successive seal exhibits an actual moving interior strictly between the old and new roofs. Cofinality plus the flat-roof limit lemma makes r itself moving. The inactive-limit shortcut is therefore unavailable at the maximal accumulating boundary.
2. **First possible anchor.** The least fixed-base PrefixLevel d at or above r is exactly h, not r. No ActiveLevel exists anywhere in [r,h). This comes from the relative age through the greatest reach and failure of age above it.
3. **Outer interior h<a.** The fixed-base horizon test blocks lowering of a and yields a genuine sealed interior. Its endpoint is the minimal long pin above h. A moved-base reply that reaches an input above h starts strictly above h: closed protection rules out a start in (d,r), and transitivity with Reach(r,h) rules out [r,h]. This supplies the roof test on exactly the moved-base replies that need it. Lower inputs use an earlier-window stop. The resulting endpoint c>a has **all six ProtectedThrough fields** (bounds, fixed-base level, closed reach, all stops, all higher marked coordinates fixed), without any ActiveLevel before a.

This does not give ProtectedThroughAct or settle E. The inner case r<a≤h still remains. The next proof step is to carry only the six geometric fields through the transfinite extension, so the outer seal contradicts maximality without making an unnecessary demand about arbitrary copies moving the base. No repository edits or pushes.

## Sources and verification
Files: DotJointPinsAccumulation{Motion,Horizon,FixedSeal,Roof,OuterStops,OuterMarked,OuterSeal}.lean. Rebuilt from their absolute inbox paths in order, using the pinned launcher and scratch-only output. Every printed theorem uses only propext, Classical.choice, Quot.sound (as listed below); no sorry, native_decide or new axioms.

```text

=== DotJointPinsAccumulationMotion ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationMotion.next_protected_through_motion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationMotion.motion_at_maximal_protected_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationHorizon ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizon.first_fixed_base_level_at_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationHorizon.no_active_level_before_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationFixedSeal ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationFixedSeal.long_pin_block_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationFixedSeal.interior_sealed_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationRoof ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationRoof.pin_interval_prefix_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRoof.pin_interval_above_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationRoof.sealed_roof_least_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationOuterStops ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops.image_base_above_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops.outer_active_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops.outer_stop_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationOuterMarked ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked.outer_prefix_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked.outer_high_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked.outer_no_over_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked.outer_drop_above_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

=== DotJointPinsAccumulationOuterSeal ===
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterSeal.outer_rising_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterSeal.outer_marked_fixed_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationOuterSeal.outer_protected_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
REPLAY_OK
```
