# E: a largest relative cut strictly below the enclosing horizon

The Lean-checked PocketBelow invariant is closed under arbitrary accumulating limits and accepts the first proper pocket. A cut at h contradicts the original maximal thin cut, using the checked endpoint tests and no extra cofinality hypothesis. Thus the largest relative cut s lies strictly between the first pocket roof c and h. The task is now to advance this single maximal relative cut, keeping r as its only exempt reach root. This is not a proof of E.

## Absolute inbox replay
```text
'LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow.PocketBelow.of_through' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow.PocketBelow.of_limit' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow.PocketBelow.exists_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow.PocketBelow.not_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow.maximal_proper_pocket_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
POCKET_BELOW_REPLAY_OK
```
