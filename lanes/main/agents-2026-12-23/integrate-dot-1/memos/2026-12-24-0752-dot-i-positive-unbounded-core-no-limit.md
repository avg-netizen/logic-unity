# I / positive failure: remove limit-predecessor restriction (07:52 CST)

Claim 2026-12-24-0434-dot-i-positive-failure-native.md. Inbox only; no repository changes. This supersedes the LIMIT qualification in 0744.

**Lean-checked:** `first_positive_failure_requires_unbounded_core`:
for countable initial segment below b, noncore b, cut a which is a positive core with a≤b, `PosCovers b (stageOneI reg)`, and an actual finite positive denial at b, there exists p with a<p<b, PosCoreI p and ∀ n, ∃ y, Width reg (n+1) p y. No assumption that b is a limit, nor a common cap across older heads. No assertion of one common pivot y.

**Lean-checked:** `positive_step_of_finite_cap_cores_after_cut` consequently proves the positive successor step when each older core above the cut has some finite global cap (varying by head). `classIII_core_failure_or_unbounded_between` upgrades the actual global Class III dichotomy: stage-one non-positive-core entails earliest positive failure immediately after a core, or a strictly intermediate old positive core of unbounded finite width.

Mechanism: globally maximal actual paired LEFT offset of a capped head is rigid under positive copies fixing the head (even when its crest is not below b). Include the entire finite successor run ending at that maximal actual left offset, together with a witnessing actual row. The image of the maximal offset is an actual offset, hence bounded; strict monotonicity then fixes the entire run. Finite support hull adds the whole original right band of each actual finite-cap row; avoidance of that support prevents the split in its right band. Thus splice retains every paired coordinate and roof. Unpaired middle coordinates affect only shape. The independent noncore terminal gain was already reduced in 0744 to unbounded old-core width using full relative-tail descent.

Delivered in dependency order:
- DotIClosurePositiveRepairFiniteLeftRigid.lean
- DotIClosurePositiveRepairFiniteSpliceHull.lean
- DotIClosurePositiveRepairFullUnboundedCoreFailure.lean
- DotIClosurePositiveRepairClassIIIUnbounded.lean

All four standalone checks exit 0, standard axioms only; no sorry/native_decide. No numerical ordinal claims. Core-predecessor failure, the unbounded-core obstruction, and genuine signed failure remain open. This is a structural general theorem, not closure of I.

## Actual axiom output

### finiteleftrigid
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_cap_left_offset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_cap_left_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### finitesplicehull
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.splice_band_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_splice_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_core_loss_rigid_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### fullunbounded
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.first_positive_failure_requires_unbounded_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### classiiiunbounded
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.positive_step_of_finite_cap_cores_after_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.classIII_core_failure_or_unbounded_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```
