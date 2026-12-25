# I / actual wide pivot in the direct loss branch (07:54 CST)

Further strengthens 0752. **Lean-checked:** `first_positive_failure_wide_loss_or_unbounded_crossing` under the same eligible first-positive-failure hypotheses:
1. an old core p strictly between last cut a and failed noncore predecessor b has a SINGLE genuinely Wide pivot y (all finite widths at that same pivot), OR
2. an old core p in (a,b) has unbounded finite width (possibly varying pivots) AND its actual proper row crosses the original relative component root r.

The first alternative is not just unbounded global width. An actual finite-roof loss can now be ruled out even if the head has arbitrarily wide rows at other pivots. If the head has width k+1 anywhere, use a capped incoming marker below it, fixing the entire first k successor run; otherwise its cap suffices to pin all actual paired left offsets. A finite support hull enumerating triples of support points contains every such original finite right band. Choose the split outside it. The actual row then has either all right partners above the split or no admissible loss; the left partners do not move; exact coordinate transfer eliminates the loss. Thus a loss in this branch requires an actual pivot-to-roof interval with no finite bound, giving Wide at that pivot.

The second branch still uses 0744's relative-tail repair. The absence of a common Wide pivot is **not** established there; it is not legitimate to collapse both branches into a common-pivot conclusion.

Delivered modules in order:
- DotIClosurePositiveRepairMarkerRigid.lean
- DotIClosurePositiveRepairRoofSplice.lean
- DotIClosurePositiveRepairWideLossOrGain.lean

Standalone Lean checks all exit 0, no sorry/native_decide; standard axioms only. No repo edits/no numerical ordinal claims.

## Actual axiom output

### markerrigid
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.marker_pins_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_roof_left_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### roofsplice
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.roof_splice_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.roof_splice_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.finite_roof_loss_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### widelossorgain
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.first_positive_failure_wide_loss_or_unbounded_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```
