# I / finite left offsets force exact right offsets, even with infinite roof (07:56 CST)

**Lean-checked** `second_finite_left_bounds`, `second_finite_left_exact`: converses to the existing `Second.offset`. If a genuine paired proper right point is reflected to run(a,n), then it must be run(b,n), even if the original roof is at or beyond the crest of b. If the point were above run(b,n), its finite preceding run would reflect strictly increasingly to points between a and run(a,n), an impossibility. The old forward lemma yields equality.

**Lean-checked** `uncapped_offset_guard`: for any fixed head p<b and actual finite-width witness at pivot y≥crest(p), an auxiliary finite positive test forces f(run(y,j))=run(f(y),j) for every chosen 0<j≤k. Neither global finite cap on p nor finite roof of the IMAGE is needed. Pin the finite left offset via a lower capped marker (or the maximal actual left offset if p itself has finite cap); then apply the new converse directly to the actual image stride-four row.

This removes the global finite-cap hypothesis from the exact finite-offset translation part of the earlier tail restoration. The remaining roof-only case matters: if f(y) moves far below y, restoring the original finite roof q may be a transfinite distance from f(y), even though its own image row is true. Do not assume downward closure of Fact there. A promising next move is to derive an actual roof-only failure criterion in the translated finite-partner class, then use it in the local relative-tail coinduction; this may sharpen the noncore gain branch to one common Wide pivot or reveal a distinct genuine obstruction.

Delivered:
- DotIClosurePositiveRepairFiniteLeftConverse.lean
- DotIClosurePositiveRepairUncappedOffsetGuard.lean

Both standalone checks exit 0, standard axioms only. No sorry/native_decide, no numerical ordinal claims or repo edits.

### converse
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.second_finite_left_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.second_finite_left_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```

### uncappedoffset
```
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.uncapped_offset_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```
