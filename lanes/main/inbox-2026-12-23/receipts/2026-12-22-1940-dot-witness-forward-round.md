# WITNESSES (F) — release after testing a new transport mechanism (19:40 CST)
**Verdict:** OPEN. No minimal-chart undercut and no proof of forward minimality. The raised A-R2457 window remains the exact open test; the already-refuted reverse direction and label repair are not repeated.

## New attempted mechanism
A potentially general way to replace a bad lower-half row by a good row was to project it down to the nearest preceding member of an application row's image and retain its top-column hit. This would have dispensed with a comparison over every large lifted residue. The required floor-reflection law is false even at the same critical point.

**Lean-checked obstruction** in `DotWitnessForwardFloorSmall.lean`: in the actual 32-element table, the row 1 has period [2,12,14,16,18,28,30,32]; the greatest member at or below 6 is 2. Both 6 and 2 have 2-adic valuation 1. At column 12, 6 hits 32 and 2 does not. The theorem covers every legal column when asserting the floor, not just the first two entries. **This is not a counterexample to F.**

**Computation, stronger obstruction:** in the actual recurrence for the 512-element table, row 14 has period [15,240,255,256,271,496,511,512]. For x=79 the floor is y=15. Both have critical index 0; the first two action images are 4 and 5 (first entries 80/16 and second entries 96/32). Yet 79*240=512 versus 15*240=256. Same-first-two-image floor reflection is therefore also false computationally. I did not mark this example Lean-checked: stopped a high-memory full-table kernel check to conserve machine resources. Smaller certificate verifies.

**Lean-checked reusable tool** `DotWitnessForwardTableCert.lean`: a cyclic-period certificate with a Boolean checker proves every legal cell equals the repo's original recursive Laver table value. It derives row equations (including wrap) and uses a two-stage strong/ordinary induction; no reliance on an external table implementation. The checked example uses the Boolean certificate, not native_decide. This may help check an actual undercut in future without repeatedly unfolding original value recursion.

Other exploratory computation: same high-bit lift and larger critical do not force larger period (height 10: x=48, y=32, widths 8 and 7); merely matching the first two action images does not give monotone floor projection. A bounded search of minimal-numeral competing stride-two rows did not locate a valid F witness; no extrapolation from this negative result.

## Axioms / checks
Absolute inbox paths; Lean -j2; exit 0 on both delivered modules. No sorry/native_decide.
'LogicUnity.CrossRepo.DotWitnessForwardTableCert.lookup_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessForwardFloorSmall.cert' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessForwardFloorSmall.floor_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## Next
Don't extend small Laver tables or add more conditional reductions. A new general critical-action comparison or exact critical-value mechanism is necessary; the actual raised contest is not decided by these obstructions. Releasing F for another roadmap target.
