# The first dyadic carry cannot lower a completion reply

Claim 2026-12-21-1809-dot-witness-reverse. **(R) remains open.** This rules out the specific owner-based mechanism from the alignment-gap memo at the first slot after a dyadic boundary, for all tape widths.

**Lean-checked decisive restriction.** Let B = 2^n with n positive. At any genuine proper completion of an admitted tape whose owner is B+1, **every actual new reply is at least 2B**. Thus the intrinsic adjacent-chart floor, which dips to B+2 at B+1, does not describe the feasible reply range at that first carry. At owner B the chart law already implies the same lower bound. This is not a monotonicity assertion for arbitrary old source data or later owners.

Proof:
1. A source triple linking the lower gap pin to a request transports through the row word. If that word sends the lower pin to p≥B and the request below 2B, all those triple origins have images in [B,p). At p=B+1 the sole origin must be the immediate predecessor and map exactly to B. A noninitial chart entry cannot map to B and then have a later point below 2B, by the general chart-link and return bound.
2. For an arbitrary actual word on an admitted chart, a short first-carry image of a noninitial chart pair descends through the producing old row. For a row with more than three entries, apply the induction to the final two source slots and the composite of the row word with the given action. The lower source must then be chart slot 1, forcing the row to include slot 0; its image is a named noninitial position hitting B. Contradiction. The three-entry case directly exposes its named critical origin, so the only possible pair starts at slot 1 and the origin is slot 0.
3. For the selected row of a proper completion, the lower gap pin would therefore be slot 1. Slot 0 must be an earlier active pin and its image a named positive-position old chart entry. That named B would force the owner to be at least 2B.

Modules: `DotWitnessReverseCarryOrigins`, `DotWitnessReverseCarryHidden`, `DotWitnessReverseCarryPins`, `DotWitnessReverseCarryDescent`, `DotWitnessReverseCarryStep`. Whole-proof reasoning uses actual initial-algebra words (including compositions) via their exact finite observations. Scope is a one-unit owner increase only.

**Remaining.** For R we still need a no-greater feasible reply above a strict old dominator, or a completed minimal chart proven to escape every such dominator. Compare a larger owner change or same-owner roof change. A fixed-owner route is to compare the minimum of the third orbit point with the minimum end of the orbit: if the minimum third point is attained only at a larger end, it can produce a strict projection failure, provided smaller owner plates cannot undercut it.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins.actual_return_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins.materialize_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins.origin_must_land_in_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins.short_reply_forces_unique_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryHidden.first_carry_origin_immediate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryHidden.exact_dyadic_divisor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryHidden.first_carry_lower_pin_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryHidden.named_dyadic_image_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryHidden.first_carry_hides_noninitial_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryPins.earlier_pin_name' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryPins.short_carry_origin_off_pins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryDescent.triple_of_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryDescent.first_carry_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryStep.actual_first_carry_reply_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCarryStep.feasible_first_carry_reply_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
