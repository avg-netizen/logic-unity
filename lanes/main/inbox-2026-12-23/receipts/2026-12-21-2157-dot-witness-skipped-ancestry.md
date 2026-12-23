# WITNESSES (R): a forced gap contraction needs skipped ancestry

Active claim 2026-12-21-1809-dot-witness-reverse. Inbox only.

## Lean-checked

Given an admitted chart whose initial label is below the dyadic floor of y, suppose it contains y, then at least one intervening label, then b, and later a label at or below b+y. The two-gap history before b cannot have all its consecutive gaps nondecreasing up to the next address after b. If it did, the later gap at most y would bound the first three gaps after y, giving a third successor below 8 times the floor of y, contradicting the uniform dyadic spacing rule. Thus the additive reversal configuration forces a genuine gap contraction between y and b; its producer is a separate wide row, not the completion row if that row owns b+y.

The contraction also forces a **specific skipped predecessor on its backward source chain**. A stride-one producer gives a lower triple origin at or below the previous chart label. For a wide producer with adjacent addresses at its third- and second-last source pins, that bound transports from the producer of the penultimate source. So in the absence of a skip on that exact ancestry the same anchor exists and the gap cannot contract. A possible reversal must supply a nonadjacent wide-source seam on this chain, rather than just some wide row anywhere in the tape.

This is a structural exclusion for the additive forcing geometry, not a proof that all admitted chart gaps are nondecreasing. It also does not prove or refute singleton reversal in other geometries.

## Absolute inbox replays

```text
'LogicUnity.CrossRepo.DotWitnessReverseWideSeam.forced_gap_contracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseWideSeam.thin_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseWideSeam.forced_extra_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
/srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseAnchoredGaps.lean:157:24: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseAnchoredGaps.lean:157:39: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseAnchoredGaps.lean:162:24: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseAnchoredGaps.lean:162:39: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps.contraction_forces_skip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps.forced_skipped_ancestry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps.anchored_neighbors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
