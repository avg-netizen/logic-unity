# E: uniqueness of the forced pin, exact roof, and the side branches

Same active claim. All modules below replayed with Lean, inbox-only.

- The outgoing pin from the plateau has exactly one input w. A later outgoing pin would transport an earlier pin into a plain reach ancestor, contradicting its row. The target w is an immediate reach child of a and a is its only proper incoming origin above d.
- A marked row reached from a has ordinary agreement unless its distinguished input is literally w and the roof is literally its immediate successor k. Above k, putting the actual pin into the finite support enforces the plateau mark.
- If k is below the horizon h, whole pins reflect into cofinally many active side branches below a. Those images do not reach a, and each has an exact smaller horizon. Neither fact gives badness of the side branch.
- If k=h, a finite test excludes an exact plateau landing: it would have to carry the short initial pin to w and place its next point at or above h while preserving a later point with image at most h. A terminal shield therefore transfers to the initial frame without an ordinary row at the plateau. The stronger gap witness retains that initial bad shell.

The two cases remain open. In the high case the missing step is transporting badness, not transporting the positive pin. In the terminal case it is obtaining the terminal shield, not classifying the exceptional roof. This is not an equality proof or a synthetic counterexample.

```text
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin.plateau_no_two_pins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin.plateau_pin_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin.plateau_pin_only_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof.plateau_row_or_literal_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSidePins.high_plateau_pin_forces_side_pins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalTransfer.no_lift_terminal_plateau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalTransfer.terminal_plateau_shield_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauWitness.gap_forces_plateau_pin_with_bad_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PIN_CLASSIFICATION_ABSOLUTE_OK
```
