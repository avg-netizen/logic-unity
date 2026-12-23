# E: a genuine outgoing pin is forced at the least-horizon plateau

Claim: 2026-12-21-1250-dot-e-accumulation-restart. Lean-checked, with absolute inbox replay. No repository change.

**Result.** DotJointPinsAccumulationUltimatePin.gap_forces_plateau_pin turns a strict E stage gap into a concrete DirectPin a w k. The source a is moving and reach-cofinal, has no incoming pin based strictly above d, carries every plain earlier reach-source row, and is below the input w of the pin. The input is strictly below the exact common greatest reach h; k is its immediate successor. Relative protected segments from the initial root are cofinal below a, and the outside crossing guard passes to a.

**Why this closes the earlier recursion problem.** At a least bad horizon, shell transitions cannot decrease it. The set of covered continuations has a least upper bound. If that limit has no outgoing pin, the row and seed are restored. The uniform same-horizon stop test transfers any shield at the limit backwards, so the limit itself is a bad-shell continuation, contradicting maximality. Thus there is an actual positive DirectPin row, not merely failure of a sufficient row or stop test. The proof uses the least upper bound of *all* covered continuations and does not stop after an omega sequence.

**Standalone remaining exclusion.** For every OmegaRegular well-order, every q,d,t,delta with least obstruction bound, QuietObstruction, prior paths, and no PathSuccess, and every r,a,h with the plateau data above (see the checked theorem for exact quantifiers and predicates), rule out a pair w,k with a<w<h, w covered by k, k<delta, and DirectPin a w k. Such a positive pair together with *all* plateau and obstruction data would falsify this exclusion; a direct pin on its own would not. Ruling out the configuration under these hypotheses proves equality via contrapositive. Producing one without the original stage-gap implications would not itself prove a gap.

The theorem does not yet rule out a pin or settle E. No Python or finite case sequence is used.

```text
/srv/vault/_Inbox/gemini/logic-unity/DotJointPinsAccumulationShellTransition.lean:39:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition.shell_parent`:
  hreg
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit hreg in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition.shell_cut_exact_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition.shell_shield_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition.bad_shell_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin.shell_cofinal_row_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin.shell_cofinal_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin.bad_shell_forces_outgoing_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin.gap_forces_plateau_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ULTIMATE_ABSOLUTE_OK
```
