# WITNESSES (R): verified reverse projection filters

Active claim: 2026-12-21-1809-dot-witness-reverse. **(R) remains open.** These are structural tests of possible failures for arbitrary valid tapes and genuine nontrivial full completion, not a count of small cases. No repo changes.

**Lean-checked.**
- `DotWitnessReversePinned`: any admitted smaller source keeping the active row pins can reuse the same actual word, with no greater reply on any request. Thus every strict old dominator in a reverse failure decreases a pin.
- `DotWitnessReverseDependencies`: when splicing two comparable admitted sources, each old row needs a common choice only on its *changed* coordinates. Order crossing is a separate directed edge. In an escape, every changed coordinate of every strict old dominator has a dependency path to a changed pin of the active row.
- `DotWitnessReverseGap`: every actual reply lies between the owner plus source distance from the left pin, and the roof minus source distance to the right pin. The right envelope at the smaller source versus the left envelope at the larger source gives pairwise comparison; an escape forces remaining overlap with each strict old dominator.
- `DotWitnessReverseProfile`: one can compare the smaller source's upper bound directly with the actual larger-source reply. In a tight gap the two bounds coincide. If a strictly smaller admitted chart with a tight gap maps to the candidate source by an increasing index map, reverse failure is impossible regardless of how the new reply was produced. Increasing maps cannot contract the left distance.
- `DotWitnessReverseOrbit`: two ordered five-pin rows with actual words have replies in the *opposite* order at a shared request. This rules out comparing **arbitrarily chosen** witnesses by pin profile alone. It does not say all smaller-source replies are larger or that these pin lists extend to comparable admitted full charts.
- `DotWitnessReverseCertificate`: if every strict old dominator can decrease only the lower pin by at least d, and an actual reply's left slack at a request is smaller than d, the reply escapes. An admitted strict old dominator plus these data imply a genuinely minimal completion with nonminimal projection, via `seen_iff`. Certifying all other entries at individual global minima gives the one-pin drop with d = 1. No actual chart satisfying the whole certificate has been found.

**Remaining work.** For a proof, find an admitted strict old dominator with a no-greater feasible reply whenever the old chart is nonminimal. For a refutation, realize the one-gap certificate in a valid tape (or use a different argument that defeats every old dominator). The row-only reversal by itself does neither.

## Absolute inbox Lean replay and axiom audit

```text
'LogicUnity.CrossRepo.DotWitnessReversePinned.lower_requests_same_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePinned.escape_moves_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePinned.no_smaller_pin_fiber_of_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseGap.owner_images' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseGap.reply_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseGap.ordered_replies_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseGap.escape_requires_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbit.actual_reverse_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseDependencies.mix_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseDependencies.escape_dependency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCertificate.one_gap_drop_of_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCertificate.escapes_of_small_slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseCertificate.failure_of_small_slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseProfile.replies_of_upper_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseProfile.tight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseProfile.lower_mono_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseProfile.tight_map_no_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
