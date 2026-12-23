# WITNESSES (R): optimal spines and exact four-factor cores

Claim 2026-12-21-1809-dot-witness-reverse. Inbox only; no repo edits.

## Lean-checked

- **Forward graph of pair states.** A pure word's critical orbit is the generator orbit transported through the left factors of its right spine, with the exact finite application law at every observation. Delete any factor that fixes the first two current points. This preserves the final critical pair and can only lower the remaining observations. Below the cap, every retained factor strictly advances the second point, and the gap between the first two points cannot contract. Thus the 4 → 256 pair needs at most 255 active stages (and at most four that move the first point).
- **Prune intermediate states without losing an optimal orbit.** If a realized fourth point is below the cap and the final pair of tail coordinates is Pareto-optimal, every intermediate suffix is Pareto-optimal for its own first two coordinates. A strictly better intermediate tail would stay strictly better after applying the same next word. Every optimum therefore has an active-spine certificate with optimal intermediate states. This bounds the number of transitions, not the complexity or number of options for each factor.
- **Stronger exact split, without dropping observations.** Left distributivity moves factors that fix the current first point outward across factors that advance that point; the conjugated factors still fix the new first point. Every word with critical pair 4 → 256 has an equal residue at the observation cap given by a core of at most four consecutive first-advancing factors on the generator, followed only by factors of critical index above 4. This separates the hard motion of the lower point from subsequent high moves. The reformulation is exact even for nonoptimal words.
- **Positive control at arbitrary returned levels.** For the shifted pair a → a+1, a returned level a≥5, the coordinatewise minimum third/fourth is (a+2,a+4), attained together. At a≥17 the later-cap mixed-square obstruction still exists there. Thus failure of the unrestricted mixed shortcut is genuinely compatible with synchronized minima; it does not imply failure of (R).

## Remaining obstruction

For 4 → 256, compare the Pareto tails of the possible cores followed by high factors that move the second point to 256. It is not enough to evaluate one core or one shell. A proof would need an exchange/least-tail principle for those transitions; a refutation must leave an actual first-roof exclusion rather than a later-cap mixed-product obstruction. No exact first roof or global least reply has been computed, and (R) remains open.

## Absolute inbox replays

The five modules below used the prescribed absolute inbox Lean replay and checked inbox imports on LEAN_PATH.

```text
'LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine.orbit_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine.trim' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine.trim_middle_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal.prefix_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal.optimal_middle_spine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks.firstMoves_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks.holds_first_iff_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks.gap_nondecreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks.middle_first_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseOrbitShell.push' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitShell.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitShell.middle_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseShiftMinima.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseShiftMinima.attains' depends on axioms: [propext, Classical.choice, Quot.sound]
ABSOLUTE_CHECK_OK
```
