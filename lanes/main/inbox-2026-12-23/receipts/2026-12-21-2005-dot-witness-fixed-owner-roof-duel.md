# The fixed-owner roof duel for WITNESSES (R)

Active claim 2026-12-21-1809-dot-witness-reverse. **(R) is still open.** This isolates an exact useful counterexample test; it does not assert that the comparison fails.

**Lean-checked general reductions.** With a single request and a pointwise least source, reverse projection is equivalent to existence of a pointwise least completion (`DotWitnessReverseLeast`). If there is a least admitted source within a candidate's old dominance box, checking that one reply fiber suffices to refute reverse projection. For a terminal proper completion, raising the roof to any greater index keeps all already feasible replies, exactly (`DotWitnessReverseRoofDuel)). Thus if the best attainable singleton reply misses the least roof, a prefix that cannot decrease within the box suffices for a genuine counterexample. If the best reply is already feasible at the least roof, its lift dominates the whole fixed-prefix face.

**Lean-checked concrete face.** For `middle` at old prefix [0,1,2,4,256], the entire prefix is frozen below any admitted source with that prefix. At a fixed old roof p, reply r is feasible exactly when an actual four-point orbit 4→256→r→p exists (`DotWitnessReverseMiddleDuel`). A smallest third point that misses the least admitted fourth point therefore refutes (R) without having to rule out an owner change or enumerate the chart's Pareto front. The question is not whether two replies exist at one roof or whether the solver chooses the least reply there.

**Lean-checked exponential bounds, not minima.** `DotWitnessReverseScaleFeedback` gives a general feedback rule for a finite-observed action: scale motion converts a lower exponent at one dyadic input to a stronger exponent at a larger one. Iterate this on the fixed-owner orbit to get third ≥2^26 and fourth ≥2^56, even for non-power third or fourth points. These are finite critical-index bounds, not ordinal calibrations. Separately `DotWitnessReverseRoofSpace` says that if the initial label is below the dyadic owner-shell floor 2^n, an old source with m completion requests already needs roof ≥2^(n+m+1). It follows from fitting the m new names one per dyadic shell; it is not an upper bound or an attainment claim.

**Source-backed hand reduction for the next attempt.** Dougherty's [Critical points in an algebra of elementary embeddings, II](https://arxiv.org/pdf/math/9503204), Proposition 6.6, identifies the first two action values with the first two zero-bit positions. An actual row word sending 0→4 and 1→256 therefore has residue 2^256−17 modulo 2^257; its successor word of the orbit has residue 2^256−16. All the variation relevant to minimizing the third and fourth is in the higher lifts of this one residue. This is a hand application of the cited proposition, not a Lean import. The paper's Theorem 7.2(c) supplies a different critical orbit (critical index 1), not the critical-4 four-point minimum. Its Section 4 block laws and Lemma 6.7 suggest a symbolic lift comparison; their hypotheses cannot be dropped to claim the minima coincide.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseRoofSpace.old_roof_reserves_dyadic_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofSpace.old_roof_single_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseLeast.target_least_projects_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseLeast.descends_of_target_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseLeast.descends_iff_target_has_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseLeast.failure_from_least_in_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofDuel.terminal_raise_to' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofDuel.fails_at_two_roofs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofDuel.best_reply_at_first_roof_dominates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel.finite_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel.lock' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel.orbit_duel_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback.scale_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback.middle_orbit_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 20:11 Central addendum: the orbit residue is Lean-checked

`DotWitnessReversePairResidue.critical_pair_residue_iff` proves the entire low residue directly, with no import of the hand use of Proposition 6.6. For any a<b below the observation cap, an actual finite-observed word of critical index a with first image b has residue exactly 2^b−2^a at height b+1, and that residue suffices for the same two observations. At an earlier height, a low lift would agree with the canonical word for an earlier jump; the final required low lift follows from the bit-clear law. For the fixed-owner duel, every and only lift of the residue 2^256−16 at height 257 supplies the required start of the orbit. The payoff test now concerns the higher-lift actions, not finding or comparing low starting residues.

```text
'LogicUnity.CrossRepo.DotWitnessReversePairResidue.critical_pair_residue_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePairResidue.critical_pair_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePairResidue.middle_pair_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
