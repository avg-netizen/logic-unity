# Every admitted chart obeys an alignment gap law

Claim 2026-12-21-1809-dot-witness-reverse. **(R) remains open.** These general theorems rule out the preceding dyadic forced-reversal family as a way to obtain a full counterexample.

**Lean-checked** in `DotWitnessReverseThinBarrier`:
- At every noninitial slot of every admitted chart, the entry and its successor are the last two points of an actual triple with strictly smaller critical point. The induction handles arbitrary width: take the last two source pins of the current row, raise an earlier triple to that pair, and apply the actual finite-table row word to it.
- Consequently if b > 0 is at a noninitial slot and 2^n divides b, every later chart point is at least b+2^n. The stronger return-chain form gives next ≥ 2b−c for any `Returns b c`. For b a power of two the next point is at least 2b.
- If b is an odd multiple of 2^n the bound b+2^n is attained by a triple with critical point b−2^n. That sharpness is local (a triple), not a guarantee of sharpness in a specified full tape.
- The forced-reversal construction chose dyadic b and also required b+y in the same row, with y<b. No admitted chart contains those two pins in that order at these positions. Inserting intermediate rows or increasing width cannot fix this construction.

**Lean-checked** in `DotWitnessReverseOwnerBarrier`: for any actual completion, every new reply must be at least p+2^n whenever 2^n divides the positive owner p. This is an intrinsic constraint from the completed tape, not an envelope from the chosen word. If every strict admitted old dominator has one such bound above the actual first new reply, the reply escapes; with an admitted strict old dominator this gives a genuine failure of (R). This owner-based certificate does not by itself construct a chart.

**Next structural test.** The intrinsic bound dips after a dyadic boundary (for example from 2p at owner p to p+2 at owner p+1 when p is a power of two ≥ 2). Determine when actual words can follow this dip. A triple linking a source gap pin a to request u transports to an orbit linking the owner to the reply. If the transported critical point is below the preceding dyadic boundary, the actual reply cannot follow the dip. For a one-unit owner increase, an escape by this mechanism requires the source pair to have only one viable triple origin, and that origin has to land exactly on the prior boundary.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.aligned_later_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.odd_multiple_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.neighbor_return_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.aligned_neighbor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.admitted_neighbors_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.dyadic_neighbor_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.no_short_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.thin_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.no_incoming_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseThinBarrier.must_be_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier.owner_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier.escapes_of_owner_barriers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier.failure_of_owner_barriers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
