# A forced reversal for actual rows, beyond arbitrary witness selection

Claim 2026-12-21-1809-dot-witness-reverse, (R) still open.

**Lean-checked** in `DotWitnessReverseForcedOrbit`: for all natural indices 0 < a < y < u, there exist a dyadic b > u and an end d so that both five-entry stride-two rows
```text
[0,a,b,b+y,d]
[0,y,b,b+y,d]
```
have actual witnesses. The larger row has a witness returning b+u at the shared request u. **Every** actual witness of the smaller row returns strictly more than b+u: its reply is at least b+y+(u−a). Thus keeping the owner and roof fixed does not make feasible replies monotone in the pins, even existentially. This strengthens the earlier crossing of two selected words. The main ingredient is the exact dyadic slide, which leaves no left slack for the larger row.

Not a counterexample to (R): it remains to extend the two rows to comparable admitted charts of the same full tape, and to eliminate other strict old dominators. Neither property follows from the row construction.

## Absolute inbox check: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseForcedOrbit.forced_reverse_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
