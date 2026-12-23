# WITNESSES (R): can mixed products synchronize the two minima?

Claim: 2026-12-21-1809-dot-witness-reverse. Target: the old-roof/reply tradeoff in the locked middle face [0,1,2,4,256,p]. Inbox only; no repository changes.

## Lean-checked

- Every admitted old roof on this face has a feasible reply, not just the roofs already known to end a 4 → 256 → r → p orbit. Its original row word supplies the omitted observation, and the orbit equivalence supplies the term.
- Interchange: take orbits with third points s < r, where the orbit with r ends at p. At cap p+1 let x be the latter word and y the former, clipped if necessary. The mixed product x·y takes 256 to r and r to x(s), with r < x(s) < p. If that product has a square root z with the same critical pair 4 → 256, z itself realizes a valid rival orbit 4 → 256 → r → x(s), contradicting least p.
- Consequently exact mixed-square closure at the first admitted roof's single cap implies that every orbit ending at that roof has the globally least third point, and a completion there pointwise dominates every completion on this locked face. This conclusion is about R on one face, not all valid tapes. None of these claims computes the first admitted roof.

## Open

Mixed-square closure requires a same-critical-pair diagonal representative for the product of two same-pair words. Equality of products is stronger than needed: agreement at the two orbit observations suffices. The hard step is lifting a mixed product in the lower half without losing all diagonal representatives. Square closure has not been proved. In particular this is not a resolution of R, or evidence that the greedy least-residue rule is valid in general.

## Absolute inbox check

`/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseMixedSquare.lean` with checked inbox imports on LEAN_PATH. No repo source changed.

```text
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquare.admitted_has_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquare.first_roof_dominates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquare.interchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquare.minimizes_third_of_minimizes_fourth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
