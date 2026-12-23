# Exact two-cap test for the fixed-owner middle duel

Claim 2026-12-21-1809-dot-witness-reverse. **(R) remains open.** Source is `middle` on the locked prefix [0,1,2,4,256]. This changes the actual exclusion target from a front or orbit search to two column tests on a single residue branch.

**Lean-checked in `DotWitnessReverseRoofCaps` and `DotWitnessReverseTwoCaps`.** Write a₀=2^256−17, the exact low residue of the row word when its first two values are 4,256. Pick a bound R≥256 and an admitted roof U>R. Then the following two statements imply failure of reverse projection:
1. At height R+1, some residue over a₀ has column 4 not at the terminal value. This provides an actual triple 4→256→r with r≤R.
2. At height U+1, every residue over a₀ with column 16 equal to 2^U has column 4 at the terminal value after projecting to height R+1.

Statement (2) is **equivalent**, not merely sufficient, to exclusion at U of all four-point witnesses with third point ≤R. The column positions are 2² and 2⁴, whereas R and U are heights. The generic terminal-height image law justifies the exact column value 2^U. Together with the one-roof theorem this avoids examining any other old roof, any other owner, or pointwise frontier enumeration.

For symbolic work, condition (1) is existence of a period exceeding 4 on the lower branch; condition (2) says all lifts which first exceed period 16 at U+1 came from branches still at period at most 4 through R+1. This is not an assertion of a separation. Literal exhaustive tables at these heights are not a feasible proof strategy; use residue or observer structure.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseRoofCaps.row_start_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofCaps.roof_exclusion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseTwoCaps.visible_supplies_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseTwoCaps.two_caps_refute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
