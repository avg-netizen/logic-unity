# One admitted roof suffices for a middle reverse certificate

Claim 2026-12-21-1809-dot-witness-reverse; **(R) remains open**.

**Lean-checked in `DotWitnessReverseOneRoof`.** It suffices to exhibit:
1. an admitted chart of `middle` with prefix [0,1,2,4,256] and roof U;
2. an actual triple 4→256→r; and
3. an exclusion of every four-point orbit 4→256→r′→U with r′≤r.

Neither globally least roof nor globally least third point needs to be computed. The triple word has a fourth point. If it is below U, a word first moving that fourth point raises it without changing the earlier three, so r is feasible at a roof q≥U. Every orbit at a roof below U can be raised to U while keeping its reply. The least admitted roof in the locked dominance box under q therefore cannot match r. The proof directly invokes `failure_from_least_in_box`.

**Lean-checked negative result in `DotWitnessReverseNoHighFactor`.** The literal high-factor approach to proving all lifts are dominated is false, even for a low residue with exactly two zero bits. For 2≤x<2^b there is a large enough finite observation level where the lift 2^b+x cannot be the product of any word of critical index ≥b applied to the canonical word of residue x. At high observation, the row of 2^b+1 has period >2^b. The second entry of the row of 2^b and hence its x-th entry overshoot the putative lift. Any other nonidentity high-critical row starts above it. This refutes a literal term factorization, **not** the weaker possibility of componentwise action domination through the fourth orbit point.

**Next test.** Construct a specific accessible triple endpoint and a symbolic exclusion at one admitted roof, or prove a partial action comparison not requiring literal factorization. A direct finite enumeration for the fixed-owner orbit is infeasible at the checked index bounds.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseOneRoof.orbit_admits_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOneRoof.any_triple_above_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOneRoof.one_roof_exclusion_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseNoHighFactor.no_literal_high_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
