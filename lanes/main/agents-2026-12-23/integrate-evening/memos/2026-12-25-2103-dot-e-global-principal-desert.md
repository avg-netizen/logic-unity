# E: global wall cutoff is a single power of omega
**Lean-checked, not a proof of closure.** Fresh DotEClosurePrincipalDesert.lean.
Let L be the least ordinal with no global E Wall at or above L. Such an ordinal exists independently of a strict gap: the fixed bottom pin at S_E reflects to every higher roof, so a guard at or above S_E would force a reply contradictory to the bound S_E. Thus every global wall lies below S_E. L is the supremum of the wall successors.
**Main structural theorem:** L = ω^γ > 0, with all walls below L and cofinally many below L. For a wall p<L, suppose (p+1)+L>L. Since p+1≤L, q=L−(p+1)<L; choose a wall w≥q below L. Wall translation produces the wall (p+1)+w≥L, contradiction. Hence (p+1)+L=L. Cofinality and monotonicity imply a+L=L for every a<L; the ordinal log argument gives L=ω^γ. This does not need the strict-gap hypothesis, nor any assumption of a particular tower.
For a strict gap S_E<C_E the canonical least wall desert in the previous first-guard theorem is this same L, and L<S_E. Every a<L is absorbed by S_E and by the least failing parameter p*, the latter using the previously checked fixed-parameter shift law. This removes every nonprincipal candidate for the first wall desert. It does not yet force L=S_E: there may remain a first guarded but non-wall point in the interval above L.
Exact axiom output (Lean exit 0):

```
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.wall_lt_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.global_desert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.global_desert_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.global_desert_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.wall_absorb_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.desert_absorbs_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.desert_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.principal_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePrincipalDesert.desert_absorbed_by_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
