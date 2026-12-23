# Higher operators preserve semantic monotonicity at the next type

Grade: **Lean-checked**, `DotRankWidthUpperHigherSemantics.lean`.

A generic family-semantic lemma proves preservation and domination of arbitrary simultaneous fixed-point Meta families. The operation which closes all finite iterates of a higher transform itself preserves semantic Meta support and monotonicity between Meta transformations. By induction every `higher r`, at arbitrary finite r, has this property, and so does `omegaHigher` (the closure of all finite higher levels). Hence all the new actual width-preserving operators also satisfy the semantic hypotheses of the general catalogue obstruction: adding any fixed finite selection of these as primitives in the earlier composition/omega grammar does not repair that grammar's upper calibration.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics.higher_sem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics.omega_sem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics.omega_sem_higher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
