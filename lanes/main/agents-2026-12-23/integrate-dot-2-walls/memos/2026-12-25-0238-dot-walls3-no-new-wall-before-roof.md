# WALLS3: no new hard wall in the first epsilon component

Grade: Lean-checked. DotWalls3TransfiniteNextComponent.lean (after FirstRoof).
The actual first new roof H satisfies H ≥ L·ω for L=T·E, because L+H=H implies L·n+H=H for every natural n. No hard wall occurs at any ordinal in [L,H): L ≤₁ H crosses each such proposed cut. Thus unconditional HardWallConverse holds for every hard wall strictly below H, in particular for all y<L·ω, not just below L. H itself remains unresolved.
Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_first_roof_ge_root_omega' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.local_hardWallConverse_before_first_new_roof' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.local_hardWallConverse_root_omega' depends on axioms: [propext,
 choice,
 Quot.sound]
