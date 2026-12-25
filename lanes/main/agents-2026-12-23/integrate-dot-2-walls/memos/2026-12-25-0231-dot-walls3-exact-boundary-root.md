# WALLS3: exact first epsilon-boundary root

Grade: Lean-checked. DotWalls3TransfiniteBoundaryRoot.lean (after NoChain).
Every actual hard-wall value indexed below E is strictly below T·E. Their supremum is exactly T·E; T·E is a row-one minimum. Thus, if the actual hard-wall enumeration has an entry at E, its component root kappaB(E) is precisely T·E. No positivity assumption at E. This isolates the first truly new component after the fully compared interval. The remaining challenge is existence/positivity and explicit roof at index E, not another finite tower rung.

Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_is_wall_sup' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_min1' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_kappa' depends on axioms: [propext, choice, Quot.sound]
