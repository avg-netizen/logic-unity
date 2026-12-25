# WALLS3: the first epsilon-indexed component exists inside the core

Grade: Lean-checked. DotWalls3TransfiniteBeyond.lean (imports BoundaryRoot and repository LineagesImage).
Every proper third-row triple has middle strictly above T·E, including the equality boundary, since the boundary is row-one minimal. The actual canonical tripleCode provides a positive hard wall strictly above that boundary and strictly below coreBoundN 3. Since every wall indexed below E lies strictly below T·E, the index of the canonical triple is at least E. In particular E is strictly in the domain of the actual hard-wall enumeration. The conditional formula in BoundaryRoot is now unconditional: kappaB(E)=T·E.

This proves actual existence of the component at E; it does not identify its roof lhB(E) nor prove that roof positive. No new finite numerical claims.

Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.triple_middle_gt_frontier' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.canonical_triple_beyond_boost' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_in_domain' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_kappa_unconditional' depends on axioms: [propext,
 choice,
 Quot.sound]
