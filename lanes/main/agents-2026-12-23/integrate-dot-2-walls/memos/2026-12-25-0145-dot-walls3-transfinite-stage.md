# 2026-12-25 — WALLS3 transfinite stage propagation
**Lean-checked** DotWalls3TransfiniteSuccessor and Limit.
The earlier omega-power tower is decomposed into actual successor and
limit theorems with no finite exponent restriction. WallStage records
the exact least source for its reach, positive wall top and exact
endpoint. wallStage_succ advances from any such stage M,r with positive
remainder to (M+r)·ω,r+1. wallStage_limit uses an arbitrary ordinal-indexed
cofinal family of certified stages, the supremum of their reaches,
and a genuine lower-row reflection from that supremum to the new
positive reach. Both clauses are proved for every pure R_n.
The concrete R3 application using the entire R2 canonical wall
enumeration is under check; no new global wall bound is yet claimed.
Verification: both exit 0, standard axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.wallStage_succ' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.wallStage_limit' depends on axioms: [propext, choice, Quot.sound]
