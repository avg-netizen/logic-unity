# 2026-12-25 02:03 CST — first missing wall index is an epsilon
**Lean-checked** DotWalls3TransfiniteMissingIndex and FirstIndex.
For every n≥2, if H₀ is the least non-positive hard wall below
coreBoundN n in the pure canonical presentation, its index λ in the
actual hard-wall enumeration (not the positive-code enumeration)
satisfies ω^λ=λ. This uses the localized exact second recurrence,
the exact root δ and its reach to H₀, and the fact that *every earlier*
hard wall is canonical. It does not assume HardWallConverseN n.
For R3, the first proper third-row target T has exact actual wall
index C = canonicalAnswer 2 in every larger interval. Thus any least
missing R3 wall has epsilon index λ strictly greater than C.
This is a new structural barrier on the index in addition to the
new ordinal-value barrier. It does not assert the missing index
exists or that no epsilon index can fail.
Verification: both files exit 0, standard axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.least_missing_wall_index_epsilon' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.first_target_index' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.least_missing_R3_index_strictly_above_R2' depends on axioms: [propext,
 choice,
 Quot.sound]
