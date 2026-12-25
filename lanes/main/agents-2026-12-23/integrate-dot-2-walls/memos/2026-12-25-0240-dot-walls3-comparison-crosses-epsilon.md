# WALLS3: comparison crosses the epsilon root itself

Grade: Lean-checked. DotWalls3TransfiniteComponentRead.lean after NextComponent.
For all x<y<L·ω with L=T·E, there is a finite exact comparison trace for all three relations using only evaluated lower R3 wall arithmetic, pure R2 and the unique first R3 edge. Instead of inventing a new wall at L, use its actual row-one minimum: across L all rows are false; from L to any y in (L,L·ω) exactly row one holds; on strictly positive offsets shift down by L, which strictly decreases y below L·ω. This is an unconditional uniform comparison theorem across the first epsilon root (not merely a bound on walls) without assuming positivity of the next roof.

At L·ω the shift need not decrease and a truly new rule is required. The actual first roof H may be strictly larger than L·ω. HardWallConverseN 3 remains open; the theorem is not an effective notation algorithm for arbitrary R3 ordinals.

Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.ComponentRead.total' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.ComponentRead.sound' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.R3_compare_through_epsilon_root_omega' depends on axioms: [propext,
 choice,
 Quot.sound]
