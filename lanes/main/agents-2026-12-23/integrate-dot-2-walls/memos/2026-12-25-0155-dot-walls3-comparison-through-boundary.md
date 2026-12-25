# 2026-12-25 01:55 CST — full strict-pair comparison through the new WALLS3 boundary
**Lean-checked** four modules Marks, Read, Compare, Base.
For T the first proper R3 target, A its unique proper row-3 source,
C = canonicalAnswer 2, and Q = T·ω^C + T + T:
1. Every strict pair x<y≤Q has a finite arithmetic TowerRead trace
   into either a negative answer, a row-one-only answer, or a pair
   u<w≤T. The rules use only certified hard-wall cuts, finite
   block shifts, minimum-root cuts/shifts, and the explicit ordinal
   wall stages. Totality is by transfinite induction on stage index.
2. R3_compare_by_R2_first_edge proves exact correctness: for k=1,2
   use the canonical R2 relation at the residual pair; for k=3 the
   residual edge is precisely (A,T). No R3 data above T is consulted.
3. local_hardWallConverse_R2_exponential proves EVERY hard wall ≤Q
   is positive. Combined with posMinSet_eq_canonicalRange this is
   WALLS3 on the entire new interval, not just an attained-rank bound.
4. The numerical sub-epsilon control checks are kernel-checked via
   R1Calculator.endpoint and intervalCheck, by decide.

This describes the reopened interval far past T·ω^ω. It is not yet
an effective notation-level algorithm for arbitrary pure-R3 inputs:
the trace existence theorem uses classical ordinal operations and
the base R2 comparison. Above Q and at coreBoundN 3 the general
HardWallConverseN 3 remains open.
Verification: four exit 0, standard axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.towerWallStage' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.TowerHardMark.hard' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.TowerRead.sound' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.TowerRead.output_bounded' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.TowerRead.total_at_stage' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.R3_compare_through_R2_exponential' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.R3_compare_by_R2_first_edge' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.local_hardWallConverse_R2_exponential' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.base_calculator_checks' depends on axioms: [propext, choice, Quot.sound]
