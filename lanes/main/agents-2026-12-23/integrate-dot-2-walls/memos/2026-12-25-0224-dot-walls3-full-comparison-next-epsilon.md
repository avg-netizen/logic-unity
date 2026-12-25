# 2026-12-25 02:24 CST — full comparison on the self-extended interval
**Lean-checked** GlobalRead and GlobalCompare. Every strict pair
x<y<T·E (E the least epsilon above the complete R2 answer)
admits a finite arithmetic GlobalRead trace. It uses only WallEval
arithmetic marks, hard-wall cuts, finite translations and minimum-root
cuts/translations. The reduction terminates by nested induction on
the actual upper ordinal and the tower exponent; zero-cut repetitions
use the earlier stage. Each residual pair u<w≤T is checked by the
canonical R2 relation for rows 1 and 2, and by the unique first
third-row pair for row 3. Thus comparison in the entire enlarged
interval is structural and has no unexplained call to the R3 row
predicate or R3 hard-wall enumeration above T. It remains a
classical ordinal arithmetic derivation, not an effective notation
algorithm on arbitrary coded inputs.
Verification, both exit 0:
'LogicUnity.CrossRepo.DotWalls3Transfinite.GlobalRead.sound' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.GlobalRead.output_bounded' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.GlobalRead.total' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.R3_global_compare_by_R2_first_edge' depends on axioms: [propext,
 choice,
 Quot.sound]
