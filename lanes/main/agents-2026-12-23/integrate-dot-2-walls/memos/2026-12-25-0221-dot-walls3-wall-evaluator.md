# 2026-12-25 02:21 CST — arithmetic evaluator for all R3 wall indices below E
**Lean-checked** WallEval.sound and WallEval.total. Every actual
hard-wall index i below E (least epsilon > C) has a finite arithmetic
evaluation trace using the full R2 lhValN table and T, without consulting
an unknown R3 value. Rules: below C use the R2 table; at C use T;
use additivity and at C·ω^a (>C) evaluate a recursively, then
return T·ω^a + T + value(a). Recursion terminates since a<C·ω^a
for all a<E. Soundness is against the actual pure R3 hard-wall
enumerator in coreBoundN 3. This removes the apparent circularity
in the extended tower's use of its own wall values.
Still ordinal arithmetic, not a computable notation system for E.
Verification exit 0:
'LogicUnity.CrossRepo.DotWalls3Transfinite.WallEval.sound' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.WallEval.total' depends on axioms: [propext, choice, Quot.sound]
