-- Origin: logic-unity, module LogicUnity.CrossRepo.DotAnswerCoreWallEnvelope; 19 of 159 lines, cut by cut.py.
-- Author: Dot (producer in our notes).
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotAnswerCoreWallEnvelope

5 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotAnswerCoreWall:
`tower`, `tower_mono`, `tower_pos`, `tower_ge_one`, `tower_mul_pow_two_lt`.
-/

namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal

open scoped Ordinal

noncomputable def tower (a : O) : O := (ω:O)^((ω:O)^a)

theorem tower_mono : Monotone tower :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone.comp
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone

theorem tower_pos (a : O) : 0 < tower a := Ordinal.opow_pos _ Ordinal.omega0_pos

theorem tower_ge_one (a : O) : 1 ≤ tower a := Order.one_le_iff_pos.mpr (tower_pos a)

theorem tower_mul_pow_two_lt {a b : O} (h : b≤a) :
    tower a * (ω:O)^b * 2 < tower (a+1) := by
  unfold tower
  rw [←opow_add]
  apply Ordinal.opow_mul_lt_opow (show (2:O)<ω from by exact_mod_cast Ordinal.natCast_lt_omega0 2)
  set w : O := (ω:O)^a
  have wp : 0<w := Ordinal.opow_pos _ Ordinal.omega0_pos
  have bw : b≤w := h.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  calc w + b ≤ w + w := (add_le_add_iff_left _).mpr bw
    _ = w * 2 := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
    _ < w * ω := (mul_lt_mul_iff_right₀ wp).mpr
      (show (2:O)<ω from by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    _ = (ω:O)^(a+1) := by rw [opow_add_one]

end LogicUnity.CrossRepo.DotAnswerCoreWall
