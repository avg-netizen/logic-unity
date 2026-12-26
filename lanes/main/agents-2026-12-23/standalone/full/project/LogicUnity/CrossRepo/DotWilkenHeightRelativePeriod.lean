-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativePeriod; 7 of 199 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry

/-! # DotWilkenHeightRelativePeriod

1 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`successor_multiple_no_proper_first`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O BinaryRow rel1 rel2 rel1_le rel2_le rel1_spec rel1_refl rel2_le_rel1 rel1_between)

open RnCarlson2016Part1Sec2

theorem successor_multiple_no_proper_first {ρ j y : O} (hρ : 0<ρ)
    (lt : ρ*(j+1)<y) : ¬rel1 ρ (ρ*(j+1)) y := by
  intro R
  have qj := (mul_lt_mul_iff_right₀ hρ).2 (lt_add_one j)
  obtain ⟨x,qx,xa,k,rfl⟩ := rel_strict_mult_cofinal hρ lt R _ qj
  exact ((mul_lt_mul_iff_right₀ hρ).1 qx).not_ge
    (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ hρ).1 xa))

end LogicUnity.CrossRepo.DotWilkenHeight
