-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceNatural; 78 of 115 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenPatternTrace

/-! # HeightWilkenTraceNatural

16 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`front`, `remnant`, `front_zero`, `front_eq`, `front_le`, `front_lt`, `front_mono`, `front_remnant`,
`remnant_lt`, `remnant_strict`, `mix`, `mix_zero_left`, `mix_left`, `mix_right`, `mix_below_power`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal

open HeightWilkenPattern (O)

open scoped Ordinal

variable {a b c d x y : O}

noncomputable def front (a : O) : O := if a = 0 then 0 else ω ^ log ω a

noncomputable def remnant (a : O) : O := a - front a

theorem front_zero : front 0 = 0 := if_pos rfl

theorem front_eq (h : a ≠ 0) : front a = ω ^ log ω a := if_neg h

theorem front_le (a : O) : front a ≤ a := by
  by_cases h : a = 0
  · rw [h,front_zero]
  · rw [front_eq h]
    exact opow_log_le_self _ h

theorem front_lt (h : b ≠ 0) : front a < front b ↔ a < front b := by
  constructor
  · intro l
    by_cases z : a = 0
    · subst a
      rwa [front_zero] at l
    · rw [front_eq h,front_eq z] at l
      rw [front_eq h]
      exact lt_opow_of_log_lt one_lt_omega0
        (((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt).mp l)
  · exact fun l => (front_le _).trans_lt l

theorem front_mono (l : a ≤ b) : front a ≤ front b := by
  by_cases h : a = 0
  · rw [h,front_zero]
    exact zero_le
  have t : b ≠ 0 := ne_of_gt ((lt_of_le_of_ne zero_le (Ne.symm h)).trans_le l)
  rw [front_eq h,front_eq t]
  exact (isNormal_opow one_lt_omega0).strictMono.monotone (log_mono_right _ l)

theorem front_remnant (a : O) : front a + remnant a = a :=
  Ordinal.add_sub_cancel_of_le (front_le _)

theorem remnant_lt (h : a ≠ 0) : remnant a < a := by
  rw [remnant,front_eq h]
  exact sub_omega0_opow_log_lt h

theorem remnant_strict (l : a < b) (e : front a = front b) :
    remnant a < remnant b := by
  refine (add_lt_add_iff_left (front b)).mp ?_
  rw [front_remnant, ← e, front_remnant]
  exact l

noncomputable def mix (a b : O) : O :=
  if _h : a = 0 then b else
  if _z : b = 0 then a else
  if front b ≤ front a then front a + mix (remnant a) b
  else front b + mix a (remnant b)
termination_by (a,b)
decreasing_by
  · exact Prod.Lex.left _ _ (remnant_lt _h)
  · exact Prod.Lex.right _ (remnant_lt _z)

theorem mix_zero_left (b : O) : mix 0 b = b := by rw [mix,dif_pos rfl]

theorem mix_zero_right (a : O) : mix a 0 = a := by
  by_cases h : a = 0
  · rw [h,mix_zero_left]
  · rw [mix,dif_neg h,dif_pos rfl]

theorem mix_left (h : a ≠ 0) (l : front b ≤ front a) :
    mix a b = front a + mix (remnant a) b := by
  by_cases z : b = 0
  · rw [z,mix_zero_right,mix_zero_right,front_remnant]
  · rw [mix,dif_neg h,dif_neg z,if_pos l]

theorem mix_right (l : front a < front b) :
    mix a b = front b + mix a (remnant b) := by
  by_cases h : a = 0
  · rw [h,mix_zero_left,mix_zero_left,front_remnant]
  have z : b ≠ 0 := ne_of_gt ((zero_le.trans_lt l).trans_le (front_le b))
  rw [mix,dif_neg h,dif_neg z,if_neg l.not_ge]

theorem mix_below_power (ha : a < ω ^ c) (hb : b < ω ^ c) :
    mix a b < ω ^ c := by
  induction a using Ordinal.lt_wf.induction generalizing b with
  | h a ia =>
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      by_cases h : a = 0
      · rwa [h,mix_zero_left]
      rcases lt_or_ge (front a) (front b) with l|l
      · have z : b ≠ 0 := ne_of_gt ((zero_le.trans_lt l).trans_le (front_le b))
        rw [mix_right l]
        exact isPrincipal_add_omega0_opow _ ((front_le b).trans_lt hb)
          (ib _ (remnant_lt z) ((remnant_lt z).trans hb))
      · rw [mix_left h l]
        exact isPrincipal_add_omega0_opow _ ((front_le a).trans_lt ha)
          (ia _ (remnant_lt h) ((remnant_lt h).trans ha) hb)

end LogicUnity.CrossRepo.HeightWilkenTrace
