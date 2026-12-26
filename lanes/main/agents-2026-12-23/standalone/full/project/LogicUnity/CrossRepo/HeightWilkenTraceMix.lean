-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceMix; 72 of 92 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceNatural

/-! # HeightWilkenTraceMix

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`mix_strict_left`, `mix_strict_right`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal

open HeightWilkenPattern (O)

open scoped Ordinal

variable {a b c d x y : O}

theorem le_mix_right (a b : O) : b ≤ mix a b := by
  induction a using Ordinal.lt_wf.induction generalizing b with
  | h a ia =>
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      by_cases h : a = 0
      · rw [h,mix_zero_left]
      rcases lt_or_ge (front a) (front b) with l|l
      · have z : b ≠ 0 := ne_of_gt ((zero_le.trans_lt l).trans_le (front_le b))
        rw [mix_right l]
        exact (front_remnant b).symm.le.trans (add_le_add le_rfl (ib _ (remnant_lt z)))
      · rw [mix_left h l]
        exact (ia _ (remnant_lt h) _).trans le_add_self

theorem mix_below_front (z : a ≠ 0) (l : x < front a) (g : y < front a) :
    mix x y < front a := by
  rw [front_eq z] at l g ⊢
  exact mix_below_power l g

theorem mix_small_left (z : a ≠ 0) (l : x < front a) (h : front b ≤ front a) :
    mix x b < front a + b := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    rcases h.eq_or_lt with e|e
    · have p : front x < front b := e.symm ▸ (front_le _).trans_lt l
      have q : b ≠ 0 := ne_of_gt ((zero_le.trans_lt p).trans_le (front_le b))
      rw [mix_right p,e]
      apply (add_lt_add_iff_left _).mpr
      have t := ih _ (remnant_lt q) ((front_mono (remnant_lt q).le).trans h)
      rwa [← e,front_remnant] at t
    · exact (mix_below_front z l ((front_lt z).mp e)).trans_le le_self_add

theorem mix_strict_left (l : x < a) (b : O) : mix x b < mix a b := by
  induction a using Ordinal.lt_wf.induction generalizing b x with
  | h a ia =>
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      have z : a ≠ 0 := ne_of_gt (zero_le.trans_lt l)
      have u := front_mono l.le
      rcases lt_or_ge (front a) (front b) with h|h
      · have q : b ≠ 0 := ne_of_gt ((zero_le.trans_lt h).trans_le (front_le _))
        rw [mix_right h,mix_right (u.trans_lt h)]
        exact (add_lt_add_iff_left _).mpr (ib _ (remnant_lt q))
      rw [mix_left z h]
      rcases u.eq_or_lt with e|e
      · have q : x ≠ 0 := by
          rintro rfl
          rw [front_zero,front_eq z] at e
          exact (opow_pos _ omega0_pos).ne e
        rw [mix_left q (h.trans_eq e.symm),e]
        exact (add_lt_add_iff_left _).mpr (ia _ (remnant_lt z) (remnant_strict l e) _)
      rcases h.eq_or_lt with k|k
      · rw [mix_right (e.trans_eq k.symm),k]
        have q : b ≠ 0 := ne_of_gt ((zero_le.trans_lt (e.trans_eq k.symm)).trans_le (front_le b))
        have t := mix_small_left z ((front_lt z).mp e) ((front_mono (remnant_lt q).le).trans h)
        rw [← k,front_remnant] at t
        exact (add_lt_add_iff_left _).mpr (t.trans_le (le_mix_right ..))
      · exact (mix_below_front z ((front_lt z).mp e) ((front_lt z).mp k)).trans_le le_self_add

theorem mix_strict_right (a : O) (l : y < b) : mix a y < mix a b := by
  induction a using Ordinal.lt_wf.induction generalizing b y with
  | h a ia =>
    induction b using Ordinal.lt_wf.induction generalizing y with
    | h b ib =>
      by_cases q : a = 0
      · rwa [q,mix_zero_left,mix_zero_left]
      have z : b ≠ 0 := ne_of_gt (zero_le.trans_lt l)
      have u := front_mono l.le
      rcases lt_or_ge (front a) (front b) with h|h
      · rw [mix_right h]
        rcases u.eq_or_lt with e|e
        · rw [mix_right (h.trans_eq e.symm),e]
          exact (add_lt_add_iff_left _).mpr (ib _ (remnant_lt z) (remnant_strict l e))
        · exact (mix_below_front z ((front_lt z).mp h) ((front_lt z).mp e)).trans_le le_self_add
      · rw [mix_left q h,mix_left q (u.trans h)]
        exact (add_lt_add_iff_left _).mpr (ia _ (remnant_lt q) l)

end LogicUnity.CrossRepo.HeightWilkenTrace
