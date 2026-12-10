import LogicUnity.Lanes.AstraA5.Translation

/-! After the second gadget, a single two-K marker can receive ordinary and
single-K siblings. These mixed tops use only one two-K marker in the unit. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

theorem stage_fixed_below {a j : O} (hj : j < a) (s : O) : level j (stage a s) = stage a s := by
  induction a using Ordinal.limitRecOn with
  | zero => exact (not_lt_bot hj).elim
  | add_one a _ =>
    have h := (push_value (transfinite_calibration a).1 s).1.2 0 (opow_pos _ omega0_pos)
    rw [veblenWith_zero,← stage_push] at h
    exact fixed_down h j (Order.lt_add_one_iff.1 hj)
  | limit l hl _ => exact (stage_limit_least hl s).1.2 _ hj

noncomputable def highDiagonal (a : O) := stage a 0

theorem high_fixed (z : O) : highDiagonal z = z ↔ Joint z := by
  constructor
  · intro h
    change stage z 0 = z at h
    exact ⟨(stage_exp z 0).trans_eq h,fun j hj => by simpa only [h] using stage_fixed_below hj (0 : O)⟩
  · intro h
    have eps := level_epsilon (h.2 0 h.1)
    have hl : IsSuccLimit z := eps ▸ isSuccLimit_opow_left isSuccLimit_omega0 h.1.ne'
    exact le_antisymm ((stage_limit_least hl 0).2 h) (stage_normal 0).strictMono.le_apply

theorem double_calibrates : Calibrates highDiagonal doubleAction := by
  refine ⟨stage_normal 0,stage_exp 0 0,fun z hz => ?_,fun x => (double_next x).1.1,fun s => ?_⟩
  · have h := (high_fixed z).1 hz
    exact level_epsilon (h.2 0 h.1)
  · have h := jointAbove_least s
    exact ⟨⟨h.1.1,(high_fixed _).2 h.1.2⟩,fun z hz => h.2 ⟨hz.1,(high_fixed z).1 hz.2⟩⟩

theorem after_second_calibrates (n : ℕ) :
    Calibrates (diagonal^[n] highDiagonal) (push^[n] doubleAction) := by
  induction n with
  | zero => exact double_calibrates
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact push_calibrates ih

/-- One d, then q copies of b and x additional a's. The first marker has two K,
each b-marker has one K, and the final x markers are ordinary. -/
def secondTailRows (q x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (lowMarkers x (markerSeq 1 q (.mark .nil (bare 2)))) .nil)).rows

theorem raw_second_tail (q x : ℕ) :
    HasRankRaw (secondTailRows q x) (veblenWith (diagonal^[q] highDiagonal) (1+(x : O)) 0) := by
  let l : Forest := .mark .nil (bare 2)
  have op : l.eval.op = doubleAction := bare_act 2 (action 0)
  have H := (atUnit .nil .nil (.node (lowMarkers x (markerSeq 1 q l)) .nil)).rank
  rw [atUnit_val] at H
  change HasRankRaw (secondTailRows q x)
    ((0 : O)+ω^ω^(Hier (lowMarkers x (markerSeq 1 q l)).eval.op (ω^(0 : O)) 0)) at H
  rw [zero_add,opow_zero,low_op,markerSeq_op,op,one_eq] at H
  rwa [calibrated_tail (after_second_calibrates q)] at H

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.high_fixed
#print axioms LogicUnity.Lanes.AstraA5.double_calibrates
#print axioms LogicUnity.Lanes.AstraA5.raw_second_tail
