import LogicUnity.Lanes.OpusA4.General

/-! Ξ (`candidate`) in the intrinsic form: the supremum over d of the least common fixed
points of the families (Sd d)ⁿ(ω^·). -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

theorem candidate_eq_iSup_Lv : candidate = ⨆ d : ℕ, Lv (Sd d) (scale 0) ω 0 := by
  have mon : Monotone fun d : ℕ => B d (action 0) 0 :=
    (strict_B (calibrates 0).expansive 0).monotone
  have hc : candidate = ⨆ d : ℕ, B d (action 0) 0 := by
    unfold candidate; simp_rw [predicted_eq_B]
  rw [hc]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro d
    exact (mon (Nat.le_add_right d 2)).trans ((P_eq_Lv d).le.trans
      (Ordinal.le_iSup (fun d : ℕ => Lv (Sd d) (scale 0) ω 0) d))
  · apply Ordinal.iSup_le
    intro d
    rw [← P_eq_Lv]
    exact Ordinal.le_iSup (fun d : ℕ => B d (action 0) 0) (d+2)

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.candidate_eq_iSup_Lv
