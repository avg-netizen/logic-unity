import LogicUnity.Lanes.AstraA3.TwoMarkers

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA2.Operators

theorem ownerLimit_lt_next : ownerLimit < limitAction siblingOrdinal := by
  let θ := limitAction siblingOrdinal
  have hl : siblingOrdinal < θ := (limitAction_next _).1.1
  have hf : ω^θ = θ := (limitAction_next _).1.2 0
  have hp : 0 < θ := zero_le.trans_lt hl
  have h1 : 1 < θ := (one_lt_opow.2 ⟨one_lt_omega0,hp.ne'⟩).trans_eq hf
  have hw : ω < θ := by simpa using ((isNormal_opow one_lt_omega0).strictMono h1).trans_eq hf
  have princ : IsPrincipal (· * ·) θ := by
    have H := isPrincipal_mul_omega0_opow_opow θ; rwa [hf,hf] at H
  exact ((isNormal_opow one_lt_omega0).strictMono (princ hl hw)).trans_eq hf

/-- Already the first positive dyadic child reaches strictly beyond the next common
fixed point above Λ. -/
theorem next_lt_double_action : limitAction siblingOrdinal < B 2 (B 2 (action 0)) 0 := by
  let g := B 2 (action 0)
  have hg0 := (calibrates 0).expansive
  have hg : Exp g := fun s => (hg0 s).trans (raises_B 2 _ hg0 s)
  have hidx : ω ≤ ω^ω^siblingOrdinal := by
    nth_rw 1 [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
  have lo := (it_strict (raises_B 1) hg0 siblingOrdinal).monotone hidx
  change it (B 1) ω _ _ ≤ g siblingOrdinal at lo
  rw [it_omega] at lo
  have mid : g (g 0) ≤ B 0 g 0 := by
    change _ ≤ Hier g (ω^(0 : O)) 0
    rw [opow_zero,Hier_one]
    exact Ordinal.le_iSup (fun n : ℕ => g^[n] (0 : O)) 2
  have g0 : g 0 = siblingOrdinal := two_zero
  rw [g0] at mid
  exact (lo.trans mid).trans_lt (strict_B hg 0 (by decide : 0 < 2))

theorem double_action_lt_three : B 2 (B 2 (action 0)) 0 < B 3 (action 0) 0 := by
  have h := it_strict (raises_B 2) (calibrates 0).expansive 0 (natCast_lt_omega0 2)
  change it (B 2) (2 : O) _ _ < _ at h
  rw [show (2 : O) = (0+1)+1 by norm_num,iter_succ,iter_succ,iter_zero] at h
  change _ < it (B 2) (ω^ω^(0 : O)) _ _
  rwa [opow_zero,opow_one]

theorem double_lt_flat_three : ω^ω^(B 2 (B 2 (action 0)) 0) < predicted 3 :=
  (isNormal_opow one_lt_omega0).strictMono ((isNormal_opow one_lt_omega0).strictMono double_action_lt_three)

theorem next_lt_double_rank : limitAction siblingOrdinal < ω^ω^(B 2 (B 2 (action 0)) 0) :=
  next_lt_double_action.trans_le ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))

theorem theta_lt_flat_three : ownerLimit < predicted 3 :=
  (ownerLimit_lt_next.trans next_lt_double_rank).trans double_lt_flat_three

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.next_lt_double_rank
#print axioms LogicUnity.Lanes.AstraA3.double_lt_flat_three
#print axioms LogicUnity.Lanes.AstraA3.theta_lt_flat_three
