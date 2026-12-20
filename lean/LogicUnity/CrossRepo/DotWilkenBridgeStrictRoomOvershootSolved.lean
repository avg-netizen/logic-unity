import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootIndex DotWilkenBridgeStrictRoomClassification
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

def secondCoefficientPoint : O := deriv (deriv G) 0

theorem first_native_overshoot_is_second_coefficient {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {b : O | Overshoot R b} secondCoefficientPoint := by
  obtain ⟨a,M⟩ := first_overshoot_exists hR
  obtain ⟨j,_,⟨e⟩⟩ := exists_strict_cycle_order R a
  let t : StrictCycleUpTo R a := ⟨a,le_rfl,M.1.1⟩
  have EA : (e t).1=a := (strict_cycle_overshoot_iff_position_eq_base hR e t).1 M.1.2
  have Aj : a<j := EA ▸ (show (e t).1<j from (e t).2)
  have E := M.1.1.2.1
  have AH := M.1.1.1
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have N := isNormal_deriv G
  have Fp : deriv G a=a := by
    apply le_antisymm
    · rw [N.apply_of_isSuccLimit Lim]
      apply Ordinal.iSup_le
      intro k
      let w : Set.Iio j := ⟨k.1,k.2.trans Aj⟩
      have WT : w < e t := (show w.1 < (e t).1 from k.2.trans_eq EA.symm)
      have B : e.symm w < t := (e.symm.strictMono WT).trans_eq (e.symm_apply_apply t)
      have F := (strict_order_before_overshoot_is_derivative hR M e w B).1
      exact F.symm.trans_le B.le
    · apply le_of_forall_lt
      intro z Z
      have Cof := (cofinal_strict_cycle_order_iff hR e t (fun _=>True)).2
      obtain ⟨b,B,C,_⟩ := Cof ⟨EA.symm ▸ Lim.pos,fun i I=>by
        have T : i+1 < a := Lim.add_one_lt (I.trans_eq EA)
        exact ⟨⟨i+1,T.trans Aj⟩,lt_add_one _,T.trans_eq EA.symm,trivial⟩⟩ z Z
      have G := (strict_order_before_overshoot_is_derivative hR M e (e b)
        (by rw [e.symm_apply_apply]; exact C)).1
      rw [e.symm_apply_apply] at G
      exact B.trans_le (G.trans_le (N.monotone ((show (e b).1 ≤ (e t).1 from (e.strictMono C).le).trans_eq EA)))
  let c := secondCoefficientPoint
  have CA : c ≤ a := by
    obtain ⟨k,K⟩ := (mem_range_deriv N).2 Fp
    exact ((isNormal_deriv (deriv G)).monotone (zero_le (a:=k))).trans_eq K
  have Fix : deriv G c=c := deriv_fp N 0
  have FixG : G c=c := by simpa only [Fix] using deriv_fp G_normal c
  have CE : IsEps c := FixG ▸ G_eps c
  have H := CA.trans AH
  have S : c^ω < muVal R c :=
    (idx_power CE).symm.trans_lt
      (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR) FixG H)
  have Eq : c=a := CA.eq_of_not_lt fun L=>by
    let d : StrictCycleUpTo R a := ⟨c,CA,H,CE,S⟩
    have F := (strict_order_before_overshoot_is_derivative hR M e (e d)
      (by rw [e.symm_apply_apply]; exact L)).1
    rw [e.symm_apply_apply] at F
    have EC := N.strictMono.injective (F.symm.trans Fix.symm)
    exact L.not_ge (M.2 ⟨d.2.2,(strict_cycle_overshoot_iff_position_eq_base hR e d).2 EC⟩)
  change IsLeast {b : O | Overshoot R b} c
  exact Eq.symm ▸ M

#print axioms first_native_overshoot_is_second_coefficient
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
