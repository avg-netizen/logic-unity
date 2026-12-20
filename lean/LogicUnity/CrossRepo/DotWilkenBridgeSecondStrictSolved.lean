import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed
  strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeAfterRestartClassification DotWilkenBridgeStrictCycleReflection
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2400000

def secondPoint : O := deriv G 1

theorem secondPoint_above_first : point < secondPoint :=
  (isNormal_deriv G).strictMono zero_lt_one

theorem next_strict_native_cycle_eq_second_point {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {b : O | NextStrict R b} secondPoint := by
  obtain ⟨s,M⟩ := next_strict_exists hR
  obtain ⟨j,_,⟨e⟩⟩ := exists_weak_cycle_order R s
  obtain ⟨PS,SH,S⟩ := M.1
  have E := SH.2.1
  let b : WeakCycleUpTo R s := ⟨s,le_rfl,SH⟩
  have ES : (e b).1=s := (weak_cycle_strict_iff_position_eq_base hR e b).1 S
  have L := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have TS : s=G s := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro z Z
      obtain ⟨c,zc,CS,EC,W⟩ := strict_cycle_has_cofinal_donors hR SH.1 E S
        (max point z) 0 (max_lt PS Z) (one_lt_of_eps E).pos
      have WC : WeakCycle R c := ⟨CS.le.trans SH.1,EC,W.elim le_of_lt (fun Q=>Q.1.ge)⟩
      let a : WeakCycleUpTo R s := ⟨c,CS.le,WC⟩
      have POS : point ≤ (e a).1 := by
        have P0 : point^ω < muVal R point := by
          have A := (firstChartBeyondCycle_spec hR).1.2.2
          rw [DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR,
            opow_mul,point_eps] at A
          exact A
        let p : WeakCycleUpTo R s := ⟨point,PS.le,PS.le.trans SH.1,point_eps,P0.le⟩
        have I := (weak_cycle_strict_iff_position_eq_base hR e p).1 P0
        exact I.symm.trans_le (e.monotone (show p ≤ a from (le_max_left point z).trans zc.le))
      have F := (ordinary_branch_through_every_position_before_second_strict hR M e (e a) POS
        (by rwa [e.symm_apply_apply])).1
      rw [e.symm_apply_apply] at F
      have I : (e a).1 < s := (show (e a).1 < (e b).1 from e.strictMono (show a < b from CS)).trans_eq ES
      exact ((le_max_right point z).trans_lt zc).trans_le (F.trans_le (G_normal.monotone I.le))
    · rw [G_normal.apply_of_isSuccLimit L]
      apply Ordinal.iSup_le
      intro k
      let i : Set.Iio j := ⟨max point k.1,(max_lt PS k.2).trans (ES ▸ (e b).2)⟩
      have IB : i < e b := (max_lt PS k.2).trans_eq ES.symm
      have B : e.symm i < b := (e.symm.strictMono IB).trans_eq (e.symm_apply_apply b)
      have F := (ordinary_branch_through_every_position_before_second_strict hR M e i
        (le_max_left _ _) B).1
      exact ((G_normal.monotone (le_max_right _ _)).trans_eq F.symm).trans B.le
  have NextLe : secondPoint ≤ s := by
    obtain ⟨k,K⟩ := (mem_range_deriv G_normal).2 TS.symm
    have P : deriv G 0 < deriv G k := PS.trans_eq K.symm
    have KP : 0 < k := (isNormal_deriv G).strictMono.lt_iff_lt.1 P
    exact ((isNormal_deriv G).monotone (one_le_iff_pos.2 KP)).trans_eq K
  have H : secondPoint ≤ nativeChainIndex 1 := NextLe.trans SH.1
  have EP : IsEps secondPoint := (show G secondPoint=secondPoint from deriv_fp G_normal 1) ▸ G_eps secondPoint
  have Strict := (idx_power EP).symm.trans_lt
    (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR)
      (deriv_fp G_normal 1) H)
  have Next : NextStrict R secondPoint := ⟨secondPoint_above_first,⟨H,EP,Strict.le⟩,Strict⟩
  have Eq := NextLe.antisymm (M.2 Next)
  exact Eq.symm ▸ M

#print axioms next_strict_native_cycle_eq_second_point
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
