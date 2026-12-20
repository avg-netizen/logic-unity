import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictClassification
import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictAdvance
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
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeFiniteStrictClassification
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
noncomputable section
set_option maxHeartbeats 2400000

theorem native_next_strict_after_derivative {R : Rows} (hR : presents (· ≤ 2) false R) {i : O}
    (H0 : deriv G i < nativeChainIndex 1)
    (S0 : (deriv G i)^ω < muVal R (deriv G i))
    (Seeds : Nonempty (WideSeed R (deriv G i)))
    (Anchors : Nonempty (RestartAnchor R (deriv G i))) :
    IsLeast {b : O | NextStrictAfter R (deriv G i) b} (deriv G (i+1)) := by
  let p0 := deriv G i
  have Fix : G p0=p0 := deriv_fp G_normal i
  have PE : IsEps p0 := Fix ▸ G_eps p0
  obtain ⟨s,M⟩ := next_strict_after_exists hR H0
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
        (max p0 z) 0 (max_lt PS Z) (one_lt_of_eps E).pos
      have WC : WeakCycle R c := ⟨CS.le.trans SH.1,EC,W.elim le_of_lt (fun Q=>Q.1.ge)⟩
      let a : WeakCycleUpTo R s := ⟨c,CS.le,WC⟩
      have POS : p0 ≤ (e a).1 := by
        let p : WeakCycleUpTo R s := ⟨p0,PS.le,PS.le.trans SH.1,PE,S0.le⟩
        have I := (weak_cycle_strict_iff_position_eq_base hR e p).1 S0
        exact I.symm.trans_le (e.monotone (show p ≤ a from (le_max_left p0 z).trans zc.le))
      have F := (ordinary_branch_at_all_positions_between_stricts hR M Fix S0 Seeds Anchors e (e a) POS
        (by rwa [e.symm_apply_apply])).1
      rw [e.symm_apply_apply] at F
      have I : (e a).1 < s := (show (e a).1 < (e b).1 from e.strictMono (show a < b from CS)).trans_eq ES
      exact ((le_max_right p0 z).trans_lt zc).trans_le (F.trans_le (G_normal.monotone I.le))
    · rw [G_normal.apply_of_isSuccLimit L]
      apply Ordinal.iSup_le
      intro k
      let i : Set.Iio j := ⟨max p0 k.1,(max_lt PS k.2).trans (ES ▸ (e b).2)⟩
      have IB : i < e b := (max_lt PS k.2).trans_eq ES.symm
      have B : e.symm i < b := (e.symm.strictMono IB).trans_eq (e.symm_apply_apply b)
      have F := (ordinary_branch_at_all_positions_between_stricts hR M Fix S0 Seeds Anchors e i
        (le_max_left _ _) B).1
      exact ((G_normal.monotone (le_max_right _ _)).trans_eq F.symm).trans B.le
  have NextLe : deriv G (i+1) ≤ s := by
    obtain ⟨k,K⟩ := (mem_range_deriv G_normal).2 TS.symm
    have P : deriv G i < deriv G k := PS.trans_eq K.symm
    have KP : i < k := (isNormal_deriv G).strictMono.lt_iff_lt.1 P
    exact ((isNormal_deriv G).monotone (add_one_le_of_lt KP)).trans_eq K
  let u := deriv G (i+1)
  have H : u ≤ nativeChainIndex 1 := NextLe.trans SH.1
  have FU : G u=u := deriv_fp G_normal (i+1)
  have EP : IsEps u := FU ▸ G_eps u
  have Strict := (idx_power EP).symm.trans_lt
    (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR) FU H)
  have Next : NextStrictAfter R p0 u :=
    ⟨(isNormal_deriv G).strictMono (lt_add_one i),⟨H,EP,Strict.le⟩,Strict⟩
  have Eq := NextLe.antisymm (M.2 Next)
  exact Eq.symm ▸ M

#print axioms native_next_strict_after_derivative
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictAdvance
