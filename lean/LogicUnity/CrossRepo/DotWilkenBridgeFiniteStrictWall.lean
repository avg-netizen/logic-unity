import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictIndex
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictWall
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlsonRecurrence
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenBridgeNativeCellFold
open DotWilkenBridgeMarkedNativeCut
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeAlignedPhase
open DotWilkenBridgeRelativeGridChainTowers (grid_sub)
open DotWilkenBridgePolyPhase (phase phase_power scale)
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanMinimum
open DotWilkenBridgeFiniteGuardReflection DotWilkenBridgePacketFanCofinality
open Wilken2021 (IsEps one_lt_of_eps)
open private no_grid_between_consecutive translate_grid_cell_local_iso from
  LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
open DotWilkenBridgeSecondStrictIndex DotWilkenBridgeSecondStrictSolved
open DotWilkenBridgeNativeCellFold (in_bar_below_core bar_bounds)
open RnDepthTwo (Ex)
open DotWilkenBridgeWideRestartSeed
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeSecondStrictNativeWall
noncomputable section
set_option maxHeartbeats 2200000


theorem next_strict_native_wall_exact {R : Rows} (hR : presents (·≤2) false R)
    {base a : O} (Min : IsLeast {b : O | NextStrictAfter R base b} a) :
    let q := (ω:O)^(a*ω+1)
    let d := nuVal R a q+a*(a*ω+2)
    muVal R a=q ∧ lhVal a=d := by
  let q := (ω:O)^(a*ω+1)
  let v := nuVal R a q
  let d := v+a*(a*ω+2)
  obtain ⟨PA,⟨AH,E,Low⟩,Strict⟩ := Min.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨Q,Pat,DD⟩ := native_actual_grid_pentagon hR aA E
    ((DotWilkenBridgeNativeCycleLimitRoom.idx_power E).trans_lt Strict)
  rw [K] at Pat DD
  have DL : d≤lhVal a := DD.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.1
  have LD : lhVal a≤d := le_of_not_gt fun N=>by
    obtain ⟨Y,t,TA,PT,Marker⟩ := finite_roofed_marker_between hR aA E K PA
    let D := roofed_seed_is_finite hR Y
    obtain ⟨x,W⟩ := Marker.1
    obtain ⟨X,XT,XR⟩ := D.1 x t W
    have VV := nuVal_mem_nuSet hR a1 aA ai Q
    obtain ⟨j,J⟩ := VV.2.1
    have Iso : LocalIso R x t (v+·) := by
      have J' : v=kappaVal R a*j := J
      rw [J']
      exact translate_grid_cell_local_iso (j:=j) hR aA E X (TA.trans_eq K.symm)
    have Neg : ¬R 2 v (v+x) := fun U=>by
      have Du := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q).1 U).2
      have L : v+x<kappaVal R a*(j+1) := by
        rw [mul_add_one,←(show v=kappaVal R a*j from J),K]
        exact (add_lt_add_iff_left _).2 (XT.trans_lt TA)
      exact no_grid_between_consecutive (native_kappa_gt_one hR aA E).pos
        (J.symm.trans_lt (lt_add_of_pos_right _ X)) L Du
    have Pack : Packet R v (v+x) (v+t) d := by
      obtain ⟨u,w,s,P,RE⟩ := Pat
      refine ⟨lt_add_of_pos_right _ X,(add_le_add_iff_left _).2 XT,?_,P.2.2.2.2.2.2.1,
        (Iso x t le_rfl XT XT le_rfl).2.1.2 XR,Neg⟩
      apply (add_le_add_iff_left _).2
      refine TA.le.trans ?_
      have H : (1:O)≤a*ω+2 := one_le_iff_pos.2 (lt_add_of_pos_right _ (zero_lt_two)).bot_lt
      exact (mul_one a).symm.trans_le (mul_le_mul_right H a)
    obtain ⟨S,_,_,SB,SC⟩ := D.2 x t W
    have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
      Iso p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
    have WW := SC (v+·) ⟨fun p pS q qS=>(Z p pS q qS).1.2,
      fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
    obtain ⟨e,EA,r,x,y,F,G,H⟩ := reflect_finite_guard_before_host hR D aA K
      (K.symm.trans_le VV.1.1) N restart_pentagon_finite_guard Pack Pat WW
    obtain ⟨b,BA,tB,BE,BM⟩ := guarded_pentagon_has_earlier_strict_donor hR D Marker AH EA F G H
    exact BA.not_ge (Min.2 ⟨PT.trans tB,⟨BA.le.trans AH,BE,BM.le⟩,BM⟩)
  have W : lhVal a=d := LD.antisymm DL
  have Up : muVal R a≤q := le_of_not_gt fun N=>by
    have L : lh2 R v<lhVal a := (lt_add_of_pos_right _ (native_kappa_gt_one hR aA E).pos).trans_le
      ((nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N).symm.trans_le
        (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt N)).1.2)
    exact L.not_ge (W.trans_le DD)
  exact ⟨Up.antisymm Q,W⟩

#print axioms next_strict_native_wall_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictWall
