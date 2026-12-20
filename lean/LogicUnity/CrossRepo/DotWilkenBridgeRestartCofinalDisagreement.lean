import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
import LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalDisagreement
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeNativeSecondTower (G G_normal nextCheck_fixed)
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open DotWilkenBridgeRestartResidualSeed DotWilkenBridgeRestartEarlierCap
open DotWilkenBridgeRestartResidualArithmetic
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeEpsilonGridIdentity
open RnKappaRecursion RnCarlsonRow2Recurrence RnKappaIndex DotWilkenHeight
open AnswerCoreFirstChainThreshold
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section
set_option maxHeartbeats 1750000

theorem hypothetical_early_restart_has_cofinal_disagreement {R : Rows}
    (hR : presents (·≤2) false R) (B : FirstChartBeyondCycle R < point) :
    ∀ z < FirstChartBeyondCycle R, ∃ a, z < a ∧ a < FirstChartBeyondCycle R ∧
      IsEps a ∧ muVal R a=a^ω ∧ (muBase 1 a < muVal R a ∨
        fixedOps.kappa [] (a+1) < kappaVal R (a+1)) := by
  let b := FirstChartBeyondCycle R
  have E : IsEps b := (firstChartBeyondCycle_spec hR).1.2.1
  have bH := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  have bL : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps E).pos
  have GP : G point=point := nextCheck_fixed
  have Gb : G b<point := (G_normal.strictMono B).trans_eq GP
  have ⟨i,ib,bi⟩ : ∃ i<b,b<G i := by
    have J := i_lt_G_before_fixed Gb
    by_contra! K
    apply J.not_ge
    rw [G_normal.apply_of_isSuccLimit bL]
    exact Ordinal.iSup_le fun j=>K j.val j.property
  have GiP : G i<point := (G_normal.strictMono ib).trans Gb
  obtain ⟨e,ie,eb,F,_,_⟩ := first_restart_has_cofinal_earlier_rooms hR i 0 ib (one_lt_of_eps E).pos
  intro z zb
  obtain ⟨a,ma,ab,Eu,M,RoomA⟩ :=
    first_restart_has_cofinal_earlier_rooms hR (max z e) e (max_lt zb eb) eb
  have ea : e<a := (le_max_right z e).trans_lt ma
  have aP := ab.trans B
  have aH := ab.trans bH
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  refine ⟨a,(le_max_left z e).trans_lt ma,ab,Eu,M,?_⟩
  have muLe := DotWilkenBridgeFirstRestartUpper.earlier_arithmetic_does_not_restart Eu aP
  by_cases Q : muBase 1 a=a^ω
  · right
    obtain ⟨r,ri,L⟩ := earlier_lambda_has_bounded_tail Eu
      (ie.trans ea) (ab.trans bi) GiP Q
    have W := residual_wall_bounded_by_arithmetic_tail Eu aP F ea.le (ri.trans ie) Q L
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le Eu
    have H : idx a≤muVal R a := by rw [idx_power Eu,M]
    have N := nu_limit_power hR aA Eu K H
    have C := RoomA.2
    rw [N,offset] at C
    have a1A : a+1<A := (bL.add_one_lt ab).trans (firstChartBeyondCycle_spec hR).1.1
    have ac : a+1<(ω₁:O) := by
      have I : a < infOp 1 := eps_first_sector_bho_inf (aP.trans point_lt_BHO).le
      have J := opow_infOp (.inl rfl : IsE1 (1:O))
      have L' : IsSuccLimit (infOp (1:O)) :=
        J ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps J).pos
      exact (L'.add_one_lt I).trans
        (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
    rw [Wilken2021W208NonmaximalEnvelope.public_kappa_successor_exact (x:=a)
      (one_lt_of_eps Eu).pos.ne' (.inl ⟨rfl,ac⟩),kappaVal_succ hR a1A]
    exact (Order.add_one_le_of_lt (W.trans_le C)).trans_lt (lt_add_one _)
  · left
    rw [M]
    exact muLe.lt_of_ne Q

#print axioms hypothetical_early_restart_has_cofinal_disagreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalDisagreement
