import LogicUnity.CrossRepo.DotWilkenBridgeTailSeededSection
import LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticDegreeAfter
import LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstSuccessorCycleExact
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00)
open DotWilkenBridgeTailSeededSection
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_BHO)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstOffBranchIsolated
open DotWilkenBridgeTernaryCutoffExact (ternary_is_least_native_tail)
open DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeResidualUsesEarlierWall
open DotWilkenBridgeAnchoredRoomReverse
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFirstArithmeticDegreeAfter
open DotWilkenBridgePolyPhase (phase)
open AnswerCoreFirstChainThreshold
open Proofs.N61 (canonicalRange)
open Wilken2021W98RecursiveEmptyScopeKappa
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

noncomputable section
set_option maxHeartbeats 2300000

theorem G_zero_eq_tau : G 0=phiOmega00 := by
  simp [G,RnTernaryVeblen.phiOmega00,FiniteArityVeblen.V,
    FiniteArityVeblen.sec_zero_len,veblenWith_zero]

theorem G_one_lt_point : G 1<point :=
  (G_normal.strictMono (one_lt_of_eps point_eps)).trans_eq nextCheck_fixed

theorem tau_lt_G_one : phiOmega00<G 1 :=
  G_zero_eq_tau.symm.trans_lt (G_normal.strictMono zero_lt_one)

theorem tau_le_any_earlier_exact_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a<nativeChainIndex 1)
    (EA : IsEps a) (M : muVal R a=a^ω) : phiOmega00≤a := by
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  exact (ternary_is_least_native_tail hR).2
    ⟨aA,EA,(grid_root_pure_limit_tail_gate hR aA EA).1 ((idx_power EA).trans_le M.ge)⟩

theorem only_tau_before_first_successor_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a<nativeChainIndex 1)
    (AL : a<G 1) (EA : IsEps a) (M : muVal R a=a^ω) : a=phiOmega00 := by
  have T := tau_le_any_earlier_exact_cycle hR AH EA M
  exact (le_of_not_gt fun L=>AL.not_ge (no_native_cycle_in_first_ordinary_gap hR AH EA L M)).antisymm T

/-- The first strict native restart cannot occur at or before G(1),
even in the hypothetical early case. -/
theorem first_successor_cycle_before_native_restart {R : Rows}
    (hR : presents (·≤2) false R) : G 1<FirstChartBeyondCycle R := by
  by_contra! H
  have E : FirstChartBeyondCycle R<point := H.trans_lt G_one_lt_point
  obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR E
  obtain ⟨AB,EA,M,NG⟩ := I.1
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have X := only_tau_before_first_successor_cycle hR AH (AB.trans_le H) EA M
  exact NG ⟨0,G_zero_eq_tau.trans X.symm⟩

theorem first_successor_native_mu_exact {R : Rows}
    (hR : presents (·≤2) false R) : muVal R (G 1)=(G 1)^ω := by
  have AB := first_successor_cycle_before_native_restart hR
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have Low := G_admits_limit hR 1 AH.le
  have Up : muVal R (G 1)≤(G 1)^ω := le_of_not_gt fun J=>
    AB.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨AH.trans (nativeChainIndex_lt_A 1),
      G_eps 1,(idx_power (G_eps 1)).trans_lt J⟩)
  exact Up.antisymm ((idx_power (G_eps 1)).symm.trans_le Low)

theorem first_successor_native_wall_exact {R : Rows}
    (hR : presents (·≤2) false R) : lhVal (G 1)=(G 1)^ω+(G 1)*(G 1*ω+1)+1 := by
  let a := G 1
  have E := G_eps 1
  have AB := first_successor_cycle_before_native_restart hR
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have M := first_successor_native_mu_exact hR
  have no2 : ¬Room R a 2 := by
    intro H
    have W : (1:O)∈canonicalRange 2 := by
      simpa only [lhVal_one] using (lhVal_mem ((one_lt_of_eps E).trans aA))
    have R := canonical_room_successor_reflects_cofinally hR AB E M one_pos W
      (by simpa only [one_add_one_eq_two] using H)
    obtain ⟨b,T,B,EB,MB,_⟩ := R phiOmega00 tau_lt_G_one
    exact T.ne' (only_tau_before_first_successor_cycle hR (B.trans AH) B EB MB)
  obtain ⟨x,_,xp,W,R⟩ := ordinary_cycle_wall_residual_is_earlier_wall hR AB E M
  have X : lhVal x=1 := ((Order.lt_add_one_iff).1 (by
    rw [one_add_one_eq_two]
    exact lt_of_not_ge fun H=>no2 ((R 2).2 H))).antisymm (one_le_iff_pos.2 xp)
  rwa [X] at W

theorem first_successor_cycle_full_mu_nu_and_wall {R : Rows}
    (hR : presents (·≤2) false R) :
    let a := G 1
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := G 1
  have E := G_eps 1
  have AH := (first_successor_cycle_before_native_restart hR).trans
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have aB := G_one_lt_point.trans point_lt_BHO
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have N := (first_successor_native_mu_exact hR).trans
    (ordinary_G_branch_cycle_limit_wilken G_one_lt_point).symm
  refine ⟨K,N,fun b B=>native_repaired_nu_entire_common_domain hR aA E aB.le K b B
    (B.trans_eq N),?_⟩
  have W := ordinary_G_wall_exact_logend G_one_lt_point
  have log1 : logend (1:O)=0 := by
    rw [logend,if_neg one_ne_zero]
    change log ω (tEnd 1)=0
    rw [tEnd_one,log_one_right]
  rw [log1,empty_tracking_zero_total,add_zero] at W
  exact (first_successor_native_wall_exact hR).trans W.symm

/-- Concrete arithmetic minimum above τ, for every finite degree. -/
theorem arithmetic_first_degree_after_tau {n : Nat} (N : 0<n) :
    IsLeast {b : O | phiOmega00<b ∧ b<towerID 1 ∧ IsEps b ∧ phase b n 1≤muBase 1 b}
      (degreeTheta n phiOmega00) ∧
    muBase 1 (degreeTheta n phiOmega00)=phase (degreeTheta n phiOmega00) n 1 := by
  refine arithmetic_first_degree_after_cycle omega0_opow_phiOmega00 (G_eps 1)
    tau_lt_G_one (G_one_lt_point.trans point_lt_BHO) ?_
    (ordinary_G_branch_cycle_limit_wilken G_one_lt_point).ge N
  rw [←G_zero_eq_tau]
  exact (ordinary_G_branch_cycle_limit_wilken (G_zero_eq_tau.trans_lt
    (tau_lt_G_one.trans G_one_lt_point))).ge

#print axioms only_tau_before_first_successor_cycle
#print axioms first_successor_cycle_before_native_restart
#print axioms first_successor_cycle_full_mu_nu_and_wall
#print axioms arithmetic_first_degree_after_tau
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstSuccessorCycleExact
