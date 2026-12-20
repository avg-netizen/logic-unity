import LogicUnity.CrossRepo.DotWilkenBridgeFiniteCutRoomComparison
import LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall
import LogicUnity.CrossRepo.DotWilkenBridgeRestartCycleHostClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteCutSingleWallGap
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeFiniteCutRoomComparison DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeLeastOrdinaryArithRoom DotWilkenBridgeRestartStrictArithWall
open DotWilkenBridgeRestartCycleHostClassification DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeInclusiveRoomDemand DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeFirstRestartRawTest (first_native_restart_strictly_after_tau)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
open Wilken2021W98RecursiveEmptyScopeKappa
open private i_lt_G_before_fixed G_eq_V from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
noncomputable section
set_option maxHeartbeats 1900000

theorem all_earlier_arithmetic_walls_below_fixed_residual {a c : O}
    (C : IsEps c) (A : IsEps a) (B : a<G c) (I : G c<point) :
    (trackingPair [] a).total<a^ω+a*(a*ω+1)+c := by
  have ap := B.trans I
  have U := earlier_arithmetic_does_not_restart A ap
  by_cases Full : muBase 1 a=a^ω
  · obtain ⟨j,_,J⟩ := (exact_arithmetic_cycle_host_iff_G A ap).1 Full
    have jc : j < c := (G_normal.strictMono.lt_iff_lt).1 (J.trans_lt B)
    have Z : logend j < c := (logend_le_self j).trans_lt jc
    have cp : c<point := (i_lt_G_before_fixed I).trans I
    have X := arithmetic_empty_scope_wall_below_epsilon C (cp.trans point_lt_BHO).le Z
    have RX := (principal_of_eps C) (one_lt_of_eps C) X
    have L := ordinary_G_wall_exact_logend (J.trans_lt ap)
    rw [J] at L
    exact L.trans_lt ((add_lt_add_iff_left _).2 RX)
  · exact (repaired_wall_strict_below_cycle_roof A ap (U.lt_of_ne Full)).trans_le
      (le_self_add.trans le_self_add)

theorem finite_cut_early_restart_forces_strict_wall_gap {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R<point) :
    ∃ n : Nat, let c := cut n
      let m := lhVal c
      let b := leastRoomHost R m
      c<FirstChartBeyondCycle R ∧ FirstChartBeyondCycle R≤cut (n+1) ∧
      c<b ∧ b<FirstChartBeyondCycle R ∧
      (∃ Y : Finset O, IsLeast {u | InclusivePostTail R Y u} (lhVal b)) ∧
      (trackingPair [] b).total<lhVal b := by
  obtain ⟨n,CB,F,Cb,bB,Raw,_⟩ := early_restart_has_finite_cut_compound_demand_gap hR H
  let c := cut n
  let m := lhVal c
  let b := leastRoomHost R m
  have BB := (firstChartBeyondCycle_spec hR).1.1
  have cA := CB.trans BB
  have M : m<FirstChartBeyondCycle R :=
    (lhVal_lt_kappaVal_of_lt hR CB BB).trans_eq (firstChartBeyondCycle_is_native_wall hR).1
  have B : ExactCycleRoom R m b := (least_room_host hR M).1
  have ns : n≠0 := fun N=>by
    rw [N,zero_add] at F
    have X : cut 1=RnTernaryVeblen.phiOmega00 := by
      change G 0=RnTernaryVeblen.phiOmega00
      rw [G_eq_V]
      rfl
    exact (first_native_restart_strictly_after_tau hR).not_ge (F.trans_eq X)
  have Ec : IsEps c := by
    obtain ⟨j,J⟩ := Nat.exists_eq_succ_of_ne_zero ns
    change IsEps (cut n)
    rw [J]
    change IsEps ((G^[j+1]) 0)
    rw [Function.iterate_succ_apply']
    exact G_eps _
  have Eq : cut (n+1)=G c := Function.iterate_succ_apply' G n 0
  have A : b<G c := bB.trans_le (F.trans_eq Eq)
  have I : G c<point := (G_normal.strictMono (CB.trans H)).trans_eq nextCheck_fixed
  have U := all_earlier_arithmetic_walls_below_fixed_residual Ec B.2.1 A I
  have bH := B.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have bA := bH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le B.2.1
  have ν := nu_limit_power hR bA B.2.1 K ((idx_power B.2.1).trans_le B.2.2.1.ge)
  have L := B.2.2.2.2
  rw [ν,offset,←add_assoc] at L
  have cm := (le_kappaVal hR cA).trans (kappaVal_le_lhVal hR cA)
  exact ⟨n,CB,F,Cb,bB,Raw,U.trans_le ((add_le_add_right cm _).trans L)⟩

#print axioms all_earlier_arithmetic_walls_below_fixed_residual
#print axioms finite_cut_early_restart_forces_strict_wall_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteCutSingleWallGap
