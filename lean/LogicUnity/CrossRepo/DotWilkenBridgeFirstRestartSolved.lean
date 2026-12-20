import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteOrdinaryAdvance
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartSolved
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_eps)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgeOrdinaryOmegaBlock
open DotWilkenBridgeOrdinaryPowerWall
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFirstRestartRawTest
open Wilken2021W98RecursiveEmptyScopeKappa
open AnswerCoreFirstChainThreshold
noncomputable section

theorem first_restart_unconditional_full_agreement {R : Rows}
    (hR : presents (·≤2) false R) :
    FirstChartBeyondCycle R=point ∧ kappaVal R point=fixedOps.kappa [] point ∧
      muVal R point=muBase 1 point ∧
      (∀ i≤muVal R point,nuVal R point i=fixedOps.nu [point] i) ∧
      lhVal point=(trackingPair [] point).total := by
  have J := first_strict_native_restart_eq_arithmetic hR
  exact ⟨J,first_restart_match_full hR J⟩

theorem native_five_point_top_is_repaired_first_restart_wall {R : Rows}
    (hR : presents (·≤2) false R) :
    beyondCycleValue=(trackingPair [] point).total :=
  (native_five_point_top_le_repaired_first_restart hR).2.2
    (first_strict_native_restart_eq_arithmetic hR)

theorem exact_cycle_before_first_restart_iff_ordinary {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (P : a<point) :
    DotWilkenBridgeCycleOrderCofinality.ExactCycle R a ↔ a∈Set.range G := by
  have B := P.trans_eq (first_strict_native_restart_eq_arithmetic hR).symm
  constructor
  · rintro ⟨_,E,M⟩
    exact no_extra_ordinary_cycles_below_first_arithmetic_restart hR P
      (B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) E M
  · rintro ⟨i,rfl⟩
    exact ordinary_exact_cycle_of_before_restart hR B

theorem ordinary_cycles_before_first_restart_full_nu {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G i<point) :
    let a := G i
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) := by
  have B := P.trans_eq (first_strict_native_restart_eq_arithmetic hR).symm
  have O : DotWilkenBridgeFiniteCycleIteration.OnlyOrdinaryBelow R (G i) :=
    fun a L AH E M=>no_extra_ordinary_cycles_below_first_arithmetic_restart hR (L.trans P) AH E M
  obtain ⟨K,M,N,_⟩ := ordinary_full_nu_and_wall_at_no_extra_frontier hR B O
  exact ⟨K,M,N⟩

#print axioms first_strict_native_restart_eq_arithmetic
#print axioms first_restart_unconditional_full_agreement
#print axioms native_five_point_top_is_repaired_first_restart_wall
#print axioms exact_cycle_before_first_restart_iff_ordinary
#print axioms ordinary_cycles_before_first_restart_full_nu
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartSolved
