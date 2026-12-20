import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartFullLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextCycleAgreement
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_eps)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeNextCycleNative DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeFullCommonNu DotWilkenBridgeEpsilonGridIdentity
open Wilken2021W82CountableBlockKappaDepth Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation
open AnswerCoreFirstChainThreshold
noncomputable section

theorem first_cycle_after_point_common_kappa_mu_nu {R : Rows}
    (hR : presents (·≤2) false R) :
    let a := G (point+1)
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) := by
  let a := G (point+1)
  have E : IsEps a := G_eps _
  obtain ⟨_,N,AH⟩ := first_native_cycle_after_point_is_exact hR
  obtain ⟨AB,W⟩ := first_cycle_after_point_repaired_exact
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have M := N.trans W.symm
  exact ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M,
    fun j J=>native_repaired_nu_entire_common_domain hR (AH.trans (nativeChainIndex_lt_A 1))
      E AB.le K j J (J.trans_eq M)⟩

#print axioms first_cycle_after_point_common_kappa_mu_nu
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextCycleAgreement
