import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomExactResidual

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootIndex DotWilkenBridgeStrictRoomOvershootSolved
open DotWilkenBridgeStrictRoomOvershootArithmetic DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeStrictRoomExactResidual DotWilkenBridgeTransfiniteStrictArithmetic
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeFullCommonNu DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNativeRestartGrid
open Wilken2021W82CountableBlockKappaDepth Wilken2021W98RecursiveEmptyScopeKappa Wilken2021W177CriticalKappaEvaluation
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2100000

theorem transfinite_strict_native_wall {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (C : strictBranch i < secondCoefficientPoint) :
    let a := strictBranch i
    let d := RnWilken2006Veblen.logend i
    muVal R a=restartIndex a ∧ d<a ∧
      lhVal a=restartCrest R a+lhVal d := by
  let a := strictBranch i
  have End := first_native_overshoot_is_second_coefficient hR
  have AH := C.le.trans End.1.1.1
  have F : G a=a := deriv_fp G_normal i
  have E := strict_branch_eps i
  have S : a^ω<muVal R a := (idx_power E).symm.trans_lt
    (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR) F AH)
  have W : StrictCycle R a := ⟨AH,E,S⟩
  have X := exact_first_restart_power_before_overshoot hR End C W
  obtain ⟨j,_,⟨e⟩⟩ := exists_strict_cycle_order R secondCoefficientPoint
  let b : StrictCycleUpTo R secondCoefficientPoint := ⟨a,C.le,W⟩
  have B := (strict_order_before_overshoot_is_derivative hR End e (e b)
    (by simpa only [e.symm_apply_apply] using C)).1
  rw [e.symm_apply_apply] at B
  have I : (e b).1=i := (isNormal_deriv G).strictMono.injective (B.symm.trans (rfl : a=deriv G i))
  have R := exact_strict_wall_from_order_position hR e b X
  rw [I] at R
  exact ⟨X,R⟩

theorem transfinite_strict_common_kappa_mu_nu {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (C : strictBranch i < secondCoefficientPoint) :
    let a := strictBranch i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) := by
  let a := strictBranch i
  have E := strict_branch_eps i
  have AH := C.le.trans (first_native_overshoot_is_second_coefficient hR).1.1.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have B := (C.trans second_coefficient_lt_BHO).le
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have M := (transfinite_strict_native_wall hR C).1.trans (transfinite_strict_repaired_mu C).symm
  exact ⟨K.trans (first_sector_epsilon_grid_identity E B).symm,M,
    fun j J=>native_repaired_nu_entire_common_domain hR aA E B K j J (J.trans_eq M)⟩

#print axioms transfinite_strict_native_wall
#print axioms transfinite_strict_common_kappa_mu_nu
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
