import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictReduction
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakNative
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictLowResidual
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleFull
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakFull
open Ordinal OriginalProblems.Patterns Wilken2021
open RnKappaRecursion RnCarlsonIncompressible
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W26PrincipalComponents (eval localKappaPrincipal kappaCut)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state local_kappa_at_stack_base)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open RnTernaryVeblen (omega0_opow_phiOmega00)
open DotWilkenBridgeWidthBeforeNextEps (nextEps_inside_relative_ladder)
open Wilken2021W40ReferencePolicy (reference_policy)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeTernaryNativeWall
open DotWilkenBridgeTernaryLimit (ternary_limit_wilken_mu)
open DotWilkenBridgeTernaryLimitPrincipal (ternary_limit_lambda_exact)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenBridgeSecondTowerTheta (point Ω point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal nextCheck_fixed)
open DotWilkenBridgeGlobalWall DotWilkenBridgeNextCycleNativeWall
open DotWilkenBridgeOrdinaryWallLogEnd (grid_plus_tail_actual_total)
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeNextCycleArithmetic DotWilkenBridgeNextCycleAgreement DotWilkenBridgeNextCycleNative
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeHighStarts
open DotWilkenHeight AnswerCoreFirstChainThreshold RnCarlsonRow2Recurrence
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open private d d_expr iota_d_shift from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open private poly_d_add from LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
open private arg_at_G from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryLogEnd
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open Wilken2021W99UniformFiniteKappaTail (global_nat)
noncomputable section
set_option maxHeartbeats 2500000
open DotWilkenBridgeNextCycleFull
open DotWilkenBridgeFullCommonNu
open DotWilkenBridgeTransfiniteWeakNative DotWilkenBridgeTransfiniteWeakArithmetic
open DotWilkenBridgeTransfiniteWeakOrder DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open DotWilkenBridgeStrictRoomOvershootFull
open DotWilkenBridgeTransfiniteStrictNative DotWilkenBridgeTransfiniteStrictArithmetic
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeTransfiniteStrictReduction
open DotWilkenBridgeTransfiniteStrictLowResidual
open AnswerCoreFirstChainThreshold
open Order

theorem transfinite_exact_weak_lambda {i : O} (B : G i<secondCoefficientPoint) (P : i<G i) :
    let a := G i
    lambdaOp stdΩ (baseΩ a) a=a*(a*ω)+logend i := by
  let a := G i
  have E : IsEps a := G_eps i
  have AB := B.trans second_coefficient_lt_BHO
  have aW := AB.trans (towerID_lt_W 1)
  have a1 := one_lt_of_eps E
  have hi : baseΩ a 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have aI : a < infOp 1 := by rwa [infOp_one]
  have θ0 := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) a1.le aI
  have θ : IsTheta0 stdΩ a := by simpa only [baseΩ_one] using θ0
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E a1 θ0
  rw [baseΩ_one] at nz
  obtain ⟨D,Z⟩ := ordinary_branch_zeta_and_arg B P
  have F := lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) θ nz
  obtain ⟨n,U⟩ := iota_d_shift E aW
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω)+logend i
  rw [F.2,←F.1,show argD stdΩ a=d from D,iotaT_eq stdLadder (baseLadder (.inr E)) hi U,Z]

theorem transfinite_exact_weak_agreement {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : G i<secondCoefficientPoint) (P : i<G i) :
    let a := G i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r<a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := G i
  let r := logend i
  have AH := B.le.trans (first_native_overshoot_is_second_coefficient hR).1.1.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have AB := B.trans second_coefficient_lt_BHO
  have E := G_eps i
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W := ordinary_branch_mu B P
  obtain ⟨M,L,N⟩ := exact_weak_cycle_native_wall hR (P.trans B).le P
  rw [two_logend_definitions_agree] at L N
  have T := exact_cycle_wall_with_given_tail_below_BHO E AB.le L W (transfinite_exact_weak_lambda B P)
  refine ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M.trans W.symm,?_,L,?_⟩
  · intro j J
    exact native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq (M.trans W.symm))
  · rw [N,T]
    exact ⟨fun H=>add_left_cancel (add_left_cancel H),fun H=>by rw [H]⟩

theorem weak_carrier_common_kappa_mu_nu {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤secondCoefficientPoint) (W : WeakCycle R a) :
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) := by
  rcases B.lt_or_eq with B|rfl
  · obtain ⟨i,rfl⟩ := weak_carrier_is_on_G_through_second_coefficient hR B.le W
    rcases (G_normal.strictMono.le_apply (x:=i)).lt_or_eq with L|F
    · obtain ⟨K,M,N,_,_⟩ := transfinite_exact_weak_agreement hR B L
      exact ⟨K,M,N⟩
    · obtain ⟨j,J⟩ := (mem_range_deriv G_normal).2 F.symm
      rw [←J,deriv_fp G_normal] at B ⊢
      exact transfinite_strict_common_kappa_mu_nu hR B
  · obtain ⟨K,M,N,_⟩ := second_coefficient_full_agreement hR
    exact ⟨K,M,N⟩

theorem weak_carrier_cannot_be_first_wall_mismatch {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤secondCoefficientPoint) (W : WeakCycle R a)
    (H : ∀ t < a,lhVal t=(trackingPair [] t).total) :
    lhVal a=(trackingPair [] a).total := by
  rcases B.lt_or_eq with B|rfl
  · obtain ⟨i,rfl⟩ := weak_carrier_is_on_G_through_second_coefficient hR B.le W
    rcases (G_normal.strictMono.le_apply (x:=i)).lt_or_eq with L|F
    · obtain ⟨_,_,_,Lt,S⟩ := transfinite_exact_weak_agreement hR B L
      exact S.2 (H _ Lt)
    · obtain ⟨j,J⟩ := (mem_range_deriv G_normal).2 F.symm
      rw [←J,deriv_fp G_normal] at B H ⊢
      exact strict_carrier_cannot_be_first_wall_mismatch hR B H
  · exact (second_coefficient_full_agreement hR).2.2.2

#print axioms transfinite_exact_weak_lambda
#print axioms transfinite_exact_weak_agreement
#print axioms weak_carrier_common_kappa_mu_nu
#print axioms weak_carrier_cannot_be_first_wall_mismatch
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakFull
