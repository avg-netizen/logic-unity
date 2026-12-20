import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsCap
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsTracking
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsNative
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictLowResidual
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsFull
open Ordinal Order OriginalProblems.Patterns Wilken2021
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
open DotWilkenHeight
open DotWilkenBridgeLimitStrictNative DotWilkenBridgeLimitStrictArithmetic
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base_plus_one)
open DotWilkenBridgeNativeRestartGrid DotWilkenBridgeFullCommonNu
open DotWilkenBridgeGlobalWall DotWilkenBridgeFiniteStrictNative
open RnCarlsonRow2Recurrence AnswerCoreFirstChainThreshold
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open Wilken2021W22Witness
open DotWilkenBridgeTransfiniteStrictArithmetic DotWilkenBridgeTransfiniteStrictNative
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOvershootArithmetic DotWilkenBridgeStrictRoomOvershootSolved
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open private erased_tail_evaluates_globally empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 2300000
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartArithmetic
open DotWilkenBridgeUniformRestartLimit DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeFiniteBranchWallsArithmetic DotWilkenBridgeFiniteBranchWallsNative
open DotWilkenBridgeFiniteBranchWallsTracking DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeTransfiniteStrictLowResidual
open DotWilkenBridgeNextCycleFull DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal)
set_option maxHeartbeats 2700000

theorem repaired_positive_finite_branch_wall {n : ℕ} {i : O}
    (B : branch (n+1) i < limitBranchPoint) (P : i < branch (n+1) i) :
    let a := branch (n+1) i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(phaseExp a n+1)+
      (trackingPair [] (logend i)).total := by
  let a := branch (n+1) i
  have E : IsEps a := branch_eps (n+1) i
  have H := B.trans limit_branch_below_BHO
  have I := eps_first_sector_bho_inf H.le
  let T := singletonScope a E I
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have RA : logend i < a := (logend_le_self i).trans_lt P
  have L := finite_cap_with_residual_total E H.le RA s rfl (finite_branch_lambda B P)
  have Lo : 1 < muBase 1 a := by
    rw [show muBase 1 a=(ω:O)^(a*ω+((n+1:ℕ):O)) from arbitrary_finite_branch_mu B P]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos n)).bot_lt.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  change (trackingPair [] a).total=_
  rw [global_epsilon_wall_formula E I Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,←add_assoc]
  simp only [phaseExp,Nat.cast_add,Nat.cast_one,←add_assoc,a]

theorem positive_finite_branch_comparison {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i < limitBranchPoint) (P : i < branch (n+1) i) :
    let a := branch (n+1) i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := branch (n+1) i
  have E := branch_eps (n+1) i
  have AH := B.trans limit_branch_point_below_host
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have HB := (B.trans limit_branch_below_BHO).le
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨N,RA,W⟩ := exact_positive_native_wall_at_any_finite_band hR B P
  have L : muBase 1 a=phaseIndex a n := by
    simpa only [phaseIndex,phaseExp,Nat.cast_add,Nat.cast_one,add_assoc] using arbitrary_finite_branch_mu B P
  have M := N.trans L.symm
  have Nu (j : O) (J : j ≤ muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E HB K j J (J.trans_eq M)
  have U := repaired_positive_finite_branch_wall B P
  dsimp only at U
  rw [←M,←Nu _ le_rfl,N] at U
  rw [two_logend_definitions_agree] at RA W
  refine ⟨K.trans (first_sector_epsilon_grid_identity E HB).symm,M,Nu,RA,?_⟩
  rw [W,U,phaseCrest,phaseSpan]
  exact ⟨fun Q=>add_left_cancel Q,fun Q=>by rw [Q]⟩

theorem ordinary_finite_branch_comparison {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : G i < limitBranchPoint) (P : i < G i) :
    let a := G i
    let r := logend i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ r < a ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  let a := G i
  have AH := B.trans limit_branch_point_below_host
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AB := B.trans limit_branch_below_BHO
  have E := G_eps i
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Z : branch 0 i=a := by simp [branch,veblenWith_zero,a]
  have B' : branch 0 i < limitBranchPoint := Z.trans_lt B
  have P' : i < branch 0 i := P.trans_eq Z.symm
  have W : muBase 1 a=a^ω := by
    have W := arbitrary_finite_branch_mu B' P'
    rw [Z,Nat.cast_zero,add_zero,opow_mul,E] at W
    exact W
  obtain ⟨M,L,N⟩ := exact_ordinary_native_wall_at_any_finite_band hR B P
  rw [two_logend_definitions_agree] at L N
  have Lam := finite_branch_lambda B' P'
  dsimp only at Lam
  rw [Z,Nat.cast_zero,add_zero] at Lam
  have T := exact_cycle_wall_with_given_tail_below_BHO E AB.le L W Lam
  refine ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M.trans W.symm,?_,L,?_⟩
  · intro j J
    exact native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq (M.trans W.symm))
  · rw [N,T]
    exact ⟨fun H=>add_left_cancel (add_left_cancel H),fun H=>by rw [H]⟩

theorem actual_weak_comparison_below_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A : a < limitBranchPoint) (W : WeakCycle R a) :
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j ≤ muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      ∃ r < a,(lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  obtain ⟨k,i,I,P,M⟩ := weak_below_limit_has_a_terminal_branch hR A W
  subst a
  cases k with
  | zero =>
    rw [show branch 0 i=G i by simp [branch,veblenWith_zero]] at A W P ⊢
    obtain ⟨K,M,N,RA,F⟩ := ordinary_finite_branch_comparison hR A P
    exact ⟨K,M,N,_,RA,F⟩
  | succ n =>
    obtain ⟨K,M,N,RA,F⟩ := positive_finite_branch_comparison hR A P
    exact ⟨K,M,N,_,RA,F⟩

theorem no_first_wall_mismatch_at_weak_below_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A : a < limitBranchPoint) (W : WeakCycle R a)
    (H : ∀ r < a,lhVal r=(trackingPair [] r).total) : lhVal a=(trackingPair [] a).total := by
  obtain ⟨_,_,_,r,RA,F⟩ := actual_weak_comparison_below_limit hR A W
  exact F.2 (H r RA)

theorem repaired_native_weak_set_agree_through_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A : a≤limitBranchPoint) (E : IsEps a) :
    a^ω≤muVal R a ↔ a^ω≤muBase 1 a := by
  have AH := A.trans limit_branch_point_below_host.le
  constructor
  · intro N
    rcases A.lt_or_eq with B|rfl
    · exact N.trans_eq (actual_weak_comparison_below_limit hR B ⟨AH,E,N⟩).2.1
    · rw [DotWilkenBridgeFiniteBranchWallsCap.repaired_limit_mu,limitPhaseIndex]
      have Z : (ω:O)^(limitBranchPoint*ω)=limitBranchPoint^ω := by
        rw [opow_mul,E]
      exact Z.symm.trans_le ((isNormal_opow one_lt_omega0).monotone le_self_add)
  · intro N
    rcases A.lt_or_eq with B|rfl
    · exact ((actual_weak_order_through_first_limit hR).2 a B.le |>.2
        (DotWilkenBridgeFiniteBranchWallsCap.repaired_weak_below_limit_is_on_G E B N)).2.2
    · exact (phase_cycle_strict ((limit_phase_iff_all_finite AH E).1
        (native_reaches_limit_phase_by_limit_branch hR) 0)).2.2.le

#print axioms repaired_native_weak_set_agree_through_limit
#print axioms repaired_positive_finite_branch_wall
#print axioms actual_weak_comparison_below_limit
#print axioms no_first_wall_mismatch_at_weak_below_limit
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsFull
