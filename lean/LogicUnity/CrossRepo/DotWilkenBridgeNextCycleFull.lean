import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextCycleFull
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

theorem exact_cycle_wall_with_given_tail_below_BHO {a z : O}
    (E : IsEps a) (H : a ≤ towerID 1) (Z : z<a)
    (M : muBase 1 a=a^ω) (L : lambdaOp stdΩ (baseΩ a) a=a*(a*ω)+z) :
    (trackingPair [] a).total = a^ω+a*(a*ω+1)+(1+(trackingPair [] z).total) := by
  let d := a^ω
  have a1 := one_lt_of_eps E
  have I := eps_first_sector_bho_inf H
  have aD : a < d := by
    simpa only [d,opow_one] using ((isNormal_opow a1).strictMono one_lt_omega0)
  have dEq : (ω:O)^(a*ω)=d := by rw [opow_mul,E]
  have dP : IsAddPrincipal d := dEq ▸ ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have dh : d<nextEps a := by
    have ad := lt_nextEps a
    have ep := nextEps_isEps a
    rw [←dEq]
    exact ((isNormal_opow one_lt_omega0).strictMono
      ((epsMult₁₉ ep).1 ad ((omega0_le_of_opow_self E).trans_lt ad))).trans_eq ep
  have μ1 : 1<muBase 1 a := M.symm ▸ (a1.trans aD)
  let T := singletonScope a E I
  let c := lambdaOp stdΩ (baseΩ a) a
  have C : T.stack.cap=c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=c
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  let s : State primaryBlock := ⟨T.stack,c,T.legal,C.ge,by
    change c < infOp a
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E a1 I⟩
  have P := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] c=localCountableFix s at P
  have U := grid_plus_tail_actual_total E H Z s rfl L
  have N := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a) μ1 le_rfl
    (M.trans_le dh.le) T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have abs : a+d=d := dP.1.add_eq_right aD
  have abs' : a*d=d := by
    change a*a^ω=a^ω
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  rw [global_epsilon_wall_formula E I μ1,first_sector_epsilon_grid_identity E H,N,
    show lambdaOp stdΩ (baseΩ a) a=c from rfl,P,M,←add_assoc,abs',abs]
  rw [U,add_assoc]


theorem arg_at_first_cycle_after_point :
    let a := G (point+1)
    thetaLim stdΩ 0 (d+point)=a ∧ argD stdΩ a=d ∧ argE stdΩ a=point := by
  let a := G (point+1)
  have Xi : point<Ω := point_lt_smallVeblen.trans svo_lt_Ω₁
  have T : d+point<Ω^Ω := by
    rw [←poly_d_add]
    have C : ∀ c∈([ω,0] : List O),c<Ω := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro c (rfl|rfl)
      · exact omega0_lt_Ω₁
      · exact stdLadder.pos 1
    exact (poly_lt_opow_omega C Xi).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  have Td : d+point<thetaSup stdΩ 2 1 := T.trans
    (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd : d+point<thetaLimSup stdΩ 1 := Td.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have S : thetaLim stdΩ 0 (d+point)=a := by
    rw [thetaLim_eq stdLadder (by decide) Td,←poly_d_add,first_cycle_after_point_theta]
  have D : Ω∣d := by change Ω∣Ω*(Ω*ω); exact dvd_mul_right _ _
  refine ⟨S,?_,?_⟩
  · change argD stdΩ a=d; rw [←S]; exact theta0_argD stdLadder Dd D Xi
  · change argE stdΩ a=point; rw [←S,argE,arg0_thetaLim stdLadder Dd]
    exact (lvl_split0 stdLadder D Xi).2

theorem first_cycle_after_point_lambda :
    let a := G (point+1)
    lambdaOp stdΩ (baseΩ a) a=a*(a*ω) := by
  let a := G (point+1)
  have E : IsEps a := G_eps _
  have AB := first_cycle_after_point_repaired_exact.1
  have aW := AB.trans (towerID_lt_W 1)
  have a1 := one_lt_of_eps E
  have hi : baseΩ a 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have aI : a < infOp 1 := by rwa [infOp_one]
  have θ0 := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) a1.le aI
  have θ : IsTheta0 stdΩ a := by simpa only [baseΩ_one] using θ0
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E a1 θ0
  rw [baseΩ_one] at nz
  obtain ⟨_,D,Q⟩ := arg_at_first_cycle_after_point
  have SP : IsSupPt stdΩ d point := by
    intro i I
    have GP : G i<point := (G_normal.strictMono I).trans_eq (show G point=point from nextCheck_fixed)
    exact (arg_at_G GP).1.trans_le GP.le
  have ζ : zetaDeg stdΩ a=0 := by
    change (if IsSupPt stdΩ (argD stdΩ a) (argE stdΩ a) then 0 else logend (argE stdΩ a))=0
    rw [D,Q,if_pos SP]
  have F := lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) θ nz
  obtain ⟨n,U⟩ := iota_d_shift E aW
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω)
  rw [F.2,←F.1,show argD stdΩ a=d from D,iotaT_eq stdLadder (baseLadder (.inr E)) hi U,ζ,add_zero]

theorem first_cycle_after_point_full_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := G (point+1)
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := G (point+1)
  obtain ⟨K,M,N⟩ := first_cycle_after_point_common_kappa_mu_nu hR
  obtain ⟨_,Mu,AH⟩ := first_native_cycle_after_point_is_exact hR
  obtain ⟨AB,W⟩ := first_cycle_after_point_repaired_exact
  have E : IsEps a := G_eps _
  have H := exact_cycle_wall_with_given_tail_below_BHO E AB.le (one_lt_of_eps E).pos W
    (by simpa only [add_zero] using first_cycle_after_point_lambda)
  rw [empty_tracking_zero_total,add_zero] at H
  have A := first_cycle_after_point_native_wall hR
  have P := nuVal_power_exact_through_first_cycles hR (AH.trans (nativeChainIndex_lt_A 1)) E
    (le_rfl : a*ω≤a*ω) (mul_pos (one_lt_of_eps E).pos omega0_pos) ((idx_power E).trans_le Mu.ge)
  have Pow := idx_power E
  change (ω:O)^(a*ω)=a^ω at Pow
  rw [HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E, Pow] at P
  have abs : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  have PP : nuVal R a (idx a)=a^ω := by
    rw [idx_power E]; exact P.trans abs
  change lhVal a=DotWilkenBridgeNativeCycleLimitRoom.crest R a+1 at A
  unfold DotWilkenBridgeNativeCycleLimitRoom.crest at A
  rw [offset,add_zero,PP] at A
  exact ⟨K,M,N,A.trans H.symm⟩

#print axioms exact_cycle_wall_with_given_tail_below_BHO
#print axioms arg_at_first_cycle_after_point
#print axioms first_cycle_after_point_lambda
#print axioms first_cycle_after_point_full_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextCycleFull
