import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapNative
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsCap
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired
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
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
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


open DotWilkenBridgeLimitCapRelative DotWilkenBridgeLimitCapNative
open DotWilkenBridgeFiniteBranchWallsArithmetic DotWilkenBridgeFiniteBranchWallsCap
open DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_one)
open DotWilkenBridgeWidthBeforeNextEps
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open DotWilkenBridgeLowKappaLinear
theorem omega_grid_pair {a : O} (E : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*ω) :
    localCountableFix s=(a*ω,1) := by
  let cap := a*ω
  have base : s.stack.base=a := by rw [S]; rfl
  have ap := (one_lt_of_eps E).pos
  have P0 : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  have P : IsAddPrincipal s.x := by
    rw [X,←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a < cap := by
    simpa only [cap,mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
  have B : cap < nextEps a :=
    (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) ((omega0_le_of_opow_self E).trans_lt (lt_nextEps a))
  have N : ¬IsEps s.x := fun e=>B.not_ge (nextEps_le_of_lt_eps upper (by simpa only [IsEps,X,cap] using e))
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have T : t.dst.x=1 := by
    change log ω (s.x/s.stack.base)=1
    rw [X,base,Ordinal.mul_div_cancel _ ap.ne']
    simpa only [opow_one] using (log_opow one_lt_omega0 (1:O))
  have g := repaired_singleton_one E t.dst S T
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E H P (X.symm ▸ upper) (X.symm ▸ B)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [g] at D
  exact Prod.ext (k.trans X) (by simpa only [Pair.total,add_zero] using D)

theorem repaired_limit_local_total {a : O} (E : IsEps a) (H : a ≤ towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a)
    (X : s.x=a*limitExp a) : (localCountableFix s).total=a*limitExp a+1 := by
  let cap := a*(a*ω)
  let z := a*ω
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0 < cap := mul_pos ap (mul_pos ap omega0_pos)
  have zp : 0 < z := mul_pos ap omega0_pos
  have za : a < z := by simpa only [z,mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 ap
  have ze : z < cap := by
    have L : 1 < a := one_lt_of_eps E
    change a*ω<a*(a*ω)
    exact (isNormal_mul_right ap).strictMono
      ((omega_lt_epsilon E).trans_le ((mul_one a).symm.trans_le (mul_le_mul_right one_lt_omega0.le a)))
  have X' : s.x=cap+z := by rw [X,limitExp,mul_add]
  have J : cap < s.x := X'.symm ▸ lt_add_of_pos_right cap zp
  have nz : s.x≠0 := (cp.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p=>(p.1 J (ze.trans J)).ne X'.symm
  have Lg : log ω s.x=a+(a+1) := by
    refine (log_eq_iff one_lt_omega0 nz _).2 ⟨Cap.le.trans (X'.symm ▸ le_self_add),?_⟩
    rw [X',opow_add_one,Cap]
    have U : cap+z < cap*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ze
    exact U.trans ((Ordinal.isNormal_mul_right cp).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at U
  rw [Lg,Cap] at U
  have D : C.d=z := U.2.trans (by rw [X',Ordinal.add_sub_cancel])
  have P := base_grid_pair E H (s.cut C.g C.gle) S U.1
  have Q := omega_grid_pair E H (s.cut C.d C.dle) S D
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
  have ZP : IsPrincipal (·+·) z := by
    change IsPrincipal (·+·) (a*ω)
    rw [←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,E]]
    exact isPrincipal_add_omega0_opow _
  have Zw : a+1 < z := by
    have K := (add_lt_add_iff_left a).2 (one_lt_of_eps E)
    rw [←Ordinal.mul_two] at K
    exact K.trans ((isNormal_mul_right ap).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  rw [P,Q,Pair.total,Pair.total]
  change cap+(a+1)+z+1=a*limitExp a+1
  rw [add_assoc cap, ZP.add_eq_right Zw,limitExp,mul_add]

theorem repaired_limit_lambda :
    lambdaOp stdΩ (baseΩ limitBranchPoint) limitBranchPoint=limitBranchPoint*limitExp limitBranchPoint := by
  let a := limitBranchPoint
  have E := limit_branch_eps
  let L := stdLadder
  let M := baseLadder (.inr E)
  have H : a < towerID 1 := limit_branch_below_BHO
  have hI := eps_first_sector_bho_inf H.le
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le hI
  have N := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E
    (one_lt_of_eps E) (by simpa only [baseΩ_one] using T)
  rw [baseΩ_one] at N
  have Z : zetaDeg stdΩ a=0 := by
    unfold zetaDeg
    rw [limit_coefficient_arg_data.2]
    simp [logend]
  have W : (ω:O)∣limitExp a := dvd_add (dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps E)
      (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)) _) (dvd_refl _)
  have Q : muOp stdΩ (baseΩ a) a=(ω:O)^limitExp a := by
    simpa only [muBase,baseΩ_one,limitExp,limitPhaseIndex] using repaired_limit_mu
  change lambdaOp stdΩ (baseΩ a) a=a*limitExp a
  rw [(lemma_3_14a L M (baseΩ_zero a) T N).2,Z,Q,
    rhoOp_eq (k:=0) W (by rw [Nat.cast_zero,add_zero,mu_log_pow]),Nat.zero_sub,
    Nat.cast_zero,add_zero,baseΩ_zero,add_zero]

theorem repaired_limit_wall :
    let a := limitBranchPoint
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*limitExp a+1 := by
  let a := limitBranchPoint
  have E : IsEps a := limit_branch_eps
  have H : a < towerID 1 := limit_branch_below_BHO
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
  have L := repaired_limit_local_total E H.le s rfl repaired_limit_lambda
  have Lo : 1 < muBase 1 a := by
    rw [show muBase 1 a=limitPhaseIndex a from repaired_limit_mu,limitPhaseIndex]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ omega0_pos).bot_lt.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  change (trackingPair [] a).total=_
  rw [global_epsilon_wall_formula E I Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,←add_assoc]

theorem first_limit_full_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitBranchPoint
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ ξ ≤ muVal R a,nuVal R a ξ=fixedOps.nu [a] ξ) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := limitBranchPoint
  have E : IsEps a := limit_branch_eps
  have H : a < towerID 1 := limit_branch_below_BHO
  have AH : a < nativeChainIndex 1 := limit_branch_point_below_host
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨M,L⟩ := first_limit_mu_and_native_wall_exact hR
  have ME : muVal R a=muBase 1 a := M.trans repaired_limit_mu.symm
  have Nu (ξ : O) (I : ξ ≤ muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E H.le K ξ I (I.trans_eq ME)
  have W := repaired_limit_wall
  dsimp only at W
  rw [←ME,←Nu _ le_rfl,M] at W
  exact ⟨K.trans (first_sector_epsilon_grid_identity E H.le).symm,ME,Nu,L.trans W.symm⟩

theorem first_limit_native_wall_closed_form {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitBranchPoint
    lhVal a=limitPhaseIndex a+a*limitExp a+1 := by
  let a := limitBranchPoint
  let q := limitPhaseIndex a
  have E : IsEps a := limit_branch_eps
  have H : a<towerID 1 := limit_branch_below_BHO
  have I := eps_first_sector_bho_inf H.le
  have Lo : 1<muBase 1 a := by
    rw [show muBase 1 a=q from repaired_limit_mu,show q=(ω:O)^limitExp a from rfl]
    exact one_lt_opow.2 ⟨one_lt_omega0,(limitExp_is_limit _).pos.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le (singletonScope a E I) (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*ω=a*ω := by
    calc
      a+a*ω=a*(1+ω) := by rw [mul_add,mul_one]
      _=a*ω := by rw [one_add_omega0]
  have Abs : a*q=q := by
    change a*(ω:O)^(a*ω+ω)=(ω:O)^(a*ω+ω)
    calc
      a*(ω:O)^(a*ω+ω)=(ω:O)^a*(ω:O)^(a*ω+ω) :=
        congrArg (·*(ω:O)^(a*ω+ω)) E.symm
      _=(ω:O)^(a*ω+ω) := by rw [←opow_add,←add_assoc,AB]
  have W := repaired_limit_wall
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*limitExp a+1 at W
  rw [V,show muBase 1 a=q from repaired_limit_mu,Abs] at W
  exact (first_limit_full_agreement hR).2.2.2.trans W

#print axioms first_limit_native_wall_closed_form
#print axioms omega_grid_pair
#print axioms repaired_limit_wall
#print axioms first_limit_full_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired
