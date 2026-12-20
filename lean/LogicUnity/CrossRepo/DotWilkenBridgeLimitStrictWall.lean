import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictWall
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
open DotWilkenHeight
open DotWilkenBridgeLimitStrictNative DotWilkenBridgeLimitStrictArithmetic
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base_plus_one)
open DotWilkenBridgeNativeRestartGrid DotWilkenBridgeFullCommonNu
open DotWilkenBridgeGlobalWall DotWilkenBridgeFiniteStrictNative
open RnCarlsonRow2Recurrence AnswerCoreFirstChainThreshold
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open Wilken2021W22Witness
noncomputable section
set_option maxHeartbeats 2300000

theorem strict_cap_plus_one_actual_total {a : O} (E : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω+1)+1) :
    (localCountableFix s).total=a*(a*ω+2)+1 := by
  let cap := a*(a*ω)
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0<cap := mul_pos ap (mul_pos ap omega0_pos)
  have ca : a≤cap := by
    change a≤a*(a*ω)
    have j : (1:O)≤a*ω := (one_lt_of_eps E).le.trans
      (by simpa only [mul_one] using (mul_le_mul_right (one_lt_omega0.le) a))
    simpa only [mul_one] using (mul_le_mul_right j a)
  let z := a+1
  have ze : z<cap := by
    have al : a+1 < a*ω := by
      have A2 : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
      exact A2.trans_le ((isNormal_mul_right ap).monotone (by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).le))
    exact al.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  have X : s.x=cap+z := by rw [X,mul_add_one,add_assoc]
  have J : cap<s.x := X ▸ (lt_add_of_pos_right cap (lt_add_one a).bot_lt)
  have nz : s.x≠0 := (cp.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p=>(p.1 J (ze.trans J)).ne X.symm
  have L : log ω s.x=a+(a+1) := by
    refine (log_eq_iff one_lt_omega0 nz _).2 ⟨Cap.le.trans (X.symm ▸ le_self_add),?_⟩
    rw [X,opow_add_one,Cap]
    have U : cap+z<cap*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ze
    exact U.trans ((Ordinal.isNormal_mul_right cp).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at U
  rw [L,Cap] at U
  have D : C.d=z := U.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have P := base_grid_pair E H (s.cut C.g C.gle) S U.1
  have T := repaired_singleton_base_plus_one E H (s.cut C.d C.dle) S D
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
  rw [P,T,Pair.total,Pair.total]
  simp only [add_zero]
  calc
    a*(a*ω)+(a+1)+(a+1)=a*(a*ω)+a+(1+a)+1 := by simp only [add_assoc]
    _=a*(a*ω)+a+a+1 := by rw [(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
    _=a*(a*ω+2)+1 := by rw [←mul_add_one,←mul_add_one,add_assoc (a*ω) 1 1,one_add_one_eq_two]


theorem limit_strict_lambda :
    lambdaOp stdΩ (baseΩ limitStrict) limitStrict=limitStrict*(limitStrict*ω+1)+1 := by
  let a := limitStrict
  let L := stdLadder
  have E := limit_strict_eps
  let M := baseLadder (.inr E)
  have hI := eps_first_sector_bho_inf limitStrict_lt_BHO.le
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le hI
  have N := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E
    (one_lt_of_eps E) (by simpa only [baseΩ_one] using T)
  rw [baseΩ_one] at N
  have C : chi (baseΩ a) (a*ω)=0 := by
    have AL : a+1<(baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have P : ω^(a+1)=a*ω := by rw [opow_add_one,show (ω:O)^a=a from E]
    rw [←P,chi_opow M E AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps E)
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps E)
      (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)) _
  have Q : muOp stdΩ (baseΩ a) a=(ω:O)^(a*ω+1) := by
    change muOp stdΩ (baseΩ limitStrict) limitStrict=_
    rw [←baseΩ_one,←muBase,limit_strict_repaired_mu,opow_add_one,opow_mul,E]
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω+1)+1
  rw [(lemma_3_14a L M (baseΩ_zero a) T N).2,show zetaDeg stdΩ a=1 from limit_strict_zeta,Q,
    rhoOp_eq (k:=1) W (by rw [Nat.cast_one,mu_log_pow]),C,Nat.sub_zero,Nat.cast_one,baseΩ_zero]

theorem limit_strict_repaired_wall_exact :
    let a := limitStrict
    (trackingPair [] a).total=a^ω*ω+a*(a*ω+2)+1 := by
  let a := limitStrict
  have E : IsEps a := limit_strict_eps
  have H := limitStrict_lt_BHO
  have I := eps_first_sector_bho_inf H.le
  let T := singletonScope a E I
  let l := lambdaOp stdΩ (baseΩ a) a
  have C : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
  let s : State primaryBlock := ⟨T.stack,l,T.legal,C.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have L := strict_cap_plus_one_actual_total E H.le s rfl limit_strict_lambda
  have Mu := limit_strict_repaired_mu
  have Lo : 1<muBase 1 a := by
    change 1<muBase 1 limitStrict
    rw [Mu]
    exact (one_lt_opow.2 ⟨one_lt_of_eps E,omega0_ne_zero⟩).trans_le (le_mul_left _ omega0_pos)
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have W := global_epsilon_wall_formula E I Lo
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  rw [first_sector_epsilon_grid_identity E H.le,V,←add_assoc,AB,
    show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,
    show muBase 1 a=a^ω*ω from Mu,←mul_assoc,
    ←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0,←add_assoc] at W
  exact W

theorem first_limit_strict_comparison {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitStrict
    let wall := (trackingPair [] a).total
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      (lhVal a=wall ∨ lhVal a+1=wall) := by
  let a := limitStrict
  have E := limit_strict_eps
  have AH := limitStrict_le_first_three_chain hR
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨M,Lo,Up⟩ := first_limit_strict_native_mu_and_wall_bracket hR
  have N := native_first_restart_grid_start hR aA E M.ge
  have MU : muVal R a=muBase 1 a := M.trans (by rw [opow_add_one,opow_mul,E,limit_strict_repaired_mu])
  have B := limitStrict_lt_BHO.le
  refine ⟨K.trans (first_sector_epsilon_grid_identity E B).symm,MU,
    fun j J=>native_repaired_nu_entire_common_domain hR aA E B K j J (J.trans_eq MU),?_⟩
  rw [limit_strict_repaired_wall_exact]
  rw [N,K,opow_add_one,opow_mul,E,←mul_assoc,
    ←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0] at Lo Up
  rcases Lo.lt_or_eq with L|L
  · exact .inl (Up.antisymm (Order.add_one_le_of_lt L))
  · exact .inr (congrArg (·+1) L.symm)

#print axioms strict_cap_plus_one_actual_total
#print axioms limit_strict_repaired_wall_exact
#print axioms first_limit_strict_comparison
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictWall
