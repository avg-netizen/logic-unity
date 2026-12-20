import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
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


theorem singleton_base_plus_small_total {a r : O} (E : IsEps a)
    (H : a ≤ towerID 1) (RA : r < a) (s : State primaryBlock)
    (S : s.stack=.push .unit a) (X : s.x=a+r) :
    (localCountableFix s).total=a+(trackingPair [] r).total := by
  rcases eq_zero_or_pos r with rfl|RP
  · rw [repaired_singleton_base E H s S (by simpa only [add_zero] using X),empty_tracking_zero_total]
  have a1 := one_lt_of_eps E
  have AS : a < s.x := X ▸ lt_add_of_pos_right a RP
  have nz : s.x≠0 := (a1.pos.trans AS).ne'
  have NP : ¬IsAddPrincipal s.x := fun P=>(P.1 AS (RA.trans AS)).ne X.symm
  have L : log ω s.x=a := by
    apply (log_eq_iff one_lt_omega0 nz a).2
    rw [E,X,opow_add_one,E]
    refine ⟨le_self_add,?_⟩
    have T : a+r < a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 RA
    exact T.trans ((isNormal_mul_right a1.pos).strictMono (natCast_lt_omega0 2))
  let C := chosenCut s nz NP
  have G := intrinsic_additive_cut s nz NP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
  rw [L,E] at G
  have D : C.d=r := G.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have V := repaired_singleton_base E H (s.cut C.g C.gle) S G.1
  have U := erased_tail_evaluates_globally E H (s.cut C.d C.dle) S (D.symm ▸ RA)
  change localCountableFix (s.cut C.d C.dle)=trackingPair [] C.d at U
  have U' := U.trans (congrArg (trackingPair []) D)
  rw [localCountableFix,fixed_sum _ s nz NP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total +
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
  rw [V,U']
  simp only [Pair.total,add_zero,add_assoc]

theorem strict_cap_with_residual_total {a r : O} (E : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (RA : r < a)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω+1)+r) :
    (localCountableFix s).total=a*(a*ω+2)+(trackingPair [] r).total := by
  let cap := a*(a*ω)
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0 < cap := mul_pos ap (mul_pos ap omega0_pos)
  have ca : a ≤ cap := by
    change a ≤ a*(a*ω)
    have j : (1:O) ≤ a*ω := (one_lt_of_eps E).le.trans
      (by simpa only [mul_one] using (mul_le_mul_right (one_lt_omega0.le) a))
    simpa only [mul_one] using (mul_le_mul_right j a)
  let z := a+r
  have ze : z < cap := by
    have al : z < a*ω := by
      have A2 : z < a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 RA
      exact A2.trans_le ((isNormal_mul_right ap).monotone (by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).le))
    exact al.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  have X : s.x=cap+z := by rw [X,mul_add_one,add_assoc]
  have J : cap < s.x := X ▸ (lt_add_of_pos_right cap (ap.trans_le le_self_add))
  have nz : s.x≠0 := (cp.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p=>(p.1 J (ze.trans J)).ne X.symm
  have L : log ω s.x=a+(a+1) := by
    refine (log_eq_iff one_lt_omega0 nz _).2 ⟨Cap.le.trans (X.symm ▸ le_self_add),?_⟩
    rw [X,opow_add_one,Cap]
    have U : cap+z < cap*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ze
    exact U.trans ((Ordinal.isNormal_mul_right cp).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at U
  rw [L,Cap] at U
  have D : C.d=z := U.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have P := base_grid_pair E H (s.cut C.g C.gle) S U.1
  have T := singleton_base_plus_small_total E H RA (s.cut C.d C.dle) S D
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2) = _
  rw [P,Pair.total,Pair.total]
  change (a*(a*ω)+(a+1))+(localCountableFix (s.cut C.d C.dle)).1+
    (localCountableFix (s.cut C.d C.dle)).2=_
  rw [add_assoc (a*(a*ω)+(a+1)),←Pair.total,T]
  calc
    a*(a*ω)+(a+1)+(a+(trackingPair [] r).total)=
        a*(a*ω)+a+(1+a)+(trackingPair [] r).total := by simp only [add_assoc]
    _=a*(a*ω)+a+a+(trackingPair [] r).total := by
      rw [(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
    _=a*(a*ω+2)+(trackingPair [] r).total := by
      rw [←mul_add_one,←mul_add_one,add_assoc (a*ω) 1 1,one_add_one_eq_two]

theorem transfinite_strict_lambda {i : O} (C : strictBranch i < secondCoefficientPoint) :
    let a := strictBranch i
    lambdaOp stdΩ (baseΩ a) a=a*(a*ω+1)+logend i := by
  let a := strictBranch i
  let L := stdLadder
  have E := strict_branch_eps i
  let M := baseLadder (.inr E)
  have hI := eps_first_sector_bho_inf (C.trans second_coefficient_lt_BHO).le
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le hI
  have N := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E
    (one_lt_of_eps E) (by simpa only [baseΩ_one] using T)
  rw [baseΩ_one] at N
  have Chi : chi (baseΩ a) (a*ω)=0 := by
    have AL : a+1 < (baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have P : ω^(a+1)=a*ω := by rw [opow_add_one,show (ω:O)^a=a from E]
    rw [←P,chi_opow M E AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps E)
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps E)
      (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)) _
  have Q : muOp stdΩ (baseΩ a) a=(ω:O)^(a*ω+1) := by
    change muOp stdΩ (baseΩ a) a=restartIndex a
    rw [←baseΩ_one,←muBase,transfinite_strict_repaired_mu C]
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω+1)+logend i
  rw [(lemma_3_14a L M (baseΩ_zero a) T N).2,show zetaDeg stdΩ a=logend i from transfinite_strict_zeta C,Q,
    rhoOp_eq (k:=1) W (by rw [Nat.cast_one,mu_log_pow]),Chi,Nat.sub_zero,Nat.cast_one,baseΩ_zero]


theorem transfinite_strict_repaired_wall {i : O} (C : strictBranch i < secondCoefficientPoint) :
    let a := strictBranch i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(a*ω+2)+(trackingPair [] (logend i)).total := by
  let a := strictBranch i
  have E : IsEps a := strict_branch_eps i
  have H := C.trans second_coefficient_lt_BHO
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
  have RA : logend i < a := (logend_le_self i).trans_lt (index_lt_strict_branch_below_end C)
  have L := strict_cap_with_residual_total E H.le RA s rfl (transfinite_strict_lambda C)
  have Lo : 1 < muBase 1 a := by
    rw [show muBase 1 a=restartIndex a from transfinite_strict_repaired_mu C,restartIndex]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  change (trackingPair [] a).total=_
  rw [global_epsilon_wall_formula E I Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,L,←add_assoc]

theorem two_logend_definitions_agree (i : O) : RnWilken2006Veblen.logend i=logend i := by
  rcases eq_zero_or_pos i with rfl|P
  · simp [logend]
  obtain ⟨η,j,J⟩ := exact_last_power P
  have V := logend_eq_of_last_power J
  rw [V]
  have L (t : O) := RnWilken2006Veblen.le_logend_iff_opow_dvd P t
  apply le_antisymm _ ((L η).2 ⟨j+1,J⟩)
  by_contra! H
  obtain ⟨k,K⟩ := (L (η+1)).1 (add_one_le_of_lt H)
  rw [opow_add_one,J,mul_assoc] at K
  have X := mul_left_cancel₀ (opow_ne_zero η omega0_pos.ne') K
  have B := Ordinal.isSuccPrelimit_iff_omega0_dvd.2 ⟨k,X⟩
  exact (B.add_one_lt (lt_add_one j)).false

theorem transfinite_strict_wall_iff_smaller_residual {R : Rows}
    (hR : presents (· ≤ 2) false R) {i : O} (C : strictBranch i < secondCoefficientPoint) :
    lhVal (strictBranch i)=(trackingPair [] (strictBranch i)).total ↔
      lhVal (logend i)=(trackingPair [] (logend i)).total := by
  obtain ⟨M,_,W⟩ := transfinite_strict_native_wall hR C
  obtain ⟨_,Mu,N⟩ := transfinite_strict_common_kappa_mu_nu hR C
  have E := transfinite_strict_repaired_wall C
  have V : RnWilken2006Veblen.logend i=logend i :=
    two_logend_definitions_agree i
  rw [V] at W
  dsimp only at E
  rw [←Mu,←N _ le_rfl,M] at E
  rw [W,E,restartCrest]
  exact ⟨fun H=>add_left_cancel H,fun H=>by rw [H]⟩

#print axioms strict_cap_with_residual_total
#print axioms transfinite_strict_repaired_wall
#print axioms transfinite_strict_wall_iff_smaller_residual
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
