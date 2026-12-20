import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleFull
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsTracking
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
open DotWilkenBridgeTransfiniteStrictWall
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeFiniteBranchWallsArithmetic
open DotWilkenBridgeNextCycleFull
open private chi_mark_mul_omega from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open RnCarlsonIncompressible
set_option maxHeartbeats 3100000

theorem finite_branch_lambda {m : ℕ} {i : O} (B : branch m i < limitBranchPoint) (P : i < branch m i) :
    let a := branch m i
    lambdaOp stdΩ (baseΩ a) a=a*(a*ω+(m:O))+logend i := by
  let a := branch m i
  have E : IsEps a := branch_eps m i
  let L := stdLadder
  let M := baseLadder (.inr E)
  have H := (B.trans limit_branch_below_BHO).le
  have hI := eps_first_sector_bho_inf H
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le hI
  have N := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E
    (one_lt_of_eps E) (by simpa only [baseΩ_one] using T)
  rw [baseΩ_one] at N
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps E)
      (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)) _
  have Q : muOp stdΩ (baseΩ a) a=(ω:O)^(a*ω+(m:O)) := by
    simpa only [muBase,baseΩ_one] using arbitrary_finite_branch_mu B P
  change lambdaOp stdΩ (baseΩ a) a=a*(a*ω+(m:O))+logend i
  rw [(lemma_3_14a L M (baseΩ_zero a) T N).2,(finite_branch_zeta_and_arg B P).2,Q,
    rhoOp_eq (k:=m) W (by rw [mu_log_pow]),chi_mark_mul_omega E,Nat.sub_zero,baseΩ_zero]

theorem singleton_finite_grid_plus_tail {a r : O} (E : IsEps a)
    (H : a ≤ towerID 1) (RA : r < a) :
    ∀ (n : ℕ) (s : State primaryBlock), s.stack=.push .unit a →
      s.x=a*((n+1:ℕ):O)+r →
      (localCountableFix s).total=a*((n+1:ℕ):O)+(trackingPair [] r).total := by
  intro n
  induction n with
  | zero =>
    intro s S X
    simpa only [Nat.zero_add,Nat.cast_one,mul_one] using
      singleton_base_plus_small_total E H RA s S (by simpa only [Nat.zero_add,Nat.cast_one,mul_one] using X)
  | succ n IH =>
    intro s S X
    let z := a*((n+1:ℕ):O)+r
    have Cast : ((n+1+1:ℕ):O)=1+((n+1:ℕ):O) := by
      calc
        ((n+1+1:ℕ):O)=((1+(n+1):ℕ):O) := congrArg (fun k : ℕ=>(k:O)) (by omega)
        _=1+((n+1:ℕ):O) := by simp only [Nat.cast_add,Nat.cast_one]
    have X' : s.x=a+z := by
      rw [X,Cast,mul_add,mul_one,add_assoc]
    have a1 := one_lt_of_eps E
    have zp : 0 < z := (mul_pos a1.pos (by exact_mod_cast Nat.succ_pos n)).trans_le le_self_add
    have as : a < s.x := X'.symm ▸ lt_add_of_pos_right a zp
    have nz : s.x≠0 := (a1.pos.trans as).ne'
    have SZ : s.x < a*ω := by
      refine (X.trans_lt (show a*((n+1+1:ℕ):O)+r < a*((n+1+1:ℕ):O)+a from
        (add_lt_add_iff_left _).2 RA)).trans ?_
      rw [←mul_add_one]
      exact (isNormal_mul_right a1.pos).strictMono (isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 _))
    have LG : log ω s.x=a := by
      apply (log_eq_iff one_lt_omega0 nz a).2
      rw [opow_add_one,E]
      exact ⟨as.le,SZ⟩
    have NP : ¬IsAddPrincipal s.x := by
      intro h
      have Zs : z < s.x := by
        have zj : z < a*((n+1+1:ℕ):O) := by
          rw [Nat.cast_add,Nat.cast_one,mul_add_one]
          exact (add_lt_add_iff_left _).2 RA
        exact zj.trans_le (X.symm ▸ le_self_add)
      exact (h.1 as Zs).ne X'.symm
    let C := chosenCut s nz NP
    have G := intrinsic_additive_cut s nz NP
    change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
    rw [LG,E] at G
    have D : C.d=z := G.2.trans (by rw [X',Ordinal.add_sub_cancel])
    have V := repaired_singleton_base E H (s.cut C.g C.gle) S G.1
    have U := IH (s.cut C.d C.dle) S D
    rw [localCountableFix,fixed_sum _ s nz NP]
    change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
      (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
    rw [V,show Pair.total (a,0)=a by simp [Pair.total],Pair.total,add_assoc,←Pair.total,U]
    rw [Cast,mul_add,mul_one,add_assoc]

theorem finite_cap_with_residual_total {a r : O} {n : ℕ} (E : IsEps a)
    (H : a ≤ towerID 1) (RA : r < a)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω+((n+1:ℕ):O))+r) :
    (localCountableFix s).total=a*(a*ω+((n+1:ℕ):O)+1)+(trackingPair [] r).total := by
  let cap := a*(a*ω)
  let z := a*((n+1:ℕ):O)+r
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0 < cap := mul_pos ap (mul_pos ap omega0_pos)
  have ze : z < cap := by
    have Za : z < a*((n+1:ℕ):O)+a := (add_lt_add_iff_left _).2 RA
    rw [←mul_add_one] at Za
    have al : z < a*ω := Za.trans ((isNormal_mul_right ap).strictMono
      (isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 _)))
    exact al.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  have X' : s.x=cap+z := by rw [X,mul_add,add_assoc]
  have zp : 0 < z := (mul_pos ap (by exact_mod_cast Nat.succ_pos n)).trans_le le_self_add
  have J : cap < s.x := X'.symm ▸ lt_add_of_pos_right cap zp
  have nz : s.x≠0 := (cp.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p=>(p.1 J (ze.trans J)).ne X'.symm
  have L : log ω s.x=a+(a+1) := by
    refine (log_eq_iff one_lt_omega0 nz _).2 ⟨Cap.le.trans (X'.symm ▸ le_self_add),?_⟩
    rw [X',opow_add_one,Cap]
    have U : cap+z < cap*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ze
    exact U.trans ((Ordinal.isNormal_mul_right cp).strictMono (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at U
  rw [L,Cap] at U
  have D : C.d=z := U.2.trans (by rw [X',Ordinal.add_sub_cancel])
  have P := base_grid_pair E H (s.cut C.g C.gle) S U.1
  have T := singleton_finite_grid_plus_tail E H RA n (s.cut C.d C.dle) S D
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2) = _
  rw [P,Pair.total,Pair.total]
  change (a*(a*ω)+(a+1))+(localCountableFix (s.cut C.d C.dle)).1+
    (localCountableFix (s.cut C.d C.dle)).2=_
  rw [add_assoc (a*(a*ω)+(a+1)),←Pair.total,T]
  have Abs : 1+a*((n+1:ℕ):O)=a*((n+1:ℕ):O) := by
    have Cast : ((n+1:ℕ):O)=1+(n:O) := by
      rw [Nat.add_comm n 1,Nat.cast_add,Nat.cast_one]
    rw [Cast,mul_add,mul_one,←add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
  calc
    a*(a*ω)+(a+1)+(a*((n+1:ℕ):O)+(trackingPair [] r).total)=
        a*(a*ω)+a+(a*((n+1:ℕ):O))+(trackingPair [] r).total := by
      have F : 1+(a*((n+1:ℕ):O)+(trackingPair [] r).total)=
          a*((n+1:ℕ):O)+(trackingPair [] r).total := by rw [←add_assoc,Abs]
      simp only [add_assoc,F]
    _=a*(a*ω+((n+1:ℕ):O)+1)+(trackingPair [] r).total := by
      have NC : 1+((n+1:ℕ):O)=((n+1:ℕ):O)+1 := by
        calc
          1+((n+1:ℕ):O)=((1+(n+1):ℕ):O) := by simp only [Nat.cast_add,Nat.cast_one]
          _=((n+1+1:ℕ):O) := congrArg (fun t : ℕ=>(t:O)) (by omega)
          _=((n+1:ℕ):O)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      have FF : a+a*((n+1:ℕ):O)=a*((n+1:ℕ):O)+a := by
        calc
          a+a*((n+1:ℕ):O)=a*(1+((n+1:ℕ):O)) := by rw [mul_add,mul_one]
          _=a*((n+1:ℕ):O)+a := by rw [NC,mul_add_one]
      apply congrArg (·+(trackingPair [] r).total)
      rw [add_assoc (a*(a*ω)),FF,←add_assoc,←mul_add,←mul_add_one]

#print axioms finite_branch_lambda
#print axioms singleton_finite_grid_plus_tail
#print axioms finite_cap_with_residual_total
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsTracking
