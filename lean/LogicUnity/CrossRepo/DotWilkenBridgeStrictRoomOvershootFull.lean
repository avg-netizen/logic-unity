import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootFull
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open DotWilkenBridgeStrictRoomOvershootIndex DotWilkenBridgeStrictRoomDoubleGrid
open DotWilkenBridgeStrictRoomOvershootNativeWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeGlobalWall
open DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRelativeGridAgreement
open DotWilkenBridgeLowKappaLinear (singletonScope singleton_scope_mu primaryBlock)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1800000

private theorem pointH : secondCoefficientPoint≤towerID 1 := second_coefficient_lt_BHO.le

private theorem pointI : secondCoefficientPoint < infOp 1 := eps_first_sector_bho_inf pointH

private def q : O := secondRestartIndex secondCoefficientPoint
private def cap : O := secondCoefficientPoint*(secondCoefficientPoint*ω+2)

private theorem q_eq : muBase 1 secondCoefficientPoint=q := second_coefficient_repaired_mu

private theorem q1 : 1<q :=
  one_lt_opow.2 ⟨one_lt_omega0,(lt_add_of_pos_right _ zero_lt_two).bot_lt.ne'⟩

private theorem cap_exact : lambdaOp stdΩ (baseΩ secondCoefficientPoint) secondCoefficientPoint=cap := by
  let a := secondCoefficientPoint
  let L := stdLadder
  let M := baseLadder (.inr second_coefficient_eps)
  have H : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ second_coefficient_eps)
      (one_lt_of_eps second_coefficient_eps).le pointI
  have n := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) second_coefficient_eps
    (one_lt_of_eps second_coefficient_eps) (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at n
  have Z' : zetaDeg stdΩ a=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl second_coefficient_arg_data.2))
  have C : chi (baseΩ a) (a*ω)=0 := by
    have AL : a+1<(baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have E : ω^(a+1)=a*ω := by rw [opow_add_one,show (ω:O)^a=a from second_coefficient_eps]
    rw [←E,chi_opow M second_coefficient_eps AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps second_coefficient_eps)
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps second_coefficient_eps)
      (one_lt_of_eps second_coefficient_eps).pos.ne' (omega0_le_of_opow_self second_coefficient_eps)) _
  have Q : muOp stdΩ (baseΩ a) a=q := by simpa only [muBase,baseΩ_one] using q_eq
  change lambdaOp stdΩ (baseΩ a) a=cap
  rw [(lemma_3_14a L M (baseΩ_zero a) H n).2,Z',add_zero,Q,
    rhoOp_eq (k:=2) W (by rw [Nat.cast_two,q,secondRestartIndex,mu_log_pow]),C,Nat.sub_zero,Nat.cast_two,baseΩ_zero]
  rfl

private theorem rel_cap_exact : relativeWallIndex secondCoefficientPoint cap=secondCoefficientPoint*(secondCoefficientPoint*ω+3) := by
  let a := secondCoefficientPoint
  let e := nextEps a
  have E : IsEps a := second_coefficient_eps
  have a1 := one_lt_of_eps E
  have a0 := a1.pos
  have A' : a<e := lt_nextEps a
  have c1 := nextEps_isEps a
  have X : a*(a*ω)<e := (epsMult₁₉ c1).1 A'
    ((epsMult₁₉ c1).1 A' ((omega0_le_of_opow_self E).trans_lt A'))
  have X' : a*(ω:O)^(a+1)=a*(a*ω) := by rw [opow_add_one,show (ω:O)^a=a from E]
  have Y : relativeWallIndex a (a+1)=a+1 := by
    rw [relativeWall_add_subbase E A' a1,DotWilkenBridgeEpsilonHullWalls.wall_mark E]
  have W : relativeWallIndex a (a*(a*ω))=a*(a*ω)+(a+1) := by
    have T := relativeWall_principal_grid E (X'.trans_lt X)
    rw [X',Y] at T
    exact T
  have X1 : a*(a*ω+1)<e := (epsMult₁₉ c1).1 A'
    ((principal_of_eps c1) ((epsMult₁₉ c1).1 A' ((omega0_le_of_opow_self E).trans_lt A')) (one_lt_of_eps c1))
  have V : relativeWallIndex a (a*(a*ω+1))=a*(a*ω+2) := by
    rw [mul_add_one,relativeWall_add_base E X,W]
    calc
      a*(a*ω)+(a+1)+a=a*(a*ω)+(a+(1+a)) := by simp only [add_assoc]
      _=a*(a*ω)+a+a := by rw [(principal_of_eps E).add_eq_right a1,←add_assoc]
      _=a*(a*ω+2) := by rw [←mul_add_one,←mul_add_one,add_assoc,one_add_one_eq_two]
  change relativeWallIndex a (a*(a*ω+2))=a*(a*ω+3)
  rw [show a*ω+2=(a*ω+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,
    relativeWall_add_base E X1,V,show a*ω+3=(a*ω+2)+1 by
      rw [add_assoc,show (2:O)+1=3 by norm_num],mul_add_one]

theorem repaired_second_coefficient_wall_exact :
    let a := secondCoefficientPoint
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(a*ω+3) := by
  let a := secondCoefficientPoint
  have E : IsEps a := second_coefficient_eps
  have a1 := one_lt_of_eps E
  have a0 := a1.pos
  have M : 1<muBase 1 a := q_eq.symm ▸ q1
  let T := singletonScope a E pointI
  have L : T.stack.cap=cap := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=cap
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
    exact cap_exact
  have inside : cap < infOp a := by
    rw [←cap_exact]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E a1 pointI
  let s : State primaryBlock := ⟨T.stack,cap,T.legal,L.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] cap=localCountableFix s at F
  have Q := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E second_coefficient_lt_BHO
  have Q' : cap<nextEps a := by
    rw [←cap_exact]
    exact DotWilkenBridgePaperEnumeration.lambda_lt_nextEps_of_mu_lt_nextEps E
      (second_coefficient_lt_svo.trans HeightThetaSvo.svo_lt_oneInf) Q
  obtain ⟨D,G⟩ := relativeWall_repaired_same_grid rfl rfl E pointH s rfl Q'
  change (localCountableFix s).total/a=relativeWallIndex a cap/a at D
  change ((localCountableFix s).total%a=0 ↔ relativeWallIndex a cap%a=0) at G
  rw [rel_cap_exact,Ordinal.mul_div_cancel _ a0.ne'] at D
  have Z : (localCountableFix s).total%a=0 := G.2 (by
    rw [rel_cap_exact,Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)])
  have Eu : (localCountableFix s).total=a*(a*ω+3) := by
    have K := Ordinal.div_add_mod (localCountableFix s).total a
    rw [D,Z,add_zero] at K
    exact K.symm
  have N := repaired_principal_nu_next_epsilon E pointH (muBase_principal 1 a) M
    le_rfl Q.le T (singleton_scope_mu E pointI)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right M]
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+a*(a*ω+3)
  rw [global_epsilon_wall_formula E pointI M,first_sector_epsilon_grid_identity E pointH,
    N,cap_exact,F,Eu,←add_assoc,AB]

theorem second_coefficient_full_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := secondCoefficientPoint
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := secondCoefficientPoint
  have E : IsEps a := second_coefficient_eps
  have AH := (first_native_overshoot_is_second_coefficient hR).1.1.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨M,L⟩ := first_overshoot_native_mu_and_wall hR
  have MU := M.trans q_eq.symm
  have N (j : O) (J : j≤muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E pointH K j J (J.trans_eq MU)
  refine ⟨K.trans (first_sector_epsilon_grid_identity E pointH).symm,MU,N,?_⟩
  rw [repaired_second_coefficient_wall_exact,←MU,←N _ le_rfl,M]
  exact L

#print axioms repaired_second_coefficient_wall_exact
#print axioms second_coefficient_full_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootFull
