import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridAgreement
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenBridgeSecondTowerTheta DotWilkenBridgeSecondTowerMu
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

private theorem pointH : point≤towerID 1 := point_lt_BHO.le

private theorem pointI : point < infOp 1 := eps_first_sector_bho_inf pointH

private def q : O := (ω:O)^(point*ω+1)
private def cap : O := point*(point*ω+1)

private theorem q_eq : muBase 1 point=q := by
  rw [point_wilken_mu,q,opow_add_one,opow_mul,point_eps]

private theorem q1 : 1<q :=
  one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).pos.ne'⟩

private theorem cap_exact : lambdaOp stdΩ (baseΩ point) point=cap := by
  let a := point
  let L := stdLadder
  let M := baseLadder (.inr point_eps)
  have H : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ point_eps)
      (one_lt_of_eps point_eps).le pointI
  have n := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) point_eps
    (one_lt_of_eps point_eps) (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at n
  have DA : arg<thetaSup stdΩ 2 1 := by
    have F : ∀ c∈([ω,1] : List O), c<Ω := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro c (rfl|rfl)
      · exact HeightThetaSvo.omega0_lt_Ω₁
      · exact one_lt_omega0.trans HeightThetaSvo.omega0_lt_Ω₁
    have T : arg<Ω^Ω := by
      rw [arg_poly]
      exact (HeightThetaSvo.poly_lt_opow_omega F (L.pos 1)).trans
        ((isNormal_opow (L.one_lt 0)).strictMono HeightThetaSvo.omega0_lt_Ω₁)
    exact T.trans (HeightThetaSvo.bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have A' : arg<thetaLimSup stdΩ 1 := DA.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 arg=a := by rw [thetaLim_eq L (by decide) DA,point_exact_theta]
  have Z : arg0 stdΩ a%Ω=0 := by
    rw [←T,arg0_thetaLim L A']
    have D : arg=Ω*(Ω*ω+1) := by
      change Ω^(2:O)*ω+Ω=_
      rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_add_one,mul_assoc]
    rw [D,Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
  have Z' : zetaDeg stdΩ a=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl Z))
  have C : chi (baseΩ a) (a*ω)=0 := by
    have AL : a+1<(baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have E : ω^(a+1)=a*ω := by rw [opow_add_one,show (ω:O)^a=a from point_eps]
    rw [←E,chi_opow M point_eps AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps point_eps)
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps point_eps)
      (one_lt_of_eps point_eps).pos.ne' (omega0_le_of_opow_self point_eps)) _
  have Q : muOp stdΩ (baseΩ a) a=q := by simpa only [muBase,baseΩ_one] using q_eq
  change lambdaOp stdΩ (baseΩ a) a=cap
  rw [(lemma_3_14a L M (baseΩ_zero a) H n).2,Z',add_zero,Q,
    rhoOp_eq (k:=1) W (by rw [Nat.cast_one,q,mu_log_pow]),C,Nat.sub_zero,Nat.cast_one,baseΩ_zero]
  rfl

private theorem rel_cap_exact : relativeWallIndex point cap=point*(point*ω+2) := by
  let a := point
  let e := nextEps a
  have E : IsEps a := point_eps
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
  change relativeWallIndex a (a*(a*ω+1))=a*(a*ω+2)
  rw [mul_add_one,relativeWall_add_base E X,W]
  calc
    a*(a*ω)+(a+1)+a=a*(a*ω)+(a+(1+a)) := by simp only [add_assoc]
    _=a*(a*ω)+a+a := by rw [(principal_of_eps E).add_eq_right a1,←add_assoc]
    _=a*(a*ω+2) := by rw [←mul_add_one,←mul_add_one,add_assoc,one_add_one_eq_two]

theorem repaired_first_restart_wall_exact :
    (trackingPair [] point).total=point^ω*ω+point*(point*ω+2) := by
  let a := point
  have E : IsEps a := point_eps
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
  have Q := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E point_lt_BHO
  have Q' : cap<nextEps a := by
    rw [←cap_exact]
    exact DotWilkenBridgePaperEnumeration.lambda_lt_nextEps_of_mu_lt_nextEps E
      (point_lt_smallVeblen.trans HeightThetaSvo.svo_lt_oneInf) Q
  obtain ⟨D,G⟩ := relativeWall_repaired_same_grid rfl rfl E pointH s rfl Q'
  change (localCountableFix s).total/a=relativeWallIndex a cap/a at D
  change ((localCountableFix s).total%a=0 ↔ relativeWallIndex a cap%a=0) at G
  rw [rel_cap_exact,Ordinal.mul_div_cancel _ a0.ne'] at D
  have Z : (localCountableFix s).total%a=0 := G.2 (by
    rw [rel_cap_exact,Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)])
  have Eu : (localCountableFix s).total=a*(a*ω+2) := by
    have K := Ordinal.div_add_mod (localCountableFix s).total a
    rw [D,Z,add_zero] at K
    exact K.symm
  have N := repaired_principal_nu_next_epsilon E pointH (muBase_principal 1 a) M
    le_rfl Q.le T (singleton_scope_mu E pointI)
  have absorb : a*(a^ω*ω)=a^ω*ω := by
    rw [←mul_assoc,←show a^((1:O)+ω)=a*a^ω by rw [opow_add,Ordinal.opow_one],one_add_omega0]
  have ab : a+a^ω*ω=a^ω*ω := by
    have q' : 1<a^ω*ω := M.trans_eq (show muBase 1 a=a^ω*ω from point_wilken_mu)
    calc
      a+a^ω*ω = a*(1+a^ω*ω) := by rw [mul_add,mul_one,absorb]
      _ = a^ω*ω := by
        have hp : IsAddPrincipal (a^ω*ω) := by rw [←show muBase 1 a=a^ω*ω from point_wilken_mu]; exact muBase_principal 1 a
        rw [hp.1.add_eq_right q',absorb]
  change (trackingPair [] a).total=a^ω*ω+a*(a*ω+2)
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E pointI M,first_sector_epsilon_grid_identity E pointH,
    N,cap_exact,F,Eu,point_wilken_mu,absorb,←add_assoc,ab]

#print axioms repaired_first_restart_wall_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartWall

