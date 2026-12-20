import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartWall
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleFull

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFull
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenBridgeSecondTowerTheta (Ω arg)
open DotWilkenBridgeSecondStrictSolved DotWilkenBridgeSecondStrictArithmetic
open DotWilkenBridgeSecondStrictNativeWall DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeFullCommonNu DotWilkenBridgeNativeRestartGrid
open HeightThetaSvo (svo_lt_oneInf svo_lt_bigTheta_std_two_three_zero bigTheta_std_two_three_zero_lt_thetaSup)
open private arg_step d from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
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
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeFiniteStrictArithmetic
noncomputable section
set_option maxHeartbeats 1800000


private theorem pointH (n : Nat) : finiteStrict n≤towerID 1 := (finiteStrict_lt_BHO n).le

private theorem pointI (n : Nat) : finiteStrict n < infOp 1 := eps_first_sector_bho_inf (pointH n)

private def q (n : Nat) : O := (ω:O)^((finiteStrict n)*ω+1)
private def cap (n : Nat) : O := (finiteStrict n)*((finiteStrict n)*ω+1)

private theorem q_eq (n : Nat) : muBase 1 (finiteStrict n)=q n := by
  rw [finite_strict_repaired_mu,q,opow_add_one,opow_mul,(finiteStrict_eps n)]

private theorem q1 (n : Nat) : 1<q n :=
  one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).pos.ne'⟩

private theorem cap_exact (n : Nat) : lambdaOp stdΩ (baseΩ (finiteStrict n)) (finiteStrict n)=cap n := by
  let a := (finiteStrict n)
  let L := stdLadder
  let M := baseLadder (.inr (finiteStrict_eps n))
  have H : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ (finiteStrict_eps n))
      (one_lt_of_eps (finiteStrict_eps n)).le (pointI n)
  have Nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) (finiteStrict_eps n)
    (one_lt_of_eps (finiteStrict_eps n)) (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at Nz
  have Z := (finite_strict_theta_and_argE n).2
  have Z' : zetaDeg stdΩ a=0 := by
    unfold zetaDeg
    rw [Z]
    split
    · rfl
    · cases n with
      | zero => simp [logend]
      | succ n => rw [Nat.cast_succ,logend_add_one]
  have C : chi (baseΩ a) (a*ω)=0 := by
    have AL : a+1<(baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have E : ω^(a+1)=a*ω := by rw [opow_add_one,show (ω:O)^a=a from (finiteStrict_eps n)]
    rw [←E,chi_opow M (finiteStrict_eps n) AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using one_lt_of_eps (finiteStrict_eps n))
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps (finiteStrict_eps n))
      (one_lt_of_eps (finiteStrict_eps n)).pos.ne' (omega0_le_of_opow_self (finiteStrict_eps n))) _
  have Q : muOp stdΩ (baseΩ a) a=q n := by simpa only [muBase,baseΩ_one] using q_eq n
  change lambdaOp stdΩ (baseΩ a) a=cap n
  rw [(lemma_3_14a L M (baseΩ_zero a) H Nz).2,Z',add_zero,Q,
    rhoOp_eq (k:=1) W (by rw [Nat.cast_one,q,mu_log_pow]),C,Nat.sub_zero,Nat.cast_one,baseΩ_zero]
  rfl

private theorem rel_cap_exact (n : Nat) : relativeWallIndex (finiteStrict n) (cap n)=(finiteStrict n)*((finiteStrict n)*ω+2) := by
  let a := (finiteStrict n)
  let e := nextEps a
  have E : IsEps a := (finiteStrict_eps n)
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

theorem repaired_finite_strict_wall (n : Nat) :
    (trackingPair [] (finiteStrict n)).total=(finiteStrict n)^ω*ω+(finiteStrict n)*((finiteStrict n)*ω+2) := by
  let a := (finiteStrict n)
  have E : IsEps a := (finiteStrict_eps n)
  have a1 := one_lt_of_eps E
  have a0 := a1.pos
  have M : 1<muBase 1 a := (q_eq n).symm ▸ q1 n
  let T := singletonScope a E (pointI n)
  have L : T.stack.cap=cap n := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=cap n
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
    exact cap_exact n
  have inside : cap n < infOp a := by
    rw [←cap_exact n]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E a1 (pointI n)
  let s : State primaryBlock := ⟨T.stack,cap n,T.legal,L.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] (cap n)=localCountableFix s at F
  have Q := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E (finiteStrict_lt_BHO n)
  have Q' : cap n<nextEps a := by
    rw [←cap_exact n]
    exact DotWilkenBridgePaperEnumeration.lambda_lt_nextEps_of_mu_lt_nextEps E
      ((finiteStrict_lt_smallVeblen n).trans HeightThetaSvo.svo_lt_oneInf) Q
  obtain ⟨D,G⟩ := relativeWall_repaired_same_grid rfl rfl E (pointH n) s rfl Q'
  change (localCountableFix s).total/a=relativeWallIndex a (cap n)/a at D
  change ((localCountableFix s).total%a=0 ↔ relativeWallIndex a (cap n)%a=0) at G
  rw [rel_cap_exact n,Ordinal.mul_div_cancel _ a0.ne'] at D
  have Z : (localCountableFix s).total%a=0 := G.2 (by
    rw [rel_cap_exact n,Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)])
  have Eu : (localCountableFix s).total=a*(a*ω+2) := by
    have K := Ordinal.div_add_mod (localCountableFix s).total a
    rw [D,Z,add_zero] at K
    exact K.symm
  have N := repaired_principal_nu_next_epsilon E (pointH n) (muBase_principal 1 a) M
    le_rfl Q.le T (singleton_scope_mu E (pointI n))
  have absorb : a*(a^ω*ω)=a^ω*ω := by
    rw [←mul_assoc,←show a^((1:O)+ω)=a*a^ω by rw [opow_add,Ordinal.opow_one],one_add_omega0]
  have ab : a+a^ω*ω=a^ω*ω := by
    have q' : 1<a^ω*ω := M.trans_eq (show muBase 1 a=a^ω*ω from finite_strict_repaired_mu n)
    calc
      a+a^ω*ω = a*(1+a^ω*ω) := by rw [mul_add,mul_one,absorb]
      _ = a^ω*ω := by
        have hp : IsAddPrincipal (a^ω*ω) := by rw [←show muBase 1 a=a^ω*ω from finite_strict_repaired_mu n]; exact muBase_principal 1 a
        rw [hp.1.add_eq_right q',absorb]
  change (trackingPair [] a).total=a^ω*ω+a*(a*ω+2)
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E (pointI n) M,first_sector_epsilon_grid_identity E (pointH n),
    N,cap_exact n,F,Eu,finite_strict_repaired_mu n,absorb,←add_assoc,ab]



theorem finite_strict_four_way_agreement {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    let a := finiteStrict n
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := finiteStrict n
  have E : IsEps a := finiteStrict_eps n
  obtain ⟨D⟩ := native_finite_strict_data hR n
  have aA := D.below.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR D.below.le E
  have M : muVal R a=muBase 1 a := D.mu.trans (q_eq n).symm
  exact ⟨K.trans (first_sector_epsilon_grid_identity E (pointH n)).symm,M,
    fun j J=>native_repaired_nu_entire_common_domain hR aA E (pointH n) K j J (J.trans_eq M),
    D.wall.trans (repaired_finite_strict_wall n).symm⟩

#print axioms repaired_finite_strict_wall
#print axioms finite_strict_four_way_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFull
