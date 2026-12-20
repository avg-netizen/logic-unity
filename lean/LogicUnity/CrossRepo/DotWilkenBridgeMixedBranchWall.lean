import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchLocal
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsFull

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchLocal
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw DotWilkenBridgeMixedRoomCopy
open DotWilkenBridgeWeakDiagonalSolved
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 4600000

theorem repaired_mixed_branch_wall {δ i : O} (W : ω≤δ)
    (B : phaseB δ i<secOmegaSuccZero) (D : δ<phaseB δ i) (I : i<phaseB δ i)
    (Prior : ∀ β<phaseB δ i,(trackingPair [] β).total<phaseB δ i) :
    let a := phaseB δ i
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+cutGrid a δ+
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := phaseB δ i
  have E := phaseB_eps δ i
  have H : a<towerID 1 := B.trans (by
    rw [←HeightChainUpper.host]
    exact arithmetic_diagonal_below_native_host)
  have W0 := eps_first_sector_bho_inf H.le
  let T := singletonScope a E W0
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap=l := by rw [show T.stack.cap=lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
    DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) W0
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] l=localCountableFix s at F
  have RA : logend i<a := (logend_le_self i).trans_lt I
  obtain ⟨MU,Lambda⟩ := repaired_mixed_branch_mu_lambda (D.trans B) B I
  have R := repaired_mixed_cap_with_residual_total E H.le W D RA Prior s rfl Lambda
  have Lo : 1<muBase 1 a := by
    rw [MU,mixedIndex,cutExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,(zero_le.trans_lt (lt_add_of_pos_right _ (omega0_pos.trans_le W))).ne'⟩
  have U := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have V := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) Lo le_rfl
    U.le T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E W0)
  have AB : a+a*muBase 1 a=a*muBase 1 a := by
    rw [←show a*(1+muBase 1 a)=a+a*muBase 1 a by rw [mul_add,mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  change (trackingPair [] a).total=_
  rw [global_epsilon_wall_formula E W0 Lo,first_sector_epsilon_grid_identity E H.le,V,
    ←add_assoc,AB,show lambdaOp stdΩ (baseΩ a) a=l from rfl,F,R,←add_assoc,←add_assoc]
  simp only [Pair.total,add_assoc,a]

theorem mixed_branch_full_agreement_of_earlier_wall_agreement {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (W : ω≤δ) (B : phaseB δ i<secOmegaSuccZero) (D : δ<phaseB δ i) (I : i<phaseB δ i)
    (Prior : ∀ β<phaseB δ i,lhVal β=(trackingPair [] β).total) :
    let a := phaseB δ i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧ lhVal a=(trackingPair [] a).total := by
  let a := phaseB δ i
  have E := phaseB_eps δ i
  have AH := B.trans arithmetic_diagonal_below_native_host
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have HT : a≤towerID 1 := (AH.trans_eq HeightChainUpper.host).le
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨MU,MR,_,Native⟩ := full_mixed_branch_mu_agreement_before_diagonal hR W (D.trans B) B I
  have Nu (j : O) (J : j≤muVal R a) :=
    native_repaired_nu_entire_common_domain hR AA E HT K j J (J.trans_eq MU)
  have Limit (β) (B : β<a) : (trackingPair [] β).total<a :=
    (Prior β B).symm.trans_lt ((lhVal_lt_kappaVal_of_lt hR B AA).trans_eq K)
  have WL := repaired_mixed_branch_wall W B D I Limit
  dsimp only at WL
  rw [←MU,←Nu _ le_rfl,MU,MR] at WL
  have βD := (logend_le_self δ).trans_lt D
  have βI := (logend_le_self i).trans_lt I
  have Y := lhVal_add (βD.trans AA) (βI.trans AA)
  refine ⟨K.trans (first_sector_epsilon_grid_identity E HT).symm,MU,Nu,?_⟩
  rw [Native,WL,mixedGrid,Y,Prior _ βD,Prior _ βI,←add_assoc]

#print axioms repaired_mixed_branch_wall
#print axioms mixed_branch_full_agreement_of_earlier_wall_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWall
