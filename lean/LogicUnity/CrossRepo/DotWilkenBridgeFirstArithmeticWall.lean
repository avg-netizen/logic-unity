import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticWall
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero lambda_in_segment)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenHeight (towerID nativeChainIndex)
open DotWilkenBridgeGlobalWall DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgePaperEnumeration (lambda_lt_nextEps_of_mu_lt_nextEps)
open RnKappaRecursion NativeMuFirstLevel
noncomputable section

theorem global_wilken_wall_below_nextEps_of_before_BHO {a : O}
    (E : IsEps a) (H : a<towerID 1) :
    (trackingPair [] a).total<nextEps a := by
  let c := nextEps a
  have ca : a<c := lt_nextEps a
  have ce : IsEps c := nextEps_isEps a
  have I : a < infOp 1 := eps_first_sector_bho_inf H.le
  have I' : a<oneInf stdΩ := by simpa [infOp_one] using I
  have μ := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  have Llt := lambda_lt_nextEps_of_mu_lt_nextEps E I' μ
  let S := singletonScope a E I
  have θ := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) (one_lt_of_eps E).le I
  rw [baseΩ_one] at θ
  have d := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E (one_lt_of_eps E)
    (by simpa only [baseΩ_one] using θ)
  have M : 1<muBase 1 a := by
    simpa only [muBase,baseΩ_one] using
      one_lt_muOp stdLadder (baseLadder (.inr E)) (baseΩ_zero a) θ (by simpa only [baseΩ_one] using d)
  have cap : S.stack.cap=lambdaOp stdΩ (baseΩ a) a := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=_
    rw [primary_floor,baseΩ_one]
  let s : State primaryBlock := ⟨S.stack,lambdaOp stdΩ (baseΩ a) a,S.legal,
    cap.ge,by
      change lambdaOp stdΩ (baseΩ a) a < infOp a
      simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I⟩
  have P := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)=localCountableFix s at P
  have T := local_singleton_total_before_next_epsilon (C:=primaryBlock) rfl rfl E H.le ca
    (epsP₁₉ ce) le_rfl s rfl Llt
  have N := repaired_principal_nu_next_epsilon E H.le (muBase_principal 1 a) M le_rfl μ.le
    S (singleton_scope_mu E I)
  rw [global_epsilon_wall_formula E I M,first_sector_epsilon_grid_identity E H.le,N,P]
  exact (principal_of_eps ce) ca
    ((principal_of_eps ce) ((epsMult₁₉ ce).1 ca μ) T)

theorem BHO_is_first_arithmetic_epsilon_wall_crossing :
    IsLeast {x : O | x < infOp 1 ∧ IsEps x ∧ nextEps x≤(trackingPair [] x).total} (towerID 1) := by
  have E : IsEps (towerID 1) := by
    rw [DotWilkenHeight.towerID_eq_thetaSup]
    exact HeightTowerLocChains.isEps_thetaSup 1
  refine ⟨⟨eps_first_sector_bho_inf le_rfl,E,?_⟩,?_⟩
  · rw [BHO_global_wilken_wall_exact]
    exact le_add_self
  · rintro x ⟨_,X,T⟩
    by_contra! L
    exact (global_wilken_wall_below_nextEps_of_before_BHO X L).not_ge T

#print axioms global_wilken_wall_below_nextEps_of_before_BHO
#print axioms BHO_is_first_arithmetic_epsilon_wall_crossing
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstArithmeticWall
