import LogicUnity.CrossRepo.DotWilkenBridgeFirstChainCoordinates

namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOPaperGrid
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeBHOTerminalWall (a c BHO_wilken_lambda BHO_repaired_nu_terminal)
open DotWilkenBridgeBHOKappaJump (BHO_nextEps_tsBase)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W48IndexSegmentation hiding O
open Wilken2021W50CriticalKappa (rowAt)
open Wilken2021W53EvaluationReferences
open Wilken2021W54TrackingEvaluation
open Wilken2021W63TrackingDepth (rs_core_first)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state local_kappa_at_stack_base)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open HeightStopsTerminalCaps (nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1400000

private theorem ae : IsEps a := by
  change IsEps (DotWilkenHeight.towerID 1)
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1
private theorem ce : IsEps c := nextEps_isEps a
private theorem ac : a<c := lt_nextEps a
private theorem aI : a < infOp 1 := eps_first_sector_bho_inf le_rfl
private theorem amu : muBase 1 a=c := HeightRichWilkenMuTowerExact.muBase_one_towerID_one
private theorem cIa : c < infOp a :=
  amu ▸ (evalMuBounds (.inl rfl : IsE1 (1:O)) ae (one_lt_of_eps ae) aI).2
private theorem cI : c < infOp 1 :=
  cIa.trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr ae) (one_lt_of_eps ae).le aI)

private def Sa : Scope [a] := singletonScope a ae aI

private def Sac : Scope [a,c] where
  block := primaryBlock
  stack := .push Sa.stack c
  legal := by
    change Sa.stack.Legal ∧ IsEps c ∧ a<c ∧ c < infOp a ∧ c≤Sa.stack.μ ∧ c≤Sa.stack.cap
    refine ⟨Sa.legal,ce,ac,cIa,?_,?_⟩
    · exact ((singleton_scope_mu ae aI).trans amu).ge
    · change c ≤ lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a
      rw [primary_floor,baseΩ_one,BHO_wilken_lambda]
  refs := rfl

private theorem muac : Sac.stack.μ=ω := by
  have F : c=thetaLim (baseΩ a) 0 (baseΩ a 1) := by
    have Z := Wilken2021W28FirstEpsilonBand.theta_first_epsilon (baseLadder (.inr ae))
    have K : c∈{e : O | baseΩ a 0 < e ∧ IsEps e} :=
      ⟨by simpa only [baseΩ_zero] using ac,ce⟩
    exact (nextEps_le_of_lt_eps (by simpa [baseΩ_zero] using Z.1.1) Z.1.2).antisymm (Z.2 K)
  change muBase a c=ω
  rw [F]
  exact Wilken2021W28FirstEpsilonBand.first_theta_mu a (.inr ae)

private theorem eval_ac : eval [a,c]=c := by
  have Z := upsilonSeg_eq_zero_iff.2 (cI.trans_eq upsilon_one.symm)
  have F : tsExt c=[a,c] := by
    simpa [tsExt,Z,upsilon_zero,tsBase] using BHO_nextEps_tsBase
  rw [←F]
  exact Wilken2021W25Evaluator.repaired_thm336.2.2.1 c (epsP₁₉ ce)

theorem BHO_arithmetic_three_cell_value : fixedOps.nu [a,c] ω=c*ω := by
  have R := case2_join_base (.inl rfl : IsE1 (1:O)) (epsP₁₉ ce)
    (one_lt_of_eps ce) cI (c:=[a]) BHO_nextEps_tsBase ce ac (one_lt_of_eps ce) cI [ω]
    (by simp) (show InMNF [ω] from ⟨by simp,by
      intro x X; simp at X; subst x
      exact ⟨multPrincipal_edges.2,⟨isPrincipal_add_omega0,omega0_ne_zero⟩⟩⟩)
    (by intro x X; simp at X; subst x; exact omega0_le_of_opow_self ce)
    (by simp [show muBase 1 c=ω from DotWilkenBridgeArithmetic.muBase_one_nextEps aI])
  rw [BHO_nextEps_tsBase] at R
  have C : c*ω < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 cI
    ((omega0_le_of_opow_self ce).trans_lt cI)
  have CC := upsilonSeg_eq_zero_iff.2 (C.trans_eq upsilon_one.symm)
  have e : tsExt (c*ω)=[a,c,ω] := by
    simpa [tsExt,CC,upsilon_zero,tsBase,BHO_nextEps_tsBase] using R
  rw [fixed_nu_principal (by simp) Sac muac.ge ⟨isPrincipal_add_omega0,omega0_ne_zero⟩ one_lt_omega0]
  change eval [a,c,ω]=c*ω
  exact e ▸ (Wilken2021W25Evaluator.repaired_thm336.2.2.1 (c*ω)
    (eval_mul_principal (epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩))

private theorem scoped_a : fixedOps.kappa [a,c] a=a := by
  let u : State primaryBlock :=
    ⟨Sa.stack,a,Sa.legal,stack_base_cap Sa.legal,lt_infOp (.inr ae)⟩
  let s : State primaryBlock :=
    ⟨Sac.stack,a,Sac.legal,ac.le.trans (stack_base_cap Sac.legal),ac.trans (lt_infOp (.inr ce))⟩
  have P := tracking_pair_from_state s (by change [a,c]≠[]; simp)
  change trackingPair [a,c] a=localCountableFix s at P
  have Q := repaired_erase_above a s u c rfl rfl rfl ac
  have B := local_kappa_at_stack_base Sa.stack Sa.legal (by change [a]≠[]; simp) ae
  change (localCountableFix u).1=eval [a] at B
  change (trackingPair [a,c] a).1=a
  rw [P,Q,B]
  exact (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ ae) aI).symm.trans
    (first_sector_epsilon_grid_identity ae le_rfl)

private theorem scoped_c : fixedOps.kappa [a,c] c=c := by
  let s : State primaryBlock :=
    ⟨Sac.stack,c,Sac.legal,stack_base_cap Sac.legal,lt_infOp (.inr ce)⟩
  have P := tracking_pair_from_state s (by change [a,c]≠[]; simp)
  change trackingPair [a,c] c=localCountableFix s at P
  have B := local_kappa_at_stack_base Sac.stack Sac.legal (by change [a,c]≠[]; simp) ce
  change (localCountableFix s).1=eval [a,c] at B
  change (trackingPair [a,c] c).1=c
  rw [P,B,eval_ac]

private theorem paper_grid_ref (x : O) :
    ers [[a,c,ω],[x]] 1 2=[a] ∧
    ers [[a,c,ω],[x]] 1 3=[a,c] ∧ ers [[a,c,ω],[x]] 2 1=[a,c] := by
  let r : Grid := [[a,c,ω],[x]]
  have Z : (initialSegment r).1=0 :=
    congrArg Prod.fst (upsilonSeg_eq_zero_iff.2 (aI.trans_eq upsilon_one.symm))
  have T : tEnd a=a := tEnd_of_principal (principal_of_eps ae) (one_lt_of_eps ae).pos.ne'
  have U : tEnd c=c := tEnd_of_principal (principal_of_eps ce) (one_lt_of_eps ce).pos.ne'
  have R₁ : rs r 1 1=[a] := by rw [rs_core_first r Z]; change [tEnd a]=_; rw [T]
  have R₂ : rs r 1 2=[a,c] := by rw [rs_core_first r Z]; change [tEnd a,tEnd c]=_; rw [T,U]
  exact ⟨by simpa [ers,ref,r] using R₁,by simpa [ers,ref,r] using R₂,
    by simpa [ers,ref,r,rowAt] using R₂⟩

theorem BHO_paper_grid_evaluation {x : O} (X : x=a ∨ x=c) :
    value fixedOps [[a,c,ω],[x]]=c*ω+x := by
  let r : Grid := [[a,c,ω],[x]]
  have F := paper_grid_ref x
  have aa : tEnd a=a := tEnd_of_principal (principal_of_eps ae) (one_lt_of_eps ae).pos.ne'
  have cc : tEnd c=c := tEnd_of_principal (principal_of_eps ce) (one_lt_of_eps ce).pos.ne'
  have v1 : indexValue fixedOps r 1 1=a := first_sector_epsilon_grid_identity ae le_rfl
  have t1 : tailValue fixedOps r 1 1=a := by
    change fixedOps.kappa [] (tEnd a)=_; rw [aa]; exact v1
  have v2 : indexValue fixedOps r 1 2=c := by
    change fixedOps.nu (ers r 1 2) c=_; rw [F.1,BHO_repaired_nu_terminal]
  have t2 : tailValue fixedOps r 1 2=c := by
    change fixedOps.nu (ers r 1 2) (tEnd c)=_; rw [cc,F.1,BHO_repaired_nu_terminal]
  have v3 : indexValue fixedOps r 1 3=c*ω := by
    change fixedOps.nu (ers r 1 3) ω=_; rw [F.2.1,BHO_arithmetic_three_cell_value]
  have last : indexValue fixedOps r 2 1=x := by
    change fixedOps.kappa (ers r 2 1) x=_; rw [F.2.2]
    rcases X with rfl|rfl
    · exact scoped_a
    · exact scoped_c
  change valueAt fixedOps r 2 1=_
  rw [valueAt]
  change valueAt fixedOps r 1 3+indexValue fixedOps r 2 1=_
  rw [valueAt,valueAt,valueAt]
  simp only [valueAt,zero_add,v1,t1,v2,t2,v3,last,
    Ordinal.add_sub_cancel_of_le ac.le,Ordinal.add_sub_cancel_of_le (le_mul_left c omega0_pos)]

#print axioms BHO_arithmetic_three_cell_value
#print axioms BHO_paper_grid_evaluation
end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOPaperGrid
