import LogicUnity.CrossRepo.DotWilkenBridgeNextEpsilonCone
import LogicUnity.CrossRepo.DotWilkenBridgeArithmetic
namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOTerminalWall
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W26PrincipalComponents (eval nuPrincipal nu_fiber)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W162PrincipalKappaPruning (activeCut evalCut repaired_principal_cut)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W22Witness (theta0_argD)
open DotWilkenHeight (towerID)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeNextEpsilonCone
noncomputable section
set_option maxHeartbeats 900000

abbrev a : O := towerID 1
abbrev c : O := nextEps a
private theorem ae : IsEps a := by
  rw [show a=towerID 1 by rfl,DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1
private theorem ce : IsEps c := nextEps_isEps a
private theorem ac : a < c := lt_nextEps a
private theorem aI : a < infOp 1 := eps_first_sector_bho_inf le_rfl
private theorem amu : muBase 1 a=c := HeightRichWilkenMuTowerExact.muBase_one_towerID_one

private theorem c_is_relative_first_theta : c=thetaLim (baseΩ a) 0 (baseΩ a 1) := by
  have E := Wilken2021W28FirstEpsilonBand.theta_first_epsilon (baseLadder (.inr ae))
  have c0 : c∈{e : O | (baseΩ a) 0 < e ∧ IsEps e} :=
    ⟨by simpa only [baseΩ_zero] using ac,ce⟩
  exact (nextEps_le_of_lt_eps (by simpa [baseΩ_zero] using E.1.1) E.1.2).antisymm (E.2 c0)

private theorem c_inside_a : c < infOp a :=
  amu ▸ (evalMuBounds (.inl rfl : IsE1 (1:O)) ae (one_lt_of_eps ae) aI).2

private theorem rho_at_next_eps : rhoOp (baseΩ a) c=c := by
  have l : logend c=c := by
    have E := opow_logend_of_principal (principal_of_eps ce) (one_lt_of_eps ce).pos.ne'
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans ce.symm)
  have w : (ω:O) ≤ c := omega0_le_of_opow_self ce
  have dvd : (ω:O)∣c := principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero
    (principal_of_eps ce) (one_lt_of_eps ce).pos.ne' w
  rw [rhoOp_of_mod_zero (by rw [l]; exact Ordinal.mod_eq_zero_of_dvd dvd),baseΩ_zero,l]
  exact mul_absorb (epsMult₁₉ ce) (one_lt_of_eps ae).pos ac

theorem BHO_wilken_lambda : lambdaOp stdΩ (baseΩ a) a=c := by
  have e := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ ae) (one_lt_of_eps ae).le aI
  rw [baseΩ_one] at e
  have dz : argD stdΩ a≠0 := by
    rw [show a=towerID 1 by rfl,DotWilkenHeight.towerID_eq_thetaSup]
    exact HeightTowerLocChains.argD_thetaSup_ne_zero 1
  have z : zetaDeg stdΩ a=0 := by
    apply zetaDeg_eq_zero_iff.2
    right; left
    rw [show a=towerID 1 by rfl,DotWilkenHeight.towerID_eq_thetaSup]
    exact HeightTowerLocChains.argE_thetaSup 1
  have E := (lemma_3_14a stdLadder (baseLadder (.inr ae)) (baseΩ_zero a) e dz).2
  have am : muOp stdΩ (baseΩ a) a=c := by simpa only [muBase,baseΩ_one] using amu
  rwa [am,rho_at_next_eps,z,add_zero] at E

private theorem c_inner_mu : muBase a c=ω := by
  rw [c_is_relative_first_theta]
  exact Wilken2021W28FirstEpsilonBand.first_theta_mu a (.inr ae)

private theorem c_inner_lambda : lambdaOp (baseΩ a) (baseΩ c) c=c := by
  let L := baseLadder (.inr ae)
  let T := baseLadder (.inr ce)
  have e := evalTheta (.inr ae) (epsP₁₉ ce) ac.le c_inside_a
  have delta : argD (baseΩ a) c≠0 := by
    rw [c_is_relative_first_theta]
    have E := theta0_argD L (s:=0) (by simpa using Omega_lt_thetaLimSup L 0)
      (dvd_refl _) (L.pos 1)
    rw [add_zero] at E
    rw [E]
    exact (L.pos 1).ne'
  have zeta : zetaDeg (baseΩ a) c=0 := by
    apply zetaDeg_eq_zero_iff.2
    right; left
    rw [c_is_relative_first_theta]
    unfold argE
    rw [arg0_thetaLim L (Omega_lt_thetaLimSup L 0),Ordinal.mod_self]
  have logw : logend (ω:O)=1 := by
    have E := opow_logend_of_principal isPrincipal_add_omega0 omega0_ne_zero
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans (opow_one ω).symm)
  have ch : chi (baseΩ c) (limPart (logend ω))=0 := by
    rw [logw]
    have p : limPart (1:O)=0 := by
      unfold limPart
      have Z := Ordinal.div_eq_zero_of_lt one_lt_omega0
      rw [Z,mul_zero]
    rw [p]
    exact chi_of_lt (T.pos 0)
  have E := (lemma_3_14a L T (baseΩ_zero c) e delta).2
  rw [show muOp (baseΩ a) (baseΩ c) c=ω from c_inner_mu,rhoOp_of_chi_zero ch,logw,
    baseΩ_zero,mul_one,zeta,add_zero] at E
  exact E

theorem BHO_repaired_nu_terminal : fixedOps.nu [a] c=c := by
  let S := singletonScope a ae aI
  have R := repaired_principal_nu_next_epsilon ae le_rfl (epsP₁₉ ce) (one_lt_of_eps ce)
    amu.symm.le le_rfl S (singleton_scope_mu ae aI)
  rw [mul_absorb (epsMult₁₉ ce) (one_lt_of_eps ae).pos ac] at R
  exact R

private theorem eval_ac : eval [a,c]=c := by
  have R := repaired_principal_eval_next_epsilon ae le_rfl (epsP₁₉ ce)
    (one_lt_of_eps ce) amu.symm.le le_rfl
  exact R.trans (mul_absorb (epsMult₁₉ ce) (one_lt_of_eps ae).pos ac)

open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W162PrincipalKappaPruning (activeCut evalCut repaired_principal_cut)

private theorem two_refsTS : IsExtTS [a,c] := by
  have R : IsLamRS 0 [a] := by
    refine ⟨.inl rfl,0,[a],rfl,.inr ⟨a,?_⟩⟩
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps ae) ae aI)
  have M : c ≤ segmentMu a := by rw [segmentMu_one_of (one_lt_of_eps ae) aI,amu]
  exact ⟨0,.inl rfl,c,epsP₁₉ ce,.inr ⟨[],a,rfl,R,(one_lt_of_eps ae).trans ac,M⟩⟩

private theorem cI : c < infOp 1 :=
  c_inside_a.trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr ae) (one_lt_of_eps ae).le aI)

private theorem eval_ac_omega : eval [a,c,ω]=c*ω := by
  have T := repaired_thm336.2.1 _ two_refsTS
  change tsExt (eval [a,c])=[a,c] at T
  rw [eval_ac] at T
  have Z := upsilonSeg_eq_zero_iff.2 (cI.trans_eq upsilon_one.symm)
  have ts : tsBase 1 c=[a,c] := by simpa [tsExt,Z,upsilon_zero,tsBase] using T
  have R := case2_join_base (.inl rfl : IsE1 (1:O)) (epsP₁₉ ce)
    (one_lt_of_eps ce) cI (c:=[a]) ts ce ac (one_lt_of_eps ce) cI [ω]
    (by simp) (show InMNF [ω] from ⟨by simp,by
      intro x X; simp at X; subst x
      exact ⟨multPrincipal_edges.2,⟨isPrincipal_add_omega0,omega0_ne_zero⟩⟩⟩)
    (by intro x X; simp at X; subst x; exact omega0_le_of_opow_self ce)
    (by simp [show muBase 1 c=ω from DotWilkenBridgeArithmetic.muBase_one_nextEps aI])
  rw [ts] at R
  have C : c*ω < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 cI
    ((omega0_le_of_opow_self ce).trans_lt cI)
  have CC := upsilonSeg_eq_zero_iff.2 (C.trans_eq upsilon_one.symm)
  have e : tsExt (c*ω)=[a,c,ω] := by
    simpa [tsExt,CC,upsilon_zero,tsBase,ts] using R
  exact e ▸ (repaired_thm336.2.2.1 (c*ω)
    (eval_mul_principal (epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩))

theorem BHO_terminal_kappa_depth :
    trackingPair [a] c=(c,c*ω+c) := by
  let S := singletonScope a ae aI
  have cap : c ≤ S.stack.cap := by
    change c ≤ lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a
    rw [primary_floor,baseΩ_one,BHO_wilken_lambda]
  let s : State primaryBlock := ⟨S.stack,c,S.legal,cap,c_inside_a⟩
  have up : s.stack.base<s.x := ac
  let v := (epsilonCall s ce up).dst
  have shape := epsilonCall_shape s ce up
  have vx : v.x=c := by
    change (epsilonCall s ce up).dst.x=c
    rw [shape.2]
    exact c_inner_lambda
  have vb : v.stack.base=c := by
    change (epsilonCall s ce up).dst.stack.base=c
    rw [shape.1]; rfl
  have ve : v.stack.fullRefs=[a,c] := by
    change (epsilonCall s ce up).dst.stack.fullRefs=[a,c]
    rw [shape.1]; rfl
  have M : s.enter.μ=ω := c_inner_mu
  have ref : s.enter.fullRefs=[a,c] := rfl
  have pair := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] c=localCountableFix s at pair
  have xp : IsAddPrincipal s.x := epsP₁₉ ce
  have sk : (localCountableFix s).1=c := by
    have cut : activeCut s.stack s.x=[a] := by
      unfold activeCut
      have flo : primaryBlock.floor < s.x := by rw [primary_floor]; exact one_lt_of_eps ce
      rw [if_pos flo]
      change [a].filter (fun b => decide (b<c))=[a]
      simp [ac]
    rw [repaired_principal_cut s xp,cut,evalCut]
    have mn : mnfFactors c=[c] := mnf_single (epsMult₁₉ ce) (epsP₁₉ ce)
    change (if [a] ≠ [] ∧ mnfHead c=evalLast [a] ∧ 1<(mnfFactors c).length then
      eval [a]*mnfTail c else eval [a,c])=c
    rw [mn]
    simpa using eval_ac
  have total : (localCountableFix v).total=c := by
    let u : State primaryBlock :=
      ⟨v.stack,v.stack.base,v.legal,stack_base_cap v.legal,lt_infOp (v.stack.baseE v.legal)⟩
    have hb : v.x=v.stack.base := vx.trans vb.symm
    have eq : v=u := by
      obtain ⟨stack,x,leg,cap,inside⟩ := v
      change x=stack.base at hb
      subst x
      rfl
    have V := local_kappa_at_stack_base v.stack v.legal (by rw [ve]; simp) (vb.symm ▸ ce)
    change (localCountableFix u).1=eval v.stack.fullRefs at V
    rw [←eq,ve,eval_ac] at V
    have z : (localCountableFix v).2=0 := by
      rw [localCountableFix,localFix_unfold,repairedBody,body]
      simp [selectPlan,vx,vb,epsP₁₉ ce,(one_lt_of_eps ce).pos.ne']
    simp [Pair.total,V,z]
  rw [pair]
  refine Prod.ext sk ?_
  rw [localCountableFix,fixed_epsilon _ s ce up]
  change nuPrincipal s.enter.fullRefs s.enter.μ+(localCountableFix v).total=c*ω+c
  rw [M,ref,total]
  exact congrArg (·+c) eval_ac_omega

/-- Exact arithmetic value of the Wilken BHO wall expression. This is
not yet an assertion about Carlson's native wall at BHO. -/
theorem BHO_repaired_wall_expression :
    a+(fixedOps.nu [a] (muBase 1 a)+(trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total)=
      c*ω+c := by
  rw [amu,BHO_wilken_lambda,BHO_repaired_nu_terminal,BHO_terminal_kappa_depth,Pair.total]
  change a+(c+(c+(c*ω+c)))=_
  have c0 := (one_lt_of_eps ce).pos
  have cω : c<c*ω := by simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 c0
  have cp : IsAddPrincipal (c*ω) := eval_mul_principal (epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
  rw [←add_assoc c (c*ω),cp.1.add_eq_right cω,
    ←add_assoc c (c*ω),cp.1.add_eq_right cω,
    ←add_assoc a (c*ω),cp.1.add_eq_right (ac.trans cω)]

#print axioms BHO_terminal_kappa_depth
#print axioms BHO_repaired_wall_expression
#print axioms BHO_wilken_lambda
#print axioms BHO_repaired_nu_terminal
end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOTerminalWall
