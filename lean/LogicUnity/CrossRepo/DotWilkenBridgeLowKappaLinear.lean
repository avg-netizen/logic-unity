import LogicUnity.CrossRepo.DotWilkenBridgeFirstMultiplicationCone

namespace LogicUnity.CrossRepo.DotWilkenBridgeLowKappaLinear
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state local_kappa_at_stack_base)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)
open Wilken2021W215EpsilonBaseRay (scope_principal_base_factor)
open Wilken2021W99UniformFiniteKappaTail (scope_nat)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeFirstMultiplicationCone
open DotWilkenBridgeDepthCone (local_kappa_depth_below)
noncomputable section
set_option maxHeartbeats 800000

def primaryBlock : Block :=
  ⟨0,0,.inl rfl,by simpa [upsilon_zero] using (one_lt_omega0.trans omega0_lt_omega_one)⟩

theorem primary_floor : primaryBlock.floor=1 := by simp [primaryBlock,Block.floor,upsilon_zero]

def singletonScope (a : O) (A : IsEps a) (I : a < infOp 1) : Scope [a] where
  block := primaryBlock
  stack := .push .unit a
  legal := by
    have F := primary_floor
    exact ⟨trivial,A,by change primaryBlock.floor < a; rw [F]; exact one_lt_of_eps A,
      by change a < infOp primaryBlock.floor; rwa [F],
      by change a ≤ infOp primaryBlock.floor; rw [F]; exact I.le,
      by change a ≤ infOp primaryBlock.floor; rw [F]; exact I.le⟩
  refs := by simp [primaryBlock,Stack.fullRefs,Stack.refs,segPrefix]

theorem singleton_scope_mu {a : O} (A : IsEps a) (I : a < infOp 1) :
    (singletonScope a A I).stack.μ=muBase 1 a := by
  change muBase primaryBlock.floor a = _
  rw [primary_floor]

private theorem singleton_valid {a x : O} (A : IsEps a) (I : a < infOp 1)
    (C : x ≤ (singletonScope a A I).stack.cap) (X : x < infOp a) :
    ValidKappa [a] x := .inr ⟨singletonScope a A I,by simp,.inl ⟨C,X⟩⟩

private theorem singleton_below_base_two {a : O} (A : IsEps a)
    (B : a ≤ DotWilkenHeight.towerID 1) (S : State primaryBlock)
    (shape : S.stack=.push .unit a) (X : S.x < a) :
    (localCountableFix S).total < a := by
  let U : State primaryBlock := ⟨.unit,S.x,trivial,
    by change S.x ≤ infOp primaryBlock.floor; rw [primary_floor];
       exact (X.trans (eps_first_sector_bho_inf B)).le,
    by change S.x < infOp primaryBlock.floor; rw [primary_floor];
       exact X.trans (eps_first_sector_bho_inf B)⟩
  have E := repaired_erase_above S.x S U a rfl rfl shape X
  have F : U.stack.base < a := by change primaryBlock.floor < a; rw [primary_floor]; exact one_lt_of_eps A
  obtain ⟨κ,dp⟩ := local_kappa_depth_below primary_floor A B U X F
  rw [E]
  exact (principal_of_eps A) κ dp

private theorem same_scope_base {a : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) :
    trackingPair [a] a=(a,0) := by
  let S := singletonScope a A (eps_first_sector_bho_inf H)
  let s : State primaryBlock := ⟨S.stack,a,S.legal,stack_base_cap S.legal,lt_infOp (.inr A)⟩
  have E := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] a=localCountableFix s at E
  rw [E]
  apply Prod.ext
  · have K := local_kappa_at_stack_base S.stack S.legal (by change [a]≠[]; simp) A
    change (localCountableFix s).1=eval [a] at K
    exact K.trans ((DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
      (epsP₁₉ A) (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H))
  · rw [localCountableFix,localFix_unfold,repairedBody,body]
    have P : s.x=a := rfl
    have B : s.stack.base=a := rfl
    simp [selectPlan,P,B,epsP₁₉ A,(one_lt_of_eps A).pos.ne']

private theorem principal_multiple_linear {a e : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (E : IsAddPrincipal e) (e1 : 1 < e)
    (ea : e ≤ a) (C : a*e ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap) :
    fixedOps.kappa [a] (a*e)=a*e ∧
      ((trackingPair [a] (a*e)).2 < a ∨ e=a ∧ (trackingPair [a] (a*e)).2=a) := by
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have base : S.stack.base=a := rfl
  have G : a*e < infOp a := (epsMult₁₉ (opow_infOp (.inr A))).1
    (lt_infOp (.inr A)) (ea.trans_lt (lt_infOp (.inr A)))
  let s : State S.block := ⟨S.stack,a*e,S.legal,C,G⟩
  have px := eval_mul_principal (epsP₁₉ A) E
  have u : a < a*e := by simpa only [mul_one] using mul_lt_mul_of_pos_left e1 (one_lt_of_eps A).pos
  have xe : a*e < a^ω := by
    have n : a*a=a^((2:ℕ):O) := by rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,opow_add_one,opow_one]
    exact (mul_le_mul_right ea a).trans_lt (n ▸
      ((opow_lt_opow_iff_right (one_lt_of_eps A)).2 (natCast_lt_omega0 2)))
  obtain ⟨head,len⟩ := principal_mnf_head_in_first_cone A px u xe
  have k := scope_principal_base_factor S (by simp) px u C G head len
  have ev := first_sector_epsilon_grid_identity A H
  have Eq : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm.trans ev
  rw [Eq] at k
  refine ⟨k.trans ((congrArg (· * mnfTail (a*e)) head.symm).trans (mnf_split px)),?_⟩
  have esp : ¬IsEps (a*e) := by
    intro h
    have m : IsMultPrincipal (a*e) := by
      have Q := isPrincipal_mul_omega0_opow_opow (a*e)
      unfold IsEps at h
      rw [h,h] at Q
      exact ⟨Q,(one_lt_of_eps A).trans u⟩
    exact xe.not_ge (mult_ge_powOmega A m u)
  have cp := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] (a*e)=localCountableFix s at cp
  rw [cp,localCountableFix,fixed_log _ s px u esp]
  let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
    (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) u s.inside px esp
  rcases ea.lt_or_eq with lt|eq
  · left
    have l : log ω ((a*e)/a) < a := by
      rw [Ordinal.mul_div_cancel _ (one_lt_of_eps A).pos.ne']
      exact (log_le_self _ _).trans_lt lt
    exact singleton_below_base_two A H (s.cut _ Q.1) rfl l
  · right
    refine ⟨eq,?_⟩
    let v := s.cut _ Q.1
    have vv : v.x=a := by
      change log ω ((a*e)/a)=a
      rw [Ordinal.mul_div_cancel _ (one_lt_of_eps A).pos.ne',eq]
      exact (congrArg (log ω) A.symm).trans (log_opow one_lt_omega0 a)
    have U := tracking_pair_from_state v (by change [a]≠[]; simp)
    change trackingPair [a] v.x=localCountableFix v at U
    change (localCountableFix v).total=a
    rw [←U,vv,same_scope_base A H]
    simp [Pair.total]

private theorem same_scope_zero {a : O} (A : IsEps a) (ai : a < infOp 1) :
    trackingPair [a] 0=(0,0) := by
  let S := singletonScope a A ai
  let N : Nonempty (Scope [a]) := ⟨S⟩
  have ne : ([a] : List O)≠[] := by simp
  rw [trackingPair,if_neg ne,dif_pos N,Wilken2021W86CanonicalTrackingOperators.scope_unique ne
    (Classical.choice N) S]
  simpa using scope_nat S 0

private theorem split_nonprincipal {x : O} (N : x≠0) (P : ¬IsAddPrincipal x) :
    ∃ y z, IsAddPrincipal y ∧ 0 < z ∧ y < x ∧ z < x ∧ x=y+z ∧ x < y*ω := by
  let y := ω^log ω x
  let z := x-y
  have Q : IsAddPrincipal y := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have yl : y < x := (opow_log_le_self _ N).lt_of_ne (fun e => P (e ▸ Q))
  have zp : 0 < z := pos_iff_ne_zero.2 (fun e => yl.not_ge (Ordinal.sub_eq_zero_iff_le.1 e))
  have E : y+z=x := Ordinal.add_sub_cancel_of_le yl.le
  have U : x < y*ω := by
    change x < ω^log ω x*ω
    simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 x
  have Z : z < x := (E ▸ le_add_self : z ≤ x).lt_of_ne (fun e =>
    U.not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 (e ▸ E)))
  exact ⟨y,z,Q,zp,yl,Z,E.symm,U⟩

theorem singleton_kappa_linear_low_grid {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) :
    ∀ u < a, a*u ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap →
      (trackingPair [a] (a*u)).1=a*u ∧ (trackingPair [a] (a*u)).2 < a := by
  let S := singletonScope a A (eps_first_sector_bho_inf H)
  let ai := eps_first_sector_bho_inf H
  intro u
  induction u using Ordinal.lt_wf.induction with
  | h u IH =>
    intro U C
    by_cases z : u=0
    · subst u; rw [mul_zero,same_scope_zero A ai]
      exact ⟨rfl,(one_lt_of_eps A).pos⟩
    by_cases one : u=1
    · subst u; rw [mul_one,same_scope_base A H]
      exact ⟨rfl,(one_lt_of_eps A).pos⟩
    by_cases P : IsAddPrincipal u
    · have u1 := (Order.one_le_iff_ne_zero.2 z).lt_of_ne (Ne.symm one)
      obtain ⟨k,d|⟨eq,_⟩⟩ := principal_multiple_linear A H P u1 U.le C
      · exact ⟨k,d⟩
      · exact (U.ne eq).elim
    · obtain ⟨v,w,V,W,vu,wu,E,up⟩ := split_nonprincipal z P
      have a0 := (one_lt_of_eps A).pos
      have vv := IH v vu (vu.trans U) ((mul_le_mul_right vu.le a).trans C)
      have ww := IH w wu (wu.trans U) ((mul_le_mul_right wu.le a).trans C)
      have xe : a*u=a*v+a*w := E ▸ mul_add _ _ _
      have top : a*v+a*w < a*v*ω := by rw [←xe,mul_assoc]; exact mul_lt_mul_of_pos_left up a0
      have ui : a*u < infOp a := (epsMult₁₉ (opow_infOp (.inr A))).1
        (lt_infOp (.inr A)) (U.trans (lt_infOp (.inr A)))
      have D := public_same_principal_band_sum (eval_mul_principal (epsP₁₉ A) V)
        (mul_pos a0 W) top (xe ▸ singleton_valid A ai C ui)
      rw [←xe] at D
      rw [D]
      simp only [Pair.total,Prod.fst,Prod.snd,vv.1,ww.1]
      refine ⟨?_,ww.2⟩
      rw [add_assoc,principal_add_mul_absorb (principal_of_eps A) vv.2 W.ne',←xe]

theorem singleton_square_kappa_depth {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1)
    (C : a*a ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap) :
    trackingPair [a] (a*a)=(a*a,a) := by
  obtain ⟨k,d|⟨_,d⟩⟩ := principal_multiple_linear A H (epsP₁₉ A) (one_lt_of_eps A) le_rfl C
  · exfalso
    -- The equality branch of the underlying computation is selected
    -- by e=a; expose the exact quotient-log depth here.
    let S := singletonScope a A (eps_first_sector_bho_inf H)
    have G : a*a < infOp a := (epsMult₁₉ (opow_infOp (.inr A))).1
      (lt_infOp (.inr A)) (lt_infOp (.inr A))
    let s : State primaryBlock := ⟨S.stack,a*a,S.legal,C,G⟩
    have a0 := (one_lt_of_eps A).pos
    have pa := eval_mul_principal (epsP₁₉ A) (epsP₁₉ A)
    have r : a < a*a := by simpa using mul_lt_mul_of_pos_left (one_lt_of_eps A) a0
    have notE : ¬IsEps (a*a) := by
      intro e
      have m : IsMultPrincipal (a*a) := by
        have Q := isPrincipal_mul_omega0_opow_opow (a*a)
        unfold IsEps at e
        rw [e,e] at Q
        exact ⟨Q,(one_lt_of_eps A).trans r⟩
      have L := mult_ge_powOmega A m r
      have R : a*a < a^ω := by
        rw [←show a^((2:ℕ):O)=a*a by
          rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,opow_add_one,opow_one]]
        exact (opow_lt_opow_iff_right (one_lt_of_eps A)).2 (natCast_lt_omega0 2)
      exact R.not_ge L
    have E := tracking_pair_from_state s (by change [a]≠[]; simp)
    change trackingPair [a] (a*a)=localCountableFix s at E
    rw [E,localCountableFix,fixed_log _ s pa r notE] at d
    let K := Wilken2021W44CanonicalCallGuards.current_quotient_guard
      (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) r s.inside pa notE
    let v := s.cut _ K.1
    have va : v.x=a := by
      change log ω ((a*a)/a)=a
      rw [Ordinal.mul_div_cancel _ a0.ne']
      exact (congrArg (log ω) A.symm).trans (log_opow one_lt_omega0 a)
    have V := tracking_pair_from_state v (by change [a]≠[]; simp)
    change trackingPair [a] v.x=localCountableFix v at V
    change (localCountableFix v).total < a at d
    rw [←V,va,same_scope_base A H] at d
    simp [Pair.total] at d
  · exact Prod.ext k d

#print axioms singleton_square_kappa_depth
#print axioms singleton_kappa_linear_low_grid
#print axioms principal_multiple_linear
end
end LogicUnity.CrossRepo.DotWilkenBridgeLowKappaLinear
