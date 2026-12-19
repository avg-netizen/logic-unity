import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeNextEpsilonCone

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
open Ordinal OriginalProblems.Patterns Wilken2021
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
noncomputable section
set_option maxHeartbeats 1450000

private theorem once_eval : eval [1]=(1:O) := by
  have T : tsExt (1:O)=[1] := by
    have zs : upsilonSeg (1:O)=(0,0) := upsilonSeg_eq_zero_iff.2
      ((lt_infOp (.inl rfl : IsE1 (1:O))).trans_eq upsilon_one.symm)
    unfold tsExt
    rw [zs]
    simp [upsilon_zero,tsBase,tsAt]
  exact T ▸ (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ ⟨isPrincipal_add_one,one_ne_zero⟩

theorem repaired_singleton_one {a : O} (A : IsEps a) (s : State primaryBlock)
    (S : s.stack=.push .unit a) (X : s.x=1) :
    localCountableFix s=(1,0) := by
  have P : IsAddPrincipal s.x := X.symm ▸ ⟨isPrincipal_add_one,one_ne_zero⟩
  have M : s.x=1 ∨ s.x=s.stack.base := .inl X
  have R : s.stack.fullRefs=[a] := by rw [S]; simp [Stack.fullRefs,Stack.refs,primaryBlock,segPrefix,upsilon_zero]
  have seg : upsilonSeg (1:O)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 ((lt_infOp (.inl rfl : IsE1 (1:O))).trans_eq upsilon_one.symm)
  have G : kappaCut 0 0 [a] 1=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,seg,(one_lt_of_eps A).not_gt]
  rw [localCountableFix,localFix_unfold,repairedBody,body]
  simp only [selectPlan,P.2,P,dif_pos M,first,R,List.cons_ne_nil,false_and,if_false]
  change (principalκ s,0)=(1,0)
  rw [principalκ,S,X]
  change (localKappaPrincipal 0 0 [a] 1,0)=(1,0)
  unfold localKappaPrincipal
  rw [G]
  simp [once_eval]

theorem repaired_singleton_base {a : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a) :
    localCountableFix s=(a,0) := by
  have base : s.stack.base=a := by rw [S]; rfl
  let u : State primaryBlock := ⟨s.stack,s.stack.base,s.legal,stack_base_cap s.legal,lt_infOp (s.stack.baseE s.legal)⟩
  have eq : s=u := by
    have C : s.x=s.stack.base := X.trans base.symm
    obtain ⟨stack,x,legal,cap,inside⟩ := s
    change x=stack.base at C
    subst x
    rfl
  have refs : s.stack.fullRefs=[a] := by rw [S]; simp [Stack.fullRefs,Stack.refs,primaryBlock,segPrefix,upsilon_zero]
  have J := local_kappa_at_stack_base s.stack s.legal (by rw [refs]; simp) (base.symm ▸ A)
  change (localCountableFix u).1=eval s.stack.fullRefs at J
  rw [←eq,refs] at J
  have K := J.trans ((DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
    (epsP₁₉ A) (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H))
  have Z : (localCountableFix s).2=0 := by
    rw [localCountableFix,localFix_unfold,repairedBody,body]
    simp [selectPlan,X,(one_lt_of_eps A).pos.ne',epsP₁₉ A,base]
  exact Prod.ext K Z

theorem repaired_singleton_base_plus_one {a : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a+1) :
    localCountableFix s=(a+1,0) := by
  have a1 := one_lt_of_eps A
  have nz : s.x≠0 := (X.trans_gt (zero_le.trans_lt (lt_add_one a))).ne'
  have N : ¬ IsAddPrincipal s.x := by
    intro h
    have P : a < s.x := (lt_add_one a).trans_eq X.symm
    exact (h.1 P (a1.trans P)).ne X.symm
  have L : log ω s.x=a := by
    apply (log_eq_iff one_lt_omega0 nz a).2
    rw [A,X,opow_add_one,A]
    refine ⟨le_self_add,?_⟩
    have T : a+1 < a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 a1
    exact T.trans ((Ordinal.isNormal_mul_right a1.pos).strictMono (natCast_lt_omega0 2))
  let C := chosenCut s nz N
  have G := intrinsic_additive_cut s nz N
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
  rw [L,A] at G
  have D : C.d=1 := G.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have F := repaired_singleton_base A H (s.cut C.g C.gle) S G.1
  have J := repaired_singleton_one A (s.cut C.d C.dle) S D
  rw [localCountableFix,fixed_sum _ s nz N]
  change ((localCountableFix (s.cut C.g C.gle)).total+(localCountableFix (s.cut C.d C.dle)).1,
    (localCountableFix (s.cut C.d C.dle)).2)=_
  rw [F,J]
  simp [Pair.total]

theorem ternary_lambda_actual_pair :
    (trackingPair [τ] (lambdaOp stdΩ (baseΩ τ) τ))=(τ*(τ*ω),τ+1) := by
  let a := τ
  let cap := a*(a*ω)
  have E : IsEps a := omega0_opow_phiOmega00
  have H := DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  let T := singletonScope a E ai
  have inside : cap < infOp a := by
    rw [←show lambdaOp stdΩ (baseΩ a) a=cap from ternary_limit_lambda_exact]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have L : T.stack.cap=cap := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=cap
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one,ternary_limit_lambda_exact]
  let s : State primaryBlock := ⟨T.stack,cap,T.legal,L.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] cap=localCountableFix s at F
  rw [ternary_limit_lambda_exact]
  change trackingPair [a] cap=(cap,a+1)
  rw [F]
  have ap := (one_lt_of_eps E).pos
  have P0 : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have P : IsAddPrincipal s.x := by
    change IsAddPrincipal cap
    rw [←P0]
    exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a < cap := by
    have Q : a < a*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
    exact Q.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  have B : cap < nextEps a := by
    have cp := nextEps_isEps a
    have al := lt_nextEps a
    have w : (ω:O) < nextEps a := (omega0_le_of_opow_self E).trans_lt al
    exact (epsMult₁₉ cp).1 al ((epsMult₁₉ cp).1 al w)
  have N : ¬IsEps s.x := fun e=>B.not_ge (nextEps_le_of_lt_eps upper e)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside P N
  let t := cutCall s _ J.1 J.2
  have X : t.dst.x=a+1 := by
    change log ω (cap/a)=a+1
    rw [Ordinal.mul_div_cancel _ ap.ne',←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,E],
      log_opow one_lt_omega0]
  have g := repaired_singleton_base_plus_one E H t.dst rfl X
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl rfl E H P upper B
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2) s P upper N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [g] at D
  exact Prod.ext k (by simpa only [Pair.total,add_zero] using D)

theorem exact_native_repaired_ternary_wall {R : Rows} (hR : presents (·≤2) false R) :
    lhVal τ=(trackingPair [] τ).total := by
  have E := omega0_opow_phiOmega00
  have H := DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have I := eps_first_sector_bho_inf H
  have M : (1:O)<muBase 1 τ := by
    rw [ternary_limit_wilken_mu]
    exact (one_lt_of_eps E).trans_le ((Ordinal.opow_one τ).symm.trans_le
      ((isNormal_opow (one_lt_of_eps E)).monotone one_lt_omega0.le))
  rw [exact_native_ternary_wall hR,DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I M,
    first_sector_epsilon_grid_identity E H,ternary_limit_wilken_mu,
    ←full_native_repaired_nu_ternary_limit hR le_rfl,ternary_terminal_native_nu hR,
    ternary_lambda_actual_pair]
  change top = τ+(τ^ω+Pair.total (τ*(τ*ω),τ+1))
  have Q : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,E]
  have L : τ<τ^ω := (show τ=τ^((1:O)) from (opow_one τ).symm).trans_lt
    ((isNormal_opow (one_lt_of_eps E)).strictMono one_lt_omega0)
  have P : τ+τ^ω=τ^ω := Q ▸ (isPrincipal_add_omega0_opow (τ*ω)).add_eq_right (L.trans_eq Q.symm)
  rw [←add_assoc,P]
  simp only [top,Pair.total,mul_add_one,add_assoc]

#print axioms ternary_lambda_actual_pair
#print axioms exact_native_repaired_ternary_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall

