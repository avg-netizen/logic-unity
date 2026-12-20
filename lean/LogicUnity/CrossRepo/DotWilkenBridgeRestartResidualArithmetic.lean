import LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualArithmetic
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
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base_plus_one)
open DotWilkenBridgeDepthCone (local_kappa_depth_below)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)

private theorem base_grid_principal {a : O} (E : IsEps a) :
    IsAddPrincipal (a*(a*ω)) := by
  have P0 : (ω:O)^(a+(a+1))=a*(a*ω) := by rw [opow_add,opow_add_one,E]
  rw [←P0]
  exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩

theorem base_grid_pair {a : O} (E : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω)) :
    localCountableFix s=(a*(a*ω),a+1) := by
  let cap := a*(a*ω)
  have base : s.stack.base=a := by rw [S]; rfl
  have ap := (one_lt_of_eps E).pos
  have P : IsAddPrincipal s.x := X.symm ▸ base_grid_principal E
  have upper : a < cap := by
    have Q : a < a*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
    exact Q.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  have B : cap < nextEps a := by
    have cp := nextEps_isEps a
    have al := lt_nextEps a
    have w : (ω:O) < nextEps a := (omega0_le_of_opow_self E).trans_lt al
    exact (epsMult₁₉ cp).1 al ((epsMult₁₉ cp).1 al w)
  have N : ¬IsEps s.x := fun e=>B.not_ge (nextEps_le_of_lt_eps upper (by simpa only [IsEps,X,cap] using e))
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal)
    (by rw [base,X]; exact upper) s.inside P N
  let t := cutCall s _ J.1 J.2
  have T : t.dst.x=a+1 := by
    change log ω (s.x/s.stack.base)=a+1
    rw [X,base,Ordinal.mul_div_cancel _ ap.ne',←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,E],
      log_opow one_lt_omega0]
  have g := repaired_singleton_base_plus_one E H t.dst S T
  have k := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
    rfl rfl S E H P (X.symm ▸ upper) (X.symm ▸ B)
  have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2)
    s P (by rw [base,X]; exact upper) N)
  change (localCountableFix s).2=(localCountableFix t.dst).total at D
  rw [g] at D
  exact Prod.ext (k.trans X) (by simpa only [Pair.total,add_zero] using D)

theorem small_tail_erased {a e : O} (E : IsEps e) (H : e ≤ DotWilkenHeight.towerID 1)
    (ea : e ≤ a) (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x<e) :
    (localCountableFix s).total < e := by
  have floor := DotWilkenBridgeLowKappaLinear.primary_floor
  have I := X.trans (eps_first_sector_bho_inf H)
  let u : State primaryBlock := ⟨.unit,s.x,trivial,
        by change s.x ≤ infOp primaryBlock.floor; rw [floor]; exact I.le,
        by change s.x < infOp primaryBlock.floor; rw [floor]; exact I⟩
  have F := repaired_erase_above s.x s u a rfl rfl S (X.trans_le ea)
  have b : u.stack.base < e := by change primaryBlock.floor < e; rw [floor]; exact one_lt_of_eps E
  obtain ⟨k,dp⟩ := local_kappa_depth_below floor E H u X b
  rw [F]
  exact (principal_of_eps E) k dp


theorem grid_plus_small_tail_total {a e z : O} (E : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (F : IsEps e) (ea : e ≤ a) (Z : z < e)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω)+z) :
    (localCountableFix s).total < a*(a*ω+1)+e := by
  let cap := a*(a*ω)
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0<cap := mul_pos ap (mul_pos ap omega0_pos)
  have ca : a≤cap := by
    change a≤a*(a*ω)
    have j : (1:O)≤a*ω := (one_lt_of_eps E).le.trans
      (by simpa only [mul_one] using (mul_le_mul_right (one_lt_omega0.le) a))
    simpa only [mul_one] using (mul_le_mul_right j a)
  have ze : z<cap := Z.trans_le (ea.trans ca)
  change s.x=cap+z at X
  have hL : 1+(0:O)<e := by simpa only [add_zero] using one_lt_of_eps F
  by_cases j : z=0
  · have V := base_grid_pair E H s S (by simpa only [j,add_zero,cap] using X)
    rw [V,Pair.total,mul_add_one]
    change (a*(a*ω))+(a+1) < _
    rw [←add_assoc]
    exact (add_lt_add_iff_left _).2 (one_lt_of_eps F)
  have J : cap<s.x := by
    rw [X]
    have h := (add_lt_add_iff_left cap).2 (pos_iff_ne_zero.2 j)
    simpa only [add_zero] using h
  have nz : s.x≠0 := (cp.trans J).ne'
  have notP : ¬ IsAddPrincipal s.x := fun p=>(p.1 J (ze.trans J)).ne X.symm
  have L : log ω s.x=a+(a+1) := by
    refine (log_eq_iff one_lt_omega0 nz _).2 ⟨Cap.le.trans (X.symm ▸ le_self_add),?_⟩
    rw [X,opow_add_one,Cap]
    have U : cap+z<cap*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ze
    exact U.trans ((Ordinal.isNormal_mul_right cp).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  let C := chosenCut s nz notP
  have U := intrinsic_additive_cut s nz notP
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at U
  rw [L,Cap] at U
  have D : C.d=z := U.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have P := base_grid_pair E H (s.cut C.g C.gle) S U.1
  have T := small_tail_erased F (ea.trans H) ea (s.cut C.d C.dle) S (D.symm ▸ Z)
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)<_
  rw [P,Pair.total,Pair.total,mul_add_one]
  have V := (add_lt_add_iff_left (a*(a*ω)+a)).2 ((principal_of_eps F) (one_lt_of_eps F) T)
  simpa only [Pair.total,Prod.fst,Prod.snd,←add_assoc] using V


open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeGlobalWall

theorem residual_wall_bounded_by_arithmetic_tail {a e z : O}
    (E : IsEps a) (B : a < point) (F : IsEps e) (ea : e ≤ a) (Z : z<e)
    (M : muBase 1 a=a^ω) (L : lambdaOp stdΩ (baseΩ a) a=a*(a*ω)+z) :
    (trackingPair [] a).total < a^ω+(a*(a*ω+1)+e) := by
  let d := a^ω
  have a1 := one_lt_of_eps E
  have H := (B.trans point_lt_BHO).le
  have I := eps_first_sector_bho_inf H
  have aD : a < d := by
    simpa only [d,opow_one] using ((isNormal_opow a1).strictMono one_lt_omega0)
  have dEq : (ω:O)^(a*ω)=d := by rw [opow_mul,E]
  have dP : IsAddPrincipal d := dEq ▸ ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have dh : d<nextEps a := by
    have ad := lt_nextEps a
    have ep := nextEps_isEps a
    rw [←dEq]
    exact ((isNormal_opow one_lt_omega0).strictMono
      ((epsMult₁₉ ep).1 ad ((omega0_le_of_opow_self E).trans_lt ad))).trans_eq ep
  have μ1 : 1<muBase 1 a := M.symm ▸ (a1.trans aD)
  let T := singletonScope a E I
  let c := lambdaOp stdΩ (baseΩ a) a
  have C : T.stack.cap=c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=c
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  let s : State primaryBlock := ⟨T.stack,c,T.legal,C.ge,by
    change c < infOp a
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E a1 I⟩
  have P := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] c=localCountableFix s at P
  have U := grid_plus_small_tail_total E H F ea Z s rfl L
  have N := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a) μ1 le_rfl
    (M.trans_le dh.le) T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have abs : a+d=d := dP.1.add_eq_right aD
  have abs' : a*d=d := by
    change a*a^ω=a^ω
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  rw [global_epsilon_wall_formula E I μ1,first_sector_epsilon_grid_identity E H,N,
    show lambdaOp stdΩ (baseΩ a) a=c from rfl,P,M,←add_assoc,abs',abs]
  exact (add_lt_add_iff_left d).2 U

#print axioms base_grid_pair
#print axioms small_tail_erased
#print axioms grid_plus_small_tail_total
#print axioms residual_wall_bounded_by_arithmetic_tail
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualArithmetic
