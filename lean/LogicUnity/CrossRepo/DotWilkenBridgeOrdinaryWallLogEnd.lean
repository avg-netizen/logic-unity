import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryLogEnd
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualArithmetic
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
import LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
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


open DotWilkenBridgeRestartResidualArithmetic
open DotWilkenBridgeOrdinaryLogEnd
open DotWilkenBridgeNativeSecondTower (G G_eps)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open Wilken2021W197PublicScopeProjection (virtual_state_is_global)

private theorem erased_tail_evaluates_globally {a : O} (E : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x<a) :
    localCountableFix s=trackingPair [] s.x := by
  have floor := DotWilkenBridgeLowKappaLinear.primary_floor
  have I := X.trans (eps_first_sector_bho_inf H)
  let u : State primaryBlock := ⟨.unit,s.x,trivial,
        by change s.x ≤ infOp primaryBlock.floor; rw [floor]; exact I.le,
        by change s.x < infOp primaryBlock.floor; rw [floor]; exact I⟩
  have F := repaired_erase_above s.x s u a rfl rfl S X
  have ct : s.x < (ω₁:O) := I.trans
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [F,trackingPair,if_pos rfl,dif_pos ct]
  exact virtual_state_is_global u rfl ct

private theorem empty_tracking_zero_total : (trackingPair [] 0).total=0 := by
  have C : (0:O)<(ω₁:O) := zero_le.trans_lt
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [trackingPair,if_pos rfl,dif_pos C,globalFix.eq_def,dif_pos rfl]
  simp [Pair.total]

theorem grid_plus_tail_actual_total {a z : O} (E : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (Z : z<a)
    (s : State primaryBlock) (S : s.stack=.push .unit a) (X : s.x=a*(a*ω)+z) :
    (localCountableFix s).total=a*(a*ω+1)+(1+(trackingPair [] z).total) := by
  let cap := a*(a*ω)
  have ap := (one_lt_of_eps E).pos
  have Cap : (ω:O)^(a+(a+1))=cap := by rw [opow_add,opow_add_one,E]
  have cp : 0<cap := mul_pos ap (mul_pos ap omega0_pos)
  have ca : a≤cap := by
    change a≤a*(a*ω)
    have j : (1:O)≤a*ω := (one_lt_of_eps E).le.trans
      (by simpa only [mul_one] using (mul_le_mul_right (one_lt_omega0.le) a))
    simpa only [mul_one] using (mul_le_mul_right j a)
  have ze : z<cap := Z.trans_le ca
  change s.x=cap+z at X
  by_cases j : z=0
  · have V := base_grid_pair E H s S (by simpa only [j,add_zero,cap] using X)
    rw [V,j,empty_tracking_zero_total,mul_add_one,add_zero]
    change a*(a*ω)+(a+1)=_
    rw [add_assoc]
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
  have T := erased_tail_evaluates_globally E H (s.cut C.d C.dle) S (D.symm ▸ Z)
  change localCountableFix (s.cut C.d C.dle)=trackingPair [] C.d at T
  have T' : localCountableFix (s.cut C.d C.dle)=trackingPair [] z :=
    T.trans (congrArg (trackingPair []) D)
  rw [localCountableFix,fixed_sum _ s nz notP]
  change Pair.total ((localCountableFix (s.cut C.g C.gle)).total+
    (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2)=_
  rw [P,T',Pair.total,Pair.total,mul_add_one]
  simp only [Pair.total,Prod.fst,Prod.snd,←add_assoc]

open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeGlobalWall

theorem actual_wall_with_given_tail {a z : O}
    (E : IsEps a) (B : a < point) (Z : z<a)
    (M : muBase 1 a=a^ω) (L : lambdaOp stdΩ (baseΩ a) a=a*(a*ω)+z) :
    (trackingPair [] a).total = a^ω+a*(a*ω+1)+(1+(trackingPair [] z).total) := by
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
  have U := grid_plus_tail_actual_total E H Z s rfl L
  have N := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a) μ1 le_rfl
    (M.trans_le dh.le) T (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have abs : a+d=d := dP.1.add_eq_right aD
  have abs' : a*d=d := by
    change a*a^ω=a^ω
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  rw [global_epsilon_wall_formula E I μ1,first_sector_epsilon_grid_identity E H,N,
    show lambdaOp stdΩ (baseΩ a) a=c from rfl,P,M,←add_assoc,abs',abs]
  rw [U,add_assoc]


theorem ordinary_G_wall_exact_logend {i : O} (I : G i<point) :
    (trackingPair [] (G i)).total=(G i)^ω+(G i)*(G i*ω+1)+
      (1+(trackingPair [] (logend i)).total) := by
  have I' := i_lt_G_before_fixed I
  have Z : logend i < G i := (logend_le_self i).trans_lt I'
  exact actual_wall_with_given_tail (G_eps i) I Z (ordinary_G_branch_cycle_limit_wilken I)
    (ordinary_G_lambda_exact_logend I)

#print axioms ordinary_G_wall_exact_logend
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
