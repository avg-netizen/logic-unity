import LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
import LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho

namespace LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
open Ordinal OriginalProblems.Patterns
open Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W26PrincipalComponents (nuPrincipal)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState blockOf)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W37FullLocalNu (fullNu_principal)
open RnKappaRecursion RnCarlsonRecurrence NativeMuFirstLevel RelativeBelowEpsilonCaps
open DotWilkenBridgeRepairedLowRho (fixed_singleton_fullNu)
open DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeBHOTerminalWall (a c BHO_repaired_wall_expression)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A)
open HeightStopsTernaryVeblen
noncomputable section
set_option maxHeartbeats 850000

/-- The actual global depth recursion for a first-sector epsilon,
not an arbitrary sum of separately computed local depths. -/
theorem global_epsilon_wall_formula {x : O} (E : IsEps x) (I : x < infOp 1)
    (M : 1 < muBase 1 x) :
    (trackingPair [] x).total =
      fixedOps.kappa [] x + (fixedOps.nu [x] (muBase 1 x) +
        (trackingPair [x] (lambdaOp stdΩ (baseΩ x) x)).total) := by
  have b := I.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  let s := rootState x b
  have seg := upsilonSeg_eq_zero_iff.2 (I.trans_eq upsilon_one.symm)
  have base : s.stack.base=1 := by
    change (blockOf x b).floor=1
    simp [blockOf,Block.floor,seg,upsilon_zero]
  have up : s.stack.base<x := base.symm ▸ one_lt_of_eps E
  have T := fixed_epsilon (fun y h => (globalFix y (h.trans (blockOf x b).small)).2) s E up
  let dst := (epsilonCall s E up).dst
  have refs : s.enter.fullRefs=[x] := by
    change segPrefix (upsilonSeg x).1 (upsilonSeg x).2 ++ ([]++[x])=[x]
    simp [seg,segPrefix]
  have smu : s.enter.μ=muBase 1 x := by change muBase s.stack.base x=_; rw [base]
  have D := epsilonCall_shape s E up
  have dstRefs : dst.stack.fullRefs=[x] := (congrArg Stack.fullRefs D.1).trans refs
  have dstX : dst.x=lambdaOp stdΩ (baseΩ x) x := by
    rw [D.2,base,baseΩ_one]; rfl
  have recP := tracking_pair_from_state dst (by simp [dstRefs])
  rw [dstRefs,dstX] at recP
  have nu : fixedOps.nu [x] (muBase 1 x)=nuPrincipal [x] (muBase 1 x) :=
    (fixed_singleton_fullNu E I le_rfl).trans
      (fullNu_principal _ _ _ _ (muBase_principal 1 x) M)
  have Gp : trackingPair [] x=localCountableFix s := by
    rw [trackingPair,if_pos rfl,dif_pos b,globalFix_unfold b (zero_lt_one.trans (one_lt_of_eps E)).ne']
  have second : (trackingPair [] x).2 =
      fixedOps.nu [x] (muBase 1 x) + (trackingPair [x] (lambdaOp stdΩ (baseΩ x) x)).total := by
    rw [Gp]
    change (localFix (fun y h => (globalFix y (h.trans (blockOf x b).small)).2) s).2=_
    rw [T]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix dst).total=_
    rw [refs,smu,←recP,nu]
  change (trackingPair [] x).1 + (trackingPair [] x).2=_
  exact congrArg ((trackingPair [] x).1 + ·) second

private theorem ae : IsEps a := by
  change IsEps (towerID 1)
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1

theorem BHO_global_wilken_wall_exact :
    (trackingPair [] a).total=c*ω+c := by
  have I : a < infOp 1 := eps_first_sector_bho_inf le_rfl
  have M : 1 < muBase 1 a := by
    rw [HeightRichWilkenMuTowerExact.muBase_one_towerID_one]
    exact (one_lt_of_eps ae).trans (lt_nextEps a)
  rw [global_epsilon_wall_formula ae I M,first_sector_epsilon_grid_identity ae le_rfl]
  exact BHO_repaired_wall_expression

theorem BHO_native_wall_agrees_iff_host {R : Rows} (hR : presents (·≤2) false R)
    (H : a≤nativeChainIndex 1) :
    lhVal a=(trackingPair [] a).total ↔ nativeChainIndex 1=a := by
  rw [BHO_global_wilken_wall_exact]
  constructor
  · intro Q
    by_contra N
    have L := lt_of_le_of_ne H (Ne.symm N)
    have A := H.trans_lt (nativeChainIndex_lt_A 1)
    have μ := muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR L ae
    have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR H ae
    have F := wall_lt_eps_of_mu_lt_nextEps hR A ae (nextEps_spec a) μ
      (nextEps_isEps a) (by rw [K]; exact lt_nextEps a)
    rw [Q] at F
    exact F.not_ge le_add_self
  · intro Q
    have W := (nativeChainIndex_one_data hR).2.2.2.2
    rw [Q] at W
    change lhVal a=c+c*(ω+1) at W
    rw [W,mul_add_one,←add_assoc]
    have P : IsPrincipal (·+·) (c*ω) :=
      (eval_mul_principal (epsP₁₉ (nextEps_isEps a)) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
    have G : c<c*ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
        (zero_lt_one.trans (one_lt_of_eps (nextEps_isEps a)))
    rw [P.add_eq_right G]

#print axioms global_epsilon_wall_formula
#print axioms BHO_global_wilken_wall_exact
#print axioms BHO_native_wall_agrees_iff_host
end
end LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
