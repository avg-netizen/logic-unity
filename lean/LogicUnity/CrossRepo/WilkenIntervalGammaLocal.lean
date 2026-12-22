import LogicUnity.CrossRepo.WilkenIntervalGammaParameters
import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRepaired

/-!
# The local tracking total at a square followed by a smaller grid
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad V_normal V_pos V_single base_fixes coord_le)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open WilkenBridgeFiniteArityVeblenMu
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair localCountableFix)
open WilkenLocation (ExactWall Agreement)
open DotWilkenHeight (towerID)

noncomputable section
set_option maxHeartbeats 1700000
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeBelowBHOPriorElimination (below_BHO_small_exp_global_wall)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope primary_floor)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total)
open WilkenBridgeBelowBHOPriorElimination (repaired_singleton_grid_and_small_tail_uncond)
open WilkenBridgeAllEpsBelowBHOWalls (below_BHO_repaired_global_wall_split)
open private erased_tail_evaluates_globally empty_tracking_zero_total from
  LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

variable {a η r : O}

theorem gamma_tail_total (E : IsEps a) (H : a ≤ towerID 1)
    (u : η < a) (z : r < a) (s : State primaryBlock)
    (S : s.stack = .push .unit a) (X : s.x = a * η + r) :
    (localCountableFix s).total =
      a * η + (trackingPair [] (logend η)).total + (trackingPair [] r).total := by
  rcases (zero_le : 0 ≤ η).eq_or_lt with e|p
  · subst η
    rw [mul_zero,zero_add] at X
    rw [erased_tail_evaluates_globally E H s S (X.trans_lt z),X,mul_zero,zero_add,
      logend_zero,empty_tracking_zero_total,zero_add]
  exact repaired_singleton_grid_and_small_tail_uncond E H _ u _ z p s S X

theorem gamma_local (E : IsEps a) (H : a ≤ towerID 1)
    (u : η < a) (z : r < a) (s : State primaryBlock)
    (S : s.stack = .push .unit a) (X : s.x = a * (a+η) + r) :
    (localCountableFix s).total =
      a * (a+(1+η)) + (trackingPair [] (logend η)).total + (trackingPair [] r).total := by
  have ap := (one_lt_of_eps E).pos
  let q := a * η + r
  have V : (ω:O)^(a+a) = a*a := by rw [opow_add,show (ω:O)^a=a from E]
  have B : q < a*a := by
    have g := (add_lt_add_iff_left (a*η)).2 z
    rw [← mul_add_one] at g
    exact g.trans_le (mul_le_mul_right (Order.add_one_le_of_lt u) _)
  have Y : s.x = (ω:O)^(a+a) + q := by rw [V,X,mul_add,add_assoc]
  have W : (localCountableFix s).total =
      (a*a + a) + (a*η + (trackingPair [] (logend η)).total + (trackingPair [] r).total) := by
    rcases (zero_le : 0 ≤ q).eq_or_lt with e|p
    · have j0 : a*η = 0 := nonpos_iff_eq_zero.1 ((le_self_add : a*η ≤ q).trans_eq e.symm)
      have j := (mul_eq_zero.1 j0).resolve_left ap.ne'
      have k : r = 0 := nonpos_iff_eq_zero.1 ((le_add_self : r ≤ q).trans_eq e.symm)
      rw [← e,add_zero,V] at Y
      rw [relative_diagonal_principal_tracking_total E H s S Y,j,k,logend_zero,
        empty_tracking_zero_total,mul_zero,add_zero,add_zero,add_zero]
    have U : s.x < (ω:O)^(a+a+1) := by
      rw [Y,opow_add_one,V]
      have T : (2:O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
      have L : a*a+a*a ≤ a*a*ω := by rw [←Ordinal.mul_two]; exact mul_le_mul_right T.le _
      exact ((add_lt_add_iff_left _).2 B).trans_le L
    refine local_sum_of_head_power s p Y U ?_ ?_
    · intro t J K
      exact relative_diagonal_principal_tracking_total E H t (J.trans S) (K.trans V)
    · intro t J K
      exact gamma_tail_total E H u z t (J.trans S) K
  rw [W,mul_add a a (1+η),mul_add a 1 η,mul_one]
  simp only [add_assoc]

#print axioms gamma_tail_total
#print axioms gamma_local

end
end LogicUnity.CrossRepo.WilkenInterval
