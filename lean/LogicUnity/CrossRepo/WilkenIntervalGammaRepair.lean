import LogicUnity.CrossRepo.WilkenIntervalGammaLocal

/-!
# The full repaired wall at every proper Veblen value over Γ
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

variable {a η i r : O}

theorem gamma_grid_total (E : IsEps a) (H : a < towerID 1)
    (u : η < a) (z : r < a) (D : lambdaOp stdΩ (baseΩ a) a = a * (a+η) + r) :
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (a+(1+η)) +
        (trackingPair [] (logend η)).total + (trackingPair [] r).total := by
  have haInf : a < infOp 1 := eps_first_sector_bho_inf H.le
  obtain ⟨hNuW,hWallSplit,_⟩ := below_BHO_repaired_global_wall_split H E
  let T := singletonScope a E haInf
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap = l := by
    rw [show T.stack.cap = lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
      primary_floor,baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l,baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) haInf
  let s : State primaryBlock := ⟨T.stack,l,T.legal,Cap.ge,inside⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] l = localCountableFix s at F
  have J := gamma_local E H.le u z s rfl D
  rw [hWallSplit,show lambdaOp stdΩ (baseΩ a) a = l from rfl,F,J,hNuW]
  simp only [add_assoc]

theorem gammaV_repaired (H : gammaV η i < towerID 1)
    (u : η < gammaV η i) (p : i < gammaV η i) :
    let a := gammaV η i
    muBase 1 a = a * (ω : O)^(1+η) ∧
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (a+(1+η)) +
        (trackingPair [] (logend η)).total + (trackingPair [] (logend i)).total := by
  obtain ⟨M,D⟩ := gammaV_parameters H.le u p
  exact ⟨M,gamma_grid_total (gammaV_eps _ _) H u ((logend_le_self i).trans_lt p) D⟩

theorem gamma_repaired (H : Ordinal.gamma i < towerID 1) (p : i < Ordinal.gamma i) :
    let a := Ordinal.gamma i
    muBase 1 a = a * ω ∧
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (a+1) + (trackingPair [] (logend i)).total := by
  have X := gammaV_repaired (η:=0) (i:=i)
    (by rwa [gammaV,veblenWith_zero]) (by rw [gammaV,veblenWith_zero]; exact p.pos)
    (by rwa [gammaV,veblenWith_zero])
  simpa only [gammaV,veblenWith_zero,add_zero,opow_one,logend_zero,empty_tracking_zero_total] using X

#print axioms gamma_grid_total
#print axioms gammaV_repaired
#print axioms gamma_repaired

end
end LogicUnity.CrossRepo.WilkenInterval
