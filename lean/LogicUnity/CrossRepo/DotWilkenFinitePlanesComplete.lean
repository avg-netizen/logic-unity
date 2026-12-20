import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.WilkenIntervalComplete
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import R1Calculator

/-! Full endpoint agreement from lower residual checks; reduction of all remaining walls. -/

namespace LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
open DotWilkenFinitePlanesWall
open DotWilkenFinitePlanesMu DotWilkenThirdDiagonalRecurrence
open DotWilkenFinitePlanesRanges
open WilkenBridgeHigherPlaneWalls DotWilkenThirdDiagonalForward DotWilkenThirdDiagonalLocation DotWilkenThirdDiagonalClosed DotWilkenThirdDiagonalBoundary DotWilkenThirdDiagonalRoom
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw DotWilkenLimitDiagonalAgreement

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight
open RnKappaRecursion (kappaVal lhVal)
open RnCarlsonRow2Recurrence (muVal nuVal)
open HeightStopsTerminalCaps (nextEps)
open HeightThetaSvo hiding O
open FiniteArityVeblen (V V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeFiniteArityVeblenMu (svo_isEps)
open WilkenBridgeSecondTowerMuExact (IT_add_lt_base)
open WilkenBridgeBelowBHOPriorElimination
  (repaired_singleton_grid_and_small_tail_uncond trackingPair_empty_total_lt_eps_of_le_BHO)
open WilkenBridgeAllEpsBelowBHOWalls
  (all_eps_below_BHO_wall_grid_dichotomy all_eps_below_BHO_succ_zero_zeta_wall_le)
open WilkenBridgeFirstBandExactWalls (exactWall_and_kappa_below_eps_phi_two_plus_omega)
open WilkenBridgeNonEpsilonReduction (through_second_iff_nonweak_limit_eps)
open RnQ2DirectUpper (unit)
open WilkenLocation
  (plane plane_V plane_eps plane_data plane_base vertex vertex_eps small_coeff
   edge edge_pow edge_succ edge_one modeExp LocalValue edge_local wall_of_local nat_log
   second second_bound postBranch post_eq_V interior_of_residuals
   Agreement ExactWall)
open WilkenBridgePostDiagonalTransfiniteWalls (postTransfiniteLandmark)
open private dvd_add_of_dvd IT_Omega_mul_omega_add_Omega mod_add_of_omega_dvd
  limPart_add_of_omega_dvd omega_dvd_Omega omega_lt_epsilon omega_lt_svo
  from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private erased_tail_evaluates_globally empty_tracking_zero_total
  from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

noncomputable section
set_option maxHeartbeats 3000000

/-! ### Section 1: Exact `muBase 1` on All Higher Ternary Veblen Planes `plane (n + 1) δ i` -/

open FiniteArityVeblen (Sec sec_props)
open RnTernaryVeblen
open WilkenLocation AnswerCoreFirstChainThreshold
open RnCarlsonRow2Recurrence (muVal_exists_opow)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open RnKappaRecursion (lhVal_add)
theorem higher_plane_agreement_of_residuals {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i) (I : i<plane (n+1) δ i)
    (L : ExactWall (logend δ)) (M : ExactWall (logend i)) :
    Agreement R (plane (n+1) δ i) :=
  (higher_plane_agreement_iff_residual_sum hR B D I).2 (congrArg₂ (·+·) L M)

theorem diagonal_agreement_of_earlier_walls {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (H : Diagonal R a)
    (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  obtain ⟨_,n,δ,i,D,I,Eq,_⟩ := diagonal_grid_agreement_below_limit hR B H
  rw [←Eq] at B D I ⊢
  exact higher_plane_agreement_of_residuals hR B D I
    (Earlier _ ((Wilken2021.logend_le_self δ).trans_lt (D.trans_eq Eq)))
    (Earlier _ ((Wilken2021.logend_le_self i).trans_lt (I.trans_eq Eq)))

theorem through_limit_iff_nondiagonal {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a≤limitVertex,ExactWall a) ↔ ∀ a<limitVertex,¬Diagonal R a→ExactWall a := by
  refine ⟨fun F a H _=>F a H.le,?_⟩
  intro F a
  induction a using Ordinal.lt_wf.induction with
  | h a IH =>
    intro A
    rcases A.eq_or_lt with rfl|AL
    · exact (limit_agreement hR).2.2.2
    by_cases D : Diagonal R a
    · exact (diagonal_agreement_of_earlier_walls hR AL D
        (fun b B=>IH b B (B.trans AL).le)).2.2.2
    · exact F a AL D

theorem finite_mode_successor_position {R : Rows} (hR : presents (·≤2) false R)
    {n m : ℕ} {i : O} (B : plane (n+1) (m:O) (i+1)<limitVertex)
    (D : (m:O)<plane (n+1) (m:O) (i+1)) (I : i+1<plane (n+1) (m:O) (i+1)) :
    Agreement R (plane (n+1) (m:O) (i+1)) := by
  apply higher_plane_agreement_of_residuals hR B D I
  · rw [finite_logend]; exact zero_wall
  · rw [DotWilkenBridgeFiniteBranchWallsArithmetic.finite_logend_add_one]; exact zero_wall

theorem higher_plane_agreement_through_low_residuals {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i) (I : i<plane (n+1) δ i)
    (L : logend δ≤veblen 2 ((ω:O)^(2:O))) (M : logend i≤veblen 2 ((ω:O)^(2:O))) :
    Agreement R (plane (n+1) δ i) :=
  higher_plane_agreement_of_residuals hR B D I
    (WilkenInterval.through_omega_sq hR _ L).2.1 (WilkenInterval.through_omega_sq hR _ M).2.1

#print axioms higher_plane_agreement_through_low_residuals
#print axioms higher_plane_agreement_of_residuals
#print axioms diagonal_agreement_of_earlier_walls
#print axioms through_limit_iff_nondiagonal
#print axioms finite_mode_successor_position
end
end LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
