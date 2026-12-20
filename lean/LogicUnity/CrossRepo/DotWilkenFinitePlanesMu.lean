import LogicUnity.CrossRepo.DotWilkenFinitePlanesRanges
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import R1Calculator

/-! Exact native caps and grid agreement on every finite higher plane below the limit. -/

namespace LogicUnity.CrossRepo.DotWilkenFinitePlanesMu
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
theorem exact_at_plane_coordinates {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i) (I : i<plane (n+1) δ i) :
    let a := plane (n+1) δ i
    GridAgreement R a ∧ muVal R a=bandMode n a δ := by
  intro a
  have AH := B.trans limitVertex_lt
  have E := plane_eps (n+1) δ i
  have BW := (AH.trans_eq HeightChainUpper.host).trans (towerID_lt_W 1)
  have M : muBase 1 a=bandMode n a δ := plane_muBase BW D I
  have Low := M.symm.trans_le (muBase_le_muVal_of_lt_BHO hR (AH.trans_eq HeightChainUpper.host) E)
  have Up : muVal R a≤bandMode n a δ := le_of_not_gt fun Bad=>by
    have N := (band_next_iff_strict hR AH.le E n).2 Bad
    have J := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    have F := forward_to_limit hR B.le ⟨J,AH.le,E,N⟩
    have Eq := (plane_next (n+1) δ a).1 F
    exact I.ne ((plane_normal _ _).strictMono.injective (Iff.mp eq_comm Eq))
  have U := Up.antisymm Low
  exact ⟨grid_of_cap hR AH E (U.trans M.symm),U⟩

theorem plane_range_tower {a δ : O} {n : ℕ} (H : a∈Set.range (plane n δ)) :
    a∈Set.range (tower n) := by
  rcases eq_zero_or_pos δ with rfl|D
  · simpa only [plane_zero] using H
  · rw [←plane_zero]
    exact ⟨a,(mem_range_veblenWith (tower_normal n) D.ne').1 H 0 D⟩

theorem native_host_iff_plane {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} {n : ℕ} (B : a<limitVertex) :
    BandHost n R δ a ↔ δ<a ∧ a∈Set.range (plane (n+1) δ) := by
  refine ⟨fun H=>⟨H.1,forward_to_limit hR B.le H⟩,?_⟩
  rintro ⟨D,H⟩
  obtain ⟨j,J⟩ := H
  have E : IsEps a := J ▸ plane_eps _ _ _
  have AH := B.trans limitVertex_lt
  refine ⟨D,AH.le,E,?_⟩
  obtain ⟨k,K,HT,HN⟩ := highest_finite_layer B (plane_range_tower ⟨j,J⟩)
  rcases K.eq_or_lt with K|K
  · subst k
    obtain ⟨γ,i,DG,GA,IA,EQ⟩ := highest_plane_coefficient E D ⟨j,J⟩ HN
    have M := (exact_at_plane_coordinates hR (EQ.trans_lt B) (GA.trans_eq EQ.symm) (IA.trans_eq EQ.symm)).2
    rw [EQ] at M
    exact ((band_strict n a).monotone DG).trans_eq M.symm
  · cases k with
    | zero => omega
    | succ k =>
      have H0 : a∈Set.range (plane (k+1) 0) := by simpa only [plane_zero] using HT
      obtain ⟨γ,i,_,GA,IA,EQ⟩ := highest_plane_coefficient E (one_lt_of_eps E).pos H0 HN
      have M := (exact_at_plane_coordinates hR (EQ.trans_lt B) (GA.trans_eq EQ.symm) (IA.trans_eq EQ.symm)).2
      rw [EQ] at M
      have Ex : bandExp n a δ≤bandExp k a γ := by
        apply le_trans _ (show edge a (k+1)≤bandExp k a γ from le_self_add)
        apply le_trans _ ((edge_strict E).monotone (show n+1+1≤k+1 from K))
        rw [bandExp,edge_succ a (n+1)]
        exact (add_le_add_iff_left _).2 (modeExp_lt E D).le
      exact ((isNormal_opow one_lt_omega0).monotone Ex).trans_eq M.symm

theorem diagonal_grid_agreement_below_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (H : Diagonal R a) :
    GridAgreement R a ∧ ∃ (n : ℕ) (δ i : O),δ<a ∧ i<a ∧ plane (n+1) δ i=a ∧
      muVal R a=bandMode n a δ := by
  have H0 := (diagonal_range_to_limit hR B.le).1 H
  obtain ⟨k,K,HT,HN⟩ := highest_finite_layer B H0
  cases k with
  | zero => omega
  | succ n =>
    have HV : a∈Set.range (plane (n+1) 0) := by simpa only [plane_zero] using HT
    obtain ⟨δ,i,_,D,I,Eq⟩ := highest_plane_coefficient H.2.1 (one_lt_of_eps H.2.1).pos HV HN
    obtain ⟨G,M⟩ := exact_at_plane_coordinates hR (Eq.trans_lt B) (D.trans_eq Eq.symm) (I.trans_eq Eq.symm)
    rw [Eq] at G M
    exact ⟨G,n,δ,i,D,I,Eq,M⟩

#print axioms exact_at_plane_coordinates
#print axioms native_host_iff_plane
#print axioms diagonal_grid_agreement_below_limit
end
end LogicUnity.CrossRepo.DotWilkenFinitePlanesMu
