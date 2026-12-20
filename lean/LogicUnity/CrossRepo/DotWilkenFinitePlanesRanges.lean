import LogicUnity.CrossRepo.DotWilkenLimitDiagonalAgreement
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import R1Calculator

/-! Normal finite-plane coordinates and forward inclusion up to the limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenFinitePlanesRanges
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
theorem below_limit_small {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (E : IsEps a) :
    muVal R a<(ω:O)^limitEdge a := by
  rw [limit_edge_pow E]
  exact lt_of_not_ge fun Q=>B.not_ge ((limit_first hR).2
    ⟨(B.trans limitVertex_lt).le,E,Q⟩)

theorem lower_limit_classify {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitVertex) (D : Diagonal R a) :
    ∃ n : ℕ,∃ δ<a,muVal R a=bandMode n a δ := by
  have AA := B.trans (limitVertex_lt.trans (nativeChainIndex_lt_A 1))
  have E := D.2.1
  obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  obtain ⟨n,N⟩ := edges_cofinal_limit E (F.lt_iff_lt.1 (V.symm.trans_lt (below_limit_small hR B E)))
  exact classify_below_edge hR AA E D (V.trans_lt (F N))

theorem continue_to_limit {R : Rows} (hR : presents (·≤2) false R) :
    Continue R limitVertex := by
  intro a AL E Q ι F FL FC FS
  have AH := AL.trans limitVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨n,δ,D,M⟩ := lower_limit_classify hR AL ⟨AH.le,E,Q⟩
  obtain ⟨T⟩ := DotWilkenThirdDiagonalInfinity.all_band_markers hR n (D.trans AA)
  exact DotWilkenThirdDiagonalRecurrence.build_anchor hR T AH E D M FL FC FS

theorem diagonal_range_to_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AL : a≤limitVertex) :
    Diagonal R a ↔ a∈Set.range (tower 1) := by
  have D : Diagonal R limitVertex := by
    have E := limitVertex_eps
    refine ⟨limitVertex_lt.le,E,?_⟩
    exact ((isNormal_opow (one_lt_of_eps E)).monotone
      ((add_le_add_iff_left _).2 one_lt_omega0.le)).trans (limitVertex_lower hR)
  rw [tower_one]
  exact diagonal_iff_of_continue hR limitVertex_lt D (continue_to_limit hR) a AL

theorem forward_to_limit {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} {n : ℕ} (AL : a≤limitVertex) (H : BandHost n R δ a) :
    a∈Set.range (plane (n+1) δ) :=
  forward_bands hR (limitVertex_lt.trans (nativeChainIndex_lt_A 1))
    (fun b B D=>(diagonal_range_to_limit hR B).1 (threshold_zero_iff.1 D)) n δ a AL H

theorem vertex_mono : Monotone vertex := by
  intro n m NM
  rw [vertex,vertex,plane_zero,plane_zero,tower,tower]
  exact (RnSmallVeblenOrdinal.sec_diag_normal 1 (isNormal_opow one_lt_omega0)
    (by simp)).monotone ((add_le_add_iff_left _).2 (by exact_mod_cast NM))

theorem highest_finite_layer {a : O} (A0 : a<limitVertex) {k : ℕ}
    (K : a∈Set.range (tower k)) :
    ∃ n : ℕ,k≤n ∧ a∈Set.range (tower n) ∧ a∉Set.range (tower (n+1)) := by
  classical
  let P (n : ℕ) := k≤n ∧ a∉Set.range (tower n)
  have H : ∃ n, P n := by
    obtain ⟨m,M⟩ := finite_vertices_cofinal A0
    refine ⟨max k (m+1), le_max_left _ _,?_⟩
    rintro ⟨i,I⟩
    have J := (vertex_mono (le_max_right k (m+1))).trans
      (show vertex (max k (m+1))≤a by
        rw [vertex,plane_zero]
        exact ((tower_normal _).monotone zero_le).trans_eq I)
    exact M.not_ge J
  have F := Nat.find_spec H
  have FK : k<Nat.find H := F.1.lt_of_ne fun Z=>F.2 (Z ▸ K)
  cases E : Nat.find H with
  | zero => omega
  | succ n =>
    rw [E] at F FK
    have J := Nat.find_min H (show n<Nat.find H from E.symm ▸ Nat.lt_succ_self n)
    have NK : k≤n := by omega
    exact ⟨n,NK,not_not.1 (fun L=>J ⟨NK,L⟩),F.2⟩

theorem highest_plane_coefficient {a δ : O} {n : ℕ} (_E : IsEps a)
    (D : δ<a) (A0 : a∈Set.range (plane n δ)) (N : a∉Set.range (tower (n+1))) :
    ∃ γ i : O,δ≤γ ∧ γ<a ∧ i<a ∧ plane n γ i=a := by
  let P := {γ : O | δ≤γ ∧ γ≤a ∧ a∉Set.range (plane n γ)}
  have A : a∈P := by
    refine ⟨D.le,le_rfl,?_⟩
    rintro ⟨i,I⟩
    apply N
    rw [tower_step]
    exact (mem_range_deriv (DotWilkenThirdDiagonalForward.section_normal n)).2
      ((((plane_normal n a).monotone zero_le).trans_eq I).antisymm (plane_base _ _))
  let b := sInf P
  have J : IsLeast P b := isLeast_csInf ⟨a,A⟩
  have Bd : δ<b := J.1.1.lt_of_ne fun Q=>J.1.2.2 (Q ▸ A0)
  have CL (γ : O) (H : γ<b) (Dγ : δ≤γ) : a∈Set.range (plane n γ) :=
    not_not.1 fun N=>H.not_ge (J.2 ⟨Dγ,H.le.trans J.1.2.1,N⟩)
  have LL (γ : O) (H : γ<δ) : a∈Set.range (plane n γ) :=
    ⟨a,(mem_range_veblenWith (tower_normal n) H.bot_lt.ne').1 A0 γ H⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit b with Z|⟨γ,Y⟩|L
  · exact ((zero_le.trans_lt Bd).ne' Z).elim
  · have GB := (Order.lt_succ γ).trans_eq Y
    have DG : δ≤γ := Order.lt_succ_iff.1 (Bd.trans_eq Y.symm)
    obtain ⟨i,I⟩ := CL γ GB DG
    have il : i≤a := ((plane_normal _ _).strictMono.id_le i).trans_eq I
    refine ⟨γ,i,DG,GB.trans_le J.1.2.1,il.lt_of_ne fun M=>?_,I⟩
    apply J.1.2.2
    rw [←Y,Order.succ_eq_add_one]
    exact (plane_next n γ a).2 (M ▸ I)
  · apply False.elim (J.1.2.2 ?_)
    apply (mem_range_veblenWith (tower_normal n) L.pos.ne').2
    intro γ G
    have K := L.add_one_lt G
    apply (plane_next n γ a).1
    rcases lt_or_ge (γ+1) δ with T|T
    · exact LL _ T
    · exact CL _ K T

#print axioms continue_to_limit
#print axioms forward_to_limit
#print axioms highest_finite_layer
#print axioms highest_plane_coefficient
end
end LogicUnity.CrossRepo.DotWilkenFinitePlanesRanges
