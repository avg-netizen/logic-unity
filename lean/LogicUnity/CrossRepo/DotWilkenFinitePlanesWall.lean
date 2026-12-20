import LogicUnity.CrossRepo.DotWilkenFinitePlanesMu
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import R1Calculator

/-! Native terminal walls from the actual host order and its two lower residual indices. -/

namespace LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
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
theorem logend_one_add (i : O) : logend (1+i)=logend i := by
  rcases lt_or_ge i ω with L|L
  · obtain ⟨m,rfl⟩ := lt_omega0.1 L
    have Eq : (1:O) + (m:O)=((m+1:ℕ):O) := by exact_mod_cast (by omega : 1+m=m+1)
    rw [Eq,finite_logend,finite_logend]
  · rw [one_add_of_omega0_le L]

theorem band_position_logend {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i)
    (H : BandHost n R δ (plane (n+1) δ i)) :
    let a := plane (n+1) δ i
    let b : BandCycleUpTo n R δ a := ⟨a,le_rfl,H⟩
    ∃ j : O,∃ e : BandCycleUpTo n R δ a ≃o Set.Iio j, logend (e b).1=logend i := by
  intro a b
  let f := plane (n+1) δ
  have F := (plane_normal (n+1) δ).strictMono
  have D0 : δ≤f 0 := plane_base _ _
  have Helper (g : O→O) (G : StrictMono g) (i' : O)
      (A : g i'=a) (Log : logend i'=logend i)
      (Rng : ∀ u≤a,BandHost n R δ u↔u∈Set.range g) :
      ∃ j : O,∃ e : BandCycleUpTo n R δ a ≃o Set.Iio j, logend (e b).1=logend i := by
    let e := prefixIso g G (i:=i') (BandHost n R δ) (fun u U=>Rng u (U.trans_eq A))
    let e' : {x : O // x≤g i' ∧ BandHost n R δ x} ≃o BandCycleUpTo n R δ a :=
      {toEquiv := Equiv.subtypeEquivRight (fun x=>by rw [A]),
       map_rel_iff' := fun {_ _}=>Iff.rfl}
    let j : Set.Iio (i'+1) := ⟨i',show i' < i'+1 from lt_add_one _⟩
    have Eq : (e.trans e') j=b := Subtype.ext A
    refine ⟨i'+1,(e.trans e').symm,?_⟩
    rw [←Eq,OrderIso.symm_apply_apply]
    exact Log
  rcases D0.lt_or_eq with DL|DE
  · apply Helper f F i rfl rfl
    intro u U
    rw [native_host_iff_plane hR (U.trans_lt B)]
    exact ⟨fun J=>J.2,fun ⟨j,J⟩=>⟨DL.trans_le ((F.monotone zero_le).trans_eq J),j,J⟩⟩
  · have IP : 0 < i := pos_iff_ne_zero.2 (fun X=>D.ne (DE.trans (congrArg f X.symm)))
    obtain ⟨k,Hk⟩ := exists_add_of_le (one_le_iff_pos.2 IP)
    let g := fun j : O=>f (1+j)
    have GM := F.comp (isNormal_add_right 1).strictMono
    apply Helper g GM k (congrArg f Hk.symm) (by rw [Hk,logend_one_add])
    intro u U
    rw [native_host_iff_plane hR (U.trans_lt B)]
    constructor
    · rintro ⟨L,j,J⟩
      have jp : 0 < j := (F.lt_iff_lt).1 (DE.symm.trans_lt (L.trans_eq J.symm))
      obtain ⟨j',E⟩ := exists_add_of_le (one_le_iff_pos.2 jp)
      exact ⟨j',(congrArg f E.symm).trans J⟩
    · rintro ⟨j,J⟩
      exact ⟨DE.trans_lt ((F (one_pos.trans_le le_self_add)).trans_eq J),1+j,J⟩

theorem native_plane_wall {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i) (I : i<plane (n+1) δ i) :
    let a := plane (n+1) δ i
    lhVal a=nuVal R a (muVal R a)+bandGrid n a δ+lhVal (logend δ)+lhVal (logend i) := by
  intro a
  have AH := B.trans limitVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := plane_eps (n+1) δ i
  have M := (exact_at_plane_coordinates hR B D I).2
  have H : BandHost n R δ a := ⟨D,AH.le,E,M.ge⟩
  obtain ⟨T⟩ := DotWilkenThirdDiagonalInfinity.all_band_markers hR n (D.trans AA)
  obtain ⟨j,e,L⟩ := band_position_logend hR B D H
  let b : BandCycleUpTo n R δ a := ⟨a,le_rfl,H⟩
  have W := exact_terminal_wall_in_native_host_order hR T e b M
  change lhVal a=bandCrest n R a δ+lhVal (logend δ+logend (e b).1) at W
  rw [L,lhVal_add ((Wilken2021.logend_le_self δ).trans_lt (D.trans AA))
    ((Wilken2021.logend_le_self i).trans_lt (I.trans AA)),bandCrest,←M,←add_assoc] at W
  exact W

theorem higher_plane_agreement_iff_residual_sum {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ i : O} (B : plane (n+1) δ i<limitVertex)
    (D : δ<plane (n+1) δ i) (I : i<plane (n+1) δ i) :
    let a := plane (n+1) δ i
    Agreement R a ↔
      lhVal (logend δ)+lhVal (logend i)=
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  intro a
  obtain ⟨G,M⟩ := exact_at_plane_coordinates hR B D I
  rw [wall_iff_grid G,ExactWall,native_plane_wall hR B D I,
    plane_wall ((B.trans limitVertex_lt).trans_eq HeightChainUpper.host) D I,
    ←G.2.1,←G.2.2 _ le_rfl]
  simp only [bandGrid,bandExp,add_assoc]
  exact ⟨fun H=>(isNormal_add_right _).strictMono.injective ((isNormal_add_right _).strictMono.injective H),
    fun H=>by rw [H]⟩

#print axioms logend_one_add
#print axioms band_position_logend
#print axioms native_plane_wall
#print axioms higher_plane_agreement_iff_residual_sum
end
end LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
