import LogicUnity.CrossRepo.WilkenLocationEnumeration
import LogicUnity.CrossRepo.WilkenLocationResidual
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls

/-!
# The native cap, grid and wall at every nonfixed position in the section
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgePostDiagonalRepairedWalls
open WilkenBridgePostDiagonalTransfiniteWalls
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open private omega_lt_svo omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (V Sec base_fixes V_lt_svo)
open HeightThetaSvo hiding O
open RnTernaryVeblen
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
noncomputable section
set_option maxHeartbeats 6000000

theorem interior_native {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : postBranch δ i<second) (I : i<postBranch δ i) :
    let a := postBranch δ i
    muVal R a=mode a δ ∧ lhVal a=crest R a δ+lhVal (logend δ+logend i) := by
  let f := postBranch δ
  let a := f i
  have D : δ<second := ((section_normal.strictMono.id_le δ).trans
    ((post_normal δ).monotone (zero_le : (0:O) ≤ i))).trans_lt B
  have H := (post_through_second hR δ D a B.le).2 ⟨i,rfl⟩
  obtain ⟨T⟩ := tested hR (second_bound.trans (nativeChainIndex_lt_A 1)).le δ D
  let e := prefixIso f (post_normal δ).strictMono (Host R δ)
    (fun t A=>post_through_second hR δ D t (A.trans B.le))
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  have regular := (second_regular hR).lower B.le
  have Not : ¬mode a δ<muVal R a := by
    intro L
    have J := (cycle_overshoot_iff_position_eq_base hR T regular e.symm (e j)).1 L
    rw [e.symm_apply_apply] at J
    exact I.ne J
  have M := (le_of_not_gt Not).antisymm H.2.2.2
  have Wall := exact_terminal_wall_in_native_host_order hR T regular e.symm (e j) M
  rw [e.symm_apply_apply] at Wall
  exact ⟨M,Wall⟩

theorem diagonal_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (D : Diagonal R a) : muVal R a=muBase 1 a := by
  obtain ⟨δ,L,i,I,rfl⟩ := post_coordinates hR B D
  exact (interior_native hR B I).1.trans
    (repaired_post_branch ((B.trans second_svo).trans svo_lt_oneInf) L I).symm

def GridAgreement (R : Rows) (a : O) : Prop :=
  kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
    ∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j

theorem grid_of_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<nativeChainIndex 1) (E : IsEps a) (M : muVal R a=muBase 1 a) :
    GridAgreement R a := by
  obtain ⟨K,_,_,_,N,_⟩ := all_eps_below_BHO_wall_grid_dichotomy hR
    (B.trans_eq HeightChainUpper.host) E
  exact ⟨K,M,fun j h=>N _ (h.trans_eq M)⟩

theorem diagonal_grid {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (D : Diagonal R a) : GridAgreement R a :=
  grid_of_cap hR (B.trans second_bound) D.2.1 (diagonal_cap hR B D)

#print axioms interior_native
#print axioms diagonal_cap
#print axioms grid_of_cap
#print axioms diagonal_grid
end
end LogicUnity.CrossRepo.WilkenLocation
