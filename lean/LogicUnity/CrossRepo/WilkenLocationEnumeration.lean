import LogicUnity.CrossRepo.WilkenLocationSecond

/-!
# The weak, diagonal and post-diagonal enumerations through the next diagonal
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
noncomputable section
set_option maxHeartbeats 6000000

theorem through_below {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (B : T<second) :
    (∀ b≤T,Diagonal R b→diagonalNext b≤muVal R b) ∧ Continue R T := by
  refine through hR (B.trans second_bound)
    (tested hR (second_bound.trans (nativeChainIndex_lt_A 1)).le)
    (fun _ h _=>proper (h.trans_lt B)) ?_
  intro a h D
  have b := h.trans B
  rw [min_eq_right b.le]
  exact below_self hR b D.2.1

theorem second_regular {R : Rows} (hR : presents (·≤2) false R) :
    RegularBelow R second :=
  fun a b=>(through_below hR b).1 a le_rfl

theorem second_continue {R : Rows} (hR : presents (·≤2) false R) :
    Continue R second := by
  intro a b E M
  exact (through_below hR (landmark_lt b)).2 (proper b) E M

theorem weak_through_second {R : Rows} (hR : presents (·≤2) false R) :
    ∀ b≤second,WeakCycle R b ↔ b∈Set.range G :=
  weak_order_of_continue hR second_bound (diagonal_weak (second_diagonal hR)) (second_continue hR)

theorem diagonal_through_second {R : Rows} (hR : presents (·≤2) false R) :
    ∀ b≤second,Diagonal R b ↔ b∈Set.range nextG :=
  diagonal_iff hR second_bound.le (weak_through_second hR)

theorem second_host {R : Rows} (hR : presents (·≤2) false R) {δ : O} (D : δ<second) :
    Host R δ second :=
  ⟨D,second_bound.le,second_eps,(((mode_strict second) D).trans_eq
    (mode_self second_eps)).le.trans (second_strict hR).le⟩

theorem post_through_second {R : Rows} (hR : presents (·≤2) false R) :
    ∀ δ<second,∀ a≤second,Host R δ a ↔ a∈Set.range (postBranch δ) := by
  intro δ D a L
  rcases L.eq_or_lt with rfl|B
  · exact iff_of_true (second_host hR D) ⟨second,post_down D ⟨0,second_fp⟩⟩
  exact post_range hR (B.trans second_bound)
    (tested hR (second_bound.trans (nativeChainIndex_lt_A 1)).le)
    (fun _ h _=>proper (h.trans_lt B)) (through_below hR B).1
    (fun b h=>diagonal_through_second hR b (h.trans B.le)) δ D.le _ le_rfl

theorem post_coordinates {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (D : Diagonal R a) :
    ∃ δ<a, ∃ i<a, postBranch δ i=a := by
  have J := (diagonal_through_second hR a B.le).1 D
  rw [←post_zero] at J
  obtain ⟨δ,_,L,H⟩ := highest_coefficient (one_lt_of_eps D.2.1).pos J (proper B)
  exact ⟨δ,L,H⟩

#print axioms through_below
#print axioms second_regular
#print axioms second_continue
#print axioms weak_through_second
#print axioms diagonal_through_second
#print axioms second_host
#print axioms post_through_second
#print axioms post_coordinates
end
end LogicUnity.CrossRepo.WilkenLocation
