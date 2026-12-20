import LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkPoint
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkDivisor
open DotWilkenThirdDiagonalMarkPoint
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalGrid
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
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps secOmegaSucc_lt_svo)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgePostDiagonalComparison (postLandmark)
open DotWilkenBridgePostDiagonalEarly (positive_post_mode_cannot_occur_at_or_before_diagonal)
open WilkenBridgePostDiagonalTransfiniteWalls
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
noncomputable section
set_option maxHeartbeats 9000000
theorem band_grid_rank_seed_forces_local_divisor {R : Rows} {n : ℕ} (hR : presents (· ≤ 2) false R)
    {b ξ p t j d η : O} {Y : Finset O}
    (AA : b < A) (E : IsEps b) (K : kappaVal R b = b) (Q : ξ ≤ muVal R b)
    (D : j = edge b (n+1) + d) (DP : 0 < d) (DB : d < b) (HB : η < b)
    (Grid : p = nuVal R b ξ + kappaVal R b * j)
    (Edge : R 2 (nuVal R b ξ) p) (Reach : R 1 p t) (PE : p ≤ t)
    (TE : t ≤ lhVal b)
    {f : O → O} (Seed : SeedMap R Y f) (Bounds : ∀ y ∈ Y, p < f y ∧ f y ≤ t)
    (Rank : SeedRank R Y (lhVal η)) :
    (ω : O) ^ η ∣ d := by
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have J0 : 0 < j := D.symm ▸ (zero_le.trans_lt (lt_add_of_pos_right _ DP))
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge
  let β := logend d
  have βA : β<b := (Wilken2021.logend_le_self d).trans_lt DB
  have Bd : (ω:O)^β∣d := (positive_last_exponent_divisibility DP).2 le_rfl
  have Raw : ReachWall (rel1 b) (b*j) (b*j+β) := D.symm ▸ band_raw_tail E DP DB n
  apply dvd_trans (opow_dvd_opow ω ?_) Bd
  apply le_of_not_gt
  intro Βη
  have bb : β + 1 < b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt (Βη.trans HB)
  let r := kappaVal R (β + 1)
  have RL : r < kappaVal R b := kappaVal_strictMono hR bb AA
  have rK : kIndex r = β + 1 := kIndex_kappaVal hR (bb.trans AA)
  have Rβ : r = lhVal β + 1 := kappaVal_succ hR (bb.trans AA)
  have tP : t < p + r := lt_of_not_ge fun F => by
    have PBar : p + r ∈ blockJBar R b ξ := by
      rcases Q.lt_or_eq with N | N
      · unfold blockJBar
        rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi Q).1 Edge).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi N
        exact ⟨(in_bar_lower PP.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · unfold blockJBar
        rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower PP.1).trans le_self_add, F.trans TE⟩
    have R' := (laws hR).between Reach le_self_add F
    have PBar' : v + kappaVal R b * j + r ∈ blockJBar R b ξ := by
      rw [show v + kappaVal R b * j = p from Grid.symm]
      exact PBar
    have H := (native_grid_to_residual hR AA E Q J0 RL PBar').1.1
      (by rwa [show v + kappaVal R b * j = p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b * j + β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ, ← add_assoc] at tP
  have TT : t ≤ p + lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t - p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE).trans_le TT)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')

#print axioms band_grid_rank_seed_forces_local_divisor
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkDivisor
