import LogicUnity.CrossRepo.WilkenLocationFirst

/-!
# The first native hosts and full agreement through the first transfinite mode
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
noncomputable section
set_option maxHeartbeats 6000000

theorem omega_bound {δ : O} (d : δ≤ω) : postBranch δ 0<nativeChainIndex 1 := by
  rw [post_eq_V]
  exact postTransfiniteLandmark_lt_nativeChainIndex_one (d.trans_lt omega_lt_svo)

theorem omega_proper {δ : O} (d : δ≤ω) (a : O) (B : a≤postBranch δ 0) (E : IsEps a) :
    a<postBranch a 0 :=
  proper_below (d.trans_lt (omega_lt_epsilon E)) B

theorem least_through_omega {R : Rows} (hR : presents (·≤2) false R) {δ : O} (d : δ≤ω) :
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ mode b δ≤muVal R b}
      (postTransfiniteLandmark δ) := by
  have H := first_host hR ((tested_omega hR).lower d) (omega_bound d) (omega_proper d)
  rw [post_eq_V] at H
  exact ⟨H.1.2,fun b B=>H.2 ⟨d.trans_lt (omega_lt_epsilon B.2.1),B⟩⟩

theorem finite_location {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b}
      (postLandmark n) := by
  simpa only [mode_finite,postTransfiniteLandmark,postLandmark] using
    least_through_omega hR (natCast_lt_omega0 n).le

theorem omega_location {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b ω≤muVal R b}
      (postTransfiniteLandmark ω) := by
  simpa only [mode_infinite _ (le_refl ω)] using least_through_omega hR le_rfl

def Agreement (R : Rows) (a : O) : Prop :=
  kappaVal R a = fixedOps.kappa [] a ∧
  muVal R a = muBase 1 a ∧
  (∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j) ∧
  lhVal a = (trackingPair [] a).total

theorem finite_agreement {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    let a := postLandmark n
    muVal R a=postPower a n ∧ lhVal a=postCrest R a n ∧ Agreement R a := by
  rcases Nat.eq_zero_or_pos n with rfl|N
  · have H : postLandmark 0=secOmegaSuccZero := by
      rw [postLandmark,Nat.cast_zero,WilkenBridgeSecondTowerMuExact.secOmegaSuccZero_eq_V]
    intro a
    obtain ⟨K,_,Q,_,_,Nu,W,_⟩ := post_landmark_native_repaired_bridge hR 0
    obtain ⟨M,_,L⟩ := DotWilkenBridgeDiagonalCapExact.first_diagonal_exact_mu_and_wall hR
    have Eq : muVal R a=muBase 1 a := by rw [show a=secOmegaSuccZero from H]; exact M
    have Wall : lhVal a=postCrest R a 0 := by
      rw [show a=secOmegaSuccZero from H,postCrest,postPower,postExp,Nat.cast_zero,add_zero]
      exact L
    exact ⟨Eq.trans Q,Wall,K,Eq,fun j J=>Nu j (J.trans_eq Eq),Wall.trans W.symm⟩
  · obtain ⟨b,B,_,_,M,L,A,_⟩ := first_post_mode_full_repaired_dichotomy hR N
    obtain rfl := B.unique (finite_location hR n)
    exact ⟨M,L,A rfl⟩

theorem omega_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := postTransfiniteLandmark ω
    muVal R a=postMixedIndex a ω ∧
      lhVal a=nuVal R a (postMixedIndex a ω)+a*postMixedExp a ω+1 ∧ Agreement R a := by
  obtain ⟨b,B,_,_,M,L,_,A⟩ := first_post_omega_exact_dichotomy hR
  obtain rfl := B.unique (omega_location hR)
  obtain ⟨K,Q,V,W⟩ := A rfl
  exact ⟨M,L,K,Q,fun j J=>V j (J.trans_eq Q),W⟩

theorem enumerations_through_omega {R : Rows} (hR : presents (·≤2) false R) :
    let T := postTransfiniteLandmark ω
    RegularBelow R T ∧ (∀ b≤T,WeakCycle R b ↔ b∈Set.range G) ∧
      (∀ b≤T,Diagonal R b ↔ b∈Set.range nextG) ∧
      (∀ δ≤ω,∀ a≤T,Host R δ a ↔ a∈Set.range (postBranch δ)) := by
  have H := through_first hR (tested_omega hR) (omega_bound le_rfl) (omega_proper le_rfl)
  rw [post_eq_V] at H
  exact H

#print axioms omega_bound
#print axioms omega_proper
#print axioms least_through_omega
#print axioms finite_location
#print axioms omega_location
#print axioms finite_agreement
#print axioms omega_agreement
#print axioms enumerations_through_omega
end
end LogicUnity.CrossRepo.WilkenLocation
