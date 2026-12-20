import LogicUnity.CrossRepo.DotWilkenThirdDiagonalGrid

/-!
# Finite tests for the position of the terminal grid
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalPackets
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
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
noncomputable section
set_option maxHeartbeats 6000000

/-- A finite test marking the last grid point before the variable tail.
Only the least bandMode n needs the extra lower bound at a reflected carrier. -/
structure BandMarker (n : ℕ) (R : Rows) (δ : O) where
  test : O → O → O → Prop
  bounds : ∀ {x p t},test x p t →
    x<p ∧ p≤t ∧ R 2 x p ∧ ∃ y z s d,BeyondCyclePat R x y z s d ∧ d≤t
  support : ∀ {x p t},test x p t →
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→test (f x) (f p) (f t)
  realize : ∀ {a r},BandHost n R δ a → lhVal (logend δ)≤r → bandRoom n R a δ r →
    test (nuVal R a (bandMode n a δ)) (bandCrest n R a δ) (bandCrest n R a δ+r)
  read : ∀ {b ξ p t}, δ<b → b≤nativeChainIndex 1 → IsEps b →
    phaseIndex b 0 ≤ muVal R b →
    ξ≤muVal R b → t≤lhVal b → test (nuVal R b ξ) p t →
    bandMode n b δ≤muVal R b ∧ (muVal R b=bandMode n b δ → nuVal R b ξ+bandGrid n b δ≤p)
  baseline : ∀ {a},BandHost n R δ a → bandRoom n R a δ (lhVal (logend δ))

variable {R : Rows} {n : ℕ} {δ : O}

/-- The first seed bounds the room, the second forces the base past a
chosen floor. Keeping the two sets separate lets them overlap. -/
def Packet (M : BandMarker n R δ) (Y Z : Finset O) (x t : O) : Prop :=
  ∃ p,M.test x p t ∧ R 1 x t ∧
    (∃ f : O→O,SeedMap R Y f ∧ ∀ u∈Y,p<f u ∧ f u≤t) ∧
    (∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤t)

theorem actual_packet (hR : presents (·≤2) false R) (M : BandMarker n R δ)
    {a r : O} (H : BandHost n R δ a) (L : lhVal (logend δ)≤r) (W : bandRoom n R a δ r)
    (Y Z : Finset O) (YB : ∀ y∈Y,0<y ∧ y≤r) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    ∃ x,0<x ∧ Packet M Y Z x (bandCrest n R a δ+r) := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (bandMode n a δ)
  let p := bandCrest n R a δ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have B : p+r∈blockJBar R a (bandMode n a δ) := by
    simpa only [p,bandCrest,bandOffset,add_assoc] using
      bandRoom_in_bar hR AA E K D Q W (le_rfl : bandOffset n a δ r≤bandOffset n a δ r)
  have RT := bar_rowone hR a1 AA ai Q B
  have DV : a∣v := K ▸ V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right a (bandExp n a δ))
  refine ⟨v,vp,p,M.realize ⟨D,AH,E,Q⟩ L W,RT,
    ⟨(p+·),shift_positive_seed_at_grid hR AA E K DP
      (fun y U=>⟨(YB y U).1,(YB y U).2.trans_lt W.1⟩),?_⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1,(add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z U
    have e0 : 0 < bandExp n a δ := (modeExp_pos δ).trans_le le_add_self
    have V0 : a≤bandGrid n a δ := by
      simpa only [bandGrid,mul_one] using mul_le_mul_right (one_le_iff_pos.2 e0) a
    exact ⟨lt_add_of_pos_right _ (ZB z U).1,
      ((add_le_add_iff_left _).2 ((ZB z U).2.le.trans V0)).trans le_self_add⟩

#print axioms actual_packet
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalPackets
