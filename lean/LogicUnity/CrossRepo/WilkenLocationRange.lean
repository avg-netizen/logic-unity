import LogicUnity.CrossRepo.WilkenLocationThrough

/-!
# All native enumerations up to the first carrier of the target mode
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
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
noncomputable section
set_option maxHeartbeats 6000000

theorem post_range {R : Rows} (hR : presents (·≤2) false R) {T cap : O}
    (TH : T<nativeChainIndex 1) (tests : Tested R cap)
    (P : ∀ a≤T,IsEps a→a<postBranch a 0)
    (good : ∀ b≤T,Diagonal R b→diagonalNext b≤muVal R b)
    (D : ∀ b≤T,Diagonal R b ↔ b∈Set.range nextG) :
    ∀ δ≤cap,∀ a≤T,Host R δ a ↔ a∈Set.range (postBranch δ) := by
  have U : RegularBelow R T := fun b L=>good b L.le
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro DC a AT
    constructor
    · intro H
      rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨γ,rfl⟩|L
      · rw [post_zero]
        exact (D a AT).1 (diagonal_of_host H)
      · have J := Order.lt_succ γ
        have G := J.trans_le DC
        obtain ⟨M⟩ := tests γ G
        have S := (next_iff_strict hR (δ:=γ) H.2.1 H.2.2.1).1
          (by simpa only [←Order.succ_eq_add_one] using H.2.2.2)
        have H0 : Host R γ a := ⟨J.trans H.1,H.2.1,H.2.2.1,S.le⟩
        obtain ⟨i,rfl⟩ := (IH γ J G.le a AT).1 H0
        let f := postBranch γ
        let e := prefixIso f (post_normal γ).strictMono (Host R γ)
          (fun t B=>IH γ J G.le t (B.trans AT))
        let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
        have Pos := (cycle_overshoot_iff_position_eq_base hR M (U.lower AT) e.symm (e j)).1 S
        rw [e.symm_apply_apply] at Pos
        have I : i=f i := Pos
        rw [Order.succ_eq_add_one]
        exact (post_next γ (f i)).2 (by rw [←I]; exact I.symm)
      · apply (mem_range_veblenWith nextG_normal L.pos.ne').2
        intro γ J
        have K := L.add_one_lt J
        have M : Host R (γ+1) a := ⟨K.trans H.1,H.2.1,H.2.2.1,
          ((mode_strict a) K).le.trans H.2.2.2⟩
        exact (post_next γ a).1 ((IH _ K (K.le.trans DC) a AT).1 M)
    · intro V
      have E : IsEps a := by obtain ⟨i,rfl⟩ := V; exact post_eps _ _
      have DA : δ<a := by
        obtain ⟨i,rfl⟩ := V
        have L := (section_normal.strictMono.id_le δ).trans ((post_normal δ).monotone (zero_le : (0:O) ≤ i))
        refine L.lt_of_ne fun J=>?_
        have Y := P _ AT E
        exact Y.not_ge (by rw [←J]; exact ((post_normal δ).monotone zero_le).trans_eq J.symm)
      exact ⟨DA,(AT.trans_lt TH).le,E,post_lower hR (AT.trans_lt TH) DA V (P _ AT E)⟩

theorem enumerations {R : Rows} (hR : presents (·≤2) false R) {T cap : O}
    (TH : T<nativeChainIndex 1) (tests : Tested R cap)
    (P : ∀ a≤T,IsEps a→a<postBranch a 0) (D : Diagonal R T)
    (NoEarly : ∀ a<T,Diagonal R a→muVal R a<mode a (min cap a)) :
    RegularBelow R T ∧ (∀ b≤T,WeakCycle R b ↔ b∈Set.range G) ∧
      (∀ b≤T,Diagonal R b ↔ b∈Set.range nextG) ∧
      (∀ δ≤cap,∀ a≤T,Host R δ a ↔ a∈Set.range (postBranch δ)) := by
  obtain ⟨U,C⟩ := through hR TH tests P NoEarly
  have W := weak_order_of_continue hR TH (diagonal_weak D) C
  have R0 := diagonal_iff hR TH.le W
  exact ⟨fun b B=>U b B.le,W,R0,post_range hR TH tests P U R0⟩

#print axioms post_range
#print axioms enumerations
end
end LogicUnity.CrossRepo.WilkenLocation
