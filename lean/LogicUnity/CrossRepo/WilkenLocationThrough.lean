import LogicUnity.CrossRepo.WilkenLocationFinite

/-!
# Simultaneous continuation and diagonal lower bound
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
noncomputable section
set_option maxHeartbeats 6000000

/-- All modes strictly below the target admit finite tests. -/
def Tested (R : Rows) (cap : O) : Prop := ∀ δ<cap, Nonempty (Marker R δ)

theorem tested_omega {R : Rows} (hR : presents (·≤2) false R) : Tested R ω := by
  intro δ W
  obtain ⟨n,rfl⟩ := lt_omega0.1 W
  exact ⟨finiteMarker hR n⟩

theorem Tested.lower {R : Rows} {cap cap' : O} (t : Tested R cap) (l : cap'≤cap) :
    Tested R cap' := fun δ d=>t δ (d.trans_le l)

/-- Between the diagonal successor power and an upper bound every pure
power is one of our modes. The switch at ω leaves no gap. -/
theorem classify {R : Rows} (hR : presents (·≤2) false R) {a γ : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (L : diagonalNext a≤muVal R a)
    (U : muVal R a<mode a γ) : ∃ δ<γ, muVal R a=mode a δ := by
  obtain ⟨v,_,V⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have p := (isNormal_opow one_lt_omega0).strictMono
  have I : diagonalExp a+1≤v := p.le_iff_le.1 (L.trans_eq V)
  obtain ⟨r,H⟩ := exists_add_of_le ((lt_add_one _).le.trans I)
  have P : 0<r := (add_lt_add_iff_left (diagonalExp a)).1
    ((add_zero _).trans_lt ((lt_add_one _).trans_le (I.trans_eq H)))
  have Z : ∃ δ, modeExp δ=r := by
    rcases lt_or_ge r ω with F|F
    · obtain ⟨n,rfl⟩ := lt_omega0.1 F
      cases n with
      | zero => simp at P
      | succ n => exact ⟨n,by rw [modeExp,if_pos (natCast_lt_omega0 n),Nat.cast_succ]⟩
    · exact ⟨r,if_neg F.not_gt⟩
  obtain ⟨δ,Q⟩ := Z
  have M : muVal R a=mode a δ := by rw [mode,V,H,Q]
  exact ⟨δ,(mode_strict a).lt_iff_lt.1 (M.symm.trans_lt U),M⟩

/-- A strict bound at the smaller of the target and the carrier suffices.
No upper bound is used at T itself. -/
theorem through {R : Rows} (hR : presents (·≤2) false R) {T cap : O}
    (TH : T<nativeChainIndex 1) (tests : Tested R cap)
    (P : ∀ a≤T,IsEps a→a<postBranch a 0)
    (NoEarly : ∀ a<T,Diagonal R a→muVal R a<mode a (min cap a)) :
    (∀ b≤T,Diagonal R b→diagonalNext b≤muVal R b) ∧ Continue R T := by
  have Joint (a : O) : a≤T → Diagonal R a →
      diagonalNext a≤muVal R a ∧
      (a<T → ∀ {ι : Type} {F : ι→O}, (∀ i,F i<a) → (∀ b<a,∃ i,b<F i) →
        (∀ i,WideSeed R (F i)) → Nonempty (RestartAnchor R a × WideSeed R a)) := by
    induction a using Ordinal.lt_wf.induction with
    | h a IH =>
      intro AT D
      have AH := AT.trans_lt TH
      have good : RegularBelow R a :=
        fun b B H=>(IH b B (B.le.trans AT) H).1
      have C : Continue R a := by
        intro b B E V ι F FL FC FS
        exact (IH b B (B.le.trans AT) ⟨(B.trans AH).le,E,V⟩).2 (B.trans_le AT) FL FC FS
      have Range := (diagonal_iff_of_continue hR AH D C a le_rfl).1 D
      have Next := diagonal_next_lower hR AH Range (P a AT D.2.1)
      refine ⟨Next,?_⟩
      intro B ι F FL FC FS
      obtain ⟨δ,d,J⟩ := classify hR AH.le D.2.1 Next (NoEarly a B D)
      obtain ⟨M⟩ := tests δ (d.trans_le (min_le_left _ _))
      exact build_anchor hR M good AH D.2.1 (d.trans_le (min_le_right _ _)) J FL FC FS
  refine ⟨fun b U H=>(Joint b U H).1,?_⟩
  intro b B E V ι F FL FC FS
  exact (Joint b B.le ⟨(B.trans TH).le,E,V⟩).2 B FL FC FS

#print axioms tested_omega
#print axioms Tested.lower
#print axioms classify
#print axioms through
end
end LogicUnity.CrossRepo.WilkenLocation
