import LogicUnity.CrossRepo.WilkenLocationRange

/-!
# Exact first host from tests at strictly earlier modes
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

theorem strict_before {R : Rows} (hR : presents (·≤2) false R)
    {cap : O} (tests : Tested R cap) (BH : postBranch cap 0<nativeChainIndex 1)
    (P : ∀ a≤postBranch cap 0,IsEps a→a<postBranch a 0) :
    ∀ a<postBranch cap 0,IsEps a→muVal R a<mode a (min cap a) := by
  intro b B E
  by_contra! Q
  let S := {a : O | IsEps a ∧ mode a (min cap a)≤muVal R a}
  let a := sInf S
  have M : IsLeast S a := isLeast_csInf ⟨b,E,Q⟩
  have AB : a<postBranch cap 0 := (M.2 ⟨E,Q⟩).trans_lt B
  have AH := AB.trans BH
  obtain ⟨AE,AQ⟩ := M.1
  have U : diagonalPower a≤mode a (min cap a) :=
    (isNormal_opow one_lt_omega0).monotone le_self_add
  have D : Diagonal R a := ⟨AH.le,AE,(diagonal_power_eq AE).symm.trans_le (U.trans AQ)⟩
  have No (x : O) (L : x<a) (X : Diagonal R x) : muVal R x<mode x (min cap x) :=
    lt_of_not_ge fun H=>L.not_ge (M.2 ⟨X.2.1,H⟩)
  have Enum := (enumerations hR AH tests (fun x X=>P x (X.trans AB.le)) D No).2.2.2
  rcases lt_or_ge cap a with C|C
  · rw [min_eq_left C.le] at AQ
    obtain ⟨i,I⟩ := (Enum _ le_rfl a le_rfl).1 ⟨C,AH.le,AE,AQ⟩
    exact AB.not_ge (((post_normal cap).monotone zero_le).trans_eq I)
  · rw [min_eq_right C] at AQ
    have L := NativeMuFirstLevel.eps_limit AE (one_lt_of_eps AE).pos
    have F : a∈Set.range (postBranch a) := by
      apply (mem_range_veblenWith nextG_normal L.pos.ne').2
      intro γ G
      have J := L.add_one_lt G
      have H : Host R (γ+1) a :=
        ⟨J,AH.le,AE,((mode_strict a) J).le.trans AQ⟩
      exact (post_next _ a).1 ((Enum _ (J.le.trans C) a le_rfl).1 H)
    obtain ⟨i,I⟩ := F
    exact (P a AB.le AE).not_ge (((post_normal a).monotone zero_le).trans_eq I)

theorem first_host {R : Rows} (hR : presents (·≤2) false R)
    {cap : O} (tests : Tested R cap) (BH : postBranch cap 0<nativeChainIndex 1)
    (P : ∀ a≤postBranch cap 0,IsEps a→a<postBranch a 0) :
    IsLeast {a | Host R cap a} (postBranch cap 0) := by
  have E := post_eps cap 0
  have Q := P _ le_rfl E
  have C : cap<postBranch cap 0 := (section_normal.strictMono.id_le cap).lt_of_ne
    (fun Eq=>Q.ne (congrArg (fun x=>postBranch x 0) Eq))
  refine ⟨⟨C,BH.le,E,post_lower hR BH C ⟨0,rfl⟩ Q⟩,?_⟩
  intro a H
  exact le_of_not_gt fun L=>(strict_before hR tests BH P a L H.2.2.1).not_ge
    (((mode_strict a).monotone (min_le_left _ _)).trans H.2.2.2)

theorem through_first {R : Rows} (hR : presents (·≤2) false R)
    {cap : O} (tests : Tested R cap) (BH : postBranch cap 0<nativeChainIndex 1)
    (P : ∀ a≤postBranch cap 0,IsEps a→a<postBranch a 0) :
    let T := postBranch cap 0
    RegularBelow R T ∧ (∀ b≤T,WeakCycle R b ↔ b∈Set.range G) ∧
      (∀ b≤T,Diagonal R b ↔ b∈Set.range nextG) ∧
      (∀ δ≤cap,∀ a≤T,Host R δ a ↔ a∈Set.range (postBranch δ)) :=
  enumerations hR BH tests P (diagonal_of_host (first_host hR tests BH P).1)
    (fun a L D=>strict_before hR tests BH P a L D.2.1)

#print axioms strict_before
#print axioms first_host
#print axioms through_first
end
end LogicUnity.CrossRepo.WilkenLocation
