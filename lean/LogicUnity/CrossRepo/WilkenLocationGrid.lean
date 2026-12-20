import LogicUnity.CrossRepo.WilkenLocationClimb
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts

/-!
# Only the terminal bar can contain the indicated mark

We combine the pre-diagonal width bound and the last-power calculation
of `WilkenBridgePostDiagonalTransfiniteHosts`.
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
noncomputable section
set_option maxHeartbeats 6000000

theorem earlier_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ : O} (AA : a<A) (E : IsEps a) (D : δ<a) (Q : mode a δ≤muVal R a)
    (X : ξ<mode a δ) : nuWidth R a ξ ≤ kappaVal R a * indexExp a δ := by
  obtain ⟨a1, _⟩ := admissible_epsilon E
  let e := diagonalExp a
  let u := indexExp a δ
  have EU : e≤u := le_self_add
  have Low : diagonalPower a ≤ muVal R a :=
    ((isNormal_opow one_lt_omega0).monotone EU).trans Q
  have I := X.trans_le Q
  have DB := modeExp_lt E D
  rcases lt_or_ge ξ (diagonalPower a) with F | F
  · exact (pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low F).trans
      (mul_le_mul_right EU _)
  · have X0 : 0 < ξ := (opow_pos _ omega0_pos).trans_le F
    obtain ⟨ζ, f, G⟩ := exact_last_power X0
    have NE : (ω : O) ^ ζ ≤ ξ := by
      rw [G]
      conv_lhs => rw [← mul_one ((ω : O) ^ ζ)]
      exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
    have N := NE.trans_lt I
    have ZU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (show (ω:O)^ζ < (ω:O)^u from NE.trans_lt X)
    have W0 : nuWidth R a ξ = kappaVal R a * powerWidthIdx R a ζ := by
      have H : ξ = (ω : O) ^ ζ * f + (ω : O) ^ ζ := G.trans (mul_add_one _ _)
      rw [H, nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I), ← powerWidthIdx_mul hR AA E N]
    rw [W0]
    rcases lt_or_ge ζ e with Z | Z
    · have Z0 : (ω : O) ^ ζ < diagonalPower a := (isNormal_opow one_lt_omega0).strictMono Z
      have Z1 := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low Z0
      rw [← powerWidthIdx_mul hR AA E N] at Z1
      exact Z1.trans (mul_le_mul_right EU _)
    · obtain ⟨r, RR⟩ := exists_add_of_le Z
      rcases eq_zero_or_pos r with rfl | RP
      · have ζE : ζ = e + ((0 : ℕ) : O) := by simpa using RR
        have C := post_powerCap_finite_translate hR AA E 0 (by rwa [← ζE])
        have EQ : powerWidthIdx R a ζ = ζ + 1 := mul_left_cancel₀ a1.pos.ne' (ζE.symm ▸ C)
        rw [EQ]
        exact mul_le_mul_right (add_one_le_of_lt ZU) _
      · have Rδ : r < modeExp δ := (add_lt_add_iff_left e).1
          (RR.symm.trans_lt ZU)
        have ζM : ζ = postMixedExp a r := RR.trans (postMixedExp_eq_diagonal_add a r).symm
        have N' : postMixedIndex a r < muVal R a := by simpa [postMixedIndex, ζM] using N
        have HW := (post_diagonal_positive_band_bar_geometry hR AA E RP (Rδ.trans DB)).1 N'
        rw [postMixedIndex, ← powerWidthIdx_mul hR AA E N'] at HW
        have EQ : powerWidthIdx R a (postMixedExp a r) = postMixedExp a r + 1 :=
          mul_left_cancel₀ (native_kappa_gt_one hR AA E).pos.ne' HW
        rw [ζM, EQ]
        exact mul_le_mul_right (add_one_le_of_lt (ζM ▸ ZU)) _

theorem terminal_grid {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ p : O} (AH : b≤nativeChainIndex 1) (E : IsEps b) (D : Δ<b)
    (M : muVal R b=mode b Δ) (Q : ξ≤muVal R b)
    (LOW : nuVal R b ξ+baseGrid b Δ≤p) (P : R 2 (nuVal R b ξ) p) :
    ξ=mode b Δ ∧ p=crest R b Δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 P
  have Xi : ξ=mode b Δ := (Q.trans_eq M).eq_of_not_lt fun H=>by
    have U := earlier_width hR AA E D M.ge H
    have P0 := PP.1
    unfold blockJBar at P0
    rw [if_pos (H.trans_eq M.symm),←nuWidth_endpoint hR AA E (H.trans_eq M.symm)] at P0
    have V := (add_le_add_iff_left (nuVal R b ξ)).2 U
    rw [K] at V
    exact (P0.2.trans_le V).not_ge LOW
  obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
  have Pe : p≤lhVal b := ((mem_compI_iff_exists_blockJBar hR b1 AA bi).2 ⟨ξ,Q,PP.1⟩).2
  have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun x : O=>nuVal R b ξ+x*j) K)
  have Lower : indexExp b Δ≤j := (mul_le_mul_iff_right₀ b1.pos).1 ((add_le_add_iff_left _).1 (LOW.trans_eq Jb))
  have A : p<crest R b Δ+b := Pe.trans_lt (wall_before_next_cell hR AH E D M)
  have B : j < indexExp b Δ+1 := by
    apply (mul_lt_mul_iff_right₀ b1.pos).1
    apply (add_lt_add_iff_left (nuVal R b (mode b Δ))).1
    rw [mul_add_one,←add_assoc,←show baseGrid b Δ=b*indexExp b Δ from rfl]
    rwa [Jb,Xi] at A
  have I := Lower.antisymm (lt_add_one_iff.1 B)
  refine ⟨Xi,?_⟩
  change p=nuVal R b (mode b Δ)+b*indexExp b Δ
  rw [Jb,Xi,←I]

#print axioms earlier_width
#print axioms terminal_grid
end
end LogicUnity.CrossRepo.WilkenLocation
