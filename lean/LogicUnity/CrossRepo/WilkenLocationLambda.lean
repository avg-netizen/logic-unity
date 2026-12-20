import LogicUnity.CrossRepo.WilkenLocationInterior

/-!
# The repaired local argument at every interior branch position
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
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open WilkenBridgeBelowBHOPriorElimination
noncomputable section
set_option maxHeartbeats 6000000

theorem interior_lt {δ i : O} (B : postBranch δ i<second) : δ<second :=
  ((section_normal.strictMono.id_le δ).trans
    ((post_normal δ).monotone (zero_le : (0:O) ≤ i))).trans_lt B

theorem interior_coeff {δ i : O} (B : postBranch δ i<second) : δ<postBranch δ i :=
  (proper (interior_lt B)).trans_le ((post_normal δ).monotone zero_le)

theorem interior_lambda {δ i : O} (B : postBranch δ i<second) (I : i<postBranch δ i) :
    let a := postBranch δ i
    lambdaOp stdΩ (baseΩ a) a = a*(diagonalExp a+δ)+logend i := by
  intro a
  have E := post_eps δ i
  have hδ : δ<a := interior_coeff B
  have aI := (B.trans second_svo).trans svo_lt_oneInf
  have AI : a < infOp 1 := by rwa [infOp_one]
  have O1 := aI.trans (oneInf_lt stdLadder)
  have AD := post_argument O1 hδ I
  have Z := post_zeta O1 (proper (interior_lt B)) I
  have N : argD stdΩ a ≠ 0 := by
    rw [AD,postArg]
    have hpos : (0 : O) < Ω * ω + Ω + δ := (Ω₁_pos.trans_le le_add_self).trans_le le_self_add
    exact (mul_pos Ω₁_pos hpos).ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have MU : muOp stdΩ (baseΩ a) a=mode a δ := by
    simpa only [muBase,baseΩ_one] using repaired_post_branch aI hδ I
  have v : (ω : O) ∣ a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2, Z, MU]
  rcases lt_or_ge δ ω with hω|hω
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 hω
    have W : (ω : O) ∣ diagonalExp a := dvd_add (dvd_mul_of_dvd_left v _) v
    have C : chi (baseΩ a) (diagonalExp a) = 1 := by
      rw [diagonalExp, cutExp, chi_add (baseLadder (.inr E)) _ (one_lt_of_eps E).pos.ne']
      have J := (chi_Omega0 (Ω := baseΩ a))
      rw [baseΩ_zero] at J
      exact J
    rw [mode_finite,rhoOp_eq (k := n+1) W (by rw [postPower,postExp,mu_log_pow,
      Nat.cast_succ,add_assoc]),C,Nat.add_sub_cancel,baseΩ_zero]
  have hlim_le : limPart δ ≤ δ := le_self_add.trans (limPart_add_mod δ).le
  have hlim_lt : limPart δ < a := hlim_le.trans_lt hδ
  have hlim_ne : limPart δ ≠ 0 := by
    intro h0
    have h1 := limPart_add_mod δ
    rw [h0, zero_add] at h1
    exact (h1 ▸ Ordinal.mod_lt δ omega0_ne_zero).not_ge hω
  have W : (ω : O) ∣ diagonalExp a + limPart δ :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left v _) v) (dvd_mul_right (ω : O) (δ / ω))
  have C : chi (baseΩ a) (diagonalExp a + limPart δ) = 0 := by
    rw [chi_add (baseLadder (.inr E)) _ hlim_ne]
    exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt δ omega0_ne_zero)
  have hExpSplit : postMixedExp a δ = (diagonalExp a + limPart δ) + (m : O) := by
    rw [postMixedExp, cutExp, ← add_assoc, show a * ω + a = diagonalExp a from rfl,
      add_assoc, ← hm, limPart_add_mod δ]
  rw [mode_infinite _ hω, rhoOp_eq (k := m) W (by rw [postMixedIndex,mu_log_pow,hExpSplit]),
    C,Nat.sub_zero,baseΩ_zero,add_assoc,←hm,limPart_add_mod δ]

#print axioms interior_lt
#print axioms interior_coeff
#print axioms interior_lambda
end
end LogicUnity.CrossRepo.WilkenLocation
