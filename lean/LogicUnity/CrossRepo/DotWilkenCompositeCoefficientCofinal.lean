import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientComplete
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
open DotWilkenCompositeCoefficientComplete
open DotWilkenCompositeCoefficientReflect
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientCell DotWilkenCompositeCoefficientRealize DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenMovingCoefficientRealize
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open FiniteArityVeblen (V Sec V_lt_svo base_fixes)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open HeightThetaSvo hiding O
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite ternary_veblen_wilken_mu_limit_delta)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
theorem composite_hosts_cofinal_svo {R : Rows} (hR : presents (·≤2) false R)
    {β : O} (ES : β<smallVeblenOrdinal) :
    ∀ z<smallVeblenOrdinal,∃ a,z<a ∧ β<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧ coeffQ a β≤muVal R a := by
  intro z Z
  let c := max (ω+β) z+1
  have ωS : (ω:O)<smallVeblenOrdinal :=
    by simpa only [opow_one,show (ω:O)^smallVeblenOrdinal=smallVeblenOrdinal from svo_isEps] using
      (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps svo_isEps)
  have cS : c<smallVeblenOrdinal :=
    (NativeMuFirstLevel.eps_limit svo_isEps (one_lt_of_eps svo_isEps).pos).add_one_lt
      (max_lt ((principal_of_eps svo_isEps) ωS
        ES) Z)
  let a := V (ω^·) [c,0] 0
  have ac : c≤a := by
    have NN := RnSmallVeblenOrdinal.sec_diag_normal 1
      (isNormal_opow one_lt_omega0) (by simp)
    have L := NN.strictMono.id_le c
    simpa [a,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero] using L
  have P : 0<c := (lt_add_one _).bot_lt
  have AE : IsEps a := base_fixes (isNormal_opow one_lt_omega0) (by simp) P [0] 0
  have C : c<a := ac.lt_of_ne (fun Eq=>
    ((NativeMuFirstLevel.eps_limit AE (one_lt_of_eps AE).pos).add_one_lt
      ((lt_add_one _).trans_eq Eq)).ne Eq)
  have AS : a<smallVeblenOrdinal := by
    apply V_lt_svo
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro v (rfl|rfl)
      · exact cS
      · exact ωS.bot_lt
    · exact ωS.bot_lt
  have AH : a<towerID 1 := (AS.trans (svo_lt_bigTheta_std_two_three_zero.trans
    bigTheta_std_two_three_zero_lt_thetaSup)).trans_eq (towerID_eq_thetaSup 1).symm
  have ML : muBase 1 a=a^c*ω := by
    simpa only [zero_add,opow_one] using ternary_veblen_wilken_mu_succ_finite
      P (fun L=>(lt_irrefl c (L.add_one_lt (lt_add_one _)))) omega0_pos
      (AS.trans svo_lt_oneInf) C (one_lt_of_eps AE).pos
  have LC : ω+β<c := (le_max_left _ _).trans_lt (lt_add_one _)
  have Q : coeffQ a β≤muVal R a := by
    rw [coeffQ,moving_threshold AE]
    exact ((isNormal_opow (one_lt_of_eps AE)).monotone LC.le).trans
      (((mul_one (a^c)).symm.trans_le (mul_le_mul_right one_lt_omega0.le _)).trans_eq ML.symm
        |>.trans (muBase_le_muVal_of_lt_BHO hR AH AE))
  exact ⟨a,(le_max_right _ _).trans_lt ((lt_add_one _).trans_le ac),
    le_add_self.trans_lt (LC.trans_le ac),AS,AE,Q⟩

theorem composite_exact_hosts_cofinal_svo {R : Rows} (hR : presents (·≤2) false R)
    {β : O} (EP : IsSuccLimit β) (ES : β<smallVeblenOrdinal) :
    ∀ z<smallVeblenOrdinal,∃ a,z<a ∧ β<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧
      muVal R a=coeffQ a β ∧ lhVal a=coeffWall R a β := by
  intro z Z
  let S := {a : O | z<a ∧ β<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧ coeffQ a β≤muVal R a}
  obtain ⟨v,V⟩ := composite_hosts_cofinal_svo hR ES z Z
  let a := sInf S
  have J : IsLeast S a := isLeast_csInf ⟨v,V⟩
  obtain ⟨ZA,EA,AS,E,Q⟩ := J.1
  have AH : a≤nativeChainIndex 1 := (AS.trans (svo_lt_bigTheta_std_two_three_zero.trans
    bigTheta_std_two_three_zero_lt_thetaSup)).le.trans_eq ((towerID_eq_thetaSup 1).symm.trans HeightChainUpper.host.symm)
  have H := composite_first_exact_above hR AH E EA EP ZA Q
    (fun b B ZB EB BE=>lt_of_not_ge fun L=>B.not_ge (J.2 ⟨ZB,EB,B.trans AS,BE,L⟩))
  exact ⟨a,ZA,EA,AS,E,H⟩

#print axioms composite_exact_hosts_cofinal_svo
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
