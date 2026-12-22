import LogicUnity.CrossRepo.DotWilkenMovingCoefficientReflect
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientComplete
open DotWilkenMovingCoefficientReflect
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
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
/-- Equivalence with a finite signed test at a normalized bar, using any
seed whose exact positive rank is the required residual. -/
theorem marked_moving_iff {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Cut : phaseIndex a 0≤muVal R a) {Y : Finset O}
    (YB : ∀ y∈Y,0<y ∧ y≤lhVal η) (Rank : SeedRank R Y (lhVal η)) :
    markedQ a η≤muVal R a ↔
      ∃ ξ≤muVal R a,∃ q≤lhVal a,MarkedMovingCarry R Y (nuVal R a ξ) q := by
  constructor
  · intro Q
    obtain ⟨⟨_,P,_⟩,W,_⟩ := marked_moving_realize_at_root hR AH E EP EA Q YB (Z:=∅) (by simp)
    exact ⟨markedQ a η,Q,markedPoint R a η,W,P⟩
  · rintro ⟨ξ,Q,q,W,P⟩
    exact (moving_threshold E ((ω:O)^η)).trans_le
      (marked_moving_read_grid hR AH E EA Cut Q W Rank P)

theorem marked_first_exact_above {R : Rows} (hR : presents (·≤2) false R)
    {a η z : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a) (Z : z<a)
    (Q : markedQ a η≤muVal R a)
    (Small : ∀ b<a,z<b→η<b→IsEps b→muVal R b<markedQ b η) :
    muVal R a=markedQ a η ∧ lhVal a=markedPoint R a η := by
  have P := marked_moving_realize hR AH E EP EA Q (Y:=∅) (Z:=∅) (by simp) (by simp)
  have No : ¬markedPoint R a η<lhVal a := by
    intro W
    obtain ⟨b,ZB,BA,EB,BE,BQ⟩ := strict_marked_point_reflects_cofinally hR AH E EP EA Q W z Z
    exact (Small b BA ZB EB BE).not_ge BQ
  exact ⟨(le_of_not_gt fun I=>No (P.2.2 I)).antisymm Q,(le_of_not_gt No).antisymm P.2.1⟩

theorem marked_hosts_cofinal_svo {R : Rows} (hR : presents (·≤2) false R)
    {η : O} (ES : η<smallVeblenOrdinal) :
    ∀ z<smallVeblenOrdinal,∃ a,z<a ∧ η<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧ markedQ a η≤muVal R a := by
  intro z Z
  let c := max (ω+(ω:O)^η) z+1
  have ωS : (ω:O)<smallVeblenOrdinal :=
    by simpa only [opow_one,show (ω:O)^smallVeblenOrdinal=smallVeblenOrdinal from svo_isEps] using
      (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps svo_isEps)
  have cS : c<smallVeblenOrdinal :=
    (NativeMuFirstLevel.eps_limit svo_isEps (one_lt_of_eps svo_isEps).pos).add_one_lt
      (max_lt ((principal_of_eps svo_isEps) ωS
        (((isNormal_opow one_lt_omega0).strictMono ES).trans_eq svo_isEps)) Z)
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
  have LC : ω+(ω:O)^η<c := (le_max_left _ _).trans_lt (lt_add_one _)
  have Q : markedQ a η≤muVal R a := by
    rw [markedQ,moving_threshold AE]
    exact ((isNormal_opow (one_lt_of_eps AE)).monotone LC.le).trans
      (((mul_one (a^c)).symm.trans_le (mul_le_mul_right one_lt_omega0.le _)).trans_eq ML.symm
        |>.trans (muBase_le_muVal_of_lt_BHO hR AH AE))
  exact ⟨a,(le_max_right _ _).trans_lt ((lt_add_one _).trans_le ac),
    ((Ordinal.right_le_opow η one_lt_omega0).trans le_add_self).trans_lt (LC.trans_le ac),AS,AE,Q⟩

theorem marked_exact_hosts_cofinal_svo {R : Rows} (hR : presents (·≤2) false R)
    {η : O} (EP : 0<η) (ES : η<smallVeblenOrdinal) :
    ∀ z<smallVeblenOrdinal,∃ a,z<a ∧ η<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧
      muVal R a=markedQ a η ∧ lhVal a=markedPoint R a η := by
  intro z Z
  let S := {a : O | z<a ∧ η<a ∧ a<smallVeblenOrdinal ∧ IsEps a ∧ markedQ a η≤muVal R a}
  obtain ⟨v,V⟩ := marked_hosts_cofinal_svo hR ES z Z
  let a := sInf S
  have J : IsLeast S a := isLeast_csInf ⟨v,V⟩
  obtain ⟨ZA,EA,AS,E,Q⟩ := J.1
  have AH : a≤nativeChainIndex 1 := (AS.trans (svo_lt_bigTheta_std_two_three_zero.trans
    bigTheta_std_two_three_zero_lt_thetaSup)).le.trans_eq ((towerID_eq_thetaSup 1).symm.trans HeightChainUpper.host.symm)
  have H := marked_first_exact_above hR AH E EP EA ZA Q
    (fun b B ZB EB BE=>lt_of_not_ge fun L=>B.not_ge (J.2 ⟨ZB,EB,B.trans AS,BE,L⟩))
  exact ⟨a,ZA,EA,AS,E,H⟩

#print axioms marked_moving_iff
#print axioms marked_first_exact_above
#print axioms marked_hosts_cofinal_svo
#print axioms marked_exact_hosts_cofinal_svo
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientComplete
