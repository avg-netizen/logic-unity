import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientReflect
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientComplete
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
theorem composite_detector_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (Desc : descendingWord (u::w))
    (W : ω≤wordValue (u::w)) (B : wordValue (u::w)<a) (L : IsSuccLimit (wordValue (u::w)))
    (Cut : phaseIndex a 0≤muVal R a) (Rank : rankWord R (u::w))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    coeffQ a (wordValue (u::w))≤muVal R a ↔
      ∃ ξ≤muVal R a,∃ q≤lhVal a,CompositeCarry R (u::w) (nuVal R a ξ) q := by
  constructor
  · intro A
    obtain ⟨_,P,Q,_⟩ := composite_marked_at_root hR AH E Desc W B L A Seeds
    exact ⟨_,A,_,Q,P⟩
  · rintro ⟨ξ,X,q,Q,P⟩
    exact composite_carry_reads hR AH E (List.cons_ne_nil _ _) W B Desc Rank Cut X Q P

theorem composite_wall_reflects_cofinally {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (CA : c<a) (CL : IsSuccLimit c) (Q : coeffQ a c≤muVal R a)
    (H : coeffWall R a c<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ c<b ∧ IsEps b ∧ coeffQ b c≤muVal R b := by
  intro z Z
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨u,w,_,CW,Desc,Rank,Seeds⟩ := canonical_marked_word hR (omega0_le_of_isSuccLimit CL) (CA.trans AA)
  subst c
  let c' := wordValue (u::w)
  let g := max z c'
  have ga := max_lt Z CA
  have g1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ga
  have HZ := (lhVal_lt_kappaVal_of_lt hR g1 AA).trans_eq K
  obtain ⟨Z0,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem (g1.trans AA)) HZ
  let v := nuVal R a (coeffQ a c')
  let q := coeffWall R a c'
  have W := omega0_le_of_isSuccLimit CL
  obtain ⟨VP,P,_,_⟩ := composite_marked_at_root hR AH E Desc W CA CL Q Seeds
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have B0 : v+a≤q := by
    change v+a≤v+a*(movingExp a c'+1)+lhVal (logend c')
    exact ((add_le_add_iff_left _).2 ((mul_one a).symm.trans_le
      (mul_le_mul_right (one_le_iff_pos.2 (lt_add_one _).bot_lt) _))).trans le_self_add
  have J : GuardedComposite R (u::w) Z0 v q :=
    ⟨P,(v+·),shift_positive_seed_at_grid hR AA E K DV ZB,
      fun z J=>⟨lt_add_of_pos_right _ (ZB _ J).1,
        ((add_le_add_iff_left _).2 (ZB _ J).2.le).trans B0⟩⟩
  have Reach := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  obtain ⟨t,TA,x,X,F⟩ := reflect_guarded_composite hR Reach H ⟨v,VP,J⟩
  have BZ : c'≤g := le_max_right z c'
  obtain ⟨b,BT,GB,_,BE,BQ⟩ := guarded_composite_normalizes hR (TA.trans_le AH) X
    (g1.trans AA) BZ (List.cons_ne_nil _ _) W Desc Rank ZR F
  exact ⟨b,(le_max_left z c').trans_lt GB,BT.trans TA,BZ.trans_lt GB,BE,BQ⟩

theorem composite_first_exact_above {R : Rows} (hR : presents (·≤2) false R)
    {a c z : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (CA : c<a) (CL : IsSuccLimit c) (Z : z<a) (Q : coeffQ a c≤muVal R a)
    (Small : ∀ b<a,z<b→c<b→IsEps b→muVal R b<coeffQ b c) :
    muVal R a=coeffQ a c ∧ lhVal a=coeffWall R a c := by
  have W := omega0_le_of_isSuccLimit CL
  obtain ⟨u,w,_,C,Desc,_,Seeds⟩ := canonical_marked_word hR W (CA.trans
    (AH.trans_lt (nativeChainIndex_lt_A 1)))
  subst c
  have P := composite_marked_at_root hR AH E Desc W CA CL Q Seeds
  have No : ¬coeffWall R a (wordValue (u::w)) <lhVal a := by
    intro H
    obtain ⟨b,ZB,BA,CB,BE,BQ⟩ := composite_wall_reflects_cofinally hR AH E CA CL Q H z Z
    exact (Small b BA ZB CB BE).not_ge BQ
  exact ⟨(le_of_not_gt fun I=>No (P.2.2.2 I)).antisymm Q,(le_of_not_gt No).antisymm P.2.2.1⟩

theorem composite_landmark_ceiling {R : Rows} (hR : presents (·≤2) false R)
    {c : O} (CL : IsSuccLimit c) (CS : ω+c<smallVeblenOrdinal)
    (Ca : ω+c<V (ω^·) [ω+c,0] 0) :
    let a := V (ω^·) [ω+c,0] 0
    muBase 1 a=coeffQ a c ∧ coeffQ a c≤muVal R a := by
  intro a
  have P : 0<ω+c := omega0_pos.trans_le le_self_add
  have AE : IsEps a := base_fixes (isNormal_opow one_lt_omega0) (by simp) P [0] 0
  have AS : a<smallVeblenOrdinal := by
    apply V_lt_svo
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro z (rfl|rfl)
      · exact CS
      · exact (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  have AH : a<towerID 1 := (AS.trans (svo_lt_bigTheta_std_two_three_zero.trans
    bigTheta_std_two_three_zero_lt_thetaSup)).trans_eq (towerID_eq_thetaSup 1).symm
  have F : muBase 1 a=a^(ω+c) := by
    simpa only [opow_zero,mul_one] using ternary_veblen_wilken_mu_limit_delta
      (isSuccLimit_add ω CL) (AS.trans svo_lt_oneInf) Ca (one_lt_of_eps AE).pos
  have M : muBase 1 a=coeffQ a c := F.trans (moving_threshold AE c).symm
  exact ⟨M,M.symm.trans_le (muBase_le_muVal_of_lt_BHO hR AH AE)⟩

#print axioms composite_detector_iff
#print axioms composite_wall_reflects_cofinally
#print axioms composite_first_exact_above
#print axioms composite_landmark_ceiling
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientComplete
