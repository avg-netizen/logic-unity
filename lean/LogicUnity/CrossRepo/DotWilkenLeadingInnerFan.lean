import LogicUnity.CrossRepo.DotWilkenLeadingInnerRoom
import LogicUnity.CrossRepo.DotWilkenCubeOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitInnerPrefix
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerFan
open DotWilkenLimitInnerPrefix DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerGrid DotWilkenThirdDiagonalInfinity
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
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
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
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





open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCell
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows inner_fan_support)

open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry
open DotWilkenMixedLeadingCell DotWilkenLeadingOuterRead

def leadingInnerAnchor (R : Rows) (a ξ k c : O) : O :=
  nuVal R a ξ+a*(mixExp a k c+((innerLen c:O)+1))

theorem leading_anchor_zero (R : Rows) (a ξ k : O) :
    leadingInnerAnchor R a ξ k 0=leadCellLast R a ξ k := by
  simp [leadingInnerAnchor,leadCellLast,mixExp,innerLen,one_add_one_eq_two]

theorem leading_anchor_pos (R : Rows) (a ξ k c : O) (C : 0<c) :
    leadingInnerAnchor R a ξ k c=mixedOuterNext R a ξ k c := by
  simp [leadingInnerAnchor,mixedOuterNext,innerLen,C.ne']

theorem leading_inner_fan_read {R : Rows} (hR : presents (·≤2) false R)
    {a k c ξ j p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (J : leadingInnerAnchor R a ξ k c≤j) {m : ℕ} (F : InnerFan R (nuVal R a ξ) j m p) :
    ∃ e,p=nuVal R a ξ+kappaVal R a*e ∧ leadingGridExp a k c (m:O)≤e := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Grid {t} (T : R 2 (nuVal R a ξ) t) :=
    let B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 T
    on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 B.2 (in_bar_lower B.1)
  induction m generalizing p with
  | zero =>
    obtain ⟨rfl,F⟩ := F
    obtain ⟨e,Kp⟩ := Grid F
    refine ⟨e,Kp,?_⟩
    rw [leadingGridExp,Nat.cast_zero,add_zero]
    exact (mul_le_mul_iff_right₀ a1.pos).1
      ((add_le_add_iff_left _).1 (J.trans_eq (Kp.trans (by rw [K]))))
  | succ m IH =>
    obtain ⟨s,S,F,P⟩ := F
    obtain ⟨j0,Ks,Km⟩ := IH F
    obtain ⟨i,Ip⟩ := Grid P
    have KI := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (Ks.symm.trans_lt (S.trans_eq Ip)))
    refine ⟨i,Ip,?_⟩
    rw [leadingGridExp,Nat.cast_succ,←add_assoc]
    exact add_one_le_of_lt (by rw [leadingGridExp] at Km; exact Km.trans_lt KI)

theorem leading_inner_fan_realize {R : Rows} (hR : presents (·≤2) false R)
    {a k c ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (m : ℕ) (B : nuVal R a ξ+leadingGrid a k c (m:O)∈blockJBar R a ξ) :
    InnerFan R (nuVal R a ξ) (leadingInnerAnchor R a ξ k c) m (nuVal R a ξ+leadingGrid a k c (m:O)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Va : a∣nuVal R a ξ := (congrArg (fun k=>k∣nuVal R a ξ) K).mp
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row (m : ℕ) (B : nuVal R a ξ+leadingGrid a k c (m:O)∈blockJBar R a ξ) :
      R 2 (nuVal R a ξ) (nuVal R a ξ+leadingGrid a k c (m:O)) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B,by rw [K]; exact dvd_add Va (dvd_mul_right a _)⟩
  induction m with
  | zero =>
    refine ⟨?_,Row 0 B⟩
    rw [leadingGrid,leadingGridExp,Nat.cast_zero,add_zero,leadingInnerAnchor]
  | succ m IH =>
    have SP : nuVal R a ξ+leadingGrid a k c (m:O)<nuVal R a ξ+leadingGrid a k c ((m+1:ℕ):O) := by
      rw [leadingGrid,leadingGrid,leadingGridExp,leadingGridExp,Nat.cast_succ,←add_assoc]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono ((add_lt_add_iff_left _).2 (lt_add_one (m:O))))
    exact ⟨_,SP,IH (bar_bounds B le_self_add SP.le),Row _ B⟩


#print axioms leading_inner_fan_read
#print axioms leading_inner_fan_realize
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerFan
