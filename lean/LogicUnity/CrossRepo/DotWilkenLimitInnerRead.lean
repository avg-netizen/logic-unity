import LogicUnity.CrossRepo.DotWilkenLimitInnerOuter
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerRead
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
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


theorem outer_read_last_grid {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (C1 : 1 ≤ c) (C : c+1 < a) (Cut : phaseIndex a 0 ≤ muVal R a)
    (Small : muVal R a<(ω:O)^movingExp a (c+1)) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ u∈w,u.1 < a) {s start t : O}
    (Eq : start+wordValue w=c) (Prefix : ∀ u∈w,(ω:O)^u.1∣start)
    (D0 : nuVal R a ξ+a*diagonalExp a ≤ s) (Start : nuVal R a ξ+a*movingExp a start ≤ s)
    (Pat : OuterRead R (nuVal R a ξ) w s t q) :
    limitCellNext R a ξ c≤t ∧ R 2 (nuVal R a ξ) t ∧ t<q := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  induction w generalizing s start with
  | nil => exact (N rfl).elim
  | cons u w IH =>
    obtain ⟨p,j,e,SP,PJ,JE,EQ,RP,RJ,RE,⟨f,Seed,FS⟩,Next⟩ := Pat
    have UW : u∈u::w := List.mem_cons_self
    obtain ⟨β,SB,BC,Div,BP⟩ := composite_step_reads hR AH E (C1.trans le_self_add) C Cut
      Small Q (EQ.trans W) (Exps u UW) D0 Start SP PJ JE RP RJ RE Seed FS (Rank u UW)
    have L := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u UW) Div SB
    let c' := start+(ω:O)^u.1
    have HM : movingExp a c'≤movingExp a β := by
      rw [moving_exp_form,moving_exp_form]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right L _)
    have New : nuVal R a ξ+a*movingExp a c'≤e :=
      (((add_le_add_iff_left _).2 (mul_le_mul_right HM _)).trans_eq BP.symm).trans
        (PJ.trans JE).le
    rcases Next with ⟨WN,rfl⟩ | ⟨WN,H⟩
    · have X : c'=c := by simpa only [WN,wordValue,add_zero] using Eq
      have B : β=c := (Order.lt_add_one_iff.1 BC).antisymm (X.symm.trans_le L)
      rw [B] at BP
      have J := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RJ
      obtain ⟨k,JK⟩ := on_grid (native_kappa_gt_one hR AA E).pos
        (nuVal_mem_nuSet hR a1 AA ai Q).2.1 J.2 (in_bar_lower J.1)
      rw [K] at JK
      have U := (mul_lt_mul_iff_right₀ a1.pos).1
        ((add_lt_add_iff_left _).1 (BP.symm.trans_lt (PJ.trans_eq JK)))
      exact ⟨((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt U) _)).trans_eq JK.symm,
        RJ,JE.trans_le EQ⟩
    · have D' := List.pairwise_cons.1 Desc
      apply IH WN D'.2 (fun u U=>Rank u (List.mem_cons_of_mem _ U))
        (fun u U=>Exps u (List.mem_cons_of_mem _ U))
        (show c'+wordValue w=c by simpa only [c',wordValue,add_assoc] using Eq) _
        (D0.trans (SP.trans (PJ.trans JE)).le) New H
      intro u' J
      exact dvd_add (Prefix u' (List.mem_cons_of_mem _ J))
        (opow_dvd_opow ω (D'.1 u' J))

#print axioms outer_read_last_grid
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerRead
