import LogicUnity.CrossRepo.DotWilkenMovingCoefficientComplete
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
open DotWilkenMovingCoefficientDetector DotWilkenMovingCoefficientRealize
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
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
/-- Cut the translated residual using the actual native chart at the
later grid point, whether its bar is terminal or nonterminal. -/
theorem grid_residual_bound {R : Rows} (hR : presents (·≤2) false R)
    {a ξ p t q i j l : O} (AA : a < A) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (IP : 0 < i) (LA : l < a) (W : q ≤ lhVal a) (PT : p ≤ t) (TQ : t ≤ q)
    (I : p=nuVal R a ξ+kappaVal R a*i) (J : t=nuVal R a ξ+kappaVal R a*j)
    (RT : R 2 (nuVal R a ξ) t) (RQ : R 1 p q)
    (Stop : ∀ z,rel1 a (a*i) z→z ≤ a*j+l) :
    q-t ≤ lhVal l := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  have L1 := (NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt LA
  let r := kappaVal R (l+1)
  have RL : r < kappaVal R a := kappaVal_strictMono hR L1 AA
  have rK : kIndex r=l+1 := kIndex_kappaVal hR (L1.trans AA)
  have Rl : r=lhVal l+1 := kappaVal_succ hR (L1.trans AA)
  have qR : q < t+r := lt_of_not_ge fun F=>by
    have TB' : t+r∈blockJBar R a ξ := by
      unfold blockJBar
      rcases Q.lt_or_eq with N|N
      · rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q).1 RT).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai N
        exact ⟨(in_bar_lower TB.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower TB.1).trans le_self_add,F.trans W⟩
    have R' := (laws hR).between RQ (PT.trans le_self_add) F
    rw [J] at TB' R'
    have Raw := (native_grid_to_residual hR AA E Q (i:=i) (j:=j) IP RL TB').1.1
    rw [←I,rK] at Raw
    exact (lt_add_one (a*j+l)).not_ge (by rw [add_assoc]; exact Stop _ (Raw R'))
  rw [Rl,←add_assoc] at qR
  exact (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le TQ).trans_le (Order.lt_add_one_iff.1 qR))

/-- A ranked step is at an exact moving grid. Its coefficient is strictly
larger than the prefix and divisible by the requested principal term. -/
theorem composite_step_reads {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ s p t q η start : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (C1 : 1 ≤ c) (C : c < a) (Cut : phaseIndex a 0 ≤ muVal R a)
    (Small : muVal R a<(ω:O)^movingExp a c) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    (EA : η < a) (D0 : nuVal R a ξ+a*diagonalExp a ≤ s) (Start : nuVal R a ξ+a*movingExp a start ≤ s)
    (SP : s < p) (PT : p < t) (TQ : t < q)
    (RP : R 2 (nuVal R a ξ) p) (RT : R 2 (nuVal R a ξ) t) (RQ : R 1 p q)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (Bounds : ∀ y∈Y,t < f y ∧ f y ≤ q) (Rank : SeedRank R Y (lhVal η)) :
    ∃ β, start<β ∧ β < c ∧ (ω:O)^η∣β ∧ p=nuVal R a ξ+a*movingExp a β := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,Jt⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  have Ii : p=nuVal R a ξ+a*i := I.trans (by rw [K])
  have PI : movingExp a start < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Start.trans_lt (SP.trans_eq Ii)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (I.symm.trans_lt (PT.trans_eq Jt)))
  have I0 : diagonalExp a ≤ i := (mul_le_mul_iff_right₀ a1.pos).1
    ((add_le_add_iff_left _).1 (D0.trans (SP.trans_eq Ii).le))
  have I1 := moving_grid_before_threshold hR AH E C1 C Cut Small Q PB.1 I
  obtain ⟨β,BP,BC,r,RA,X⟩ := moving_split E I0 I1
  have βA := BC.trans C
  have βr : r=0 := by
    by_contra! RP
    have Rh := moving_tail_reach E βA (pos_of_ne_zero RP) RA
    have Stop (z : O) (Z : rel1 a (a*i) z) : z ≤ a*j+0 := by
      have J := Rh.2 (X ▸ Z)
      have L : a*i+a ≤ a*j := (mul_add_one _ _).symm.trans_le (mul_le_mul_right (add_one_le_of_lt IJ) _)
      rw [←X] at J
      exact J.trans (((add_le_add_iff_left _).2 ((Wilken2021.logend_le_self r).trans_lt RA).le).trans
        (L.trans_eq (add_zero _).symm))
    have Bad := grid_residual_bound hR AA E Q PI.bot_lt a1.pos W PT.le TQ.le I Jt RT RQ Stop
    rw [lhVal_zero] at Bad
    exact TQ.not_ge (Ordinal.sub_eq_zero_iff_le.1 (le_zero_iff.1 Bad))
  rw [βr,add_zero] at X
  have LB : start<β := ((isNormal_mul_right a1.pos).strictMono.lt_iff_lt).1 (by
    have H := PI.trans_eq X
    rw [moving_exp_form,moving_exp_form] at H
    exact (add_lt_add_iff_left _).1 H)
  have lA := (Wilken2021.logend_le_self β).trans_lt βA
  have Stop (z : O) (Z : rel1 a (a*i) z) : z ≤ a*j+logend β := by
    have J := (raw_moving_grid E BP βA).2.2.2 (show rel1 a (movingGrid a β) z by
      change rel1 a (a*movingExp a β) z
      rwa [←X])
    rw [movingGrid,←X] at J
    exact J.trans (add_le_add_left ((mul_add_one _ _).symm.trans_le
      (mul_le_mul_right (add_one_le_of_lt IJ) _)) _)
  have QR := grid_residual_bound hR AA E Q PI.bot_lt lA W PT.le TQ.le I Jt RT RQ Stop
  have B0 := (lhVal_lt_kappaVal_of_lt hR lA AA).trans_eq K
  have N := seeded_rank_read_inside_any_grid_cell hR AA E K TB.2 TQ.le (QR.trans_lt B0) Seed Bounds Rank
  have Lη : η ≤ logend β := le_of_not_gt fun H=>(lhVal_strictMono H (EA.trans AA)).not_ge (N.trans QR)
  exact ⟨β,LB,BC,(positive_last_exponent_divisibility BP).2 Lη,Ii.trans (congrArg (fun x=>nuVal R a ξ+a*x) X)⟩

#print axioms grid_residual_bound
#print axioms composite_step_reads
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
