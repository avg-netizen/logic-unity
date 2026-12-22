import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientWord
open DotWilkenCompositeCoefficientStep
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
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
/-- Each mark uses an actual wide carry and a ranked seed just beyond its
next row-two grid. Marks remain ordered in one common normalized bar. -/
def CompositeRead (R : Rows) (x : O) : List Tag→O→O→Prop
  | [],s,q => s ≤ q
  | u::w,s,q => ∃ p t e,s < p ∧ p < t ∧ t < e ∧ e ≤ q ∧
    R 2 x p ∧ R 2 x t ∧ R 1 p e ∧
    (∃ f : O→O,SeedMap R u.2 f ∧ ∀ y∈u.2,t < f y ∧ f y ≤ e) ∧
    CompositeRead R x w e q

theorem composite_start_le {R : Rows} {x s q : O} {w : List Tag}
    (P : CompositeRead R x w s q) : s ≤ q := by
  cases w with
  | nil => exact P
  | cons u w =>
    obtain ⟨p,t,e,SP,PT,TE,EQ,_⟩ := P
    exact (SP.trans (PT.trans TE)).le.trans EQ

theorem composite_word_excludes_smaller {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (C1 : 1 ≤ c) (C : c < a) (Cut : phaseIndex a 0 ≤ muVal R a)
    (Small : muVal R a<(ω:O)^movingExp a c) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ u∈w,u.1 < a) {s start : O}
    (Eq : start+wordValue w=c) (Prefix : ∀ u∈w,(ω:O)^u.1∣start)
    (D0 : nuVal R a ξ+a*diagonalExp a ≤ s) (Start : nuVal R a ξ+a*movingExp a start ≤ s)
    (Pat : CompositeRead R (nuVal R a ξ) w s q) : False := by
  induction w generalizing s start with
  | nil => exact N rfl
  | cons u w IH =>
    obtain ⟨p,t,e,SP,PT,TE,EQ,RP,RT,RE,⟨f,Seed,FS⟩,Next⟩ := Pat
    have UW : u∈u::w := List.mem_cons_self
    obtain ⟨β,SB,BC,Div,BP⟩ := composite_step_reads hR AH E C1 C Cut Small Q
      (EQ.trans W) (Exps u UW) D0 Start SP PT TE RP RT RE Seed FS (Rank u UW)
    have L := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u UW) Div SB
    let c' := start+(ω:O)^u.1
    have HM : movingExp a c' ≤ movingExp a β := by
      rw [moving_exp_form,moving_exp_form]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right L _)
    have New : nuVal R a ξ+a*movingExp a c' ≤ e :=
      (((add_le_add_iff_left _).2 (mul_le_mul_right HM _)).trans_eq BP.symm).trans
        (PT.trans TE).le
    by_cases R : w=[]
    · have X : c'=c := by simpa only [R,wordValue,add_zero] using Eq
      exact BC.not_ge (X.symm.trans_le L)
    · have D' := List.pairwise_cons.1 Desc
      apply IH R D'.2 (fun u U=>Rank u (List.mem_cons_of_mem _ U))
        (fun u U=>Exps u (List.mem_cons_of_mem _ U))
        (show c'+wordValue w=c by simpa only [c',wordValue,add_assoc] using Eq) _
        (D0.trans (SP.trans (PT.trans TE)).le) New Next
      intro u' J
      exact dvd_add (Prefix u' (List.mem_cons_of_mem _ J))
        (opow_dvd_opow ω (D'.1 u' J))

def CompositeCarry (R : Rows) (w : List Tag) (x q : O) : Prop :=
  ∃ s,CarryChain R x 0 s ∧ CompositeRead R x w s q ∧ R 1 x q

theorem composite_carry_reads {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    {w : List Tag} (N : w≠[]) (W0 : ω ≤ wordValue w) (B : wordValue w < a)
    (Desc : descendingWord w) (Rank : rankWord R w)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    (P : CompositeCarry R w (nuVal R a ξ) q) :
    (ω:O)^movingExp a (wordValue w) ≤ muVal R a := by
  by_contra! Small
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨s,J,RQ,_⟩ := P
  obtain ⟨k,KS,KK⟩ := chain_grid hR AA E Q J
  have D0 : nuVal R a ξ+a*diagonalExp a ≤ s := by
    rw [KS,K,←edge_one]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right KK.le _)
  have M : movingExp a 0 ≤ diagonalExp a := by
    rw [movingExp,add_zero,diagonalExp,cutExp]
    exact le_self_add
  have Start := ((add_le_add_iff_left (nuVal R a ξ)).2 (mul_le_mul_right M a)).trans D0
  exact composite_word_excludes_smaller hR AH E (one_lt_omega0.le.trans W0) B Cut Small Q W
    N Desc Rank (fun u J=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
      (tag_pow_le_word_value J)).trans_lt B) (zero_add _) (fun _ _=>dvd_zero _) D0 Start RQ

#print axioms composite_word_excludes_smaller
#print axioms composite_carry_reads
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientWord
