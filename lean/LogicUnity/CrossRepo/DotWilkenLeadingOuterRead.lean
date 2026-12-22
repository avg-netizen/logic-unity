import LogicUnity.CrossRepo.DotWilkenLeadingOuterBound
import LogicUnity.CrossRepo.DotWilkenCubeOuterBound
import LogicUnity.CrossRepo.DotWilkenCubeOuterWide
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterWide
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLeadingOuterRead
open DotWilkenSuccessorOuterWide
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
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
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



open DotWilkenCubeOuterRaw DotWilkenCubeOuterTail DotWilkenCubeOuterBound DotWilkenCubeOuterCell
open DotWilkenCubeInnerRaw (cube_raw_tail)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)


open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingCell DotWilkenLeadingOuterBound

def mixedOuterNext (R : Rows) (a ξ k c : O) : O := nuVal R a ξ+a*(mixExp a k c+1)
theorem mixed_outer_step_reads {R : Rows} (hR : presents (·≤2) false R)
    {a k c ξ s p t q η start : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (K2 : (2:O) ≤ k) (KA : k < a) (C : c < a) (Cut : ackQ a ≤ muVal R a)
    (Head : (ω:O)^headExp a k ≤ muVal R a)
    (Small : muVal R a<(ω:O)^mixExp a k c) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    (EA : η < a) (D0 : nuVal R a ξ+a*(headExp a k+2) ≤ s) (Start : nuVal R a ξ+a*mixExp a k start ≤ s)
    (SP : s < p) (PT : p < t) (TQ : t ≤ q)
    (RP : R 2 (nuVal R a ξ) p) (RT : R 2 (nuVal R a ξ) t) (RQ : R 1 p q)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (Bounds : ∀ y∈Y,t < f y ∧ f y ≤ q) (Rank : SeedRank R Y (lhVal η)) :
    ∃ β, start<β ∧ β < c ∧ (ω:O)^η∣β ∧ p=nuVal R a ξ+a*mixExp a k β := by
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
  have PI : mixExp a k start < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Start.trans_lt (SP.trans_eq Ii)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (I.symm.trans_lt (PT.trans_eq Jt)))
  have I0 : headExp a k+2 < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (D0.trans_lt (SP.trans_eq Ii)))
  have I1 := native_grid_before_mixed hR AH E K2 KA C Cut Head Small Q PB.1 I
  obtain ⟨β,BC,r,RA,X⟩ := split_mixed_coefficient a1.pos (le_self_add.trans I0.le) I1
  have βA := BC.trans C
  have B0 : nuVal R a ξ+kappaVal R a*j+kappaVal R 0∈blockJBar R a ξ := by
    rw [kappaVal_zero hR,add_zero,←Jt]
    exact TB.1
  have T := (native_grid_to_residual hR AA E Q (i:=i) (j:=j) PI.bot_lt
    (kappaVal_strictMono hR a1.pos AA) B0).1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,←I,←Jt] at T
  have G := T ((laws hR).between RQ PT.le TQ)
  have No (l : O) (L : l<a) (U : a*j≤a*i+l) : False := by
    have T : a*i+l<a*j := ((add_lt_add_iff_left _).2 L).trans_le
        ((mul_add_one _ _).symm.le.trans (mul_le_mul_right (add_one_le_of_lt IJ) _))
    exact T.not_ge U
  have BP : 0<β := by
    apply pos_iff_ne_zero.2
    intro Z
    rw [Z,mixExp,mul_zero,add_zero] at X
    have U2 : 2<r := (add_lt_add_iff_left _).1 (I0.trans_eq X)
    have KP0 : 0 < k := (by norm_num : (0:O)<2).trans_le K2
    have Eq : i=mixExp a k 0+r := by rw [mixExp,mul_zero,add_zero]; exact X
    have K := (mixed_positive_tail E KP0 KA a1.pos (zero_lt_two.trans U2) RA).2 (Eq ▸ G)
    rw [←Eq] at K
    exact No _ ((Wilken2021.logend_le_self r).trans_lt RA) K
  have βr : r=0 := by
    by_contra! RP
    have Rh := mixed_positive_tail E ((by norm_num : (0:O)<2).trans_le K2) KA βA (pos_of_ne_zero RP) RA
    have J := Rh.2 (X ▸ G)
    rw [←X] at J
    exact No _ ((Wilken2021.logend_le_self r).trans_lt RA) J
  rw [βr,add_zero] at X
  have LB : start<β := ((isNormal_mul_right a1.pos).strictMono.lt_iff_lt).1 (by
    have H := PI.trans_eq X
    rw [mixExp,mixExp] at H
    exact (add_lt_add_iff_left _).1 H)
  have lA := (Wilken2021.logend_le_self β).trans_lt βA
  have Stop (z : O) (Z : rel1 a (a*i) z) : z ≤ a*j+logend β := by
    have J := (raw_mixed_grid E ((by norm_num : (0:O)<2).trans_le K2) KA BP βA).2.2.2 (X ▸ Z)
    rw [←X,←add_assoc] at J
    exact J.trans (add_le_add_left ((mul_add_one _ _).symm.trans_le
      (mul_le_mul_right (add_one_le_of_lt IJ) _)) _)
  have QR := grid_residual_bound hR AA E Q PI.bot_lt lA W PT.le TQ I Jt RT RQ Stop
  have B0 := (lhVal_lt_kappaVal_of_lt hR lA AA).trans_eq K
  have N := seeded_rank_read_inside_any_grid_cell hR AA E K TB.2 TQ (QR.trans_lt B0) Seed Bounds Rank
  have Lη : η ≤ logend β := le_of_not_gt fun H=>(lhVal_strictMono H (EA.trans AA)).not_ge (N.trans QR)
  exact ⟨β,LB,BC,(positive_last_exponent_divisibility BP).2 Lη,Ii.trans (congrArg (fun x=>nuVal R a ξ+a*x) X)⟩

theorem mixed_outer_read_last_grid {R : Rows} (hR : presents (·≤2) false R)
    {a k c upper ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (K2 : (2:O) ≤ k) (KA : k < a) (C : upper < a) (Cut : ackQ a ≤ muVal R a)
    (Head : (ω:O)^headExp a k ≤ muVal R a)
    (Small : muVal R a<(ω:O)^mixExp a k upper) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ u∈w,u.1 < a) {s start t : O}
    (Eq : start+wordValue w=c) (Prefix : ∀ u∈w,(ω:O)^u.1∣start)
    (D0 : nuVal R a ξ+a*(headExp a k+2) ≤ s) (Start : nuVal R a ξ+a*mixExp a k start ≤ s)
    (Pat : WideRead R (nuVal R a ξ) w s t q) :
    mixedOuterNext R a ξ k c≤t ∧ R 2 (nuVal R a ξ) t ∧ t≤q ∧ c<upper := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  induction w generalizing s start with
  | nil => exact (N rfl).elim
  | cons u w IH =>
    obtain ⟨p,j,e,SP,PJ,JE,EQ,RP,RJ,RE,⟨f,Seed,FS⟩,Next⟩ := Pat
    have UW : u∈u::w := List.mem_cons_self
    obtain ⟨β,SB,BC,Div,BP⟩ := mixed_outer_step_reads hR AH E K2 KA C Cut Head
      Small Q (EQ.trans W) (Exps u UW) D0 Start SP PJ JE RP RJ RE Seed FS (Rank u UW)
    have L := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u UW) Div SB
    let c' := start+(ω:O)^u.1
    have HM : mixExp a k c'≤mixExp a k β := by
      rw [mixExp,mixExp]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right L _)
    have New : nuVal R a ξ+a*mixExp a k c'≤e :=
      (((add_le_add_iff_left _).2 (mul_le_mul_right HM _)).trans_eq BP.symm).trans
        (PJ.le.trans JE)
    rcases Next with ⟨WN,rfl⟩ | ⟨WN,H⟩
    · have X : c'=c := by simpa only [WN,wordValue,add_zero] using Eq
      have B : c≤β := X.symm.trans_le L
      have J := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RJ
      obtain ⟨j0,JK⟩ := on_grid (native_kappa_gt_one hR AA E).pos
        (nuVal_mem_nuSet hR a1 AA ai Q).2.1 J.2 (in_bar_lower J.1)
      rw [K] at JK
      have U := (mul_lt_mul_iff_right₀ a1.pos).1
        ((add_lt_add_iff_left _).1 (BP.symm.trans_lt (PJ.trans_eq JK)))
      have M : mixExp a k c≤mixExp a k β := by
        rw [mixExp,mixExp]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right B _)
      have N := add_one_le_of_lt (M.trans_lt U)
      exact ⟨((add_le_add_iff_left _).2 (mul_le_mul_right N _)).trans_eq JK.symm,
        RJ,JE.trans EQ,B.trans_lt BC⟩
    · have D' := List.pairwise_cons.1 Desc
      apply IH WN D'.2 (fun u U=>Rank u (List.mem_cons_of_mem _ U))
        (fun u U=>Exps u (List.mem_cons_of_mem _ U))
        (show c'+wordValue w=c by simpa only [c',wordValue,add_assoc] using Eq) _
        (D0.trans (SP.le.trans (PJ.le.trans JE))) New H
      intro u' J
      exact dvd_add (Prefix u' (List.mem_cons_of_mem _ J))
        (opow_dvd_opow ω (D'.1 u' J))


#print axioms mixed_outer_step_reads
#print axioms mixed_outer_read_last_grid
end
end LogicUnity.CrossRepo.DotWilkenLeadingOuterRead
