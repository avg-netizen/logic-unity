import LogicUnity.CrossRepo.DotWilkenCubeOuterReadPrefix
import LogicUnity.CrossRepo.DotWilkenCubeOuterWide
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRead
import LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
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

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterPrefix
open DotWilkenSuccessorOuterRead DotWilkenSuccessorOuterWide DotWilkenSuccessorOuterCell
open DotWilkenBridgePostDiagonalFan (post_fan_base)
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenLimitInnerSupport DotWilkenCompositeCoefficientSupport DotWilkenLimitInnerRead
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





open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCell DotWilkenCubeOuterWide
open DotWilkenCubeOuterReadPrefix
open DotWilkenQuaternaryCubePacket (CubeRoof cubeRoof_support)
open DotWilkenQuaternaryCubeRead (cube_grid_index_lower)
open DotWilkenQuaternaryIntervalEndpoint (cube_double_in_bar)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenSuccessorOuterPrefix (wide_read_bounds wide_read_mono)

def QWidePrefix (R : Rows) (w : List Tag) (x j t : O) : Prop :=
  ∃ s,CubeRoof R x s t ∧ WideRead R x w s j t

theorem q_wide_prefix_bounds {R : Rows} {x j t : O} {w : List Tag}
    (N : w≠[]) (H : QWidePrefix R w x j t) :
    x<j ∧ j≤t ∧ R 2 x j ∧ R 1 x t := by
  obtain ⟨s,S,P⟩ := H
  obtain ⟨SJ,JT,RP⟩ := wide_read_bounds N P
  exact ⟨S.1.trans SJ,JT,RP,S.2.2.2⟩

theorem q_wide_prefix_support {R : Rows} {x j t : O} {w : List Tag}
    (N : w≠[]) (H : QWidePrefix R w x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→QWidePrefix R w (f x) (f j) (f t) := by
  obtain ⟨s,S,P⟩ := H
  have XS := S.1.le
  obtain ⟨SJ,JT,_⟩ := wide_read_bounds N P
  obtain ⟨U,X,_,J,T,B,F⟩ := wide_read_support XS (XS.trans SJ.le) P
  obtain ⟨V,_,_,_,D,G⟩ := cubeRoof_support S
  have i {v} (h : v∈U) : v∈U∪V := Finset.mem_union_left _ h
  have k {v} (h : v∈V) : v∈U∪V := Finset.mem_union_right _ h
  refine ⟨U∪V,i X,i J,i T,?_,?_⟩
  · intro y A
    rcases Finset.mem_union.1 A with A|A
    · exact B y A
    · exact D y A
  · intro f C
    exact ⟨f s,G f (cover_restrict C (fun _ H=>k H)),
      F f (cover_restrict C (fun _ H=>i H))⟩

theorem q_wide_prefix_actual {R : Rows} (hR : presents (·≤2) false R)
    {a c δ r : O} (H : QArbHost c R δ a)
    (Base : lhVal (qArbResid c δ)≤r) (Room : QArbRoom c R a δ r)
    {u : Tag} {w : List Tag} (T : wordValue (u::w)=c)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    QWidePrefix R (u::w) (nuVal R a (qArbMode c a δ))
      (qCellNext R a (qArbMode c a δ) c) (qArbCrest c R a δ+r) := by
  obtain ⟨CP,CA,DA,AH,E,Q⟩ := H
  have HH : QArbHost c R δ a := ⟨CP,CA,DA,AH,E,Q⟩
  let ξ := qArbMode c a δ
  let v := nuVal R a ξ
  let s := v+a*(ackExp a+2)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have S0 : s<qCellHead R a ξ ((0:O)+(ω:O)^u.1) := by
    have EX : ackExp a+2<outerExp a ((ω:O)^u.1) := by
      have A2 : (2:O)<a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
      exact (add_lt_add_iff_left _).2 (A2.trans_le ((mul_one a).symm.trans_le
        (mul_le_mul_right (one_le_iff_pos.2 (opow_pos _ omega0_pos)) a)))
    rw [zero_add]
    exact (add_lt_add_iff_left v).2 ((isNormal_mul_right a1.pos).strictMono EX)
  have P := q_wide_read_realize hR HH Base Room ((zero_add _).trans T) S0 Seeds
  have CB := q_wide_outer_cell hR HH Base Room CP le_rfl (rfl : logend c=logend c)
  have B : qArbCrest c R a δ+r∈blockJBar R a ξ := by
    simpa only [qArbCrest,qArbOffset,add_assoc] using
      QArbRoom_in_bar hR AA E K CP CA DA Q Room (le_rfl : qArbOffset c a δ r≤qArbOffset c a δ r)
  have L := wide_read_bounds (List.cons_ne_nil _ _) P
  have SB := bar_bounds CB.2.2.2.2.2.1 (le_self_add : v≤s) (L.1.le.trans L.2.1)
  have D := cube_double_in_bar hR AH E Q SB
  have Sx : v<s := lt_add_of_pos_right _ (mul_pos a1.pos ((zero_lt_two : (0:O)<2).trans_le le_add_self))
  exact ⟨s,⟨Sx,L.1.le.trans (L.2.1.trans CB.2.2.2.2.2.2),D,bar_rowone hR a1 AA ai Q B⟩,
    wide_read_mono P CB.2.2.2.2.2.2⟩

theorem q_wide_prefix_lower {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    {a c δ ξ j t : O} (H : QWidePrefix R w (nuVal R a ξ) j t)
    (WC : wordValue w=c) (CP : 0<c) (CA : c<a) (DA : δ<a)
    (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : ackQ a≤muVal R a) (Q : ξ≤muVal R a) (U : t≤lhVal a) :
    (ω:O)^outerExp a c≤muVal R a ∧
    (muVal R a≤qArbMode c a δ→qCellNext R a ξ c≤j) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,S,P⟩ := H
  have Wa : wordValue w<a := WC.symm ▸ CA
  obtain ⟨k,KS,KK⟩ := cube_grid_index_lower hR AH E Q S.2.2.1
  have D0 : nuVal R a ξ+a*(ackExp a+2)≤s := by
    rw [KS,K]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right KK _)
  have M : outerExp a 0≤ackExp a+2 := by
    rw [outerExp,mul_zero,add_zero]
    exact le_self_add
  have Start := ((add_le_add_iff_left (nuVal R a ξ)).2 (mul_le_mul_right M a)).trans D0
  have Read {b : O} (J : 1≤b) (B : b<a) (S : muVal R a<(ω:O)^outerExp a b) :=
    q_wide_read_last_grid hR AH E J B Cut S Q U N Desc Rank
      (fun u J=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
        (tag_pow_le_word_value J)).trans_lt Wa) ((zero_add _).trans WC) (fun _ _=>dvd_zero _) D0 Start P
  have C1 := one_le_iff_pos.2 CP
  refine ⟨le_of_not_gt fun S=>(lt_irrefl c) (Read C1 CA S).2.2.2,fun Small=>?_⟩
  have La := (NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt CA
  have XB : qArbExp c a δ<outerExp a (c+1) := by
    simp only [qArbExp,outerExp,mul_add_one,add_assoc]
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (qAdmOffset_lt E DA))
  have Small' : muVal R a<(ω:O)^outerExp a (c+1) := Small.trans_lt
    ((isNormal_opow one_lt_omega0).strictMono XB)
  exact (Read (C1.trans le_self_add) La Small').1

#print axioms q_wide_prefix_support
#print axioms q_wide_prefix_actual
#print axioms q_wide_prefix_lower
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterPrefix
