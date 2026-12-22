import LogicUnity.CrossRepo.DotWilkenLeadingInnerBase
import LogicUnity.CrossRepo.DotWilkenCubeOuterPrefix
import LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
import LogicUnity.CrossRepo.DotWilkenCubeOuterFan
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterSuffix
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

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerBadge
open DotWilkenSuccessorOuterSuffix DotWilkenSuccessorOuterPrefix DotWilkenSuccessorOuterGrid DotWilkenLimitInnerBadge
open DotWilkenLimitInnerFan DotWilkenLimitInnerMark DotWilkenLimitInnerPoint
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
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






open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCell DotWilkenCubeOuterPrefix
open DotWilkenCubeOuterSuffix DotWilkenCubeOuterFan DotWilkenCubeOuterGrid
open DotWilkenQuaternaryCubePacket (CubeRoof)
open DotWilkenAckermannEndpointExact (ackQ)


open DotWilkenLeadingInnerMode DotWilkenLeadingInnerGrid DotWilkenLeadingInnerRoom DotWilkenLeadingInnerFan
open DotWilkenLeadingInnerSuffix DotWilkenLeadingInnerBase DotWilkenMixedLeadingGeometry
structure LeadingSuffix (k c : O) (R : Rows) (δ : O) where
  readPat : O→O→O→O→Prop
  bounds : ∀ {x j p t},readPat x j p t → j ≤ p ∧ p ≤ t ∧ R 2 x p
  support : ∀ {x j p t},x ≤ j→ readPat x j p t →
    ∃ U : Finset O,x∈U ∧ j∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→ readPat (f x) (f j) (f p) (f t)
  realize : ∀ {a r},LeadingHost k c R δ a → lhVal (leadingResid k c δ) ≤ r → LeadingRoom k c R a δ r →
    readPat (nuVal R a (leadingMode a k c δ)) (leadingInnerAnchor R a (leadingMode a k c δ) k c)
      (leadingCrest k c R a δ) (leadingCrest k c R a δ+r)
  read : ∀ {a ξ j p t}, 2 ≤ k → k < a → c < a → δ < a → a ≤ nativeChainIndex 1 → IsEps a →
    (ω:O)^mixExp a k c ≤ muVal R a → muVal R a ≤ leadingMode a k c δ → ξ ≤ muVal R a →
    t ≤ lhVal a → leadingInnerAnchor R a ξ k c ≤ j → readPat (nuVal R a ξ) j p t →
    nuVal R a ξ+leadingGrid a k c δ ≤ p

def leading_finite_suffix {R : Rows} (hR : presents (· ≤ 2) false R) (k c : O) (m : ℕ) :
    LeadingSuffix k c R (m:O) where
  readPat x j p t := InnerFan R x j m p ∧ p ≤ t
  bounds F := ⟨(inner_fan_rows F.1).1,F.2,(inner_fan_rows F.1).2⟩
  support := by
    rintro x j p t XJ ⟨F,U⟩
    obtain ⟨D,X,J,P,B,M⟩ := inner_fan_support XJ F
    have I {x} (H : x∈D) : x∈insert t D := Finset.mem_insert_of_mem H
    have T : t∈insert t D := Finset.mem_insert_self _ _
    refine ⟨insert t D,I X,I J,I P,T,?_,?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl|Y
      · exact ⟨(B p P).1.trans U,le_rfl⟩
      · exact ⟨(B y Y).1,(B y Y).2.trans U⟩
    · intro f C
      exact ⟨M f (cover_restrict C (fun _ Y=>I Y)),cover_mono_le C (I P) T U⟩
  realize := by
    rintro a r ⟨K2,KA,CA,DA,AH,E,Q⟩ _ W
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    exact ⟨leading_inner_fan_realize hR AH E Q m (LeadingRoom_in_bar hR AH E K ((by norm_num : (0:O) < 2).trans_le K2) KA CA DA Q W le_self_add),le_self_add⟩
  read := by
    rintro a ξ j p t K2 KA CA D AH E L U Q EW J ⟨F,_⟩
    obtain ⟨e,Kp,K⟩ := leading_inner_fan_read hR AH E Q J F
    rw [Kp,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E,leadingGrid]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right K _)

theorem leading_infinite_suffix {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ : O} (W : ω ≤ δ) (D : δ < A) :
    Nonempty (LeadingSuffix k c R δ) := by
  obtain ⟨u,w,UP,rfl,Desc,Rank,Seeds⟩ := canonical_marked_word hR W D
  have N := List.cons_ne_nil u w
  have D0 := omega0_pos.trans_le W
  refine ⟨⟨(fun x j p t=>MarkRead R x p (u::w) j t),?_,?_,?_,?_⟩⟩
  · intro x j p t F
    obtain ⟨J,P,Rp⟩ := mark_read_gives_grid N F
    exact ⟨J.le,P,Rp⟩
  · intro x j p t X F
    obtain ⟨U,X,J,T,P,B,M⟩ := mark_read_support X F
    exact ⟨U,X,J,P N,T,B,M⟩
  · intro a r H L Room
    have E := H.2.2.2.2.2.1
    have I : leadingInnerAnchor R a (leadingMode a k c (wordValue (u::w))) k c <
        nuVal R a (leadingMode a k c (wordValue (u::w))) + a*(mixExp a k c+(0+(ω:O)^u.1)) := by
      have F : ((innerLen c:O)+1) < ω := by
        unfold innerLen
        split
        · rw [show ((1:ℕ):O)+1=2 by norm_num]; exact natCast_lt_omega0 2
        · rw [Nat.cast_zero,zero_add]; exact one_lt_omega0
      have M : ((innerLen c:O)+1) < (ω:O)^u.1 := F.trans_le (by
        simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP))
      rw [leadingInnerAnchor,zero_add]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
        ((add_lt_add_iff_left _).2 M))
    have P := leading_actual_mark_read hR H L Room W (zero_add _) I Seeds
    rw [leadingCrest,leadingGrid,leading_grid_infinite W]
    refine mark_read_end_mono P ?_
    rw [leadingInnerPoint,←logend_wordValue_eq_lastRank Desc]
    rw [leading_resid_infinite W] at L
    exact (add_le_add_iff_left _).2 L
  · intro a ξ j p t K2 KA CA B AH E L U Q EW J F
    have Start : nuVal R a ξ+a*(mixExp a k c+0) ≤ j := by
      rw [leadingInnerAnchor] at J
      exact ((add_le_add_iff_left _).2 (mul_le_mul_right
        ((add_le_add_iff_left _).2 zero_le) _)).trans J
    have P := leading_marked_grid hR AH E K2 KA CA W B L U Q EW N Desc Rank
      (fun u U=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
        (tag_pow_le_word_value U)).trans_lt B)
      (fun u _=>dvd_zero _) Start F
    simpa only [leadingGrid,leading_grid_infinite W,zero_add] using P

#print axioms leading_infinite_suffix
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerBadge
