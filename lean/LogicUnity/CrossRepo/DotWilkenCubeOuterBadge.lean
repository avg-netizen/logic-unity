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

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterBadge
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

theorem positive_marked_word {R : Rows} (hR : presents (·≤2) false R) {c : O}
    (C : 0<c) (B : c<A) :
    ∃ (u : Tag) (w : List Tag),wordValue (u::w)=c ∧
      descendingWord (u::w) ∧ rankWord R (u::w) ∧ SeedsWithin (u::w) := by
  obtain ⟨l,LD,LV⟩ := canon_expWord c
  have O : ∀ e∈l,e<A := by
    intro e E
    exact ((Ordinal.right_le_opow e one_lt_omega0).trans
      ((pow_le_exp_value E).trans_eq LV)).trans_lt B
  obtain ⟨w,M,V,D,R,S⟩ := tag_exp_word hR LD O
  cases w with
  | nil =>
    rw [wordValue,LV] at V
    exact (C.ne' V.symm).elim
  | cons u w => exact ⟨u,w,V.trans LV,D,R,S⟩

structure QOuterMarker (c : O) (R : Rows) (δ : O) where
  test : O→O→O→Prop
  bounds : ∀ {x p t},test x p t→ x<p ∧ p≤t ∧ R 2 x p ∧ R 1 x t
  support : ∀ {x p t},test x p t →
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→test (f x) (f p) (f t)
  realize : ∀ {a r},QArbHost c R δ a→lhVal (qArbResid c δ)≤r→QArbRoom c R a δ r→
    test (nuVal R a (qArbMode c a δ)) (qArbCrest c R a δ) (qArbCrest c R a δ+r)
  read : ∀ {b ξ p t},c<b→δ<b→b≤nativeChainIndex 1→IsEps b→ackQ b≤muVal R b→
    ξ≤muVal R b→t≤lhVal b→ test (nuVal R b ξ) p t→
    qArbMode c b δ≤muVal R b ∧ (muVal R b=qArbMode c b δ→nuVal R b ξ+qArbGrid c b δ≤p)
  baseline : ∀ {a},QArbHost c R δ a→QArbRoom c R a δ (lhVal (qArbResid c δ))
  anchor : ∀ {x p t},test x p t→∃ j,j≤p ∧ CubeRoof R x j t

structure QOuterSuffix (c : O) (R : Rows) (δ : O) where
  readPat : O→O→O→O→Prop
  bounds : ∀ {x j p t},readPat x j p t → j≤p ∧ p≤t ∧ R 2 x p
  support : ∀ {x j p t},x≤j→ readPat x j p t →
    ∃ U : Finset O,x∈U ∧ j∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→ readPat (f x) (f j) (f p) (f t)
  realize : ∀ {a r},QArbHost c R δ a → lhVal (qArbResid c δ)≤r → QArbRoom c R a δ r →
    readPat (nuVal R a (qArbMode c a δ)) (qCellNext R a (qArbMode c a δ) c)
      (qArbCrest c R a δ) (qArbCrest c R a δ+r)
  read : ∀ {a ξ j p t}, c<a → δ<a → a≤nativeChainIndex 1 → IsEps a →
    (ω:O)^outerExp a c≤muVal R a → muVal R a≤qArbMode c a δ → ξ≤muVal R a →
    t≤lhVal a → qCellNext R a ξ c≤j → readPat (nuVal R a ξ) j p t →
    nuVal R a ξ+qArbGrid c a δ≤p

def q_finite_suffix {R : Rows} (hR : presents (·≤2) false R) (c : O) (m : ℕ) :
    QOuterSuffix c R (m:O) where
  readPat x j p t := InnerFan R x j m p ∧ p≤t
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
    rintro a r ⟨CP,CA,DA,AH,E,Q⟩ _ W
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    exact ⟨q_inner_fan_realize hR AH E Q m (QArbRoom_in_bar hR AA E K CP CA DA Q W le_self_add),le_self_add⟩
  read := by
    rintro a ξ j p t CA D AH E L U Q EW J ⟨F,_⟩
    obtain ⟨k,Kp,K⟩ := q_inner_fan_read hR AH E Q J F
    rw [Kp,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E,qArbGrid]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right K _)

theorem q_infinite_suffix {R : Rows} (hR : presents (·≤2) false R)
    {c δ : O} (CP : 0<c) (W : ω≤δ) (D : δ<A) :
    Nonempty (QOuterSuffix c R δ) := by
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
    have E := H.2.2.2.2.1
    have I : qCellNext R a (qArbMode c a (wordValue (u::w))) c <
        nuVal R a (qArbMode c a (wordValue (u::w))) + a*(outerExp a c+(0+(ω:O)^u.1)) := by
      have M : (1:O)<(ω:O)^u.1 := one_lt_omega0.trans_le (by
        simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP))
      rw [qCellNext,zero_add]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
        ((add_lt_add_iff_left _).2 M))
    have P := q_arbitrary_actual_mark_read hR H L Room W (zero_add _) I Seeds
    rw [qArbCrest,qArbGrid,qArbGridExp,modeExp,if_neg W.not_gt]
    refine mark_read_end_mono P ?_
    rw [qInnerPoint,←logend_wordValue_eq_lastRank Desc]
    rw [qArbResid_infinite W] at L
    exact (add_le_add_iff_left _).2 L
  · intro a ξ j p t CA B AH E L U Q EW J F
    have Start : nuVal R a ξ+a*(outerExp a c+0)≤j := by
      rw [qCellNext] at J
      exact ((add_le_add_iff_left _).2 (mul_le_mul_right
        ((add_le_add_iff_left _).2 zero_le) _)).trans J
    have P := q_arbitrary_marked_grid hR AH E CP CA W B L U Q EW N Desc Rank
      (fun u U=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
        (tag_pow_le_word_value U)).trans_lt B)
      (fun u _=>dvd_zero _) Start F
    simpa only [qArbGrid,qArbGridExp,modeExp,if_neg W.not_gt,zero_add] using P

theorem all_q_outer_markers {R : Rows} (hR : presents (·≤2) false R)
    {c δ : O} (CP : 0<c) (CA : c<A) (D : δ<A) :
    Nonempty (QOuterMarker c R δ) := by
  obtain ⟨u,w,WC,Desc,Rank,Seeds⟩ := positive_marked_word hR CP CA
  have N := List.cons_ne_nil u w
  have Suffix : Nonempty (QOuterSuffix c R δ) := by
    rcases lt_or_ge δ ω with F|G
    · obtain ⟨m,rfl⟩ := lt_omega0.1 F; exact ⟨q_finite_suffix hR c m⟩
    · exact q_infinite_suffix hR CP G D
  obtain ⟨S⟩ := Suffix
  refine ⟨⟨(fun x p t=>∃ j,QWidePrefix R (u::w) x j t ∧ S.readPat x j p t),?_,?_,?_,?_,q_arb_baseline hR,?_⟩⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨X,JT,_,RT⟩ := q_wide_prefix_bounds N O
    obtain ⟨JP,PT,RP⟩ := S.bounds I
    exact ⟨X.trans_le JP,PT,RP,RT⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨U,X,J,T,B,M⟩ := q_wide_prefix_support N O
    obtain ⟨V,X',J',P,T',B',M'⟩ := S.support (q_wide_prefix_bounds N O).1.le I
    have i {y} (H : y∈U) : y∈U∪V := Finset.mem_union_left _ H
    have k {y} (H : y∈V) : y∈U∪V := Finset.mem_union_right _ H
    refine ⟨U∪V,i X,k P,i T,?_,?_⟩
    · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
      · exact B y Y
      · exact B' y Y
    · intro f C
      exact ⟨f j,M f (cover_restrict C (fun _ Y=>i Y)), M' f (cover_restrict C (fun _ Y=>k Y))⟩
  · intro a r H B Room
    exact ⟨_,q_wide_prefix_actual hR H B Room WC Seeds,S.realize H B Room⟩
  · rintro a ξ p t CB DB AH E Cut Q U ⟨j,O,I⟩
    obtain ⟨Low,Start⟩ := q_wide_prefix_lower hR N Desc Rank O WC CP CB DB AH E Cut Q U
    have Read (Sml : muVal R a≤qArbMode c a δ) := S.read CB DB AH E Low Sml Q U (Start Sml) I
    refine ⟨le_of_not_gt fun B=>?_,fun Eq=>Read Eq.le⟩
    exact B.ne (q_terminal_at_grid hR AH E CP CB DB Low B.le Q (Read B.le) (S.bounds I).2.2).1


  · rintro x p t ⟨j,⟨s,Roof,W⟩,I⟩
    exact ⟨s,(wide_read_bounds N W).1.le.trans (S.bounds I).1,Roof⟩

#print axioms all_q_outer_markers
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterBadge
