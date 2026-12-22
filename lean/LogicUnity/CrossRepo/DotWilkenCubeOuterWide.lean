import LogicUnity.CrossRepo.DotWilkenCubeOuterCell
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterWide
open DotWilkenSuccessorOuterCell DotWilkenCompositeCoefficientSupport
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

open DotWilkenCubeOuterRaw DotWilkenCubeOuterCaps DotWilkenCubeOuterRoom
open DotWilkenCubeOuterCell
open DotWilkenSuccessorOuterWide (WideRead wide_read_support)

theorem q_wide_read_realize {R : Rows} (hR : presents (·≤2) false R)
    {a c δ r : O} (H : QArbHost c R δ a)
    (Base : lhVal (qArbResid c δ)≤r) (Room : QArbRoom c R a δ r)
    {u : Tag} {w : List Tag} {p s : O}
    (T : p+wordValue (u::w)=c)
    (S : s<qCellHead R a (qArbMode c a δ) (p+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    WideRead R (nuVal R a (qArbMode c a δ)) (u::w) s
      (qCellNext R a (qArbMode c a δ) c) (qCellEnd R a (qArbMode c a δ) c (logend c)) := by
  obtain ⟨CP,CA,DA,AH,E,Q⟩ := H
  have HH : QArbHost c R δ a := ⟨CP,CA,DA,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := qArbMode c a δ
  let v := nuVal R a ξ
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  induction w generalizing u p s with
  | nil =>
    have B : p+(ω:O)^u.1=c := by simpa only [wordValue,add_zero] using T
    have L : logend c=u.1 := by rw [←B,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self c).trans_lt CA
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      q_wide_outer_cell hR HH Base Room CP le_rfl L
    let t := qCellNext R a ξ c
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    rw [B] at S
    rw [L]
    refine ⟨_,t,_,S,PT,TE,le_rfl,RP,RT,RE,⟨(t+·),?_,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩
  | cons u' w IH =>
    let β := p+(ω:O)^u.1
    have F : β+wordValue (u'::w)=c := by simpa only [β,wordValue,add_assoc] using T
    have BC : β<c := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have BP : 0<β := (opow_pos _ omega0_pos).trans_le le_add_self
    have L : logend β=u.1 := by change logend (p+(ω:O)^u.1)=u.1; rw [logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self β).trans_lt (BC.trans CA)
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      q_wide_outer_cell hR HH Base Room BP BC.le L
    let t := qCellNext R a ξ β
    let e := qCellEnd R a ξ β u.1
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    have EQ : e≤qCellEnd R a ξ c (logend c) :=
      (q_cell_below_later hR AH E Ra BC).le.trans
        (show qCellHead R a ξ c≤qCellEnd R a ξ c (logend c) from
          (((add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _))).trans le_self_add)
    have Up : e<qCellHead R a ξ (β+(ω:O)^u'.1) :=
      q_cell_below_later hR AH E Ra (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    refine ⟨_,t,e,S,PT,TE,EQ,RP,RT,RE,⟨(t+·),?_,?_⟩,
      Or.inr ⟨List.cons_ne_nil _ _,IH F Up
        (fun t J=>Seeds t (List.mem_cons_of_mem _ J))⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩


#print axioms q_wide_read_realize
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterWide
