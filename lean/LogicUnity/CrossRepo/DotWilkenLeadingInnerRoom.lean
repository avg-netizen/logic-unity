import LogicUnity.CrossRepo.DotWilkenLeadingInnerGrid
import LogicUnity.CrossRepo.DotWilkenCubeOuterCaps
import LogicUnity.CrossRepo.DotWilkenArbitraryBandCaps
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerRoom
open DotWilkenArbitraryBandCaps DotWilkenMovingCoefficientRaw
open WilkenLocation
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


open DotWilkenCubeOuterRaw DotWilkenCubeOuterCaps

open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry
open DotWilkenMixedLeadingCell DotWilkenLeadingOuterCell DotWilkenLeadingOuterRead

def leadingOffset (k c a δ r : O) : O := leadingGrid a k c δ+r

theorem leading_width_native {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (KP : 0 < k) (KA : k < a) (CA : c < a) (D : δ < a)
    (Q : leadingMode a k c δ < muVal R a) :
    nuWidth R a (leadingMode a k c δ)=a*(leadingGridExp a k c δ+1) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W := powerWidthIdx_mul hR AA E Q
  rw [K] at W
  exact W.symm.trans (leading_width hR AA E KP KA CA D Q)

theorem LeadingRoom_in_bar {R : Rows} {k c : O} (hR : presents (· ≤ 2) false R)
    {a δ r x : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K : kappaVal R a=a)
    (KP : 0 < k) (KA : k < a) (CA : c < a) (D : δ < a) (H : leadingMode a k c δ ≤ muVal R a) (W : LeadingRoom k c R a δ r)
    (X : x ≤ leadingOffset k c a δ r) :
    nuVal R a (leadingMode a k c δ)+x∈blockJBar R a (leadingMode a k c δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have S := (add_le_add_iff_left (nuVal R a (leadingMode a k c δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR AA E NT
    rw [leading_width_native hR AH E KP KA CA D NT,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 W.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [leadingCrest,leadingOffset,add_assoc] using W.2)⟩

theorem leading_wall_before_next_cell {R : Rows} {k c : O} (hR : presents (· ≤ 2) false R)
    {a δ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KP : 0 < k) (KA : k < a) (CA : c < a) (D : δ < a)
    (H : muVal R a=leadingMode a k c δ) :
    lhVal a < leadingCrest k c R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := ((leading_bounds hR AA E KP KA CA D H.symm).2)
  have Q : liftChart R a (nuVal R a (leadingMode a k c δ)) (a*(leadingGridExp a k c δ+1))=leadingCrest k c R a δ+a := by
    rw [←add_zero (a*(leadingGridExp a k c δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,leadingCrest,leadingGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem leading_higher_all_room {R : Rows} {k c : O} (hR : presents (· ≤ 2) false R)
    {a δ r : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KP : 0 < k) (KA : k < a) (CA : c < a) (D : δ < a)
    (M : leadingMode a k c δ < muVal R a) (R0 : r < a) : LeadingRoom k c R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [leading_width_native hR AH E KP KA CA D M,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

theorem leading_baseline {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (H : LeadingHost k c R δ a) :
    LeadingRoom k c R a δ (lhVal (leadingResid k c δ)) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let r := leadingResid k c δ
  let g := leadingGridExp a k c δ
  let v := nuVal R a (leadingMode a k c δ)
  let p := leadingCrest k c R a δ
  have RA : r < a := leadingResid_lt E KA CA D
  have LR := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  rcases Q.lt_or_eq with NT|TT
  · exact leading_higher_all_room hR AH E KP KA CA D NT LR
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have L := (leading_bounds hR AA E KP KA CA D TT).1
  have J := (chart_adjunction hR AA E V.1.2).2 L
  change liftChart R a v (a*g+r) ≤ lhVal a at J
  rw [lift_mul_add RA,K] at J
  have J' : p+kappaVal R r ≤ lhVal a := J
  refine ⟨LR,?_⟩
  change p+lhVal r ≤ lhVal a
  rcases eq_zero_or_pos r with R0|R0
  · simpa only [R0,kappaVal_zero hR,lhVal_zero,add_zero] using J'
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right _ _)
  obtain ⟨j,Jj⟩ := DP
  have S : R 1 (p+kappaVal R r) (p+lhVal r) := by
    rw [Jj]
    exact (by
      have L := (smallInterval_recurrence hR a1 AA ai j _ _
        (R0.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
        (LR.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (RA.trans AA)).2.1.1
      simpa only [K] using L)
  have H := (kappaVal_spec hR AA).2.1.1
  exact (kappaVal_spec hR AA).2.1.2 ((laws hR).trans
    ((laws hR).between H (V.1.1.trans (le_self_add.trans le_self_add)) J') S)

#print axioms LeadingRoom_in_bar
#print axioms leading_baseline
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerRoom
