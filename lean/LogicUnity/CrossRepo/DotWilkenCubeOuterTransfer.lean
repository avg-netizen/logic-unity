import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer
import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenArbitraryBandRoom

/-!
# Copy a finite diagram through the designated post-diagonal cell

The construction specializes `DotWilkenBridgeMixedRoomCopy` to a moving
coefficient. Both occurrences of the base in the exponent rebase.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer
open DotWilkenArbitraryBandRoom DotWilkenMovingCoefficientRaw
open WilkenLocation DotWilkenThirdDiagonalRoom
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




open DotWilkenQuaternaryCubeTransfer (LinkedCut linked_room_diagram_copy)
open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom
open DotWilkenAckermannEndpointRaw (ackExp)

theorem qArb_linked_cut {R : Rows} (hR : presents (·≤2) false R)
    {c a δ r : O} (H : QArbHost c R δ a) (W : QArbRoom c R a δ r) :
    LinkedCut R a (qArbMode c a δ) (qArbOffset c a δ r) := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  exact ⟨Q,QArbRoom_in_bar hR AA E K CP CA D Q W le_rfl⟩

theorem q_arb_room_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {c a δ r0 : O} (H : QArbHost c R δ a) (W : QArbRoom c R a δ r0)
    (S : ∀ z<a,∃ b,z<b ∧ b<a ∧ QArbHost c R δ b ∧ QArbRoom c R b δ r0)
    (Y : Finset O) (B : ∀ y∈Y,a≤y ∧ y≤qArbCrest c R a δ+r0) :
    ∃ b<a,∃ f : O→O,IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have Weight : max c (max δ r0)<a := max_lt CA (max_lt D W.1)
  have F : outerExp a c<nextEps a := (principal_of_eps N)
    ((epsMult₁₉ N).1 L L) ((epsMult₁₉ N).1 L (CA.trans L))
  have P : qArbMode c a δ<nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono
      ((principal_of_eps N) F ((qAdmOffset_lt E D).trans L))).trans_eq N
  have X : qArbOffset c a δ r0<nextEps a :=
    (principal_of_eps N) (outer_tail_grid_lt_next E CA (modeExp_lt E D)) (W.1.trans L)
  refine linked_room_diagram_copy hR AA E K (qArbMode c · δ) (fun b=>qArbOffset c b δ r0)
    (qArb_linked_cut hR ⟨CP,CA,D,AH,E,Q⟩ W) P X Weight ?_ ?_ Y
    (by intro y Y; simpa only [qArbOffset,qArbCrest,add_assoc] using B y Y)
  · intro b BA WB B
    let SetUp : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
    have CB := (le_max_left c _).trans_lt WB
    have DB := ((le_max_left δ r0).trans (le_max_right c _)).trans_lt WB
    have RB := ((le_max_right δ r0).trans (le_max_right c _)).trans_lt WB
    have GX : Linked a b b (outerExp a c) (outerExp b c) :=
      linked_add SetUp (linked_mul_mark SetUp linked_mark) (linked_mul_mark SetUp (linked_const CB))
    exact ⟨linked_opow SetUp (linked_add SetUp GX (linked_const (qAdmOffset_lt B DB))),
      linked_add SetUp (linked_mul_mark SetUp (linked_add SetUp GX (linked_const (modeExp_lt B DB)))) (linked_const RB)⟩
  · intro z Z
    obtain ⟨b,Zb,BA,HB,WB⟩ := S z Z
    exact ⟨b,Zb,BA,HB.2.2.2.2.1,
      HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR HB.2.2.2.1 HB.2.2.2.2.1,
      qArb_linked_cut hR HB WB⟩

#print axioms q_arb_room_diagram_copy
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer
