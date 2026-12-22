import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenArbitraryBandClimb
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandCopy DotWilkenArbitraryBandClimb DotWilkenMovingCoefficientRaw DotWilkenMovingCoefficientCaps
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalBoundary
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000


open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)

open DotWilkenCubeOuterRaw DotWilkenCubeOuterCaps DotWilkenCubeOuterRoom
def QOuterHost (c : O) (R : Rows) (a : O) : Prop :=
  0<c ∧ c<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^outerExp a c≤muVal R a

theorem qArbMode_strict (c a : O) : StrictMono (qArbMode c a) := by
  have F : StrictMono (qAdmOffset c) := by
    intro x y H
    unfold qAdmOffset
    split
    · have P := (mode_strict a) H
      change (ω:O)^(diagonalExp a+modeExp x)<(ω:O)^(diagonalExp a+modeExp y) at P
      exact (add_lt_add_iff_left _).1 ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 P)
    · exact H
  exact (isNormal_opow one_lt_omega0).strictMono.comp ((isNormal_add_right _).strictMono.comp F)

theorem qArbMode_next {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    qArbMode c a (δ+1)≤muVal R a ↔ qArbMode c a δ<muVal R a := by
  refine ⟨((qArbMode_strict c a) (lt_add_one δ)).trans_le,?_⟩
  intro S
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have X : qArbExp c a δ<e := F.lt_iff_lt.1 (S.trans_eq M)
  have Y : qAdmOffset c (δ+1)=qAdmOffset c δ+1 := by
    unfold qAdmOffset
    split
    · rw [exp_succ]
    · rfl
  rw [qArbMode,qArbExp,Y,←add_assoc,M]
  exact F.monotone (add_one_le_of_lt X)

theorem q_arb_base_iff {R : Rows} (hR : presents (·≤2) false R) {a c : O} :
    QArbHost c R 0 a ↔ QOuterHost c R a := by
  constructor
  · rintro ⟨CP,CA,_,AH,E,Q⟩
    exact ⟨CP,CA,AH,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q⟩
  · rintro ⟨CP,CA,AH,E,Q⟩
    refine ⟨CP,CA,(one_lt_of_eps E).pos,AH,E,?_⟩
    rcases eq_zero_or_pos (logend c) with Z|Z
    · have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
      have W := cube_outer_base_raw_eq E CP CA
      have Lt : (ω:O)^outerExp a c<muVal R a := Q.lt_of_ne fun Eq=>
        (terminal_limit_no_successor_grid hR AA E (outer_exp_limit E CP) Eq)
          ⟨_,by rw [W,Z,add_zero]⟩
      obtain ⟨e,_,M⟩ := muVal_exists_opow hR AA E
      let F := (isNormal_opow one_lt_omega0).strictMono
      rw [qArbMode,qArbExp,qAdmOffset,if_pos Z,modeExp,if_pos omega0_pos,zero_add,M]
      exact F.monotone (add_one_le_of_lt (F.lt_iff_lt.1 (Lt.trans_eq M)))
    · simpa only [qArbMode,qArbExp,qAdmOffset,if_neg Z.ne',add_zero] using Q


#print axioms q_arb_base_iff
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
