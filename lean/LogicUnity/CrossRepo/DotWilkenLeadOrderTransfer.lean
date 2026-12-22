import LogicUnity.CrossRepo.DotWilkenLeadOrderReflect
import LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderTransfer
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenLeadingInnerMode DotWilkenLeadingInnerRoom DotWilkenMixedLeadingGeometry
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenQuaternaryCubeTransfer (LinkedCut linked_room_diagram_copy)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeEpsilonHullArithmetic
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullCoverage
noncomputable section
set_option maxHeartbeats 8500000

theorem grid_tail_lt {a c δ : O} (E : IsEps a) (D : δ < a) :
    ((innerLen c:O)+1)+δ < a := by
  apply principal_of_eps E _ D
  have H : ((innerLen c:O)+1) ≤ 2 := by
    unfold innerLen; split <;> norm_num
  exact H.trans_lt ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))

theorem leading_linked_cut {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c a δ r : O} (H : LeadingHost k c R δ a) (W : LeadingRoom k c R a δ r) :
    LinkedCut R a (leadingMode a k c δ) (leadingOffset k c a δ r) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  exact ⟨Q,LeadingRoom_in_bar hR AH E K ((by norm_num : (0:O) < 2).trans_le K2) KA CA D Q W le_rfl⟩

theorem leading_room_diagram_copy {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c a δ r0 : O} (H : LeadingHost k c R δ a) (W : LeadingRoom k c R a δ r0)
    (S : ∀ z < a,∃ b,z < b ∧ b < a ∧ LeadingHost k c R δ b ∧ LeadingRoom k c R b δ r0)
    (Y : Finset O) (B : ∀ y∈Y,a ≤ y ∧ y ≤ leadingCrest k c R a δ+r0) :
    ∃ b < a,∃ f : O→O,IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b ≤ f y ∧ f y ≤ lhVal b := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have Weight : max k (max c (max δ r0)) < a := max_lt KA (max_lt CA (max_lt D W.1))
  have F : mixExp a k c < nextEps a := mix_lt_next KA CA
  have P : leadingMode a k c δ < nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono
      ((principal_of_eps N) F ((innerAdm_lt E D).trans L))).trans_eq N
  have X : leadingOffset k c a δ r0 < nextEps a := by
    apply principal_of_eps N _ (W.1.trans L)
    apply (epsMult₁₉ N).1 L
    change mixExp a k c+((innerLen c:O)+1)+δ < nextEps a
    rw [add_assoc]
    exact (principal_of_eps N) F ((grid_tail_lt E D).trans L)
  refine linked_room_diagram_copy hR AA E K (fun b=>leadingMode b k c δ) (fun b=>leadingOffset k c b δ r0)
    (leading_linked_cut hR ⟨K2,KA,CA,D,AH,E,Q⟩ W) P X Weight ?_ ?_ Y
    (by intro y Y; simpa only [leadingOffset,leadingCrest,add_assoc] using B y Y)
  · intro b BA WB B
    let SetUp : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
    have KB := (le_max_left k _).trans_lt WB
    have CB := ((le_max_left c _).trans (le_max_right k _)).trans_lt WB
    have DB := (((le_max_left δ r0).trans (le_max_right c _)).trans (le_max_right k _)).trans_lt WB
    have RB := (((le_max_right δ r0).trans (le_max_right c _)).trans (le_max_right k _)).trans_lt WB
    have GX : Linked a b b (mixExp a k c) (mixExp b k c) := by
      unfold mixExp headExp ackExp
      simp only [mul_assoc]
      exact linked_add SetUp (linked_mul_mark SetUp (linked_mul_mark SetUp (linked_const KB)))
        (linked_mul_mark SetUp (linked_const CB))
    refine ⟨linked_opow SetUp (linked_add SetUp GX (linked_const (innerAdm_lt B DB))),?_⟩
    change Linked a b b (a*(mixExp a k c+((innerLen c:O)+1)+δ)+r0)
      (b*(mixExp b k c+((innerLen c:O)+1)+δ)+r0)
    simp only [add_assoc]
    exact linked_add SetUp (linked_mul_mark SetUp (linked_add SetUp GX (linked_const (by simpa only [add_assoc] using grid_tail_lt (c:=c) B DB)))) (linked_const RB)
  · intro z Z
    obtain ⟨b,Zb,BA,HB,WB⟩ := S z Z
    have H0 := HB
    obtain ⟨_,_,_,_,BH,BE,_⟩ := HB
    exact ⟨b,Zb,BA,BE,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH BE,
      leading_linked_cut hR H0 WB⟩

#print axioms leading_room_diagram_copy
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderTransfer
