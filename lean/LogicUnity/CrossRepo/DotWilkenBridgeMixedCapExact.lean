import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapExact
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RelativeKappaWallRecurrence
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapNormalize
open DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapPressure
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 3600000

abbrev SeedsWithin (w : List Tag) : Prop :=
  ∀ t∈w,∀ y∈t.2,0<y ∧ y≤lhVal t.1

def MixedHost (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ mixedIndex a δ≤muVal R a

theorem mixed_excess_has_cofinal_donors {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {u : Tag} {w : List Tag} (UP : 0<u.1) (Desc : descendingWord (u::w))
    (Rank : rankWord R (u::w)) (Seeds : SeedsWithin (u::w))
    (Host : MixedHost R (wordValue (u::w)) a)
    (M : mixedCrest R a (u::w)<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ MixedHost R (wordValue (u::w)) b := by
  intro z Z
  obtain ⟨B,AH,E,Q⟩ := Host
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let g := max (wordValue (u::w)) z
  have gl : g<a := max_lt B Z
  have g1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt gl
  have Lh := (lhVal_lt_kappaVal_of_lt hR g1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (g1.trans AA)) Lh
  have P := (actual_mixed_packet hR AH E UP B Q Seeds V VB).1
  have R := (kappaVal_spec hR AA).2.1.1
  rw [K] at R
  obtain ⟨t,TA,x,X,Packet⟩ := reflect_word_packet hR R M P
  obtain ⟨b,BT,GB,BH,BE,QB⟩ := mixed_word_packet_normalizes hR (word_at_least_omega UP) Desc Rank
    (le_max_left (wordValue (u::w)) z) (g1.trans AA) (TA.trans_le AH) X Packet VR
  exact ⟨b,(le_max_right _ z).trans_lt GB,BT.trans TA,(le_max_left _ z).trans_lt GB,BH,BE,QB⟩

theorem exact_mixed_host_above_floor {R : Rows} (hR : presents (·≤2) false R)
    {a z : O} {u : Tag} {w : List Tag} (UP : 0<u.1) (Desc : descendingWord (u::w))
    (Rank : rankWord R (u::w)) (Seeds : SeedsWithin (u::w))
    (L : IsLeast {b : O | z<b ∧ MixedHost R (wordValue (u::w)) b} a) :
    muVal R a=mixedIndex a (wordValue (u::w)) ∧ lhVal a=mixedCrest R a (u::w) := by
  obtain ⟨ZA,B,AH,E,Q⟩ := L.1
  obtain ⟨_,EL,Strict⟩ := actual_mixed_packet hR AH E UP B Q Seeds ∅ (by simp)
  have No : ¬mixedCrest R a (u::w)<lhVal a := by
    intro Bad
    obtain ⟨b,ZB,BA,Host⟩ := mixed_excess_has_cofinal_donors hR UP Desc Rank Seeds ⟨B,AH,E,Q⟩ Bad z ZA
    exact BA.not_ge (L.2 ⟨ZB,Host⟩)
  exact ⟨(le_of_not_gt (fun J=>No (Strict J))).antisymm Q,(le_of_not_gt No).antisymm EL⟩

theorem mixed_first_host_above_any_floor_exists {R : Rows} (hR : presents (·≤2) false R)
    {z : O} {u : Tag} {w : List Tag} (UP : 0<u.1) (Desc : descendingWord (u::w))
    (Rank : rankWord R (u::w)) (Seeds : SeedsWithin (u::w))
    (WH : wordValue (u::w)<nativeChainIndex 1) (ZH : z<nativeChainIndex 1) :
    ∃ a,IsLeast {b : O | z<b ∧ MixedHost R (wordValue (u::w)) b} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=mixedIndex a (wordValue (u::w)) ∧
      lhVal a=mixedCrest R a (u::w) := by
  let H := nativeChainIndex 1
  obtain ⟨_,E,M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have Q : mixedIndex H (wordValue (u::w))<HeightStopsTerminalCaps.nextEps H :=
    ((isNormal_opow one_lt_omega0).strictMono (cut_exp_lt_next E WH)).trans_eq
      (HeightStopsTerminalCaps.nextEps_isEps H)
  let S := {a : O | z<a ∧ MixedHost R (wordValue (u::w)) a}
  have Hs : H∈S := ⟨ZH,WH,le_rfl,E,Q.le.trans M⟩
  let a := sInf S
  have L : IsLeast S a := isLeast_csInf ⟨H,Hs⟩
  obtain ⟨U,V⟩ := exact_mixed_host_above_floor hR UP Desc Rank Seeds L
  refine ⟨a,L,(L.2 Hs).lt_of_ne ?_,U,V⟩
  intro Eq
  rw [Eq] at U
  exact U.not_gt (Q.trans_le M)

#print axioms mixed_excess_has_cofinal_donors
#print axioms exact_mixed_host_above_floor
#print axioms mixed_first_host_above_any_floor_exists
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapExact
