import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapAll
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedCapPacket DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeRankedCapRaw
open AnswerCoreFirstChainThreshold
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
noncomputable section
set_option maxHeartbeats 4000000

theorem word_has_last_tag {u : Tag} {w : List Tag} : ∃ t∈u::w,t.1=lastRank (u::w) := by
  induction w generalizing u with
  | nil => exact ⟨u,List.mem_cons_self,rfl⟩
  | cons t w IH =>
    obtain ⟨v,V,R⟩ := IH (u:=t)
    exact ⟨v,List.mem_cons_of_mem _ V,R⟩

theorem logend_word_value {u : Tag} {w : List Tag} (D : descendingWord (u::w)) :
    logend (wordValue (u::w))=lastRank (u::w) := by
  suffices ∃ j,wordValue (u::w)=(ω:O)^lastRank (u::w)*(j+1) by
    obtain ⟨j,J⟩ := this
    exact logend_eq_of_last_power J
  induction w generalizing u with
  | nil => exact ⟨0,by simp [wordValue,lastRank]⟩
  | cons t w IH =>
    obtain ⟨Hd,Tl⟩ := List.pairwise_cons.1 D
    obtain ⟨j,J⟩ := IH Tl
    obtain ⟨p,P,F⟩ := word_has_last_tag (u:=t) (w:=w)
    have L : lastRank (t::w)≤u.1 := F ▸ Hd p P
    obtain ⟨k,K⟩ := opow_dvd_opow (ω:O) L
    exact ⟨k+j,by rw [wordValue,J,lastRank,K,←mul_add,add_assoc]⟩

def mixedWall (R : Rows) (a δ : O) : O :=
  mixedPoint R a (mixedIndex a δ) δ (logend δ)

theorem exact_first_native_host_for_every_mixed_coefficient {R : Rows} (hR : presents (·≤2) false R)
    {δ z : O} (W : ω≤δ) (DH : δ<nativeChainIndex 1) (ZH : z<nativeChainIndex 1) :
    ∃ a,IsLeast {b : O | z<b ∧ MixedHost R δ b} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=mixedIndex a δ ∧ lhVal a=mixedWall R a δ := by
  obtain ⟨u,w,UP,V,Desc,Rank,Seeds⟩ := canonical_marked_word hR W (DH.trans (nativeChainIndex_lt_A 1))
  obtain ⟨a,L,AH,M,EL⟩ := mixed_first_host_above_any_floor_exists hR UP Desc Rank Seeds (V.trans_lt DH) ZH
  have Wall : mixedCrest R a (u::w)=mixedWall R a δ := by
    unfold mixedCrest mixedWall
    rw [←logend_word_value Desc,V]
  exact ⟨a,V ▸ L,AH,V ▸ M,EL.trans Wall⟩

theorem exact_mixed_hosts_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (DH : δ<nativeChainIndex 1) :
    ∀ z<nativeChainIndex 1,∃ a,z<a ∧ δ<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      muVal R a=mixedIndex a δ ∧ lhVal a=mixedWall R a δ := by
  intro z Z
  obtain ⟨a,L,AH,M,EL⟩ := exact_first_native_host_for_every_mixed_coefficient hR W DH Z
  exact ⟨a,L.1.1,L.1.2.1,AH,L.1.2.2.2.1,M,EL⟩

theorem exact_mixed_first_host_monotone {R : Rows} {δ γ z a b : O} (L : δ<γ)
    (A : IsLeast {x : O | z<x ∧ MixedHost R δ x} a)
    (B : IsLeast {x : O | z<x ∧ MixedHost R γ x} b)
    (U : muVal R a=mixedIndex a δ) :
    a<b := by
  obtain ⟨Z,G,BH,E,Q⟩ := B.1
  have X : mixedIndex b δ<mixedIndex b γ :=
    (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left (b*ω)).2 L)
  have T := A.2 ⟨Z,L.trans G,BH,E,X.le.trans Q⟩
  rcases T.lt_or_eq with T|rfl
  · exact T
  · exact False.elim ((X.trans_le Q).not_ge U.le)

#print axioms logend_word_value
#print axioms exact_first_native_host_for_every_mixed_coefficient
#print axioms exact_mixed_hosts_cofinal
#print axioms exact_mixed_first_host_monotone
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapAll
