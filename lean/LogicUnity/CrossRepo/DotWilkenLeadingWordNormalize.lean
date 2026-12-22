import LogicUnity.CrossRepo.DotWilkenLeadingWordPrefix

namespace LogicUnity.CrossRepo.DotWilkenLeadingWordNormalize
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenLeadingWordPrefix DotWilkenLeadingWordPattern
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingCell
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeUniformRestartFan (GridFan)
open DotWilkenBridgeLimitWeakNormalize (normalized_layer_fan)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeRankedCapRaw
open WilkenLocation
noncomputable section
set_option maxHeartbeats 8000000

def GuardedLeading (R : Rows) (w : List Tag) (Z : Finset O) (x p t : O) : Prop :=
  LeadingPrefix R w x p t ∧ ∃ g : O→O,SeedMap R Z g ∧ ∀ y∈Z,x < g y ∧ g y ≤ t

theorem guarded_leading_support {R : Rows} {w : List Tag} {Z : Finset O} {x p t : O}
    (N : w≠[]) (H : GuardedLeading R w Z x p t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→GuardedLeading R w Z (f x) (f p) (f t) := by
  obtain ⟨P,g,G,L⟩ := H
  obtain ⟨U,X,J,T,B,M⟩ := leading_prefix_support N P
  let S := U∪Z.image g
  have i {y} (Y : y∈U) : y∈S := Finset.mem_union_left _ Y
  have k (y) (Y : y∈Z) : g y∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ Y)
  refine ⟨S,i X,i J,i T,?_,?_⟩
  · intro y Y
    rcases Finset.mem_union.1 Y with Y|Y
    · exact B _ Y
    · obtain ⟨u,V,rfl⟩ := Finset.mem_image.1 Y
      exact ⟨(L _ V).1.le,(L _ V).2⟩
  · intro f F
    exact ⟨M f (cover_restrict F (fun _ Y=>i Y)),f∘g,cover_compose_seed F G k,
      fun y Y=>⟨F.1 _ (i X) _ (k y Y) (L y Y).1,cover_mono_le F (k y Y) (i T) (L y Y).2⟩⟩

theorem guarded_leading_actual {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ t : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a)
    (Q : ξ ≤ muVal R a) (B : t∈blockJBar R a ξ) (H : leadCellTop R a ξ k ≤ t)
    {u : Tag} {w : List Tag} (T : wordValue (u::w)=k)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1)
    {Z : Finset O} (ZB : ∀ z∈Z,0 < z ∧ z < a) :
    GuardedLeading R (u::w) Z (nuVal R a ξ) (leadCellLast R a ξ k) t := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣v := (congrArg (fun x : O=>x∣v) K).mp V.2.1
  refine ⟨leading_prefix_actual hR AH E KA Q B H T Seeds, (v+·),
    shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  intro z U
  have Kp : 0 < k := (word_value_nonzero (List.cons_ne_nil _ _)).trans_eq T
  have P : 0 < headExp a k := mul_pos (mul_pos a1.pos a1.pos) Kp
  have A0 : a ≤ a*(headExp a k+2) := by
    simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 (P.trans_le le_self_add)) a
  exact ⟨lt_add_of_pos_right _ (ZB z U).1,
    (((add_le_add_iff_left _).2 ((ZB z U).2.le.trans A0)).trans le_self_add).trans H⟩

theorem guarded_leading_normalizes {R : Rows} (hR : presents (· ≤ 2) false R)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    {guard k x p t : O} (WC : wordValue w=k) (KP : 0 < k) (KG : k ≤ guard)
    (Exps : ∀ u∈w,u.1 ≤ guard) (GA : guard+1 < A) (TH : t < nativeChainIndex 1) (X : 0 < x)
    {Z : Finset O} (H : GuardedLeading R w Z x p t) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b < t,guard < b ∧ ∃ ξ ≤ muVal R b,IsEps b ∧ (ω:O)^headExp b k ≤ muVal R b ∧
      (muVal R b < (ω:O)^headExp b (k+1)→
        ∃ f : O→O, f x=nuVal R b ξ ∧ leadCellLast R b ξ k ≤ f p ∧ f t ≤ lhVal b) := by
  obtain ⟨P,g,G,GB⟩ := H
  obtain ⟨XP',PT,RP,RT⟩ := leading_prefix_bounds N P
  have P0 := P
  obtain ⟨s,S,C,Read,Reach⟩ := P
  obtain ⟨y,z,h,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR TH X (show GridFan R x y z h 0 d from F)
    ((DE.trans ES).le.trans ((leading_read_bounds N Read).1.le.trans PT)) RT
  let b := W.a
  let v := nuVal R b W.ξ
  let l := W.shift
  let L := W.local_iso
  have BH : b ≤ nativeChainIndex 1 := (W.base_lt.trans TH).le
  have E := W.phase.2.1
  have XP := XP'.le
  have XT := XP.trans PT
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0 < g u-l := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-l ≤ t-l := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard < b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans W.endpoint)
  obtain ⟨U,_,_,_,Bounds,Map⟩ := leading_prefix_support N P0
  have P' : LeadingPrefix R w v (p-l) (t-l) := by
    rw [show v=x-l from W.start]
    exact Map (·-l) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Low,Anchor⟩ := leading_prefix_threshold hR BH E W.phase.2.2 W.admitted W.endpoint N Desc Rank
    (fun u U=>(Exps u U).trans_lt Gbound) WC KP (KG.trans_lt Gbound) P'
  exact ⟨b,W.base_lt,Gbound,W.ξ,W.admitted,E,Low,fun Sm=>⟨(·-l),W.start.symm,Anchor Sm,W.endpoint⟩⟩

#print axioms guarded_leading_actual
#print axioms guarded_leading_support
#print axioms guarded_leading_normalizes
end
end LogicUnity.CrossRepo.DotWilkenLeadingWordNormalize
