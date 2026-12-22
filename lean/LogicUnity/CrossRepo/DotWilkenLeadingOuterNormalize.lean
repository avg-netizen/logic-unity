import LogicUnity.CrossRepo.DotWilkenLeadingOuterPrefix

namespace LogicUnity.CrossRepo.DotWilkenLeadingOuterNormalize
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
open DotWilkenSuccessorOuterWide
open DotWilkenSuccessorOuterPrefix (wide_read_bounds)
open DotWilkenLeadingOuterPrefix DotWilkenLeadingOuterRead DotWilkenLeadingOuterCell
noncomputable section
set_option maxHeartbeats 8000000

def GuardedLeadingOuter (R : Rows) (w z : List Tag) (Z : Finset O) (x p t : O) : Prop :=
  LeadingOuterPrefix R w z x p t ∧ ∃ g : O→O,SeedMap R Z g ∧ ∀ y∈Z,x < g y ∧ g y ≤ t

theorem guarded_leading_outer_support {R : Rows} {w z : List Tag} {Z : Finset O} {x p t : O}
    (N : w≠[]) (NZ : z≠[]) (H : GuardedLeadingOuter R w z Z x p t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→GuardedLeadingOuter R w z Z (f x) (f p) (f t) := by
  obtain ⟨P,g,G,L⟩ := H
  obtain ⟨U,X,J,T,B,M⟩ := leading_outer_support N NZ P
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

theorem guarded_leading_outer_actual {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c ξ t : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a) (CA : c < a)
    (Q : ξ ≤ muVal R a) (B : t∈blockJBar R a ξ) (H : mixedCellTop R a ξ k c ≤ t)
    {u v : Tag} {w z : List Tag} (WK : wordValue (u::w)=k) (WC : wordValue (v::z)=c)
    (SK : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1)
    (SC : ∀ t∈v::z,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1)
    {Z : Finset O} (ZB : ∀ z∈Z,0 < z ∧ z < a) :
    GuardedLeadingOuter R (u::w) (v::z) Z (nuVal R a ξ) (mixedOuterNext R a ξ k c) t := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let x := nuVal R a ξ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣x := (congrArg (fun k : O=>k∣x) K).mp V.2.1
  refine ⟨leading_outer_actual hR AH E KA CA Q B H WK WC SK SC,(x+·),
    shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  intro z U
  have A0 : a ≤ a*(mixExp a k c+1) := by
    simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 (lt_add_one (mixExp a k c)).bot_lt) a
  exact ⟨lt_add_of_pos_right _ (ZB z U).1,
    (((add_le_add_iff_left _).2 ((ZB z U).2.le.trans A0)).trans le_self_add).trans H⟩

theorem guarded_leading_outer_normalizes {R : Rows} (hR : presents (· ≤ 2) false R)
    {w z : List Tag} (N : w≠[]) (NZ : z≠[]) (Desc : descendingWord w) (DZ : descendingWord z) (Rank : rankWord R w) (RZ : rankWord R z)
    {guard k c x p t : O} (WK : wordValue w=k) (WC : wordValue z=c) (K2 : (2:O) ≤ k) (KG : k ≤ guard) (CG : c ≤ guard)
    (Exps : ∀ u∈w,u.1 ≤ guard) (EZ : ∀ u∈z,u.1 ≤ guard) (GA : guard+1 < A) (TH : t < nativeChainIndex 1) (X : 0 < x)
    {Z : Finset O} (H : GuardedLeadingOuter R w z Z x p t) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b < t,guard < b ∧ ∃ ξ ≤ muVal R b,IsEps b ∧ (ω:O)^mixExp b k c ≤ muVal R b ∧
      (muVal R b < (ω:O)^mixExp b k (c+1)→
        ∃ f : O→O, f x=nuVal R b ξ ∧ mixedOuterNext R b ξ k c ≤ f p ∧ f t ≤ lhVal b) := by
  obtain ⟨P,g,G,GB⟩ := H
  obtain ⟨XP',PT,RP,RT⟩ := leading_outer_bounds N NZ P
  have P0 := P
  obtain ⟨s0,P,Read0⟩ := P
  obtain ⟨s,S,C,Read,Reach⟩ := P
  obtain ⟨y,z0,h,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR TH X (show GridFan R x y z0 h 0 d from F)
    ((DE.trans ES).le.trans ((leading_read_bounds N Read).1.le.trans ((wide_read_bounds NZ Read0).1.le.trans PT))) RT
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
  obtain ⟨U,_,_,_,Bounds,Map⟩ := leading_outer_support N NZ P0
  have P' : LeadingOuterPrefix R w z v (p-l) (t-l) := by
    rw [show v=x-l from W.start]
    exact Map (·-l) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Low,Anchor⟩ := leading_outer_threshold hR BH E W.phase.2.2 W.admitted W.endpoint N NZ Desc DZ Rank RZ
    (fun u U=>(Exps u U).trans_lt Gbound) (fun u U=>(EZ u U).trans_lt Gbound) WK WC K2
      (KG.trans_lt Gbound) (CG.trans_lt Gbound) P'
  exact ⟨b,W.base_lt,Gbound,W.ξ,W.admitted,E,Low,fun Sm=>⟨(·-l),W.start.symm,Anchor Sm,W.endpoint⟩⟩

#print axioms guarded_leading_outer_actual
#print axioms guarded_leading_outer_support
#print axioms guarded_leading_outer_normalizes
end
end LogicUnity.CrossRepo.DotWilkenLeadingOuterNormalize
