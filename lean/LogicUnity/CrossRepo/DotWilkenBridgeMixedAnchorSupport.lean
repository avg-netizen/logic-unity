import LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorTemplate
import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomDemand

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorSupport
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapDivisibility DotWilkenBridgeMixedCapWord
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapPacket DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeMixedAnchorTemplate
open DotWilkenBridgeStackedRoofSyntax (RoofPredicate Transports)
open DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeVariableRoofGeometry (WeakBare)
open DotWilkenBridgeMixedRoomNormalize
open RnDepthTwo (Ex)
noncomputable section
set_option maxHeartbeats 5000000

theorem mark_room_packet_support {R : Rows}
    {t x : O} {w : List Tag} {Y Z : Finset O}
    (NE : w≠[]) (J : MarkRoomPacket R w Y Z x t) :
    ∃ D : Finset O,x∈D ∧ t∈D ∧ (∀ p∈D,x≤p ∧ p≤t) ∧
      (∀ f : O→O,IsCovering R D f→MarkRoomPacket R w Y Z (f x) (f t)) ∧
      (∀ R' f,CrossCover R R' D f→WeakBare R' (f x) (f t)) := by
  obtain ⟨y,z,s,d,p,F,W,RT,⟨f,FY,BY⟩,g,G,Q⟩ := J
  have xd := F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))
  have xp := xd.trans (mark_read_gives_grid NE W).1
  obtain ⟨U,UX,UD,UT,UP,UB,M⟩ := mark_read_support xd.le W
  let D : Finset O := {y,z,s}
  let S := ((D ∪ U) ∪ Z.image g) ∪ Y.image f
  have incl {p : O} (P : p∈U) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ P))
  have inclD {p : O} (P : p∈D) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ P))
  have memx := incl UX
  have memy : y∈S := inclD (by simp [D])
  have memz : z∈S := inclD (by simp [D])
  have mems : s∈S := inclD (by simp [D])
  have memd := incl UD
  have memp := incl (UP NE)
  have memt := incl UT
  have gS (u) (U : u∈Z) : g u∈S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have fS (u) (U : u∈Y) : f u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  refine ⟨S,memx,memt,?_,?_,?_⟩
  · intro u U0
    simp only [S,Finset.mem_union,Finset.mem_image] at U0
    rcases U0 with (((U0|U0)|⟨u,U0,rfl⟩)|⟨u,U0,rfl⟩)
    · simp only [D,Finset.mem_insert,Finset.mem_singleton] at U0
      have D0 := (UB _ UD).2
      have S1 := F.2.2.2.1.le.trans D0
      have Z1 := F.2.2.1.le.trans S1
      have Y1 := F.2.1.le.trans Z1
      rcases U0 with rfl|rfl|rfl
      · exact ⟨F.1.le,Y1⟩
      · exact ⟨(F.1.trans F.2.1).le,Z1⟩
      · exact ⟨(F.1.trans (F.2.1.trans F.2.2.1)).le,S1⟩
    · exact UB _ U0
    · exact ⟨(Q _ U0).1.le,(Q _ U0).2⟩
    · exact ⟨xp.le.trans (BY _ U0).1.le,(BY _ U0).2⟩
  · intro h C
    have N {u v : O} (U : u∈S) (V : v∈S) (L : u≤v) : h u≤h v := by
      rcases L.lt_or_eq with J|rfl
      · exact (C.1 _ U _ V J).le
      · exact le_rfl
    have Compose {V : Finset O} {k : O→O} (F : SeedMap R V k) (KV : ∀ u∈V,k u∈S) :
        SeedMap R V (h∘k) := ⟨
      (fun u U v V J=>C.1 _ (KV u U) _ (KV v V) (F.1 u U v V J)),
      (fun u U v V J L=>C.2.1 _ (KV u U) _ (KV v V) (F.2.1 u U v V J L)),
      (fun u U v V J L=>C.2.2 _ (KV u U) _ (KV v V) (F.2.2 u U v V J L))⟩
    refine ⟨h y,h z,h s,h d,h p,?_,
      M h ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
        (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
        (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩,
      C.2.1 _ memx _ memt RT,⟨h∘f,Compose FY fS,
        (fun u U=>⟨C.1 _ memp _ (fS u U) (BY u U).1,N (fS u U) memt (BY u U).2⟩)⟩,
      h∘g,Compose G gS,fun u U=>⟨C.1 _ memx _ (gS u U) (Q u U).1,N (gS u U) memt (Q u U).2⟩⟩
    exact ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
        C.1 _ mems _ memd F.2.2.2.1,C.2.2 _ memx _ memy F.2.2.2.2.1,
        C.2.2 _ memx _ memz F.2.2.2.2.2.1,C.2.2 _ memx _ memd F.2.2.2.2.2.2.1,
        C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩

  · intro R' h C
    have ST : s≤t := F.2.2.2.1.le.trans (word_read_start_le (mark_read_to_word W))
    have Smap : h s≤h t := by
      rcases ST.lt_or_eq with L|rfl
      · exact (C.1 _ mems _ memt L).le
      · exact le_rfl
    exact ⟨h y,h z,h s,
      ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
        C.2.2 _ memx _ memy F.2.2.2.2.1,C.2.2 _ memx _ memz F.2.2.2.2.2.1,
        C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩,Smap,C.2.1 _ memx _ memt RT⟩

theorem marked_room_roof_bare {R : Rows} {w : List Tag} {Y Z : Finset O} {x e : O}
    (H : MarkRoomPacket R w Y Z x e) : WeakBare R x e := by
  obtain ⟨y,z,s,d,p,F,Read,RT,_,_⟩ := H
  exact ⟨y,z,s,⟨F.1,F.2.1,F.2.2.1,F.2.2.2.2.1,F.2.2.2.2.2.1,F.2.2.2.2.2.2.2⟩,
    F.2.2.2.1.le.trans (word_read_start_le (mark_read_to_word Read)),RT⟩

theorem sampled_room_roof {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} {Y Z : Finset O} {x e : O} (N : w≠[]) (H : MarkRoomPacket R w Y Z x e) :
    ∃ P : RoofPredicate,(∀ R,Ex R (P R)) ∧ Transports P ∧ P R x e ∧
      (∀ l t,P R l t→MarkRoomPacket R w Y Z l t) ∧
      ∀ R' l t,P R' l t→WeakBare R' l t := by
  obtain ⟨D,X,E,B,M,Bare⟩ := mark_room_packet_support N H
  obtain ⟨P,XP,TP,PV,Map⟩ := sampled_roof_has_cross_cover hR X E B
  refine ⟨P,XP,TP,PV,?_,?_⟩
  · intro l t U
    obtain ⟨f,FX,FE,C⟩ := Map R l t U
    simpa only [FX,FE] using M f (show IsCovering R D f from C)
  · intro R' l t U
    obtain ⟨f,FX,FE,C⟩ := Map R' l t U
    simpa only [FX,FE] using Bare R' f C

#print axioms mark_room_packet_support
#print axioms marked_room_roof_bare
#print axioms sampled_room_roof
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorSupport
