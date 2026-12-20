import LogicUnity.CrossRepo.ImageCoreCofinalLiftUniversalGuard

/-!
# The part of a terminal profile measured by room contact

For a fixed finite G the witness needs at most three additional
labels. The two extra proper labels bound the copy of G and
the final label is the point of contact.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


theorem room_trace (h : Fact [a,b,x] 1) (j : FitsClosed G a b)
    (low : ∀ z ∈ F, z < a) (k : Tests F x a) :
    ∃ A : Finset Ω, (insert x A).card ≤ G.card+3 ∧ InsideTriple G (insert x A) A ∧
      Trace x (insert x A) A F id := by
  obtain ⟨f,l,m,u⟩ := j
  let A := RoomSet a b G f
  have p : Pin a b := ⟨_,h⟩
  have e := closed_pinned p l
  have lim (y) (i : y ∈ A) : a ≤ y ∧ y ≤ b := e.range.2 _ i
  have lt (y) (i : y ∈ A) := (lim _ i).2.trans_lt (triple_shape h).2
  refine ⟨A,?_,?_,?_⟩
  · unfold A RoomSet
    have := Finset.card_insert_le x (insert a (insert b (G.image f)))
    have := Finset.card_insert_le a (insert b (G.image f))
    have := Finset.card_insert_le b (G.image f)
    have : (G.image f).card ≤ G.card := Finset.card_image_le
    omega
  · refine ⟨a,e.start,b,e.range.1,x,Finset.mem_insert_self ..,fun i => (lt _ i).false,
      h,f,fun _ i => ⟨(l _ i).1,(l _ i).2,?_⟩,m,u⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i))
  refine ⟨fun _ _ _ _ => id,lt,fun _ i _ j => (low _ j).trans_le (lim _ i).1,?_,
    fun _ _ _ h => by rwa [List.map_id],?_⟩
  · intro y i xs n w
    exact ⟨w.1,lift_fact (p.reach.trim (lim _ i).1 (lim _ i).2) (k _ _ w).2⟩
  intro xs l _ z i j h
  have m := (Finset.mem_insert.mp i).resolve_right j
  rwa [List.map_id,← m]

theorem RoomContact.table (v : RoomContact G x) :
    ∃ A : Finset Ω, (insert x A).card ≤ G.card+3 ∧ InsideTriple G (insert x A) A ∧
      Echo x (insert x A) A := by
  obtain ⟨F,k⟩ := universal_guard x (G.card+3)
  obtain ⟨a,b,h,j,l,u⟩ := v F k.1
  obtain ⟨A,n,i,t⟩ := room_trace h j l u
  exact ⟨A,n,i,k.2 _ _ n (Finset.subset_insert ..) _ t⟩

theorem room_contact_iff :
    RoomContact G x ↔ ∃ H A : Finset Ω, H.card ≤ G.card+3 ∧ A ⊆ H ∧
      InsideTriple G H A ∧ Echo x H A := by
  refine ⟨fun v => ?_,fun ⟨_,_,_,_,h,t⟩ => h.contact t⟩
  obtain ⟨A,n,i,t⟩ := v.table
  exact ⟨_,A,n,Finset.subset_insert ..,i,t⟩

theorem TraceLe.room_contact (v : TraceLe x y) (k : RoomContact G x) :
    RoomContact G y := by
  obtain ⟨_,_,_,s,i,t⟩ := room_contact_iff.mp k
  exact i.contact (v _ _ s i.through t)

theorem FirstClosedRoom.separated (v : FirstClosedRoom d b x G F)
    (k : RoomContact G d) :
    ∃ H A : Finset Ω, H.card ≤ G.card+3 ∧ A ⊆ H ∧ Through H A ∧
      Echo d H A ∧ ¬Echo x H A := by
  obtain ⟨H,A,n,s,i,t⟩ := room_contact_iff.mp k
  exact ⟨H,A,n,s,i.through,t,v.omits i⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RoomContact.table
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.room_contact_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TraceLe.room_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.separated

