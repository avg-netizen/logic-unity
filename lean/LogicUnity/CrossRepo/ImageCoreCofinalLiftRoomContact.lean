import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosedBarrier

/-!
# Terminal profiles detected by a fixed positive interval diagram

RoomContact G x means that cofinally many true triples at x
have a positive copy of G between their first two labels.
The heads must pass the prescribed terminal tests at x.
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


def RoomContact (G : Finset Ω) (x : Ω) :=
  ∀ L : Finset Ω, (∀ t ∈ L, t < x) →
    ∃ y r, Fact [y,r,x] 1 ∧ FitsClosed G y r ∧ (∀ t ∈ L, t < y) ∧ Tests L x y

theorem FirstClosedRoom.no_contact (v : FirstClosedRoom d b x G F) :
    ¬ RoomContact G x := by
  intro h
  obtain ⟨p,j⟩ := v.prev
  obtain ⟨y,r,k,t,w,u⟩ := h (insert p F) (fun _ i =>
    ((Finset.mem_insert.mp i).elim (fun e => e.trans_lt j.1) (v.low _)).trans_le v.above)
  have by' : b ≤ y := le_of_not_gt fun z => j.2 (w _ (Finset.mem_insert_self _ _)) z
  have q : Tests F d y :=
    fun _ _ a => u.subset (Finset.subset_insert _ _) _ _ (v.test _ _ a)
  exact ((triple_shape k).1.trans (triple_shape k).2).not_ge (v.least _ by' q ⟨r,⟨x,k⟩,t⟩)

def InsideTriple (G H A : Finset Ω) :=
  ∃ y ∈ A, ∃ r ∈ A, ∃ z ∈ H, z ∉ A ∧ Fact [y,r,z] 1 ∧
    ∃ f : Ω → Ω, (∀ t ∈ G, y ≤ f t ∧ f t ≤ r ∧ f t ∈ A) ∧
      (∀ a ∈ G, ∀ b ∈ G, a < b → f a < f b) ∧
      ∀ zs l, (∀ a ∈ zs, a ∈ G) → Fact zs l → Fact (zs.map f) l

theorem InsideTriple.through (s : InsideTriple G H A) : Through H A := by
  obtain ⟨y,i,r,j,z,k,u,h,_⟩ := s
  exact ⟨y,i,r,j,z,k,u,h⟩

theorem InsideTriple.contact (s : InsideTriple G H A) (v : Echo x H A) :
    RoomContact G x := by
  intro F low
  obtain ⟨y,i,r,j,z,k,u,h,f,b,m,t⟩ := s
  obtain ⟨g,w⟩ := v F low
  have sy (a) (e : a ∈ G) := (b _ e).2.2
  refine ⟨g y,g r,w.endrow [y,r] 1 (by simp [i,j]) z k u h,?_,w.high _ i,w.test _ i⟩
  refine ⟨g ∘ f,fun _ a => ⟨?_,?_⟩,
    fun _ a _ c l => w.strict _ (sy _ a) _ (sy _ c) (m _ a _ c l),?_⟩
  · exact (b _ a).1.lt_or_eq.elim (fun l => (w.strict _ i _ (sy _ a) l).le)
      (fun l => (congrArg g l).le)
  · exact (b _ a).2.1.lt_or_eq.elim (fun l => (w.strict _ (sy _ a) _ j l).le)
      (fun l => (congrArg g l).le)
  intro xs n a e
  rw [← List.map_map]
  apply w.positive _ _ _ (t _ _ a e)
  intro p ip
  obtain ⟨o,q,rfl⟩ := List.mem_map.mp ip
  exact sy _ (a _ q)

theorem FirstClosedRoom.omits (v : FirstClosedRoom d b x G F)
    (t : InsideTriple G H A) : ¬Echo x H A := fun e => v.no_contact (t.contact e)

theorem RoomTriple.contact (u : RoomTriple G x z) (k : Pin x z) : RoomContact G x := by
  obtain ⟨y,r,l,h,f,b,m,t⟩ := u
  let A := RoomSet y r G f
  let H := insert z A
  have q := closed_pinned (show Pin y r from ⟨z,h⟩) b
  have top : z ∈ H := Finset.mem_insert_self ..
  have low (a) (i : a ∈ A) : x ≤ a ∧ a < z :=
    ⟨l.trans (q.high _ i),(q.range.2 _ i).2.trans_lt (triple_shape h).2⟩
  have e : Echo x H A := by
    have hi (a) (i : a ∈ H) : x ≤ a ∧ a ≤ z := by
      rcases Finset.mem_insert.mp i with v|v
      · rw [v];exact ⟨k.lt.le,le_rfl⟩
      exact ⟨(low _ v).1,(low _ v).2.le⟩
    have eq : H.erase z = A := Finset.erase_insert (fun i => (low _ i).2.false)
    exact eq ▸ k.echo hi
  apply InsideTriple.contact _ e
  exact ⟨y,q.start,r,q.range.1,z,top,fun i => (low _ i).2.false,h,f,
    fun _ i => ⟨(b _ i).1,(b _ i).2,Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i))⟩,m,t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.no_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.InsideTriple.contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.omits
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RoomTriple.contact

