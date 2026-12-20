import LogicUnity.CrossRepo.ImageCoreCofinalLiftCut

/-!
# Earlier cuts carrying a prescribed finite positive diagram

Whenever a finite diagram fits strictly before a pivot pinned
from D, it also fits strictly before a pivot pinned from an
earlier cut selected above any guard. The cut passes all the
given low tests. The pivot is forced to be the last possible
one in the entire stopped component.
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


theorem Fits.map {w : Ω} (v : Fits G a b) (z : Ω) (r : Ω → Ω)
    (k : ∀ x, a ≤ x → x < b → z ≤ r x ∧ r x < w)
    (u : ∀ x y, a ≤ x → x < y → y < b → r x < r y)
    (t : ∀ xs l, (∀ x ∈ xs, a ≤ x ∧ x < b) → Fact xs l → Fact (xs.map r) l) : Fits G z w := by
  obtain ⟨f,j,m,h⟩ := v
  refine ⟨r ∘ f,fun _ i => k _ (j _ i).1 (j _ i).2,fun _ i _ v l =>
    u _ _ (j _ i).1 (m _ i _ v l) (j _ v).2,?_⟩
  intro xs n a b
  rw [← List.map_map]
  apply t _ _ _ (h _ _ a b)
  intro x i
  obtain ⟨y,jy,rfl⟩ := List.mem_map.mp i
  exact j _ (a _ jy)

def RoomSet (x q : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  insert x (insert q (G.image f))

theorem room_pinned (t : Pin x q) (lim : ∀ z ∈ G, x ≤ f z ∧ f z < q) :
    PinnedTop x (RoomSet x q G f) q := by
  refine ⟨Finset.mem_insert_self _ _,⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),?_⟩,t⟩
  intro z i
  rcases Finset.mem_insert.mp i with a|a
  · rw [a]; exact ⟨le_rfl,t.lt.le⟩
  rcases Finset.mem_insert.mp a with m|m
  · rw [m]; exact ⟨t.lt.le,le_rfl⟩
  obtain ⟨u,j,rfl⟩ := Finset.mem_image.mp m
  exact ⟨(lim _ j).1,(lim _ j).2.le⟩

theorem room_image (t : Pin x q) (lim : ∀ z ∈ G, x ≤ f z ∧ f z < q)
    (m : ∀ a ∈ G, ∀ b ∈ G, a < b → f a < f b)
    (u : ∀ xs l, (∀ z ∈ xs, z ∈ G) → Fact xs l → Fact (xs.map f) l)
    (j : Rooted x (RoomSet x q G f) g) : PinRoom G (g x) := by
  let A := RoomSet x q G f
  have b := room_pinned t lim
  have sub (z) (i : z ∈ G) : f z ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f i))
  refine ⟨g q,j.2 _ b.range.1 t,g ∘ f,fun _ i => ⟨(b.last j _ (sub _ i)).1,
    j.1.1 _ (sub _ i) _ b.range.1 (lim _ i).2⟩,
    fun _ i _ h l => j.1.1 _ (sub _ i) _ (sub _ h) (m _ i _ h l),?_⟩
  intro xs n s a
  rw [← List.map_map]
  apply j.1.2.2 _ _ _ (u _ _ s a)
  intro z i
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp i
  exact sub _ (s _ r)

structure FirstRoom (d b x : Ω) (G F : Finset Ω) : Prop where
  stop : Stopped b
  prev : ∃ a, a ⋖ b
  low : ∀ z ∈ F, z < b
  above : b ≤ x
  test : Tests F d x
  room : PinRoom G x
  least : ∀ a, b ≤ a → Tests F d a → PinRoom G a → x ≤ a

variable (reg : Reg Ω)

include reg in
theorem FirstRoom.cut (v : FirstRoom d b x G F) : Cut x := by
  intro zs l h n e y i
  by_contra! m
  obtain ⟨a,j,t,k⟩ := v.room.cross h n e i m
  have ba : b ≤ a := le_of_not_gt fun r => v.stop _ r (t.trim r.le v.above)
  exact j.not_ge (v.least _ ba ((reach_tests reg v.stop ba v.low t).mpr v.test) k)

theorem FirstRoom.endpoint (v : FirstRoom d b x G F) (t : Pin x q) (u : Fits G x q) :
    ExactEnd reg (reachRoot reg x) q := by
  let r := reachRoot reg x
  have m : Reach r x := reach_reachRoot reg _
  have br := stopped_root_after reg v.stop v.above
  refine ⟨stopped_reachRoot reg _,m.1.trans t.lt.le,m.trans (t.cover reg),?_⟩
  intro y h
  by_contra! l
  obtain ⟨f,w,k,z⟩ := u
  obtain ⟨a,i⟩ := v.prev
  have low (z) (j : z ∈ insert a F) : z < r := ((Finset.mem_insert.mp j).elim
    (fun e => e.trans_lt i.1) (v.low _)).trans_le br
  have b := room_pinned t w
  have g : Rooted x (RoomSet x q G f) id := ⟨posCopy_id _ _,fun _ _ => id⟩
  obtain ⟨j,c,lim,e,y⟩ := g.lower reg b m.1 h l low
  have bj : _ ≤ j x := le_of_not_gt fun v => i.2 (e _ (Finset.mem_insert_self _ _)) v
  have p := (reach_tests reg v.stop br v.low m).mpr v.test
  have r' : Tests F d (j x) := fun _ _ o =>
    y.subset (Finset.subset_insert _ _) _ _ (p _ _ o)
  exact (lim _ b.start).not_ge (m.1.trans (v.least _ bj r' (room_image t w k z c)))

local notation "D" => leastPosCoreI reg

theorem first_room (v : PinRoom G D) (low : ∀ z ∈ F, z ≤ a) (ad : a < D) :
    ∃ b x, a < b ∧ x < D ∧ FirstRoom D b x G F := by
  obtain ⟨b,bd,l,s,i⟩ := stopped_successor reg ad
  obtain ⟨q,t,f,w,k,z⟩ := v
  have p := room_pinned t w
  obtain ⟨_,g,m,h,j⟩ := first_placement reg p (fun _ i => (low _ i).trans l.le) bd
  let A := {x | b ≤ x ∧ Tests F D x ∧ PinRoom G x}
  have h' : g D ∈ A := ⟨m.le.trans h.place.above,h.place.test,
    room_image t w k z h.place.rooted⟩
  have gd := (h.place.rooted.2 _ p.range.1 t).lt.trans j
  let x := wellFounded_lt.min A ⟨_,h'⟩
  have ix : x ∈ A := wellFounded_lt.min_mem A _
  exact ⟨b,x,l,(wellFounded_lt.min_le h').trans_lt gd,s,i,fun _ i => (low _ i).trans_lt l,
    ix.1,ix.2.1,ix.2.2,fun _ j t u => wellFounded_lt.min_le (s:=A) ⟨j,t,u⟩⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.endpoint
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_room
