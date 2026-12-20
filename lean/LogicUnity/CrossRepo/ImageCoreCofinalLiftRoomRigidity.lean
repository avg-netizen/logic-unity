import LogicUnity.CrossRepo.ImageCoreCofinalLiftBarrierRoofs

/-!
# Rigidity of both endpoints of a first placement

A later admissible head in the original component would itself
be pinned from the first head. Compress its diagram below it,
and the original room would have a second, earlier endpoint.
The same finite marker therefore fixes the head, the pivot
and its successor pointwise.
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


theorem FirstPivot.no_next (v : FirstPivot x G q) (k : Pin x y) (h : PinRoom G y) : q ≤ y := by
  obtain ⟨_,u,t⟩ := h
  exact v.least _ k (t.lower u k.lt)

theorem FirstRoom.rigid (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (w : Pin y r) (h : Fits G y r) (by' : b ≤ y) (t : Tests F d y) (reg : Reg Ω) :
    (y = x ∧ r = q) ∨ stepUp reg q < y := by
  rcases v.barrier u k w h by' t reg with ⟨eq,l|l⟩|m
  · exact .inl ⟨l.symm,eq⟩
  · have a : FirstPivot x G q := ⟨u,k,fun _ j i => (v.unique reg u k j i).le⟩
    exact ((w.lt.trans_eq eq).not_ge (a.no_next l ⟨r,w,h⟩)).elim
  exact .inr m

def Anchors (b x q r z : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a ≤ r) ∧ x ∈ A ∧ q ∈ A ∧ r ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → f x = x ∧ f q = q ∧ f r = r

theorem FirstRoom.anchors (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (reg : Reg Ω) (n : BeforeNextRoom reg d q z G F) :
    Anchors b x q (stepUp reg q) z := by
  obtain ⟨a,j⟩ := v.prev
  obtain ⟨f,h,r,t⟩ := k
  have w := room_pinned u h
  let H := RoomSet x q G f
  let A := insert a (F ∪ insert (stepUp reg q) H)
  have sub : H ⊆ A := by
    intro p i
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem i))
  have sf : F ⊆ A := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have ia : a ∈ A := Finset.mem_insert_self _ _
  have iq : stepUp reg q ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have qz := (cov_step reg q).1
  have bz := v.above.trans_lt (u.lt.trans qz)
  refine ⟨A,?_,sub w.start,sub w.range.1,iq,?_⟩
  · intro p i
    simp only [A,Finset.mem_insert,Finset.mem_union] at i
    rcases i with l|l|l|l
    exacts [(l.trans_lt (j.1.trans bz)).le,((v.low _ l).trans bz).le,l.le,
      ((w.range.2 _ l).2.trans_lt qz).le]
  intro g e l
  have px := e.2.1 _ ia j.1
  have bg : b ≤ g x := le_of_not_gt fun s => j.2 (px.symm.trans_lt
    (e.1 _ ia _ (sub w.start) (j.1.trans_le v.above))) s
  have tg := v.test.transfer e sf v.low (sub w.start)
  have p : Pin (g x) (g q) :=
    ⟨_,e.2.2 [x,q,stepUp reg q] 1 (by simp [sub w.start,sub w.range.1,iq])
      (u.at_succ (cov_step reg q))⟩
  have onA (y) (i : y ∈ G) : f y ∈ A :=
    sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)))
  have fit : Fits G (g x) (g q) := by
    refine ⟨g ∘ f,fun _ i => ⟨?_,e.1 _ (onA _ i) _ (sub w.range.1) (h _ i).2⟩,
      fun _ i _ y m => e.1 _ (onA _ i) _ (onA _ y) (r _ i _ y m),?_⟩
    · exact (h _ i).1.lt_or_eq.elim (fun s => (e.1 _ (sub w.start) _ (onA _ i) s).le)
        (fun s => (congrArg g s).le)
    intro xs n s a
    rw [← List.map_map]
    apply e.2.2 _ _ _ (t _ _ s a)
    intro y i
    obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    exact onA _ (s _ j)
  obtain ⟨ex,eq⟩ := (v.rigid u ⟨f,h,r,t⟩ p fit bg tg reg).resolve_right
    (fun j => n _ j (l _ (sub w.start)) tg ⟨_,p,fit⟩)
  have row := e.2.2 [x,q,stepUp reg q] 1 (by simp [sub w.start,sub w.range.1,iq])
      (u.at_succ (cov_step reg q))
  simp only [List.map_cons,List.map_nil,ex,eq] at row
  have bnd := (v.endpoint reg u ⟨f,h,r,t⟩).short row
  exact ⟨ex,eq,le_antisymm (le_of_not_gt (fun h => bnd.2 (cov_step reg q).1 h))
    (le_of_not_gt (fun h => (cov_step reg q).2 bnd.1 h))⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstPivot.no_next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.rigid
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.anchors
