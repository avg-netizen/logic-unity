import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosedGap

/-!
# The first closed room excludes a whole family of terminal tests

Up to any pivot pinned from x there is no positive copy of a
triple with its first two labels containing a copy of G. At the
very next point such a triple exists for the chosen pivot.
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


theorem FitsClosed.lower_room (u : Pin x q) (v : FitsClosed G y r) (w : Pin y r)
    (l : x ≤ y) (m : r < q) (low : ∀ z ∈ F, z < x) (reg : Reg Ω) :
    ∃ a < x, ClosedRoom G a ∧ (∀ z ∈ F, z < a) ∧ Tests F x a := by
  obtain ⟨f,j,s,h⟩ := v
  have k := closed_pinned w j
  have t : Rooted y (RoomSet y r G f) id := ⟨posCopy_id _ _,fun _ _ => id⟩
  obtain ⟨g,b,c,i,e⟩ := t.shift k.start k.high u l (fun _ a =>
    (k.range.2 _ a).2.trans_lt m) low reg
  exact ⟨g y,c _ k.start,closed_image w j s h b,i,e⟩

theorem FirstClosedRoom.no_inner (reg : Reg Ω) (v : FirstClosedRoom d b x G F)
    (p : Pin x q) (k : Pin y r) (l : x ≤ y) (m : r < q) : ¬FitsClosed G y r := by
  intro h
  obtain ⟨a,j⟩ := v.prev
  obtain ⟨y',t,n,e,w⟩ := h.lower_room p k l m (F:=insert a F) (fun _ i =>
    ((Finset.mem_insert.mp i).elim (fun z => z.trans_lt j.1) (v.low _)).trans_le v.above) reg
  have by' : b ≤ y' := le_of_not_gt fun o => j.2 (e _ (Finset.mem_insert_self _ _)) o
  have s : Tests F d y' :=
    fun _ _ z => w.subset (Finset.subset_insert _ _) _ _ (v.test _ _ z)
  exact t.not_ge (v.least _ by' s n)

def RoomTriple (G : Finset Ω) (x z : Ω) :=
  ∃ y r, x ≤ y ∧ Fact [y,r,z] 1 ∧ FitsClosed G y r

theorem FirstClosedRoom.excludes (reg : Reg Ω) (v : FirstClosedRoom d b x G F)
    (p : Pin x q) (zq : z ≤ q) : ¬ RoomTriple G x z := by
  rintro ⟨y,r,l,t,h⟩
  exact v.no_inner reg p ⟨_,t⟩ l ((triple_shape t).2.trans_le zq) h

theorem FirstClosedRoom.first_triple (reg : Reg Ω) (v : FirstClosedRoom d b x G F)
    (p : Pin x q) (h : FitsClosed G x q) :
    IsLeast {z | RoomTriple G x z} (stepUp reg q) := by
  refine ⟨⟨x,q,le_rfl,p.at_succ (cov_step reg q),h⟩,?_⟩
  intro z k
  exact le_of_not_gt fun t => v.excludes reg p
    (le_of_not_gt (fun a => (cov_step reg q).2 a t)) k

theorem FirstClosedRoom.first_cut_endpoint (reg : Reg Ω) (v : FirstClosedRoom d b x G F)
    (h : x < leastPosCoreI reg) :
    ∃ z, NextCut x z ∧ Reach x z ∧ IsLeast {y | RoomTriple G x y} z := by
  obtain ⟨q,e,k⟩ := v.anchored reg
  exact ⟨_,at_end_next e (v.cut reg) h,e.pin.cover reg,v.first_triple reg e.pin k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.no_inner
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.first_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.first_cut_endpoint

