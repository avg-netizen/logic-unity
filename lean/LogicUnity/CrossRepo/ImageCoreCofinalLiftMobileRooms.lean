import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstMobile

/-!
# Repetition of all pinned diagrams at a movable root

Every finite diagram ending at a pinned pivot at a first movable
root admits arbitrarily late copies strictly below that root.
The copies preserve all the indicated pins and the selected
terminal tests from below the original parameter bound.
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


open ImageCoreReachMaxAndMinimalScreen
namespace FirstMobile
variable (reg : Reg Ω) (v : FirstMobile b x z r) (rd : r < leastPosCoreI reg)
include reg v rd

theorem rooted (k : PinnedTop r G q) (br : b ≤ r)
    (low : ∀ y ∈ F, y < b) (l : a < r) :
    ∃ f, Rooted r G f ∧ a < f r ∧ (∀ y ∈ G, f y < r) ∧ Tests F r (f r) := by
  let H := F ∪ (G ∪ G.image (stepUp reg))
  have sf : F ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_left.trans Finset.subset_union_right
  have st (y) (j : y ∈ G) : stepUp reg y ∈ H :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ j))
  have bound (y) (j : y ∈ H) : y ≤ reachMax reg r := by
    rcases Finset.mem_union.mp j with i|i
    · exact (low _ i).le.trans (br.trans (le_reachMax reg rd))
    have m := reach_le_reachMax reg rd (k.pin.cover reg)
    rcases Finset.mem_union.mp i with i|i
    · exact (k.range.2 _ i).2.trans ((cov_step reg q).1.le.trans m)
    obtain ⟨t,ti,rfl⟩ := Finset.mem_image.mp i
    exact (run_mono reg (k.range.2 _ ti).2 1).trans m
  obtain ⟨f,u,g,h,_⟩ := v.shift reg rd l bound
  have c := posCopy_mono_subset u sg
  have j : Rooted r G f := by
    refine ⟨⟨c.1,fun _ i t => (t.not_ge (k.high _ i)).elim,c.2.2⟩,?_⟩
    intro y i p
    exact ⟨_,u.2.2 [r,y,stepUp reg y] 1 (by simp [sg k.start,sg i,st y i])
      (p.at_succ (cov_step reg y))⟩
  have m := j.2 _ k.range.1 k.pin
  have fr : f q < r := lt_of_not_ge fun t => v.stop _ h (m.reach.trim h.le t)
  have test : Tests F r r := fun _ _ => id
  exact ⟨f,j,g,fun _ i => (k.last j _ i).2.trans_lt fr,
    test.transfer u sf low (sg k.start)⟩

theorem rooms (w : PinRoom G r) (br : b ≤ r) (low : ∀ y ∈ F, y < b) (l : a < r) :
    ∃ t, a < t ∧ t < r ∧ Tests F r t ∧ PinRoom G t := by
  obtain ⟨_,k,_,m,u,h⟩ := w
  have a := room_pinned k m
  obtain ⟨f,j,q,n,t⟩ := v.rooted reg rd a br low l
  exact ⟨_,q,n _ a.start,t,room_image k m u h j⟩

theorem active (w : Active r) (l : a < r) : ∃ t, a < t ∧ t < r ∧ Active t := by
  obtain ⟨p,rp,j⟩ := w
  have h : Reach r (run reg r 1) := j.trim (run_ge reg _ _)
    (le_of_not_gt (fun s => (cov_step reg r).2 rp s))
  have m : Pin r (run reg r 1) := ⟨_,mark_one reg v.stop h⟩
  have bnd (y) (i : y ∈ ({r,run reg r 1,run reg r 2} : Finset Ω)) :
      y ≤ reachMax reg r := by
    have u := reach_le_reachMax reg rd (m.cover reg)
    simp only [Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with i|i|i
    exacts [i.trans_le (le_reachMax reg rd),i.trans_le ((run_cov reg r 1).1.le.trans u),
      i.trans_le u]
  obtain ⟨f,u,k,t,_⟩ := v.shift reg rd l bnd
  have pin : Pin (f r) (f (run reg r 1)) := ⟨_,u.2.2 [r,run reg r 1,run reg r 2] 1
    (by simp) (mark_one reg v.stop h)⟩
  exact ⟨f r,k,t,pin.active⟩

end FirstMobile

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.rooted
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.rooms
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.active
