import LogicUnity.CrossRepo.ImageCoreCofinalLiftNextCut

/-!
# Positive support strictly before the next cut

The right endpoint itself can be included when active. No
existence assumption on a later cut is needed.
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


def BeforeCut (d p : Ω) : Prop :=
  ∀ x, d < x → Cut x → p < x

theorem BeforeCut.closed (reg : Reg Ω) (v : BeforeCut d p) (s : Cut d)
    (u : Active d) (lim : ∀ z ∈ G, d ≤ z ∧ z ≤ p) (dp : d ≤ p) :
    ClosedRoom G d := by
  have f := FitsClosed.self lim
  exact (closed_room_iff reg s u f dp).mpr (fun _ i t => f.open_at (v _ i t))

theorem ClosedRoom.before_cut (v : ClosedRoom G d) :
    ∃ p, d ≤ p ∧ BeforeCut d p ∧ FitsClosed G d p := by
  obtain ⟨p,h,t⟩ := v
  refine ⟨p,h.lt.le,?_,t⟩
  obtain ⟨z,k⟩ := h
  exact fun _ i c => c k (by simp) ⟨d,by simp,i⟩ p (by simp)

theorem NextCut.through_active (reg : Reg Ω) (v : NextCut d x)
    (u : Active d) (k : Active x) (lim : ∀ z ∈ G, d ≤ z ∧ z ≤ x) :
    ClosedRoom G d := by
  obtain ⟨p,i,h⟩ := first_fit (FitsClosed.self lim) v.lt.le
  have px := i.lt_of_ne (fun e => h.inactive (v.lt.trans_eq e.symm) (e ▸ k))
  exact (v.rooms reg u).mpr (h.fits.open_at px)

theorem NextCut.high (v : NextCut d x) (_u : d < p) (h : p ≤ x) :
    BeforeCut d p ∨ p = x :=
  h.lt_or_eq.imp_left (fun i _ l k => i.trans_le (v.least _ l k))

theorem Cut.reach_before (reg : Reg Ω) (s : Cut d) (u : Active d)
    (low : d < leastPosCoreI reg) (v : BeforeCut d p) (dp : d ≤ p) :
    Reach d (stepUp reg p) := by
  obtain ⟨x,_,w⟩ := next_cut_below s u low
  exact (w.reaches u low).trim (dp.trans (cov_step reg p).1.le)
    (le_of_not_gt fun i => (cov_step reg p).2 (v x w.lt w.right) i)

theorem FirstClosedRoom.first_pivot (reg : Reg Ω) (v : FirstClosedRoom d b x G F) :
    ∃ q, AtEnd reg x q ∧ FirstClosedPivot x G q := by
  obtain ⟨q,t⟩ := v.room.first
  exact ⟨q,⟨Cut.first (v.cut reg),t.pin,v.endpoint reg t.pin t.fits⟩,t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BeforeCut.closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ClosedRoom.before_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.through_active
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.reach_before
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstClosedRoom.first_pivot

