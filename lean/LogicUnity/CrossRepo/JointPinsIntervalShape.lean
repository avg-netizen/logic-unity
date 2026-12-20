import LogicUnity.CrossRepo.JointPinsIntervalNecessary

/-!
# Conditions on three intervals for a returning product

The endpoint checks suffice for an abstract product. Regular excludes
a long left interval starting strictly inside the right one.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

structure Hit (x y z : Segment) : Prop where
  cut : x.acts y.lo z.lo
  endpt : z.hi = y.hi+1
  bound : x.hi ≤ y.hi ∨ (y.hi = x.lo ∧ x.hi = x.lo+1)

def Regular (x y : Segment) := x.lo ≤ y.lo ∨ x.hi = x.lo+1

namespace Hit

theorem iff_prod : Hit x y z ↔ x.prod y = some z := by
  have a := x.lt
  have b := y.lt
  constructor
  · rintro ⟨c,t,u⟩
    apply Segment.arithmetic c
    · unfold Segment.acts
      omega
    · omega
    omega
  intro e
  have c := Segment.hit e
  refine ⟨c,?_,?_⟩ <;> unfold Segment.prod at e <;> split_ifs at e <;>
    cases e <;> first | rfl | omega

variable (t : Hit x y z)
include t

theorem old : run x (P y.lo) = P z.lo := (graph.read _ _ _).mpr t.cut

theorem top : run x (P y.hi) = P z.hi := by
  apply (graph.read _ _ _).mpr
  obtain ⟨_,p,q⟩ := t
  unfold Segment.acts
  omega

theorem end_out : ¬inside x y.hi := by
  have b := t.bound
  unfold inside
  omega

theorem end_route : route x y.hi = z.hi := by
  have h := t.top
  rw [atom,if_neg t.end_out] at h
  exact inc.injective h

theorem starts (e : x.lo = y.lo) : z.lo = x.hi := by
  have h := t.cut
  have a := x.lt
  unfold Segment.acts at h
  omega

theorem apart (e : x.lo < y.lo) : x.hi ≤ y.lo ∧ z.lo = y.lo+1 := by
  have h := t.cut
  unfold Segment.acts at h
  omega

theorem inner (h : inside y m) (k : ¬ (y.lo = x.lo ∧ m < x.hi)) :
    inside z (route x m) := by
  obtain ⟨c,t,u⟩ := t
  have a := x.lt
  unfold Segment.acts at c
  unfold inside at h ⊢
  unfold route
  split_ifs <;> omega

theorem left_only (h : inside x m) (l : ¬ inside y m) :
    x.hi ≤ y.lo ∧ z.lo = y.lo+1 := by
  obtain ⟨c,t,u⟩ := t
  unfold Segment.acts at c
  unfold inside at h l
  omega

set_option maxHeartbeats 900000 in
theorem outside (a : ¬ inside x m) (b : ¬ inside y m) :
    ¬ inside z (route x m) ∧ ¬ inside x (route y m) ∧
      route z (route x m) = route x (route y m) := by
  have A := x.lt
  have B := y.lt
  obtain ⟨c,t,u⟩ := t
  unfold Segment.acts at c
  unfold inside at a b ⊢
  unfold route
  split_ifs <;> omega

end Hit

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.iff_prod
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.inner
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.left_only
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.outside
