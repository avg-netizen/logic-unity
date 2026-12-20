import LogicUnity.CrossRepo.JointPinsIntervalShape

/-!
# Guarded pairs under a second interval action

A pair kept by the right input is kept by the product after
transport. A pair kept only on the left is harmless for a regular
product, as its entries precede the other two critical points.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}


theorem guarded_long (h : Pair a b) (w : guard x a b) : x.lo+1 < x.hi :=
  inc.lt_iff_lt.mp ((h.clear _ w.1).trans_lt w.2)

namespace Hit
variable (t : Hit x y z)
include t

theorem guard_iff : guard z (run x a) (run x b) ↔ guard y a b := by
  unfold guard
  rw [←t.old,←t.top,(strict x).injective.eq_iff,(strict x).lt_iff_lt]

theorem keep (h : Pair a b) (v : ¬ guard x a b) (w : ¬ guard y a b) : ¬ guard x (run y a) (run y b) := by
  intro g
  have l := guarded_long (pair h w) g
  have p := t.bound
  rcases lt_or_ge x.lo y.lo with e|e
  · have u := (t.apart e).1
    have w : b < P y.lo := (lt_of_le_of_lt (strict y).le_apply g.2).trans_le (inc.monotone u)
    rw [early (x:=y) w,early (x:=y) (h.lt.trans w)] at g
    exact v g
  rcases lt_or_ge x.lo y.hi with k|k
  · exact cannot e k g.1
  omega

theorem guard_both (v : guard x a b) (w : guard y a b) :
    a < P z.lo ∧ b < P z.lo := by
  have r := inc.injective (v.1.symm.trans w.1)
  rw [t.starts r]
  exact ⟨v.1.trans_lt (inc x.lt),v.2⟩

theorem guard_left (l : Regular x y) (h : Pair a b) (v : guard x a b) (w : ¬ guard y a b) :
    b < P y.lo ∧ b < P z.lo := by
  have e := guarded_long h v
  have r : x.lo ≤ y.lo := by unfold Regular at l;omega
  rcases r.eq_or_lt with r|r
  · have u := t.bound
    have g : x.hi ≤ y.hi := by omega
    exact (w ⟨v.1.trans (congrArg P r),v.2.trans_le (inc.monotone g)⟩).elim
  obtain ⟨f,k⟩ := t.apart r
  exact ⟨v.2.trans_le (inc.monotone f),v.2.trans (inc (by omega))⟩

end Hit

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.guarded_long
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.guard_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.keep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.guard_both
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.guard_left
