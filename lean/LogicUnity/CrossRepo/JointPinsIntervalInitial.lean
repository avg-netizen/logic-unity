import LogicUnity.CrossRepo.JointPinsIntervalClassify

/-!
# The old actions at lengths one and two

All returning products with output of length at most three are
exact. The two inputs may themselves be arbitrarily long.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

def seg (a b : ℕ) (l : a < b := by omega) : Segment := ⟨a,b,l⟩

def Short (m : ℕ) (x : Segment) := x.hi ≤ x.lo+m

namespace Slots

theorem single_route (n i : ℕ) : route (seg n (n+1)) i = skipAt n i := by
  simp only [route,seg,skipAt]
  split_ifs <;> omega

theorem single (n : ℕ) : run (seg n (n+1)) = J n := by
  have o (m : ℕ) : ¬ inside (seg n (n+1)) m := by simp [inside,seg]
  funext i
  induction i using PairSlots.induction with
  | base m => rw [atom,if_neg (o _),J_base,single_route]
  | node m a b h l u v =>
    have w : ¬guard (seg n (n+1)) a b := fun e => (lt_irrefl _ (guarded_long h e))
    rw [node _ h l,if_neg (o _),if_neg w,single_route,J_tag _ h l,u,v]

theorem double_route (n i : ℕ) : route (seg n (n+2)) i = dest n i := by
  simp only [route,seg,dest]
  split_ifs <;> omega

theorem double (n : ℕ) : run (seg n (n+2)) = R n := by
  have o (m : ℕ) : inside (seg n (n+2)) m ↔ m = n+1 := by simp [inside,seg];omega
  funext i
  induction i using PairSlots.induction with
  | base m =>
    rw [atom,base,double_route]
    by_cases t : m = n+1
    · rw [if_pos ((o _).mpr t),if_pos t,t]
      rfl
    rw [if_neg (mt (o _).mp t),if_neg t]
  | node m a b h l u v =>
    rw [node _ h l,PairSlots.node _ h l,double_route,u,v]
    by_cases t : m = n+1
    · rw [if_pos ((o _).mpr t),if_pos t]
      rfl
    rw [if_neg (mt (o _).mp t),if_neg t]
    rfl

theorem Hit.small (t : Hit x y z) (l : Short 3 z) : Regular x y := by
  have u := x.lt
  have v := y.lt
  obtain ⟨c,p,k⟩ := t
  unfold Segment.acts at c
  unfold Short at l
  unfold Regular
  omega

theorem short_iff (l : Short 3 z) :
    (run x (P y.lo) = P z.lo ∧ ∀ i, Square run x y z i) ↔ x.prod y = some z :=
  classification.trans ⟨And.left,fun p => ⟨p,(Hit.iff_prod.mpr p).small l⟩⟩

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.double
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.short_iff
