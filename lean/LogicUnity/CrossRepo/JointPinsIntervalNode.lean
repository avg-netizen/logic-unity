import LogicUnity.CrossRepo.JointPinsIntervalGuard

/-!
# Composition at a node whose block lies outside both open intervals
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

namespace Hit
variable (t : Hit x y z)
include t

theorem outside_node (r : Regular x y)
    (h : Pair a b) (l : b < P m) (f : ¬inside x m) (g : ¬inside y m)
    (u : Square run x y z a) (v : Square run x y z b) : Square run x y z (tag m a b) := by
  obtain ⟨o,p,q⟩ := t.outside f g
  have c := l.trans_le (inc.monotone (route_ge x m))
  have d := l.trans_le (inc.monotone (route_ge y m))
  rw [Square,node x h l,node y h l,if_neg f,if_neg g]
  by_cases w : guard y a b
  · rw [if_pos w,node x h d,if_neg p]
    by_cases i : guard x a b
    · obtain ⟨k,e⟩ := t.guard_both i w
      rw [if_pos i,node z h c,if_neg o,q,early k,early e]
      split <;> rfl
    rw [if_neg i,node z (pair h i) (high f l),if_neg o,if_pos (t.guard_iff.mpr w),q,if_neg i]
  rw [if_neg w,node x (pair h w) (high g l),if_neg p]
  by_cases i : guard x a b
  · obtain ⟨k,e⟩ := t.guard_left r h i w
    rw [if_pos i,node z h c,if_neg o,q,early k,early (h.lt.trans k),early e,early (h.lt.trans e),
      if_pos i]
    split <;> rfl
  dsimp only [Square] at u v
  rw [if_neg i,node z (pair h i) (high f l),if_neg o,if_neg (mt t.guard_iff.mp w),
    if_neg (t.keep h i w),q,u,v]

theorem outside_atom (f : ¬inside x m) (g : ¬inside y m) : Square run x y z (P m) := by
  obtain ⟨o,p,q⟩ := t.outside f g
  rw [Square,atom x m,atom y m,if_neg f,if_neg g,atom,atom,if_neg o,if_neg p,q]

theorem right_band (v : inside y (level i)) : Square run x y z i := by
  obtain ⟨h,l⟩ := middle_pair v
  rw [Square,middle v,node x h l,if_neg t.end_out,t.end_route]
  by_cases w : guard x (P y.lo) i
  · have e := inc.injective w.1
    have a : inside x (level i) := ⟨e ▸ v.1,lt_base.mp w.2⟩
    have b := t.starts e.symm
    rw [if_pos w,middle a,←e,←b,own h (show i < P z.lo by rw [b];exact w.2)]
  have p : inside z (level (run x i)) := by
    rw [level_run]
    exact t.inner v fun u => w ⟨congrArg P u.1,lt_base.mpr u.2⟩
  rw [if_neg w,middle p,t.old]

theorem left_band (f : inside x (level i)) (g : ¬inside y (level i)) :
    Square run x y z i := by
  obtain ⟨u,e⟩ := t.left_only f g
  have a : i < P y.lo := lt_base.mpr (f.2.trans_le u)
  have b : run x i < P z.lo := by
    rw [lt_base,level_run,route_in f,e]
    omega
  rw [Square,early a,early b]

end Hit

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.outside_node
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.outside_atom
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.right_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.left_band
