import LogicUnity.CrossRepo.JointPinsIntervalAbstract

/-!
# Slot action for an arbitrary interval

A block strictly inside the interval becomes a row of pairs in the
destination block. In later blocks the same pairs are kept intact
when lifting the remaining coordinates would destroy admissibility.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

def inside (x : Segment) (m : ℕ) := x.lo < m ∧ m < x.hi
def guard (x : Segment) (a b : ℕ) := a = P x.lo ∧ b < P x.hi
instance (x : Segment) (m : ℕ) : Decidable (inside x m) := by unfold inside;infer_instance
instance (x : Segment) (a b : ℕ) : Decidable (guard x a b) := by unfold guard;infer_instance

def route (x : Segment) (m : ℕ) : ℕ :=
  if m < x.lo then m else if m < x.hi then x.hi else m+1

theorem route_ge (x : Segment) (m : ℕ) : m ≤ route x m := by
  unfold route; split_ifs <;> omega

theorem route_in (w : inside x m) : route x m = x.hi :=
  by rw [route,if_neg w.1.not_gt,if_pos w.2]

theorem route_own (x : Segment) : route x x.lo = x.hi :=
  by rw [route,if_neg (lt_irrefl _),if_pos x.lt]

theorem route_last (h : x.hi ≤ m) : route x m = m+1 :=
  by rw [route,if_neg (x.lt.trans_le h).not_gt,if_neg h.not_gt]

theorem route_lt (l : i < j) (d : ¬ inside x j) : route x i < route x j := by
  have u := x.lt
  unfold inside at d
  unfold route
  split_ifs <;> omega

noncomputable def run (x : Segment) : ℕ → ℕ :=
  fold (fun m => if inside x m then tag x.hi (P x.lo) (P m) else P (route x m))
    (fun m a b v w => if inside x m then tag x.hi (P x.lo) (tag m a b)
      else if guard x a b then tag (route x m) a b else tag (route x m) v w)

theorem atom (x : Segment) (m : ℕ) :
    run x (P m) = if inside x m then tag x.hi (P x.lo) (P m) else P (route x m) :=
  fold_base _ _ _

theorem node (x : Segment) (h : Pair a b) (l : b < P m) :
    run x (tag m a b) = if inside x m then tag x.hi (P x.lo) (tag m a b)
      else if guard x a b then tag (route x m) a b
      else tag (route x m) (run x a) (run x b) := fold_tag _ _ h l

theorem moves (x : Segment) : run x (P x.lo) = P x.hi :=
  by rw [atom,if_neg (fun h => (lt_irrefl _ h.1)),route_own]

theorem late (h : x.hi ≤ m) : run x (P m) = P (m+1) :=
  by rw [atom,if_neg (fun v => h.not_gt v.2),route_last h]

theorem level_run (x : Segment) (i : ℕ) : level (run x i) = route x (level i) := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,h,l,rfl⟩
  · rw [atom,level_base]
    split
    · rw [route_in ‹_›,tag_level]
    rw [level_base]
  rw [node x h l,tag_level]
  split
  · rw [route_in ‹_›,tag_level]
  split <;> rw [tag_level]

theorem early (e : i < P x.lo) : run x i = i := by
  induction i using PairSlots.induction with
  | base m =>
    have u := inc.lt_iff_lt.mp e
    rw [atom,if_neg (fun h => u.not_gt h.1),route,if_pos u]
  | node m a b h l g r =>
    have u := (before h l _).mp e
    have t := l.trans (inc u)
    rw [node x h l,if_neg (fun v => u.not_gt v.1),route,if_pos u,g (h.lt.trans t),r t]
    split <;> rfl

theorem middle (h : inside x (level i)) : run x i = tag x.hi (P x.lo) i := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,k,l,rfl⟩
  · rw [level_base] at h
    rw [atom,if_pos h]
  rw [tag_level] at h
  rw [node x k l,if_pos h]

theorem middle_pair (h : inside x (level i)) : Pair (P x.lo) i ∧ i < P x.hi :=
  ⟨pair_of_levels ((level_base _).trans_lt h.1),lt_base.mpr h.2⟩

theorem own (h : Pair a b) (l : b < P x.lo) : run x (tag x.lo a b) = tag x.hi a b := by
  rw [node x h l,if_neg (fun w => (lt_irrefl _ w.1)),route_own,early l,early (h.lt.trans l)]
  split <;> rfl

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.route_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.late
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.level_run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.middle
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.own
