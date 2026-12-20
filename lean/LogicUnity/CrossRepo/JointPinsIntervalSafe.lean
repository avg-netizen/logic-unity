import LogicUnity.CrossRepo.JointPinsIntervalMap

/-!
# Order at block boundaries and admissibility of the output pair
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

theorem high (w : ¬ inside x m) (l : i < P m) : run x i < P (route x m) :=
  lt_base.mpr ((level_run _ _).trans_lt (route_lt (lt_base.mp l) w))

theorem middle_lt (h : inside x (level i)) (k : inside x (level j)) (l : i < j) :
    run x i < run x j := by
  rw [middle h,middle k]
  exact (compare (middle_pair h).1 (middle_pair h).2
    (middle_pair k).1 (middle_pair k).2).mpr (.inr ⟨rfl,l⟩)

theorem low (x : Segment) (l : i < P m) : run x i < run x (P m) := by
  by_cases w : inside x m
  · have u : inside x (level (P m)) := (level_base m).symm ▸ w
    rcases lt_or_ge i (P (x.lo+1)) with a|a
    · obtain ⟨p,q⟩ := middle_pair u
      have j := (band p q).1
      rw [middle u]
      rcases lt_or_ge i (P x.lo) with e|e
      · rw [early e]
        exact (e.trans (inc x.lt)).trans j
      rcases cases_band e a with rfl|⟨c,d,h,t,rfl⟩
      · rw [moves]
        exact j
      rw [own h t]
      exact (compare h (t.trans (inc x.lt)) p q).mpr (.inl (h.lt.trans t))
    exact middle_lt ⟨ge_base.mp a,(lt_base.mp l).trans w.2⟩ u l
  rw [atom,if_neg w]
  exact high w l

structure Safe (x : Segment) (m : ℕ) : Prop where
  mono : Before (run x) m
  back : ∀ i < P m, ∀ j, run x i = P j → ∃ r, i = P r ∧ ¬ inside x r ∧ j = route x r

theorem Safe.pair (s : Safe x m) (h : Pair a b) (l : b < P m) (u : ¬ guard x a b) :
    Pair (run x a) (run x b) := by
  refine ⟨s.mono h.lt l,fun i v => ?_⟩
  obtain ⟨r,rfl,z,rfl⟩ := s.back a (h.lt.trans l) _ v
  have p := ge_base.mp (h.clear r rfl)
  have t : ¬(r = x.lo ∧ level b < x.hi) := by
    rintro ⟨g,k⟩
    exact u ⟨congrArg P g,lt_base.mpr k⟩
  rw [ge_base,level_run]
  have a := x.lt
  unfold inside at z
  unfold route
  split_ifs <;> omega

theorem nonbase (s : Safe x m) (h : Pair a b) (l : b < P m) (j : ℕ) :
    run x (tag m a b) ≠ P j := by
  rw [node x h l]
  by_cases w : inside x m
  · rw [if_pos w]
    have t := middle_pair (x:=x) (i:=tag m a b) (by rw [tag_level];exact w)
    exact distinct t.1 t.2 j
  rw [if_neg w]
  split
  · exact distinct h (l.trans_le (inc.monotone (route_ge _ _))) _
  exact distinct (s.pair h l ‹_›) (high w l) _

theorem safe_next (s : Safe x m) (e : Before (run x) (m+1)) : Safe x (m+1) := by
  refine ⟨e,fun i l j u => ?_⟩
  rcases lt_or_ge i (P m) with t|t
  · exact s.back _ t _ u
  rcases cases_band t l with rfl|⟨a,b,h,v,rfl⟩
  · by_cases w : inside x m
    · rw [atom,if_pos w] at u
      exact (distinct (pair_bases w.1) (inc w.2) j u).elim
    rw [atom,if_neg w] at u
    exact ⟨m,rfl,w,inc.injective u.symm⟩
  exact (nonbase s h v j u).elim

theorem positive (s : Safe x m) (h : Pair a b) (l : b < P m) :
    run x (P m) < run x (tag m a b) := by
  by_cases w : inside x m
  · exact middle_lt (by rw [level_base];exact w) (by rw [tag_level];exact w) (band h l).1
  rw [atom,if_neg w]
  have v := (limits (run x (tag m a b))).1
  rw [level_run,tag_level] at v
  exact lt_of_le_of_ne v (nonbase s h l _).symm

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.middle_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Safe.pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.nonbase
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.safe_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.positive
