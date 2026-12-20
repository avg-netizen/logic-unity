import LogicUnity.CrossRepo.JointPinsIntervalSafe

/-!
# The interval action is strictly increasing

The pairs retained intact form an initial interval among pairs with
the same left entry. This gives the strict comparisons at both ends.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

theorem lex (s : Safe x m) (h : Pair a b) (l : b < P m)
    (u : Pair c d) (v : d < P m) (o : a < c ∨ a = c ∧ b < d) :
    run x (tag m a b) < run x (tag m c d) := by
  by_cases w : inside x m
  · exact middle_lt (by rw [tag_level];exact w) (by rw [tag_level];exact w)
      ((compare h l u v).mpr o)
  have g := inc.monotone (route_ge x m)
  rw [node x h l,node x u v,if_neg w,if_neg w]
  by_cases i : guard x a b
  · rw [if_pos i]
    by_cases j : guard x c d
    · rw [if_pos j]
      exact (compare h (l.trans_le g) u (v.trans_le g)).mpr o
    rw [if_neg j]
    refine (compare h (l.trans_le g) (s.pair u v j) (high w v)).mpr (.inl ?_)
    have t : a ≤ c := by omega
    have e : run x a ≤ run x c := by
      rcases t.eq_or_lt with rfl|r
      · exact le_rfl
      exact (s.mono r (u.lt.trans v)).le
    apply lt_of_lt_of_le _ e
    rw [i.1,moves]
    exact inc x.lt
  rw [if_neg i]
  by_cases j : guard x c d
  · rw [if_pos j]
    have g' : a < c := by
      rcases o with r|⟨rfl,r⟩
      · exact r
      exact (i ⟨j.1,r.trans j.2⟩).elim
    refine (compare (s.pair h l i) (high w l) u (v.trans_le g)).mpr (.inl ?_)
    rw [early (g'.trans_eq j.1)]
    exact g'
  rw [if_neg j]
  exact (compare (s.pair h l i) (high w l) (s.pair u v j) (high w v)).mpr
    (compare_pair s.mono h l u v o)

theorem safe (x : Segment) (m : ℕ) : Safe x m := by
  induction m with
  | zero => exact ⟨zero _,by rw [blocks.zero];simp⟩
  | succ m s =>
    exact safe_next s (PairSlots.extend s.mono (fun _ => low x) (fun _ _ => positive s)
      (fun _ _ _ _ => lex s))

theorem strict (x : Segment) : StrictMono (run x) := from_before fun m => (safe x m).mono

theorem pair (h : Pair a b) (v : ¬ guard x a b) :
    Pair (run x a) (run x b) := (safe x _).pair h (limits b).2 v

theorem returns (e : run x i = P j) : ∃ m, i = P m ∧ ¬ inside x m ∧ j = route x m :=
  (safe x _).back i (limits i).2 _ e

theorem below (l : j < x.lo) : run x i = P j ↔ i = P j := by
  conv_lhs => rhs; rw [←early (inc l)]
  exact (strict x).injective.eq_iff

theorem cannot (l : x.lo ≤ j) (k : j < x.hi) : run x i ≠ P j := by
  intro e
  obtain ⟨m,rfl,_,r⟩ := returns e
  unfold route at r
  split_ifs at r <;> omega

theorem graph : Axis P run :=
  axis inc (fun x => (strict x).comp inc) (fun _ _ h => early (inc h)) moves
    (fun _ _ h => late h)

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.lex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.returns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.cannot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.graph
