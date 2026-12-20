import LogicUnity.CrossRepo.JointPinsIntervalNode

/-!
# Exact extent of the interval realization on paired slots

When a longer left interval starts strictly inside the right one,
a single pair witnesses strict inequality. Every other returning
product satisfies the square on the entire slot order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Slots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}

noncomputable def test (x y : Segment) := tag y.hi (P x.lo) (P (x.lo+1))

namespace Hit
variable (t : Hit x y z)
include t

theorem good (r : Regular x y) (i : ℕ) : Square run x y z i := by
  induction i using PairSlots.induction with
  | base m =>
    by_cases g : inside y (level (P m))
    · exact t.right_band g
    by_cases f : inside x (level (P m))
    · exact t.left_band f g
    rw [level_base] at f g
    exact t.outside_atom f g
  | node m a b h l u v =>
    by_cases g : inside y (level (tag m a b))
    · exact t.right_band g
    by_cases f : inside x (level (tag m a b))
    · exact t.left_band f g
    rw [tag_level] at f g
    exact t.outside_node r h l f g u v

theorem bad (r : ¬ Regular x y) :
    run z (run x (test x y)) < run x (run y (test x y)) := by
  have e := t.cut
  have p := t.bound
  have s := x.lt
  unfold Regular at r
  unfold Segment.acts at e
  have g : y.lo < x.lo := by omega
  have d : x.lo+1 < x.hi := by omega
  have k : x.hi ≤ y.hi := by omega
  have f : ¬inside x y.hi := t.end_out
  have w : ¬inside y y.hi := fun h => lt_irrefl _ h.2
  have u : guard x (P x.lo) (P (x.lo+1)) := ⟨rfl,inc d⟩
  have v : ¬guard y (P x.lo) (P (x.lo+1)) := fun l => (inc g).ne' l.1
  have b : ¬guard z (P x.lo) (P (x.lo+1)) := fun l =>
    (inc (by omega : z.lo < x.lo)).ne' l.1
  have a : ¬guard x (run y (P x.lo)) (run y (P (x.lo+1))) := fun l =>
    cannot g.le (s.trans_le k) l.1
  obtain ⟨o,m,q⟩ := t.outside f w
  have h := pair_bases (Nat.lt_succ_self x.lo)
  have l := inc (d.trans_le k)
  have low := l.trans_le (inc.monotone (route_ge x y.hi))
  have t' := high o low
  rw [q] at t'
  rw [test,node x h l,if_neg f,if_pos u,node y h l,if_neg w,if_neg v,
    node z h low,if_neg o,if_neg b,node x (pair h v) (high w l),if_neg m,if_neg a,q]
  apply (compare (pair h b) t' (pair (pair h v) a) (high m (high w l))).mpr
  have L := t.right_band (i:=P x.lo) (by rw [level_base];exact ⟨g,s.trans_le k⟩)
  unfold Square at L
  exact .inl ((strict z (show P x.lo < run x (P x.lo) by rw [moves];exact inc s)).trans_eq L)

theorem regular_iff : (∀ i, Square run x y z i) ↔ Regular x y := by
  refine ⟨fun h => ?_,t.good⟩
  by_contra r
  exact (t.bad r).ne (h _)

end Hit

theorem classification :
    (run x (P y.lo) = P z.lo ∧ ∀ i, Square run x y z i) ↔
      x.prod y = some z ∧ Regular x y := by
  constructor
  · rintro ⟨g,h⟩
    have l := Probe.recognized (s:=P) (F:=run) (x:=x) (y:=y) (z:=z)
      ⟨g,h _,h _,h _⟩ graph
    exact ⟨l,(Hit.iff_prod.mpr l).regular_iff.mp h⟩
  rintro ⟨l,r⟩
  have t := Hit.iff_prod.mpr l
  exact ⟨t.old,t.good r⟩

theorem finite :
    (Probe P run x y z ∧ Square run x y z (test x y)) ↔
      run x (P y.lo) = P z.lo ∧ ∀ i, Square run x y z i := by
  refine ⟨fun h => ?_,fun h => ⟨⟨h.1,h.2 _,h.2 _,h.2 _⟩,h.2 _⟩⟩
  have l := h.1.recognized graph
  exact classification.mpr ⟨l,Classical.byContradiction fun r => ((Hit.iff_prod.mpr l).bad r).ne h.2⟩

end Slots

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.bad
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.Hit.regular_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.classification
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Slots.finite
