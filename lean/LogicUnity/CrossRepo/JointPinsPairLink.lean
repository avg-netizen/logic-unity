import LogicUnity.CrossRepo.JointPinsPairCommute

/-!
# How two separated translations act on the entries of a pair
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {k : ℕ}

noncomputable def link (n a b x : ℕ) := if Special n a b then x else R n x

theorem link_pair (n : ℕ) (h : Pair a b) : Pair (link n a b a) (link n a b b) := by
  unfold link
  split
  · exact h
  exact shift_pair _ h ‹_›

theorem link_lt (n : ℕ) (w : m ≠ n+1) (a : ℕ) (l : b < P m) :
    link n a b b < P (dest n m) := by
  unfold link
  split
  · exact l.trans_le (inc.monotone (dest_ge _ _))
  exact high _ w l

theorem link_tag (n : ℕ) (w : m ≠ n+1) (h : Pair a b) (l : b < P m) :
    R n (tag m a b) = tag (dest n m) (link n a b a) (link n a b b) := by
  rw [node n h l,if_neg w]
  unfold link
  split <;> rfl

theorem late_dest (w : i+2 ≤ n) : dest i n = n+1 := by unfold dest;split_ifs <;> omega

theorem late_level (w : i+2 ≤ level a) : level (R i a) = level a + 1 := by
  rw [destination,late_dest w]

theorem late_tag (w : i+2 ≤ n) (h : Pair a b) (l : b < P n) :
    R i (tag n a b) = tag (n+1) (link i a b a) (link i a b b) := by
  rw [link_tag _ (by omega : n ≠ i+1) h l,late_dest w]

theorem later_special (w : i+2 ≤ n) (a b : ℕ) :
    Special (n+1) (link i a b a) (link i a b b) ↔ Special n a b := by
  by_cases t : Special i a b
  · have d := t.1
    have x := (inc (show i < n by omega)).ne
    have y := (inc (show i < n+1 by omega)).ne
    simp only [link,if_pos t]
    simp only [Special,d,x,y,false_and]
  have y : P (n+1+2) = R i (P (n+2)) := by
    rw [late (by omega : i+2 ≤ n+2),show n+1+2=n+2+1 by omega]
  simp only [link,if_neg t]
  simp only [Special,y,←late w,(strict i).injective.eq_iff,(strict i).lt_iff_lt]

theorem earlier_special (w : i+2 ≤ n) (a b : ℕ) :
    Special i (link n a b a) (link n a b b) ↔ Special i a b := by
  by_cases t : Special n a b
  · simp only [link,if_pos t]
  have d : R n b < P (i+2) ↔ b < P (i+2) := by
    constructor
    · intro l
      exact (strict n).le_apply.trans_lt l
    intro l
    rwa [early (l.trans_le (inc.monotone w))]
  have z : R n a = P i ↔ a = P i := by
    simpa only [early (inc (by omega : i < n))] using ((strict n).injective.eq_iff (a:=a) (b:=P i))
  simp only [link,if_neg t]
  simp only [Special,z,d]

theorem commute_link (w : i+2 ≤ n) (a b : ℕ) (l : k ≤ b) (e : R (n+1) (R i k) = R i (R n k)) :
    link (n+1) (link i a b a) (link i a b b) (link i a b k) =
      link i (link n a b a) (link n a b b) (link n a b k) := by
  unfold link at *
  have u := later_special w a b
  have v := earlier_special w a b
  unfold link at u v
  simp only [u,v]
  by_cases h : Special i a b
  · simp only [if_pos h]
    have f : k < P n := (l.trans_lt h.2).trans_le (inc.monotone w)
    rw [early f,early (f.trans (inc (Nat.lt_succ_self _)))]
  by_cases d : Special n a b
  · simp only [if_pos d,if_neg h]
  simp only [if_neg d,if_neg h,e]


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.link_tag
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.late_tag
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.later_special
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.earlier_special
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.commute_link
