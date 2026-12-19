import LogicUnity.CrossRepo.JointPinsPairTranslate

/-!
# The shared output block and the pair condition
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


theorem low (n : ℕ) (e : i < P m) : R n i < R n (P m) := by
  by_cases v : m = n+1
  · subst m
    rw [fresh]
    rcases lt_or_ge i (P n) with l|l
    · rw [early l]
      exact (l.trans (inc (show n < n+2 by omega))).trans (gap n).1
    rcases cases_band l e with rfl|⟨a,b,h,k,rfl⟩
    · rw [own]
      exact (gap _).1
    rw [left h k,D]
    refine (compare h (k.trans (inc (show n < n+2 by omega)))
      (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1)))).mpr ?_
    exact .inl (h.lt.trans k)
  rw [base,if_neg v,lt_base,destination]
  exact dest_lt n (lt_base.mp e) v

theorem high (n : ℕ) (w : m ≠ n+1) (e : i < P m) : R n i < P (dest n m) :=
  lt_base.mpr ((destination _ _).trans_lt (dest_lt n (lt_base.mp e) w))

structure Safe (n m : ℕ) : Prop where
  mono : Before (R n) m
  back : ∀ i < P m, ∀ j, R n i = P j → ∃ r, i = P r ∧ r ≠ n+1 ∧ j = dest n r

theorem Safe.pair (s : Safe n m) (h : Pair a b) (l : b < P m) (u : ¬ Special n a b) :
    Pair (R n a) (R n b) := by
  refine ⟨s.mono h.lt l,fun i v => ?_⟩
  obtain ⟨r,rfl,z,rfl⟩ := s.back a (h.lt.trans l) _ v
  have p := ge_base.mp (h.clear r rfl)
  have t : ¬(r = n ∧ level b < n+2) := by
    rintro ⟨rfl,g⟩
    exact u ⟨rfl,lt_base.mpr g⟩
  rw [ge_base,destination]
  unfold dest
  split_ifs <;> omega

theorem nonbase (s : Safe n m) (h : Pair a b) (l : b < P m) (j : ℕ) :
    R n (tag m a b) ≠ P j := by
  rw [node n h l]
  by_cases w : m = n+1
  · rw [if_pos w]
    have t := right_pair ((tag_level m a b).trans w)
    exact distinct t.1 t.2 j
  rw [if_neg w]
  split
  · exact distinct h (l.trans_le (inc.monotone (dest_ge _ _))) _
  · exact distinct (s.pair h l ‹_›) (high _ w l) _

theorem safe_next (s : Safe n m) (e : Before (R n) (m+1)) : Safe n (m+1) := by
  refine ⟨e,fun i l j u => ?_⟩
  rcases lt_or_ge i (P m) with t|t
  · exact s.back _ t _ u
  rcases cases_band t l with rfl|⟨a,b,h,v,rfl⟩
  · by_cases w : m = n+1
    · rw [w,fresh,D] at u
      exact (distinct (pair_bases (Nat.lt_succ_self n))
        (inc (Nat.lt_succ_self (n+1))) j u).elim
    rw [base,if_neg w] at u
    exact ⟨m,rfl,w,inc.injective u.symm⟩
  exact (nonbase s h v j u).elim

theorem positive (s : Safe n m) (h : Pair a b) (l : b < P m) :
    R n (P m) < R n (tag m a b) := by
  by_cases w : m = n+1
  · have f := (tag_level m a b).trans w
    have y := (level_base m).trans w
    have z := right_pair f
    have t := right_pair y
    rw [right f,right y]
    exact (compare t.1 t.2 z.1 z.2).mpr (.inr ⟨rfl,(band h l).1⟩)
  rw [base,if_neg w]
  have v := (limits (R n (tag m a b))).1
  rw [destination,tag_level] at v
  exact lt_of_le_of_ne v (nonbase s h l _).symm


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Safe.pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.nonbase
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.safe_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.positive
