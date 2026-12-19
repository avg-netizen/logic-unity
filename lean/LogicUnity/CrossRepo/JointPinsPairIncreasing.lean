import LogicUnity.CrossRepo.JointPinsPairTranslatePair

/-!
# Strict increase of all the translated maps
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


theorem inside (s : Safe n m) (h : Pair a b) (l : b < P m)
    (u : Pair c d) (v : d < P m) (o : a < c ∨ a = c ∧ b < d) :
    R n (tag m a b) < R n (tag m c d) := by
  by_cases w : m = n+1
  · have t := (tag_level m a b).trans w
    have t' := (tag_level m c d).trans w
    rw [right t,right t']
    exact (compare (right_pair t).1 (right_pair t).2 (right_pair t').1 (right_pair t').2).mpr
      (.inr ⟨rfl,(compare h l u v).mpr o⟩)
  have g := inc.monotone (dest_ge n m)
  rw [node n h l,node n u v,if_neg w,if_neg w]
  by_cases i : Special n a b
  · rw [if_pos i]
    by_cases j : Special n c d
    · rw [if_pos j]
      exact (compare h (l.trans_le g) u (v.trans_le g)).mpr o
    rw [if_neg j]
    refine (compare h (l.trans_le g) (s.pair u v j) (high _ w v)).mpr (.inl ?_)
    have t : a ≤ c := by omega
    have e : R n a ≤ R n c := by
      rcases t.eq_or_lt with rfl|r
      · exact le_rfl
      exact (s.mono r (u.lt.trans v)).le
    apply lt_of_lt_of_le _ e
    rw [i.1,own]
    exact inc (by omega)
  rw [if_neg i]
  by_cases j : Special n c d
  · rw [if_pos j]
    have g' : a < c := by
      rcases o with r|⟨rfl,r⟩
      · exact r
      exact (i ⟨j.1,r.trans j.2⟩).elim
    refine (compare (s.pair h l i) (high _ w l) u (v.trans_le g)).mpr (.inl ?_)
    rw [early (g'.trans_eq j.1)]
    exact g'
  rw [if_neg j]
  exact (compare (s.pair h l i) (high _ w l) (s.pair u v j) (high _ w v)).mpr
    (compare_pair s.mono h l u v o)

theorem safe (n m : ℕ) : Safe n m := by
  induction m with
  | zero => exact ⟨zero _,by rw [blocks.zero];simp⟩
  | succ m s =>
    exact safe_next s (extend s.mono (fun _ => low n) (fun _ _ => positive s)
      (fun _ _ _ _ => inside s))

theorem strict (n : ℕ) : StrictMono (R n) := from_before fun m => (safe n m).mono

theorem rise (n : ℕ) : P n < R n (P n) := by rw [own];exact inc (by omega)

theorem shift_pair (n : ℕ) (h : Pair a b) (v : ¬Special n a b) :
    Pair (R n a) (R n b) := (safe n _).pair h (limits b).2 v

theorem off_base (n : ℕ) (h : Pair a b) (l : b < P m) (j : ℕ) :
    R n (tag m a b) ≠ P j := nonbase (safe n m) h l j

theorem at_D (n : ℕ) : R n (D n) = tag (n+3) (P n) (P (n+1)) := by
  rw [D,node _ (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1))),
    if_neg (by omega : n+2 ≠ n+1),
    if_pos (show Special n (P n) (P (n+1)) from ⟨rfl,inc (by omega)⟩),
    dest,if_neg (by omega : ¬n+2 < n),if_neg (by omega : n+2 ≠ n)]


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.inside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.safe
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.rise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.shift_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.off_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.at_D
