import LogicUnity.CrossRepo.JointPinsPairIncreasing

/-!
# Every translated map solves its own application equation

Omitting n+1 avoids both exceptional cases in the recursive map.
The resulting calculation reduces to the corresponding old shifts.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


noncomputable def J (n : ℕ) := lift (skipAt n)

theorem J_strict (n : ℕ) : StrictMono (J n) := lift_strict (skipAt_mono n)

@[simp] theorem J_base (n m : ℕ) : J n (P m) = P (skipAt n m) := lift_base _ _

theorem J_tag (n : ℕ) (h : Pair a b) (l : b < P m) :
    J n (tag m a b) = tag (skipAt n m) (J n a) (J n b) := lift_tag _ h l

theorem J_pair (n : ℕ) (h : Pair a b) : Pair (J n a) (J n b) :=
  lift_pair (skipAt_mono _) h

theorem J_lt (n : ℕ) (l : b < P m) : J n b < P (skipAt n m) :=
  lift_lt (skipAt_mono _) l

theorem J_fix (h : i < P n) : J n i = i :=
  lift_fixed (skipAt_mono n) h (fun _ l => if_pos l)

theorem J_moves (n : ℕ) : P n < J n (P n) := by
  rw [J_base,skipAt,if_neg (lt_irrefl _)]
  exact inc (by omega)

theorem J_level (n i : ℕ) : level (J n i) = skipAt n (level i) :=
  lift_level (skipAt_mono n) _

theorem miss (m n : ℕ) : skipAt n m ≠ n := by
  unfold skipAt
  split <;> omega

theorem not_special (h : Pair a b) (n : ℕ) :
    ¬Special n (J (n+1) a) (J (n+1) b) := by
  rintro ⟨e,z⟩
  have w : J (n+1) (P n) = P n := J_fix (inc (by omega))
  have t := h.clear n ((J_strict _).injective (e.trans w.symm))
  have k := (J_strict (n+1)).monotone t
  rw [J_base,skipAt,if_neg (lt_irrefl _)] at k
  exact z.not_ge k

theorem own_step (n i : ℕ) :
    dest n (skipAt (n+1) i) = skipAt (n+1) (skipAt n i) := by
  unfold skipAt dest
  split_ifs <;> omega

theorem square (n i : ℕ) : R n (J (n+1) i) = J (n+1) (J n i) := by
  induction i using PairSlots.induction with
  | base m =>
    rw [J_base,base,if_neg (miss _ _),own_step,J_base,J_base]
  | node m a b h l x y =>
    rw [J_tag _ h l,node _ (J_pair (n+1) h) (J_lt (n+1) l),
      if_neg (miss _ _),if_neg (not_special h n),own_step,J_tag n h l,
      J_tag _ (J_pair n h) (J_lt n l)]
    rw [x,y]

theorem JJ (l : i ≤ j) (x : ℕ) : J (j+1) (J i x) = J i (J j x) := by
  have e : skipAt (j+1) ∘ skipAt i = skipAt i ∘ skipAt j := by
    funext k
    simp only [Function.comp_apply,skipAt]
    split_ifs <;> omega
  unfold J
  change (lift _ ∘ lift _) x = (lift _ ∘ lift _) x
  rw [←lift_comp (skipAt_mono i),←lift_comp (skipAt_mono j),e]

theorem plan (n : ℕ) : RealizePair.Plan (fun i => P (n+i)) (J n) (J (n+1)) (R n) where
  mono := fun _ _ l => inc (Nat.add_lt_add_left l n)
  strictJ := J_strict _
  strictK := J_strict _
  strictR := strict _
  next i := by rw [J_base,skipAt,if_neg (by omega : ¬n+i < n),Nat.add_assoc]
  fixJ _ h := J_fix h
  fixK _ h := J_fix h
  kj := JJ le_rfl
  rk := square n


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.J_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.J_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.J_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.square
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.JJ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.plan
