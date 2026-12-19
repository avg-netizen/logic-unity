import LogicUnity.CrossRepo.JointPinsPairSupport

/-!
# A uniform candidate for every left translate of the third map

Rₙ sends the nth seed to the (n+2)nd and the next one to a paired
slot in that block. The two adjacent input blocks therefore share
one output block. The earlier part ends just before the new point.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


def dest (n m : ℕ) : ℕ := if m < n then m else if m = n then m+2 else m+1

theorem dest_ge (n m : ℕ) : m ≤ dest n m := by unfold dest; split_ifs <;> omega

theorem dest_le (n : ℕ) (h : i ≤ j) : dest n i ≤ dest n j := by
  unfold dest
  split_ifs <;> omega

theorem dest_lt (n : ℕ) (h : i < j) (d : j ≠ n+1) : dest n i < dest n j := by
  unfold dest
  split_ifs <;> omega

theorem tag_level (n a b : ℕ) : level (tag n a b) = n := by
  by_cases e : toLex (a,b) ∈ cells (bases n)
  · obtain ⟨h,l⟩ := (member _ _ _).mp e
    exact level_tag h l
  rw [tag,dif_neg e,level_base]

def Special (n a b : ℕ) := a = P n ∧ b < P (n+2)
instance : Decidable (Special n a b) := inferInstanceAs (Decidable (_ = _ ∧ _ < _))

noncomputable def D (n : ℕ) := tag (n+2) (P n) (P (n+1))

noncomputable def R (n : ℕ) : ℕ → ℕ :=
  fold (fun m => if m = n+1 then D n else P (dest n m))
    (fun m a b x y =>
      if m = n+1 then tag (n+2) (P n) (tag m a b)
      else if Special n a b then tag (dest n m) a b
      else tag (dest n m) x y)

theorem base (n m : ℕ) :
    R n (P m) = if m = n+1 then D n else P (dest n m) := fold_base _ _ _

theorem node (n : ℕ) (h : Pair a b) (l : b < P m) :
    R n (tag m a b) = if m = n+1 then tag (n+2) (P n) (tag m a b)
      else if Special n a b then tag (dest n m) a b
      else tag (dest n m) (R n a) (R n b) := fold_tag _ _ h l

@[simp] theorem own (n : ℕ) : R n (P n) = P (n+2) := by simp [base,dest]
@[simp] theorem fresh (n : ℕ) : R n (P (n+1)) = D n := by simp [base]

theorem late (u : n+2 ≤ m) : R n (P m) = P (m+1) := by
  rw [base,if_neg (by omega : m ≠ n+1),dest,if_neg (by omega : ¬m < n),if_neg (by omega)]

theorem destination (n i : ℕ) : level (R n i) = dest n (level i) := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,h,l,rfl⟩
  · rw [base,level_base]
    split
    · subst m
      simp [D,tag_level,dest]
    rw [level_base]
  rw [node n h l,tag_level]
  split
  · subst m
    simp [tag_level,dest]
  split <;> rw [tag_level]

theorem early (e : i < P n) : R n i = i := by
  induction i using PairSlots.induction with
  | base m =>
    have a := inc.lt_iff_lt.mp e
    rw [base,if_neg (by omega : m ≠ n+1),dest,if_pos a]
  | node m a b h l x y =>
    have g := (before h l _).mp e
    have z := l.trans (inc g)
    rw [node n h l,if_neg (by omega : m ≠ n+1),dest,if_pos g]
    split
    · rfl
    rw [x (h.lt.trans z),y z]

theorem right (h : level i = n+1) : R n i = tag (n+2) (P n) i := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,x,l,rfl⟩
  · rw [level_base] at h
    rw [h,fresh]
    rfl
  rw [tag_level] at h
  rw [node n x l,if_pos h]

theorem left (h : Pair a b) (l : b < P n) : R n (tag n a b) = tag (n+2) a b := by
  rw [node n h l,if_neg (by omega : n ≠ n+1),dest,if_neg (lt_irrefl _),if_pos rfl]
  split
  · rfl
  rw [early l,early (h.lt.trans l)]

theorem right_pair (h : level i = n+1) : Pair (P n) i ∧ i < P (n+2) :=
  ⟨pair_of_levels (by rw [level_base,h];omega),lt_base.mpr (by omega)⟩

theorem gap (n : ℕ) : P (n+2) < D n ∧ D n < P (n+3) :=
  band (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1)))

theorem deps_D (n : ℕ) : deps (D n) = {n,n+1,n+2} := by
  rw [D,deps_tag (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1)))]
  ext i
  simp
  tauto


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.own
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.fresh
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.late
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.destination
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.deps_D
