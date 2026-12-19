import LogicUnity.CrossRepo.JointPinsPairRange

/-!
# The forced split holds at every translated intermediate point

Read the absolute indices in the first block by comparing its five
entries. Higher blocks satisfy the same comparisons after translation.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


theorem J_D (i n : ℕ) : J i (D n) =
    tag (skipAt i (n+2)) (P (skipAt i n)) (P (skipAt i (n+1))) := by
  rw [D,J_tag _ (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1))),
    J_base,J_base]

theorem split (n : ℕ) :
    R n (D n) = J (n+2) (D n) ∧ R n (D n) < J (n+1) (D n) ∧
    J (n+1) (D n) < J n (D n) := by
  have a := pair_bases (show n < n+1 by omega)
  have b := pair_bases (show n < n+2 by omega)
  have c := pair_bases (show n+1 < n+2 by omega)
  have d := inc (show n+1 < n+3 by omega)
  have e := inc (show n+2 < n+3 by omega)
  rw [at_D,J_D,J_D,J_D]
  simp only [skipAt,if_pos (show n < n+1 by omega),if_pos (show n+1 < n+2 by omega),
    if_pos (show n < n+2 by omega),if_neg (lt_irrefl _),if_neg (by omega : ¬n+1<n),
    if_neg (by omega : ¬n+2<n),if_neg (by omega : ¬n+2<n+1)]
  exact ⟨trivial,(compare a d b e).mpr (.inr ⟨rfl,c.lt⟩),(compare b e c e).mpr (.inl a.lt)⟩

theorem first_indices :
    D 0 = 3 ∧ R 0 (D 0) = 5 ∧ J 1 (D 0) = 6 ∧ J 0 (D 0) = 8 ∧ R 1 (D 0) = 9 := by
  have g := gap 0
  have a := pair_bases (show 0 < 1 by decide)
  have b := pair_bases (show 0 < 2 by decide)
  have c := pair_bases (show 1 < 2 by decide)
  have d : Pair (P 0) (D 0) :=
    pair_of_levels (by rw [D,level_base,tag_level];decide)
  have e : Pair (P 1) (D 0) :=
    pair_of_levels (by rw [D,level_base,tag_level];decide)
  have l := inc (show 1 < 3 by decide)
  have v := inc (show 2 < 3 by decide)
  have x := (band a l).1
  have y := (compare a l b v).mpr (.inr ⟨rfl,c.lt⟩)
  have z := (compare b v d g.2).mpr (.inr ⟨rfl,g.1⟩)
  have u := (compare d g.2 c v).mpr (.inl a.lt)
  have t := (compare c v e g.2).mpr (.inr ⟨rfl,g.1⟩)
  have w := (band e g.2).2
  have j : R 1 (D 0) = tag 3 (P 1) (D 0) := right (tag_level _ _ _)
  rw [j,at_D,J_D,J_D]
  change D 0 = 3 ∧ tag 3 (P 0) (P 1) = 5 ∧ tag 3 (P 0) (P 2) = 6 ∧
    tag 3 (P 1) (P 2) = 8 ∧ tag 3 (P 1) (D 0) = 9
  obtain ⟨_,_,b₂,b₃,b₄⟩ := initial
  change P 2 < D 0 ∧ D 0 < P 3 at g
  change tag 3 (P 1) (D 0) < P 4 at w
  change tag 3 (P 0) (D 0) < tag 3 (P 1) (P 2) at u
  clear j
  omega


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.first_indices
