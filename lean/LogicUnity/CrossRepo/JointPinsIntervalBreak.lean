import LogicUnity.CrossRepo.JointPinsIntervalForced

/-!
# A finite obstruction to adding the next two jumps

The outer maps agree at the old input and separate at the forced
image. Three instances of the application law already contradict
one another. No regularity of the two proposed new maps is needed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Obstruction
variable {i j a b c d m n p q : ℕ}

theorem separates_u (n : ℕ) : J (n+3) (U n) < R (n+1) (U n) := by
  have h := pair_bases (show n < n+1 by omega)
  have l := inc (show n+1 < n+3 by omega)
  have w : ¬Special (n+1) (P n) (P (n+1)) := fun e => h.lt.ne e.1
  rw [U,J_tag _ h l,skip_after (n:=n+1) le_rfl,J_fix l,J_fix (h.lt.trans l),
    shift le_rfl h l w,early h.lt,own]
  exact (compare h (inc (by omega : n+1 < n+4))
    (pair_bases (by omega : n < n+3)) (inc (by omega))).mpr (.inr ⟨rfl,l⟩)

theorem separates (n : ℕ) : J (n+3) (Y n) < R (n+1) (Y n) := by
  have h := pair_uv n
  have l := uv_low n
  have w := off (n+1) n
  have r := show n+1+2 ≤ n+4 by omega
  rw [Y,J_tag _ h l,shift r h l w]
  have k := J_lt (n+3) l
  have u := PairSlots.high (n+1) (by omega : n+4 ≠ n+1+1) l
  rw [skip_after (n:=n+1) r] at k ⊢
  rw [late_dest r] at u
  exact (compare (J_pair _ h) k (shift_pair _ h w) u).mpr (.inl (separates_u n))

theorem obstruction (n : ℕ) (X Z : ℕ → ℕ)
    (t : R n (X (D (n+1))) = R (n+2) (R n (D (n+1))))
    (r : Z (R (n+1) (D (n+1))) = R (n+1) (X (D (n+1))))
    (j : Z (J (n+3) (D (n+1))) = J (n+3) (X (D (n+1)))) : False := by
  rw [unique t,(PairSlots.split (n+1)).1] at r
  rw [unique t] at j
  exact (separates n).ne (j.symm.trans r)

theorem no_maps (n : ℕ) :
    ¬ ∃ X Z : ℕ → ℕ, (∀ i, R n (X i) = R (n+2) (R n i)) ∧
      (∀ i, Z (R (n+1) i) = R (n+1) (X i)) ∧ (∀ i, Z (J (n+3) i) = J (n+3) (X i)) := by
  rintro ⟨X,Z,t,r,j⟩
  exact obstruction n X Z (t _) (r _) (j _)

end Obstruction

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.separates_u
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.separates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.obstruction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.no_maps
