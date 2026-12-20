import LogicUnity.CrossRepo.JointPinsIntervalStrict

/-!
# A new value forced at the translated gap

Any third jump X with Rₙ ∘ X = Rₙ₊₂ ∘ Rₙ must send the very next
gap Dₙ₊₁ to the pair of intermediate images Uₙ and Vₙ.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
namespace Obstruction
variable {i j a b c d m n p q : ℕ}

noncomputable def U (n : ℕ) := tag (n+3) (P n) (P (n+1))
noncomputable def V (n : ℕ) := tag (n+3) (P n) (P (n+2))
noncomputable def Y (n : ℕ) := tag (n+4) (U n) (V n)

theorem pair_uv (n : ℕ) : Pair (U n) (V n) := by
  apply pair_of_lt
  · exact (compare (pair_bases (show n < n+1 by omega)) (inc (show n+1 < n+3 by omega))
      (pair_bases (show n < n+2 by omega)) (inc (show n+2 < n+3 by omega))).mpr
      (.inr ⟨rfl,inc (by omega)⟩)
  exact distinct (pair_bases (show n < n+1 by omega)) (inc (show n+1 < n+3 by omega))

theorem uv_low (n : ℕ) : V n < P (n+4) :=
  (band (pair_bases (show n < n+2 by omega)) (inc (show n+2 < n+3 by omega))).2

theorem shift (l : i+2 ≤ n) (h : Pair a b) (k : b < P n) (u : ¬Special i a b) :
    R i (tag n a b) = tag (n+1) (R i a) (R i b) := by
  rw [late_tag l h k,link,link,if_neg u,if_neg u]

theorem off (i n : ℕ) : ¬Special i (U n) (V n) :=
  fun w => distinct (pair_bases (show n < n+1 by omega))
    (inc (show n+1 < n+3 by omega)) i w.1

theorem step_u (n : ℕ) : R n (U n) = tag (n+4) (P n) (P (n+1)) := by
  rw [U,late_tag (by omega : n+2 ≤ n+3) (pair_bases (by omega)) (inc (by omega))]
  simp only [link,if_pos (show Special n (P n) (P (n+1)) from ⟨rfl,inc (by omega)⟩)]

theorem step_v (n : ℕ) : R n (V n) = D (n+2) := by
  have w : ¬Special n (P n) (P (n+2)) := fun e => (lt_irrefl _ e.2)
  rw [V,shift (by omega : n+2 ≤ n+3) (pair_bases (by omega)) (inc (by omega)) w,
    own,late le_rfl]
  rfl

theorem step_d (n : ℕ) : R n (D (n+1)) = tag (n+4) (D n) (P (n+3)) := by
  have u : ¬Special n (P (n+1)) (P (n+2)) := fun e => (inc (Nat.lt_succ_self n)).ne' e.1
  rw [D,shift (by omega : n+2 ≤ n+3) (pair_bases (by omega)) (inc (by omega)) u,
    fresh,late le_rfl]

theorem forced (n : ℕ) : R n (Y n) = R (n+2) (R n (D (n+1))) := by
  have g := gap n
  have h : Pair (D n) (P (n+3)) :=
    pair_of_levels (by rw [D,tag_level,level_base];omega)
  have w : ¬ Special (n+2) (D n) (P (n+3)) := fun e => g.1.ne' e.1
  rw [Y,shift (by omega : n+2 ≤ n+4) (pair_uv n) (uv_low n) (off _ _),step_u,step_v,step_d,
    shift le_rfl h (inc (by omega)) w,fresh]
  unfold D
  rw [left (pair_bases (by omega)) (inc (by omega))]

theorem unique (w : R n i = R (n+2) (R n (D (n+1)))) : i = Y n :=
  (strict _).injective (w.trans (forced n).symm)

end Obstruction

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.pair_uv
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.step_u
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.step_v
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.step_d
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.unique
