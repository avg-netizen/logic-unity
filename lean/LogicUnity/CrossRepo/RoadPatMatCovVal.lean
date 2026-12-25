import LogicUnity.CrossRepo.RoadPatMatCov
import LogicUnity.CrossRepo.RoadPatMatVal

/-!
# Patterns and Bashicu matrices: a covered standard matrix is not larger, by the values

* `Covers.val_le`: a matrix covered by another one has no larger value. For all matrices, standard or not.
* **`covOrd`**: a standard matrix that is covered by a standard one is not larger, for every number N of rows. The proof uses ordinals (`val`).
-/

namespace LogicUnity.CrossRepo.PatMat

variable {N : ℕ} {A B : Mx N}

theorem Covers.val_le (h : Covers A B) : val A ≤ val B := by
  obtain ⟨f, f1, f2, f3⟩ := h
  obtain ⟨g, ⟨g1, g2⟩, gv⟩ := exists_cov B
  exact PatMat.val_le A (f := g ∘ f) ⟨fun i j l lj => g1 _ _ (f1 i j l lj) (f2 j lj), fun k _ h2 i j lj a => g2 k ‹_› h2 _ _ (f2 j lj) (f3 k h2 i j lj a)⟩ fun i l => gv _ (f2 i l)
/-- **A standard matrix that is covered by a standard one is not larger.** -/
theorem covOrd (N : ℕ) : CovOrd N := fun A B hA hB h => by
  rcases std_total hA hB with l | rfl | l
  · exact l.le
  · exact Le.refl _
  · exact absurd (val_lt l) h.val_le.not_gt

end LogicUnity.CrossRepo.PatMat
#print axioms LogicUnity.CrossRepo.PatMat.covOrd
