import LogicUnity.CrossRepo.JointPinsWellorderTail
import LogicUnity.CrossRepo.JointPinsFullLimitStagePush

/-!
# Cofinal supports obtained by appending finite tails
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

variable {X : Type} [LinearOrder X]
variable {i n : ℕ}
open RealizeAbstractRestriction

theorem tail_mono (F : Finset X) : Monotone (endSupport F) :=
  monotone_nat_of_le_succ (fun _ => Finset.subset_insert _ _)

theorem tail_tip (F : Finset X) (m : i < n) : tip X i ∈ endSupport F n :=
  tail_mono F (show i + 1 ≤ n from m) (Finset.mem_insert_self ..)

theorem tail_full (G : Finset (X ⊕ₗ ℕ)) : ∃ F : Finset X, ∃ n, G ⊆ endSupport F n := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅,0,Finset.empty_subset _⟩
  | insert a G _ ih =>
    obtain ⟨F,n,h⟩ := ih
    change X ⊕ ℕ at a
    cases a with
    | inl x =>
      exact ⟨insert x F,n,by
        rw [end_insert]
        exact Finset.insert_subset_insert _ h⟩
    | inr k =>
      exact ⟨F,max n (k+1),Finset.insert_subset_iff.mpr ⟨tail_tip F (by omega : k < max n (k+1)),
        h.trans (tail_mono F (le_max_left ..))⟩⟩

#print axioms tail_mono
#print axioms tail_tip
#print axioms tail_full

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
