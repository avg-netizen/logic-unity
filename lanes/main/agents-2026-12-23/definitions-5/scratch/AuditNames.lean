import LogicUnity.CrossRepo.RoadCrossRootPlainRunNamesProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain
open scoped Ordinal
open Ordinal
#print axioms countResults
/-- The parts of ω+1 are ω and 1. -/
example : Parts [ω,1] (ω+1) := by
  refine ⟨?_,?_,by simp⟩
  · simp [one_lt_omega0.le]
  · intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨1,(opow_one _).symm⟩
    · exact ⟨0,by rw [opow_zero]; exact List.mem_singleton.mp h⟩
/-- The natural sum of 1 and ω is ω+1, not 1+ω = ω. -/
example : NatSum 1 ω (ω+1) := ⟨[1],[ω],[ω,1],⟨List.pairwise_singleton _ _,fun p h => ⟨0,by rw [opow_zero]; exact List.mem_singleton.mp h⟩,by simp⟩,
  ⟨List.pairwise_singleton _ _,fun p h => ⟨1,by rw [opow_one]; exact List.mem_singleton.mp h⟩,by simp⟩,
  ⟨by simp [one_lt_omega0.le],fun p h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨1,(opow_one _).symm⟩
    · exact ⟨0,by rw [opow_zero]; exact List.mem_singleton.mp h⟩,by simp⟩,List.Perm.swap _ _ _⟩
/-- 1 needs three rows. -/
example : Rows 1 3 := by have := rowsFirst.2.1 0 2 rowsFirst.1; rwa [zero_add] at this
