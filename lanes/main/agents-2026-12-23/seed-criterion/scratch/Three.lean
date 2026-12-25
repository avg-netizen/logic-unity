import LogicUnity.CrossRepo.RoadMixedLeastSeven
open LogicUnity.CrossRepo.RealizeTapePointwise LogicUnity.CrossRepo.RealizeRowSolver
theorem no_three : ∀ t ≤ 8, ¬ Triple 0 3 t := by
  intro t l h
  have : 6 ≤ t := by have := LogicUnity.CrossRepo.RealizeTapeGaps.triple (by decide : 0 < 3) h; omega
  unfold Triple at h
  interval_cases t <;> revert h <;> decide +kernel
#print axioms no_three
