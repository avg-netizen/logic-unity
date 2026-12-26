-- Origin: logic-unity, module LogicUnity.CrossRepo.RnWrappingMinima; 20 of 205 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnExtentSuccessor

/-! # RnWrappingMinima

4 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnWrappingMinima:
`minimumMap`, `minimumMap_le`, `minimumMap_strictMono`, `minimumMap_isLeast_of_cov`.
-/

namespace LogicUnity.CrossRepo.RnWrappingMinima

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

/-- The vector of separately defined coordinate minima. -/
noncomputable def minimumMap (rows : Rows) (P : Pat2) : Fin P.n → Ord :=
  fun i => leastVal rows P i

/-- Every cover is pointwise above the coordinate-minimum vector. -/
theorem minimumMap_le {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : Cov rows P f) : minimumMap rows P ≤ f :=
  fun i => leastVal_le i hf

/-- Coordinate minima of strict finite covers remain strictly increasing.
A cover attaining the later coordinate supplies the strict inequality. -/
theorem minimumMap_strictMono {rows : Rows} {P : Pat2}
    (hne : ∃ f, Cov rows P f) : StrictMono (minimumMap rows P) := by
  intro i j hij
  obtain ⟨f, hf, hfj⟩ := leastVal_attained j hne
  exact (minimumMap_le hf i).trans_lt ((hf.1 hij).trans_eq hfj)

/-- Once relation preservation is proved, joint attainment gives a
pointwise least cover. This lemma does not assert that preservation in general. -/
theorem minimumMap_isLeast_of_cov {rows : Rows} {P : Pat2}
    (hmu : Cov rows P (minimumMap rows P)) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  ⟨hmu, fun _ hf => minimumMap_le hf⟩

end LogicUnity.CrossRepo.RnWrappingMinima
