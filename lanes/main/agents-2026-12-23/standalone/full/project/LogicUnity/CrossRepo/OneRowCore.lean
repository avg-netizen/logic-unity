-- Origin: logic-unity, module LogicUnity.CrossRepo.OneRowCore; 7 of 89 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import LogicUnity.CrossRepo.GlobalImage
import LogicUnity.CrossRepo.GlobalMove

/-! # OneRowCore

1 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`one_row_core`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8

open scoped Ordinal Classical

variable {R : Rows} {m : ℕ}

/-- Every coordinate below μ is signed minimal somewhere. Every signed
minimal realization of a finite one-row diagram lies entirely below μ. -/
theorem one_row_core (hR : presents (· ≤ 1) true R) :
    sourceCore 1 true R = Set.Iio epsilonIntersectionMin :=
  Set.Subset.antisymm
    (sourceCore_one_subset_of_global_epsilon_move hR (global_epsilon_move hR))
    (one_row_initial hR)

end LogicUnity.CrossRepo
