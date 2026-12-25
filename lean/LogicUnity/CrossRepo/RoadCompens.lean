import LogicUnity.CrossRepo.RoadPatMatAddCore
import LogicUnity.CrossRepo.RoadPatMatVal
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.OneRowCore

/-!
# The two halves of the compensation conjecture

`canonicalCoreType n true` is the order type of the core of `≤₁, …, ≤ₙ` with addition.
`canonicalAnswer (n+1)` is the order type of the values of the pure patterns of order `n+1`.
Both are at least the order type `Ordinal.type (StdLt (n+1))` of the standard matrices with `n+1` rows.
Here are the statements of the two halves, and what follows if one of the two sides *is* that type.
None of the two halves is proved here. For `n = 1` both are proved in `RoadCompensOne` (`compensation_one`).
-/

namespace LogicUnity.CrossRepo.RoadCompens
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8 PatMat

/-- Addition is not stronger than one more relation. -/
def Upper (n : ℕ) : Prop := canonicalCoreType n true ≤ canonicalAnswer (n + 1)

/-- One more relation is not stronger than addition. -/
def Lower (n : ℕ) : Prop := canonicalAnswer (n + 1) ≤ canonicalCoreType n true

theorem both_iff (n : ℕ) : Upper n ∧ Lower n ↔ canonicalCoreType n true = canonicalAnswer (n + 1) :=
  ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- If the core with addition is not longer than the matrices with `n+1` rows, the upper half holds. -/
theorem upper_of_le_std {n : ℕ} (h : canonicalCoreType n true ≤ Ordinal.type (StdLt (n + 1))) : Upper n :=
  h.trans (type_std_le (n + 1))

/-- In that case the core has exactly the type of the matrices. -/
theorem core_eq_std {n : ℕ} (h1 : 1 ≤ n) (h : canonicalCoreType n true ≤ Ordinal.type (StdLt (n + 1))) :
    canonicalCoreType n true = Ordinal.type (StdLt (n + 1)) :=
  le_antisymm h (Add.type_std_le_core n h1)

/-- If the pure patterns of order `n+1` are not longer than the matrices, the lower half holds. -/
theorem lower_of_le_std {n : ℕ} (h1 : 1 ≤ n) (h : canonicalAnswer (n + 1) ≤ Ordinal.type (StdLt (n + 1))) :
    Lower n :=
  h.trans (Add.type_std_le_core n h1)

/-- The case `n = 1` is one equation between two ordinals that are both known as such. -/
theorem one_iff : Upper 1 ∧ Lower 1 ↔ epsilonIntersectionMin = DotBuchholzReference.O := by
  rw [both_iff, one_row_core_type, show canonicalAnswer (1 + 1) = DotBuchholzReference.O from HeightChainUpper.answer_cut]

end LogicUnity.CrossRepo.RoadCompens

#print axioms LogicUnity.CrossRepo.RoadCompens.upper_of_le_std
#print axioms LogicUnity.CrossRepo.RoadCompens.one_iff
