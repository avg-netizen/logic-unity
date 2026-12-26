-- Origin: logic-unity, module LogicUnity.CrossRepo.RnTopPoint; 9 of 440 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnTopPoint

5 of the 44 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnTopPoint:
`e`, `w`, `LeastPair`, `w_lt_we`.
-/

namespace LogicUnity.CrossRepo.RnTopPoint

open OriginalProblems.Patterns Ordinal

/-- `ε₀`. -/
noncomputable abbrev e : Ord := veblen 1 0

/-- `ε₀·ω = ω^(ε₀+1)`, the least `<₂`-source. -/
noncomputable abbrev w : Ord := e * ω

theorem e_pos : 0 < e := veblen_pos

/-- The pointwise least `<₂`-pair is `ε₀·ω <₂ ε₀·(ω+1)`: every pair has source `≥ ε₀·ω` and
target `≥ ε₀·(ω+1)`. -/
def LeastPair (rows : Rows) : Prop := ∀ p q, p < q → rows 2 p q → w ≤ p ∧ w + e ≤ q

theorem w_lt_we : w < w + e := by simpa using (add_lt_add_iff_left w).2 e_pos

end LogicUnity.CrossRepo.RnTopPoint
