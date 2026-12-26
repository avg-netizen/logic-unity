-- Origin: logic-unity, module LogicUnity.CrossRepo.RnVeblenOmega; 10 of 1044 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnVeblenOmega

3 of the 72 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnVeblenOmega:
`ForkPos`, `ForkPos.lt`, `ForkPos.rowTwo`.
-/

namespace LogicUnity.CrossRepo.RnVeblenOmega

open Classical OriginalProblems.Patterns Ordinal

variable {rows : Rows}

/-- A `(k + 1)`-fork `c <₂ b₁ < ... < b_{k+1} = b`. -/
def ForkPos (rows : Rows) : ℕ → Ord → Ord → Prop
  | 0 => fun c b => c < b ∧ rows 2 c b
  | k + 1 => fun c b => (∃ b', ForkPos rows k c b' ∧ b' < b) ∧ rows 2 c b

theorem ForkPos.lt : ∀ {k : ℕ} {c b : Ord}, ForkPos rows k c b → c < b
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨⟨_, hf, hlt⟩, _⟩ => (ForkPos.lt hf).trans hlt

theorem ForkPos.rowTwo : ∀ {k : ℕ} {c b : Ord}, ForkPos rows k c b → rows 2 c b
  | 0, _, _, h => h.2
  | _ + 1, _, _, ⟨_, h2⟩ => h2

end LogicUnity.CrossRepo.RnVeblenOmega
