-- Origin: logic-unity, module LogicUnity.CrossRepo.RnNestLemma; 22 of 432 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnLimitRowCode

/-! # RnNestLemma

3 of the 44 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnNest:
`conjRange`, `conjRange_eval`, `conjRange_scope`.
-/

namespace LogicUnity.CrossRepo.RnNest

open OriginalProblems.Patterns Ordinal

open Proofs.N61

variable {rows : Rows}

local notation "B" => RnLimitRowCode.value

/-- Conjunction of `F 0, …, F (k-1)` (true for `k = 0`). -/
def conjRange (F : ℕ → Matrix) : ℕ → Matrix
  | 0 => .le 0 0
  | j + 1 => .conj (F j) (conjRange F j)

theorem conjRange_eval (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (v : ℕ → Ord)
    (F : ℕ → Matrix) : ∀ k, (conjRange F k).eval rows allowed additive v ↔
      ∀ j < k, (F j).eval rows allowed additive v
  | 0 => by simp [conjRange, Matrix.eval]
  | k + 1 => by
    simp only [conjRange, Matrix.eval, conjRange_eval rows allowed additive v F k]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact h j h'
      · exact h0
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

theorem conjRange_scope {n : ℕ} (hn : 0 < n) (F : ℕ → Matrix) :
    ∀ k, (∀ j < k, (F j).inScope n) → (conjRange F k).inScope n
  | 0, _ => ⟨hn, hn⟩
  | k + 1, h => ⟨h k (Nat.lt_succ_self k),
      conjRange_scope hn F k (fun j hj => h j (Nat.lt_succ_of_lt hj))⟩

end LogicUnity.CrossRepo.RnNest
