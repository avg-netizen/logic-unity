-- Origin: logic-lineages, module Proofs.N61.ChainedDivisibility; 13 of 154 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.FiniteReflection

/-! # ChainedDivisibility

3 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`chainEdges`, `chainEdges_scope`, `chainEdges_eval`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

def chainEdges (m : ℕ) : Matrix :=
  andMatrix ((List.range m).map (fun i => .row 1 i (i+1)))

theorem chainEdges_scope (m : ℕ) : (chainEdges m).inScope (m+2) := by
  apply andMatrix_scope (by omega)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have h := List.mem_range.mp hi
  exact ⟨by omega,by omega⟩

theorem chainEdges_eval (R : Rows) (A : ℕ → Prop) (b : Bool) (h1 : A 1)
    (m : ℕ) (v : ℕ → Ord) :
    (chainEdges m).eval R A b v ↔ ∀ i < m, R 1 (v i) (v (i+1)) := by
  rw [chainEdges,andMatrix_eval,List.forall_mem_map]
  simp [Matrix.eval,h1]

end Proofs.N61
