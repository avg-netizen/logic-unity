-- Origin: logic-lineages, module Proofs.N61.FiniteDisplacements; 13 of 113 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.FiniteReflection

/-! # FiniteDisplacements

3 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`chainMatrix`, `chainMatrix_scope`, `chainMatrix_eval`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

def chainMatrix (n : ℕ) : Matrix :=
  andMatrix ((List.range n).map (fun i => .neg (.le (i+1) i)))

theorem chainMatrix_scope (n : ℕ) :
    (chainMatrix n).inScope (n+2) := by
  apply andMatrix_scope (by omega)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hk := List.mem_range.mp hi
  exact ⟨by omega,by omega⟩

theorem chainMatrix_eval (R : Rows) (A : ℕ → Prop) (b : Bool) (n : ℕ) (v : ℕ → Ord) :
    (chainMatrix n).eval R A b v ↔ ∀ i<n, v i < v (i+1) := by
  rw [chainMatrix,andMatrix_eval,List.forall_mem_map]
  simp [Matrix.eval,not_le]

end Proofs.N61
