-- Origin: logic-lineages, module Proofs.N61.FiniteReflection; 44 of 158 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import OriginalProblems.Patterns

/-! # FiniteReflection

10 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`atomList`, `atomList_scope`, `mem_atomList_le`, `mem_atomList_row`, `andMatrix`, `andMatrix_scope`,
`andMatrix_eval`, `signedLit`, `signedLit_scope`, `signedLit_eval`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

def atomList (k n : ℕ) : List Matrix :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    [.eqn i j,.le i j] ++ (List.range (k+1)).map (fun r => .row r i j) ++
      (List.range n).map (fun l => .add i j l)

theorem atomList_scope {k n : ℕ} {p : Matrix} (h : p ∈ atomList k n) : p.inScope n := by
  simp only [atomList,List.mem_flatMap,List.mem_range,List.mem_append,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false] at h
  obtain ⟨i,hi,j,hj,((rfl|rfl)|⟨r,hr,rfl⟩)|⟨l,hl,rfl⟩⟩ := h
  · exact ⟨hi,hj⟩
  · exact ⟨hi,hj⟩
  · exact ⟨hi,hj⟩
  · exact ⟨hi,hj,hl⟩

theorem mem_atomList_le {k n i j : ℕ} (hi : i<n) (hj : j<n) :
    Matrix.le i j ∈ atomList k n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,by simp⟩⟩

theorem mem_atomList_row {k n r i j : ℕ} (hr : r≤k) (hi : i<n) (hj : j<n) :
    Matrix.row r i j ∈ atomList k n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.lt_succ_of_le hr),rfl⟩))⟩⟩

def andMatrix : List Matrix → Matrix
  | [] => .eqn 0 0
  | p::ps => .conj p (andMatrix ps)

theorem andMatrix_scope {n : ℕ} (hn : 0 < n) {ps : List Matrix}
    (h : ∀ p ∈ ps, Matrix.inScope n p) : Matrix.inScope n (andMatrix ps) := by
  induction ps with
  | nil => exact ⟨hn,hn⟩
  | cons p ps ih =>
    exact ⟨h _ (List.mem_cons_self ..),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem andMatrix_eval (R : Rows) (A : ℕ → Prop) (b : Bool) (v : ℕ → Ord) (ps : List Matrix) :
    (andMatrix ps).eval R A b v ↔ ∀ p ∈ ps, p.eval R A b v := by
  induction ps with
  | nil => simp [andMatrix,Matrix.eval]
  | cons p ps ih => simp [andMatrix,Matrix.eval,ih]

noncomputable def signedLit (R : Rows) (A : ℕ → Prop) (b : Bool) (v : ℕ → Ord) (p : Matrix) : Matrix :=
  if p.eval R A b v then p else .neg p

theorem signedLit_scope (R : Rows) (A : ℕ → Prop) (b : Bool) (v : ℕ → Ord) {n : ℕ} {p : Matrix}
    (h : p.inScope n) : (signedLit R A b v p).inScope n := by
  unfold signedLit
  split <;> exact h

theorem signedLit_eval (R : Rows) (A : ℕ → Prop) (b : Bool) (v w : ℕ → Ord) (p : Matrix) :
    (signedLit R A b v p).eval R A b w ↔ (p.eval R A b v ↔ p.eval R A b w) := by
  by_cases h : p.eval R A b v <;> simp [signedLit,Matrix.eval,h]

end Proofs.N61
