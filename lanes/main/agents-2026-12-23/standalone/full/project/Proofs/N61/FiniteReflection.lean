-- Origin: logic-lineages, module Proofs.N61.FiniteReflection; 128 of 158 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.IV6Levels
import Proofs.N61.ZeroLanguage

/-! # FiniteReflection

21 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`atomList`, `atomList_scope`, `mem_atomList_le`, `mem_atomList_row`, `andMatrix`, `andMatrix_scope`,
`andMatrix_eval`, `signedLit`, `signedLit_scope`, `signedLit_eval`, `AgreeMatrices`, `Rewitness`,
`rowOne_iff_rewitness`.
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

theorem mem_atomList_eq {k n i j : ℕ} (hi : i<n) (hj : j<n) :
    Matrix.eqn i j ∈ atomList k n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,by simp⟩⟩

theorem mem_atomList_le {k n i j : ℕ} (hi : i<n) (hj : j<n) :
    Matrix.le i j ∈ atomList k n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,by simp⟩⟩

theorem mem_atomList_row {k n r i j : ℕ} (hr : r≤k) (hi : i<n) (hj : j<n) :
    Matrix.row r i j ∈ atomList k n := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.lt_succ_of_le hr),rfl⟩))⟩⟩

theorem mem_atomList_add {k n i j l : ℕ} (hi : i<n) (hj : j<n) (hl : l<n) :
    Matrix.add i j l ∈ atomList k n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_append_right _
      (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩)⟩⟩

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

def AgreeMatrices (R : Rows) (k : ℕ) (b : Bool) (n : ℕ) (v w : ℕ → Ord) : Prop :=
  ∀ p : Matrix, p.inScope n → (p.eval R (· ≤ k) b v ↔ p.eval R (· ≤ k) b w)

theorem agreeMatrices_iff_atoms (R : Rows) (k : ℕ) (b : Bool) (n : ℕ) (v w : ℕ → Ord) :
    AgreeMatrices R k b n v w ↔
      ∀ p ∈ atomList k n, (p.eval R (· ≤ k) b v ↔ p.eval R (· ≤ k) b w) := by
  refine ⟨fun h p hp => h p (atomList_scope hp),?_⟩
  intro h p hp
  induction p with
  | eqn i j => exact h _ (mem_atomList_eq hp.1 hp.2)
  | le i j => exact h _ (mem_atomList_le hp.1 hp.2)
  | row r i j =>
    by_cases hr : r≤k
    · exact h _ (mem_atomList_row hr hp.1 hp.2)
    · simp [Matrix.eval,hr]
  | add i j l => exact h _ (mem_atomList_add hp.1 hp.2.1 hp.2.2)
  | neg p ih => exact not_congr (ih hp)
  | conj p q ih ih' => exact and_congr (ih hp.1) (ih' hp.2)

noncomputable def describeTuple (R : Rows) (k : ℕ) (b : Bool) (m : ℕ) (v : ℕ → Ord) : Matrix :=
  andMatrix ((atomList k m).map (signedLit R (· ≤ k) b v))

theorem describeTuple_scope (R : Rows) (k : ℕ) (b : Bool) (m : ℕ) (v : ℕ → Ord) (hm : 0<m) :
    (describeTuple R k b m v).inScope m := by
  apply andMatrix_scope hm
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact signedLit_scope R _ b v (atomList_scope hq)

theorem describeTuple_eval (R : Rows) (k : ℕ) (b : Bool) (m : ℕ) (v w : ℕ → Ord) :
    (describeTuple R k b m v).eval R (· ≤ k) b w ↔ AgreeMatrices R k b m v w := by
  rw [describeTuple,andMatrix_eval,agreeMatrices_iff_atoms]
  simp only [List.forall_mem_map,signedLit_eval]

theorem matrix_scope_zero (p : Matrix) : ¬ p.inScope 0 := by
  induction p with
  | eqn i j | le i j | row _ i j | add i j _ => simp [Matrix.inScope]
  | neg p ih => exact ih
  | conj p q ih ih' => simp [Matrix.inScope,ih]

def Rewitness (R : Rows) (k : ℕ) (b : Bool) (a c : Ord) : Prop :=
  ∀ (n m : ℕ) (v : ℕ → Ord) (w : Fin m → Ord), (∀ i<n, v i<a) → (∀ j, w j<c) →
    ∃ f : Fin m → Ord, (∀ j, f j<a) ∧ AgreeMatrices R k b (m+n) (push m w v) (push m f v)

theorem rewitness_of_present_row {R : Rows} {k j : ℕ} {b : Bool}
    (hR : presents (· ≤ k) b R) (hj : 0<j) (hjk : j≤k) {a c : Ord} (h : R j a c) :
    Rewitness R k b a c := by
  intro n m v w hv hw
  by_cases hn : 0 < m+n
  · let D := describeTuple R k b (m+n) (push m w v)
    have hD : D.inScope (m+n) := describeTuple_scope _ _ _ _ _ hn
    have hs : sigma R (· ≤ k) b c (.neg D) [m] v := by
      refine ⟨w,hw,fun hn => hn ((describeTuple_eval _ _ _ _ _ _).mpr (fun _ _ => Iff.rfl))⟩
    have hsc : (.neg D : Matrix).inScope ([m].sum+n) := by simpa [Matrix.inScope] using hD
    have hwit := ((hR.2 j hj hjk a c).mp h).2 [m] (by simpa using Nat.succ_le_of_lt hj) n
      (.neg D) hsc v hv |>.mpr hs
    obtain ⟨f,hf,hh⟩ := hwit
    have hF : D.eval R (· ≤ k) b (push m f v) := not_not.mp hh
    exact ⟨f,hf,(describeTuple_eval _ _ _ _ _ _).mp hF⟩
  · have hm : m=0 := by omega
    subst m
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,?_⟩
    intro p hp
    have hn : n=0 := by omega
    subst n
    exact False.elim (matrix_scope_zero p hp)

theorem rowOne_iff_rewitness {R : Rows} {k : ℕ} {b : Bool}
    (hR : presents (· ≤ k) b R) (hk : 1≤k) (a c : Ord) :
    R 1 a c ↔ a≤c ∧ Rewitness R k b a c := by
  refine ⟨fun h => ⟨((hR.2 1 Nat.one_pos hk _ _).mp h).1,
    rewitness_of_present_row hR Nat.one_pos hk h⟩,?_⟩
  rintro ⟨hac,h⟩
  refine (hR.2 1 Nat.one_pos hk a c).mpr ⟨hac,fun ks hks n p hp v hv => ?_⟩
  refine ⟨one_block_up hac p ks hks v,?_⟩
  intro H
  rcases ks with (_|⟨m,(_|⟨l,ls⟩)⟩)
  · exact H
  · obtain ⟨w,hw,hW⟩ := H
    obtain ⟨f,hf,hEq⟩ := h n m v w hv hw
    have hp' : p.inScope (m+n) := by simpa using hp
    exact ⟨f,hf,fun h => hW ((hEq p hp').mpr h)⟩
  · simp at hks

end Proofs.N61
