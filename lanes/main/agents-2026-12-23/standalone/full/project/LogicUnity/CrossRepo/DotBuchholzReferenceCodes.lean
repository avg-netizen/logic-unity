-- Origin: logic-unity, module LogicUnity.CrossRepo.DotBuchholzReferenceCodes; 71 of 93 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotBuchholzReferenceOrdering
import LogicUnity.CrossRepo.DotBuchholzReferenceSource
import LogicUnity.CrossRepo.RnPatternWQODichotomy
import Proofs.N61.FiniteCodeExtensions

/-! # DotBuchholzReferenceCodes

9 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotBuchholzReference:
`zero_tree_wqo`.
-/

namespace LogicUnity.CrossRepo.DotBuchholzReference

open DotBuchholzReferenceSource

open OriginalProblems.Patterns RnKruskalCover RnPatternWQODichotomy Proofs.N61

open DoubleTreeQiDiagrams

structure Enumeration (A : M2F) where
  e : Fin A.n ≃ Fin A.n
  forward : ∀ i j, A.le1 (e i) (e j) → i≤j
  interval : ∀ i j k, i≤j → j≤k → A.le1 (e i) (e k) → A.le1 (e i) (e j)

noncomputable def Enumeration.of (A : M2F) : Enumeration A := by
  let H : IsForest A.le1 := ⟨A.le1_refl,A.le1_trans _ _ _,A.le1_antisymm _ _,A.le1_forest _ _ _⟩
  let e := Classical.choose (linearize A.le1 H)
  have hs := Classical.choose_spec (linearize A.le1 H)
  exact ⟨e,hs.1,hs.2⟩

noncomputable def code {A : M2F} (E : Enumeration A) : ℕ := by
  classical
  exact encodeMatrix 2 A.n fun r i j =>
    if hi : i<A.n then if hj : j<A.n then
      if r=1 then decide (A.le1 (E.e ⟨i,hi⟩) (E.e ⟨j,hj⟩))
      else decide (A.le2 (E.e ⟨i,hi⟩) (E.e ⟨j,hj⟩))
    else false else false

@[simp] theorem code_size {A : M2F} (E : Enumeration A) : size (code E)=A.n := by
  unfold code; rw [size_encodeMatrix]

theorem code_first {A : M2F} (E : Enumeration A) {i j : ℕ} (hi : i<A.n) (hj : j<A.n) :
    rel (code E) 1 i j ↔ A.le1 (E.e ⟨i,hi⟩) (E.e ⟨j,hj⟩) := by
  unfold code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [hi,hj]

theorem code_second {A : M2F} (E : Enumeration A) {i j : ℕ} (hi : i<A.n) (hj : j<A.n) :
    rel (code E) 2 i j ↔ A.le2 (E.e ⟨i,hi⟩) (E.e ⟨j,hj⟩) := by
  unfold code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [hi,hj]

theorem code_pattern {A : M2F} (E : Enumeration A) (pos : 0<A.n) : pattern 2 (code E) := by
  refine ⟨by simpa using pos,?_⟩
  intro r hr i hi j hj k hk
  rw [code_size] at hi hj hk
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simp only [zero_add,code_first E hi hi,code_first E hi hj,code_first E hj hk,
      code_first E hi hk]
    change A.le1 _ _ ∧ (A.le1 _ _ → i≤j) ∧
      (A.le1 _ _ → A.le1 _ _ → A.le1 _ _) ∧ (i≤j → j≤k → A.le1 _ _ → A.le1 _ _)
    exact ⟨A.le1_refl _,E.forward _ _,A.le1_trans _ _ _,fun ij jk r => E.interval ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ij jk r⟩
  · simp only [show 1+1=2 by decide,code_second E hi hi,code_second E hi hj,
      code_second E hj hk,code_second E hi hk,code_first E hi hj,code_first E hj hk]
    exact ⟨A.le2_refl _,A.le2_sub _ _,A.le2_trans _ _ _,A.le2_respects _ _ _⟩

theorem cover_code {A B : M2F} (E : Enumeration A) (F : Enumeration B)
    (zero : ∀ i,A.delta i=0) (h : CodeCovers (code E) (code F)) : Covers A B := by
  obtain ⟨g,mono,s⟩ := h
  let ea : Fin (size (code E)) ≃ Fin A.n := (Fin.castOrderIso (code_size E)).toEquiv.trans E.e
  let eb : Fin (size (code F)) ≃ Fin B.n := (Fin.castOrderIso (code_size F)).toEquiv.trans F.e
  let f := eb ∘ g ∘ ea.symm
  have hf₁ (i j : Fin A.n) (h : A.le1 i j) : B.le1 (f i) (f j) := by
    have l (x : Fin A.n) : (ea.symm x).val<A.n := by simpa only [code_size] using (ea.symm x).isLt
    have r (x : Fin A.n) : (g (ea.symm x)).val<B.n := by simpa only [pat,code_size] using (g (ea.symm x)).isLt
    have a := s 1 (Or.inl rfl) (ea.symm i) (ea.symm j)
      ((code_first E (l i) (l j)).2 (by
        change A.le1 (ea (ea.symm i)) (ea (ea.symm j)); simpa))
    exact (code_first F (r i) (r j)).1 a
  have hf₂ (i j : Fin A.n) (h : A.le2 i j) : B.le2 (f i) (f j) := by
    have l (x : Fin A.n) : (ea.symm x).val<A.n := by simpa only [code_size] using (ea.symm x).isLt
    have r (x : Fin A.n) : (g (ea.symm x)).val<B.n := by simpa only [pat,code_size] using (g (ea.symm x)).isLt
    have a := s 2 (Or.inr rfl) (ea.symm i) (ea.symm j)
      ((code_second E (l i) (l j)).2 (by
        change A.le2 (ea (ea.symm i)) (ea (ea.symm j)); simpa))
    exact (code_second F (r i) (r j)).1 a
  exact ⟨⟨f,eb.injective.comp (mono.injective.comp ea.symm.injective),
    hf₁,hf₂,fun x => (zero x).symm ▸ Nat.zero_le _⟩⟩

theorem zero_tree_wqo (T : ℕ → M2T) (z : ∀ n,(T n).ord=0) :
    ∃ i j, i<j ∧ Covers (T i).toM2F (T j).toM2F := by
  let E i := Enumeration.of (T i).toM2F
  obtain ⟨i,j,ij,h⟩ := pattern2_wqo (fun i => code (E i))
    (fun i => code_pattern (E i) (T i).n_pos)
  refine ⟨i,j,ij,cover_code (E i) (E j) ?_ h⟩
  intro x
  exact Nat.eq_zero_of_le_zero ((T i).delta_le_ord x |>.trans (z i).le)

end LogicUnity.CrossRepo.DotBuchholzReference
