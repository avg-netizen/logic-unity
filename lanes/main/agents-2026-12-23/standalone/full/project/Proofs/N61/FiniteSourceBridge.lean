-- Origin: logic-lineages, module Proofs.N61.FiniteSourceBridge; 96 of 112 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveSuccessor
import Proofs.N61.FiniteReflection

/-! # FiniteSourceBridge

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`FiniteCopy`, `rowOne_iff_finiteCopy`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

def FiniteCopy (R : Rows) (k : ℕ) (b : Bool) (a c : Ord) : Prop :=
  ∀ F : Finset Ord, (∀ x ∈ F, x<c) →
    ∃ h : Ord → Ord, (∀ x ∈ F, h x<a) ∧ (∀ x ∈ F, x<a → h x=x) ∧
      (∀ x ∈ F, ∀ y ∈ F, x≤y ↔ h x≤h y) ∧
      (∀ r≤k, ∀ x ∈ F, ∀ y ∈ F, R r x y ↔ R r (h x) (h y)) ∧
      (b=true → ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x+y=z ↔ h x+h y=h z)

theorem finiteCopy_of_rewitness {R : Rows} {k : ℕ} {b : Bool} {a c : Ord}
    (h : Rewitness R k b a c) : FiniteCopy R k b a c := by
  intro F hF
  let P := F.filter (· < a)
  let m := F.card
  let n := P.card
  let e : F ≃ Fin m := F.equivFin
  let d : P ≃ Fin n := P.equivFin
  let w : Fin m → Ord := fun i => (e.symm i).val
  let v : ℕ → Ord := fun i => if hi : i<n then (d.symm ⟨i,hi⟩).val else 0
  have hv : ∀ i<n, v i<a := by
    intro i hi
    rw [show v i=(d.symm ⟨i,hi⟩).val from dif_pos hi]
    exact (Finset.mem_filter.mp (d.symm ⟨i,hi⟩).property).2
  have hw (i : Fin m) : w i<c := hF _ (e.symm i).property
  obtain ⟨f,hf,hA⟩ := h n m v w hv hw
  let H : Ord → Ord := fun x => if hx : x∈F then f (e ⟨x,hx⟩) else x
  have H_eq (x : Ord) (hx : x∈F) : H x=f (e ⟨x,hx⟩) := dif_pos hx
  have hW (x : Ord) (hx : x∈F) : push m w v (e ⟨x,hx⟩).val=x := by
    have he := (e ⟨x,hx⟩).isLt
    simp [push,he,w]
  have hG (x : Ord) (hx : x∈F) : push m f v (e ⟨x,hx⟩).val=H x := by
    have he := (e ⟨x,hx⟩).isLt
    simp [push,he,H_eq x hx]
  refine ⟨H,fun x hx => (H_eq x hx).symm ▸ hf _,?_,?_,?_,?_⟩
  · intro x hx hL
    let j : Fin n := d ⟨x,Finset.mem_filter.mpr ⟨hx,hL⟩⟩
    have hV : v j.val=x := by
      have hj := j.isLt
      simp [v,hj,j]
    have hPush (q : Fin m → Ord) : push m q v (m+j.val)=x := by
      have hB : ¬ m+j.val<m := by omega
      rw [push,dif_neg hB,show m+j.val-m=j.val by omega,hV]
    have hEq := hA (.eqn (e ⟨x,hx⟩).val (m+j.val))
      ⟨((e ⟨x,hx⟩).isLt).trans_le (Nat.le_add_right m n),by have h := j.isLt; omega⟩
    simpa only [Matrix.eval,hW x hx,hG x hx,hPush,true_iff] using hEq
  · intro x hx y hy
    have hL := hA (.le (e ⟨x,hx⟩).val (e ⟨y,hy⟩).val)
      ⟨(e ⟨x,hx⟩).isLt.trans_le (Nat.le_add_right m n),(e ⟨y,hy⟩).isLt.trans_le (Nat.le_add_right m n)⟩
    simpa only [Matrix.eval,hW x hx,hW y hy,hG x hx,hG y hy] using hL
  · intro r hr x hx y hy
    have hL := hA (.row r (e ⟨x,hx⟩).val (e ⟨y,hy⟩).val)
      ⟨(e ⟨x,hx⟩).isLt.trans_le (Nat.le_add_right m n),(e ⟨y,hy⟩).isLt.trans_le (Nat.le_add_right m n)⟩
    simpa only [Matrix.eval,hr,true_and,hW x hx,hW y hy,hG x hx,hG y hy] using hL
  · intro hB x hx y hy z hz
    have hL := hA (.add (e ⟨x,hx⟩).val (e ⟨y,hy⟩).val (e ⟨z,hz⟩).val)
      ⟨(e ⟨x,hx⟩).isLt.trans_le (Nat.le_add_right m n),(e ⟨y,hy⟩).isLt.trans_le (Nat.le_add_right m n),
        (e ⟨z,hz⟩).isLt.trans_le (Nat.le_add_right m n)⟩
    simpa only [Matrix.eval,hB,true_and,hW x hx,hW y hy,hW z hz,hG x hx,hG y hy,hG z hz] using hL

theorem rewitness_of_finiteCopy {R : Rows} {k : ℕ} {b : Bool} {a c : Ord} (ha : a≤c)
    (h : FiniteCopy R k b a c) : Rewitness R k b a c := by
  intro n m v w hv hw
  let W := push m w v
  let F := (Finset.range (m+n)).image W
  have hMem (i : ℕ) (hi : i<m+n) : W i∈F :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hWO (i : ℕ) (hi : i<m+n) : W i<c := by
    unfold W push
    split
    · exact hw _
    · exact (hv _ (by omega)).trans_le ha
  have hF (x : Ord) (hx : x∈F) : x<c := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hWO i (Finset.mem_range.mp hi)
  obtain ⟨H,hH,hFix,hOrd,hRows,hAdd⟩ := h F hF
  let f : Fin m → Ord := H ∘ w
  have hP (i : ℕ) (hi : i<m+n) : push m f v i=(H ∘ W) i := by
    by_cases hI : i<m
    · simp only [W,push,dif_pos hI,Function.comp_apply,f]
    · simp only [W,push,dif_neg hI,Function.comp_apply]
      have hh : v (i-m) < a := hv _ (by omega)
      exact (hFix _ (by simpa only [W,push,dif_neg hI] using hMem i hi) hh).symm
  refine ⟨f,?_,?_⟩
  · intro i
    apply hH
    have E := hMem i.val (i.isLt.trans_le (Nat.le_add_right m n))
    simpa only [W,push,dif_pos i.isLt,f,Function.comp_apply] using E
  intro M hM
  have E := map_matrix (R := R) (A := (· ≤ k)) (additive := b) (v := W) (f := H ∘ W) hM
    (fun i hi j hj => le_antisymm_iff.trans ((and_congr (hOrd _ (hMem i hi) _ (hMem j hj)).symm
      (hOrd _ (hMem j hj) _ (hMem i hi)).symm).trans (le_antisymm_iff.symm)))
    (fun i hi j hj => (hOrd _ (hMem i hi) _ (hMem j hj)).symm)
    (fun r hr i hi j hj => (hRows _ hr _ (hMem i hi) _ (hMem j hj)).symm)
    (fun hB i hi j hj l hl => (hAdd hB _ (hMem i hi) _ (hMem j hj) _ (hMem l hl)).symm)
  exact E.symm.trans (matrix_eval_agrees R _ b M hM hP).symm

theorem rowOne_iff_finiteCopy {R : Rows} {k : ℕ} {b : Bool}
    (hR : presents (· ≤ k) b R) (hk : 1≤k) (a c : Ord) :
    R 1 a c ↔ a≤c ∧ FiniteCopy R k b a c := by
  rw [rowOne_iff_rewitness hR hk]
  exact and_congr_right (fun ha => ⟨finiteCopy_of_rewitness,rewitness_of_finiteCopy ha⟩)

end Proofs.N61
