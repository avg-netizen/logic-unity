-- Origin: logic-lineages, module Proofs.N61.ScaleWitness; 81 of 91 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveScalePlan
import Proofs.N61.FiniteReflection

/-! # ScaleWitness

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`rowOne_scale_shortening`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem rowOne_scale_shortening {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (h1 : A 1)
    (s : AddScale) {a l : Ord} (hla : l < a) (h : R 1 a (Order.succ (s.value a+l))) :
    ∀ p < a, ∃ d < a, p < d ∧ l < d ∧ R 1 d (s.value d+l) := by
  intro p hp
  let M := max p l
  have hM : M < a := max_lt hp hla
  let k := s.width+2
  let q := s.width+1
  let C := andMatrix (s.constraints 1)
  let ψ : Matrix := .neg (.conj (.neg (.le 0 k)) (.conj C
    (.conj (.add (s.out 1) (k+1) q) (.row 1 0 q))))
  let params : ℕ → Ord := fun i => if i=0 then M else l
  have hParams : ∀ i < 2, params i < a := by intro i _; unfold params; split <;> assumption
  have hK : 0 < k := by dsimp [k]; omega
  have ho := s.out_lt (start := 1) (by decide)
  have hC : C.inScope (k+2) := by
    apply andMatrix_scope (by omega)
    intro z hz
    exact matrix_scope_mono (by dsimp [k]; omega) (s.constraints_scope (by decide : 0 < 1) z hz)
  have hScope : ψ.inScope ([k].sum+2) := by
    have hO : s.out 1 < k+2 := by dsimp [k]; omega
    have hQ : q < k+2 := by dsimp [q,k]; omega
    simpa [ψ,Matrix.inScope] using (show (0 < k+2 ∧ k < k+2) ∧ C.inScope (k+2) ∧
      ((s.out 1 < k+2 ∧ k+1 < k+2 ∧ q < k+2) ∧ (0 < k+2 ∧ q < k+2)) from
        ⟨⟨by omega,by omega⟩,hC,⟨hO,by omega,hQ⟩,⟨by omega,hQ⟩⟩)
  let L := a :: (s.layout a ++ [s.value a+l])
  have hLen : L.length=k := by simp [L,k,AddScale.layout_length]
  let w : Fin k → Ord := fun i => L.getD i.val 0
  let v := push k w params
  have hGet (i : ℕ) (hi : i < k) : v i=L.getD i 0 := dif_pos hi
  have hv0 : v 0=a := by rw [hGet 0 hK]; rfl
  have hvLayout : ∀ i < s.width, v (1+i)=(s.layout a).getD i 0 := by
    intro i hi
    rw [hGet _ (by dsimp [k]; omega),show 1+i=i+1 by omega]
    change (s.layout a++[s.value a+l]).getD i 0=(s.layout a).getD i 0
    have hL : i < (s.layout a).length := by rwa [AddScale.layout_length]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hL]
  have hvq : v q=s.value a+l := by
    rw [hGet _ (by dsimp [q,k]; omega)]
    change (s.layout a++[s.value a+l]).getD s.width 0=s.value a+l
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right
      (by rw [AddScale.layout_length]),AddScale.layout_length,Nat.sub_self]
    rfl
  have hvm : v k=M := by simp [v,push,params]
  have hvl : v (k+1)=l := by simp [v,push,params,show ¬k+1 < k by omega,show k+1-k=1 by omega]
  have hW (i : Fin k) : w i < Order.succ (s.value a+l) := by
    have hi : i.val < L.length := by rw [hLen]; exact i.isLt
    have hi' : w i∈L := by
      unfold w
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    apply Order.lt_succ_iff.mpr
    rcases List.mem_cons.mp hi' with h|h
    · rw [h]
      exact (s.value_ge a).trans le_self_add
    · rcases List.mem_append.mp h with hl|hl
      · exact (s.layout_bounded a hl).trans le_self_add
      · exact (List.mem_singleton.mp hl).le
  have hExact := s.constraints_realized (R := R) (A := A) a v 1 hv0 hvLayout
  have hRow := rowOne_between hR h1 ((s.value_ge a).trans le_self_add) (Order.le_succ _) h
  have hS : sigma R A true (Order.succ (s.value a+l)) ψ [k] params :=
    ⟨w,hW,not_not.mpr (by
      change (¬v 0 ≤ v k) ∧ C.eval R A true v ∧
        ((true=true ∧ v (s.out 1)+v (k+1)=v q) ∧ (A 1 ∧ R 1 (v 0) (v q)))
      rw [hv0,hvm,hvq,hvl,hExact.1]
      exact ⟨hM.not_ge,(andMatrix_eval _ _ _ _ _).mpr hExact.2,⟨rfl,rfl⟩,h1,hRow⟩)⟩
  obtain ⟨f,hF,hF'⟩ := ((hR.2 1 Nat.one_pos h1 a _).mp h).2 [k] (by simp) 2 ψ hScope params hParams |>.mpr hS
  let e := push k f params
  have hOut : (¬e 0 ≤ e k) ∧ C.eval R A true e ∧
      ((true=true ∧ e (s.out 1)+e (k+1)=e q) ∧ (A 1 ∧ R 1 (e 0) (e q))) := not_not.mp hF'
  have he0 : e 0 < a := by simpa only [e,push,dif_pos hK] using hF ⟨0,hK⟩
  have heM : e k=M := by simp [e,push,params]
  have heL : e (k+1)=l := by simp [e,push,params,show ¬k+1 < k by omega,show k+1-k=1 by omega]
  have hD : M < e 0 := lt_of_not_ge (heM ▸ hOut.1)
  have hLe := s.constraints_lower e 1 ((andMatrix_eval _ _ _ _ _).mp hOut.2.1)
  have hFin : e (s.out 1)+l=e q := by
    rw [← heL]
    exact hOut.2.2.1.2
  have hTop : s.value (e 0)+l ≤ e q := (add_le_add_left hLe _).trans_eq hFin
  exact ⟨e 0,he0,(le_max_left _ _).trans_lt hD,(le_max_right _ _).trans_lt hD,
    rowOne_between hR h1 ((s.value_ge (e 0)).trans le_self_add) hTop hOut.2.2.2.2⟩

end Proofs.N61
