import LogicUnity.CrossRepo.DotLongPortRightClip

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem core_parent {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (T : Row) :
    fromEnd (completedCore r T++[i+1]) 3=fromEnd r.1 3 := by
  let A := (r.1.drop r.2).dropLast
  let B := r.1.take r.2++T
  obtain ⟨size,step⟩ := suitable_size row suit
  have lenA : A.length=r.1.length-r.2-1 := by simp [A,List.length_dropLast,List.length_drop]
  have atLeast : 2≤A.length := by omega
  have rhsFit : r.1.length-3<r.1.length := by omega
  have lhsFit : (B++A++[i+1]).length-3<(B++A++[i+1]).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega
  have ix : (B++A++[i+1]).length-3=B.length+(A.length-2) := by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega
  have j : A.length-2<A.length := by omega
  change fromEnd (B++A++[i+1]) 3=fromEnd r.1 3
  rw [fromEnd,fromEnd,List.getD_eq_getElem _ _ lhsFit,List.getD_eq_getElem _ _ rhsFit]
  have eq : (B++A++[i+1])[(B++A++[i+1]).length-3]'lhsFit=A[A.length-2] := by
    rw [List.getElem_append_left (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),
      List.getElem_append_right (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)]
    congr 1
    omega
  rw [eq]
  dsimp only [A] at lenA ⊢
  rw [List.getElem_dropLast,List.getElem_drop]
  congr 1
  omega

theorem range_parent {i k : ℕ} (L : Row) (hk : 0<k) :
    fromEnd (L++[i]++List.range' (i+1) (k+1)) 3=i+k-1 := by
  by_cases e : k=1
  · subst k
    have r : List.range' (i+1) 2=[i+1,i+2] := by rfl
    rw [r]
    unfold fromEnd
    have idx : (L++[i]++[i+1,i+2]).length-3=L.length := by simp
    rw [idx,List.getD_eq_getElem _ _ (by simp)]
    rw [List.getElem_append_left (by simp),List.getElem_append_right le_rfl]
    simp
  · have k2 : 2≤k := by omega
    unfold fromEnd
    have fit : (L++[i]++List.range' (i+1) (k+1)).length-3<
      (L++[i]++List.range' (i+1) (k+1)).length := by simp <;> omega
    rw [List.getD_eq_getElem _ _ fit,List.getElem_append_right (by simp <;> omega),List.getElem_range']
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_range']
    omega

theorem block_row_shape (r : Row×ℕ) (i : ℕ) (T : Row) (k : ℕ)
    (hk : k<(compBlock r i T).length) :
    ∃ S : Row,(compBlock r i T)[k].1 =
      completedCore r S++List.range' (i+1) (k+1) := by
  by_cases early : k<T.length
  · refine ⟨T.take (k+1),?_⟩
    unfold compBlock
    rw [List.getElem_append_left (by simp; exact early),List.getElem_map,List.getElem_range]
  · have eq : k=T.length := by rw [comp_block_length] at hk; omega
    subst k
    refine ⟨T,?_⟩
    unfold compBlock
    rw [List.getElem_append_right (by simp)]
    have ix : T.length-((List.range T.length).map (fun k=>
        (completedCore r (T.take (k+1))++List.range' (i+1) (k+1),r.2+k+1))).length=0 := by simp
    simp only [ix,List.getElem_cons_zero]

theorem block_parent {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (T : Row) (k : ℕ)
    (hk : k<(compBlock r i T).length) :
    fromEnd (compBlock r i T)[k].1 3 =
      if k=0 then fromEnd r.1 3 else i+k-1 := by
  obtain ⟨S,e⟩ := block_row_shape r i T k hk
  rw [e]
  by_cases z : k=0
  · subst k
    simp only [Nat.zero_add,if_pos rfl]
    change fromEnd (completedCore r S++[i+1]) 3=fromEnd r.1 3
    exact core_parent row suit S
  · rw [if_neg z]
    obtain ⟨L,h⟩ := core_owned row suit S
    rw [h]
    exact range_parent L (by omega)

#print axioms core_parent
#print axioms block_parent
end LogicUnity.CrossRepo.DotLongPortExposure
