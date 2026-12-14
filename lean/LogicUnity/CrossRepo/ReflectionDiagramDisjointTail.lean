import LogicUnity.CrossRepo.ReflectionDiagramClipping

/-! A disjoint common tail yields a balanced even fact at its full
width. No source/target overlap or interpolation is asserted here. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem even_fact_of_common_tail {a e c : Ω} {L R : List Ω}
    (len : L.length = R.length) (wide : 2 ≤ L.length)
    (ord : (L ++ R).Pairwise (· < ·)) (head : L.head? = some a)
    (lastL : L.getLast? = some e) (lastR : R.getLast? = some c) (ec : e < c)
    (f : Map Fact e c true) (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (pin : ∀ (i : ℕ) (x : Point e) (y : Ω),
      L[i]? = some x.val → R[i]? = some y → (f.fn x).val = y)
    (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    Fact (L ++ R) L.length := by
  have endTop : (L ++ R).getLast? = some c := by simp [List.getLast?_append,lastR]
  have large : 3 ≤ (L ++ R).length := by simp only [List.length_append]; omega
  have first : (L ++ R).head? = some a := by
    have ne : L ≠ [] := by intro eq; simp [eq] at wide
    simpa [List.head?_append_of_ne_nil _ ne] using head
  have endSource : (L ++ R)[(L ++ R).length-1-L.length]? = some e := by
    have idx : (L ++ R).length-1-L.length = L.length-1 := by
      simp only [List.length_append]
      omega
    rw [idx,List.getElem?_append_left (by omega)]
    exact (List.getLast?_eq_getElem?).symm.trans lastL
  apply (fact_iff_candidate endTop).2
  have high : (L.length != 1) = true := bne_iff_ne.mpr (by omega)
  rw [high]
  refine ⟨⟨ord,by omega,by simp only [List.length_append]; omega⟩,
    large,a,e,first,endSource,ec,f,⟨fixed,?_,cap⟩⟩
  intro i x y hx hy
  have lti := (List.getElem?_eq_some_iff.mp hy).1
  simp only [List.length_append] at lti
  rw [List.getElem?_append_left (by omega : i < L.length)] at hx
  rw [List.getElem?_append_right (by omega : L.length ≤ i+L.length),
    Nat.add_sub_cancel] at hy
  exact pin i x y hx hy

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.even_fact_of_common_tail
