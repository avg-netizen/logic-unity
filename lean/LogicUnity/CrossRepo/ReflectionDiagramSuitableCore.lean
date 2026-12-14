import LogicUnity.CrossRepo.ReflectionDiagramCriticalGap

/-! A one-overlap high map is exactly the five-pin suitable-row target:
the two extra pins can canonically be chosen as successors. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder FirstOrder.Language Ordinal Order
open DiagramLanguage ReflectionPinnedType

theorem map_succ {e c u : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (hu : u+1 ≤ e) :
    (f.fn ⟨u+1,hu⟩).val = (f.fn ⟨u,(lt_add_one u).le.trans hu⟩).val+1 := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  let a : Point e := ⟨u,(lt_add_one u).le.trans hu⟩
  let b : Point e := ⟨u+1,hu⟩
  have lt := (Clipping.map_lt f a b).2 (show a < b from lt_add_one u)
  apply le_antisymm _ (add_one_le_iff.mpr lt)
  apply le_of_not_gt
  intro gap
  let x : Point c := ⟨(f.fn a).val+1,(show (f.fn a).val+1 < (f.fn b).val from gap).le.trans (f.fn b).prop⟩
  obtain ⟨y,ay,yb,-⟩ := (@exists_between_map language (Point e) (Point c) Empty E C f
    Symbol.lt ⊤ Empty.elim a b).1
      ⟨x,lt_add_one (f.fn a).val,gap,by simp [Holds]⟩
  exact (not_lt_of_ge (add_one_le_iff.mpr (show u < y.val from ay))
    (show y.val < u+1 from yb))

/-- Only the first source point has to overlap with its first image,
at the source cap. The two unused inner pins can be supplied canonically. -/
theorem suitable_five_of_one_overlap {a e c : Ordinal.{0}}
    (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e)
    (cap : (f.fn ⟨e,show e ≤ e from le_rfl⟩).val = c) :
    Fact [a,a+1,e,e+1,c] 2 := by
  have gap := critical_image_gap f ae.le (hit.symm ▸ ae) fixed
  have one : (1 : Ordinal) < ω ^ (ω : Ordinal) :=
    one_lt_omega0.trans_le (right_le_opow ω one_lt_omega0)
  have ae' : a+1 < e := ((isNormal_add_right a).strictMono one).trans_le (hit ▸ gap)
  have hs : (f.fn ⟨a+1,ae'.le⟩).val = e+1 := (map_succ f ae'.le).trans (congrArg (·+1) hit)
  have ec' := (Clipping.map_lt f ⟨a+1,ae'.le⟩ ⟨e,show e ≤ e from le_rfl⟩).2 ae'
  change (f.fn ⟨a+1,ae'.le⟩).val < (f.fn ⟨e,show e ≤ e from le_rfl⟩).val at ec'
  rw [hs,cap] at ec'
  have aa := lt_add_one a
  have ee := lt_add_one e
  have strictly : ([a,a+1,e,e+1,c] : List Ordinal).Pairwise (· < ·) := by
    simp [List.pairwise_cons,aa,ae,ec,ae',ec',ee,
      ae.trans ee,ae.trans ec,ae'.trans ee,ae'.trans ec]
  apply (fact_iff_candidate (show ([a,a+1,e,e+1,c] : List Ordinal).getLast? = some c from rfl)).2
  change candidate Fact c [a,a+1,e,e+1,c] 2 true
  refine ⟨⟨strictly,by decide,by simp⟩,by simp,a,e,rfl,rfl,ec,f,⟨fixed,?_ ,cap⟩⟩
  intro i x y sx sy
  have idx := (List.getElem?_eq_some_iff.mp sy).1
  have le : i < 3 := by simp only [List.length_cons,List.length_nil] at idx; omega
  interval_cases i
  · have ex : x = ⟨a,ae.le⟩ := Subtype.ext (Option.some.inj sx.symm)
    have ey : e = y := Option.some.inj sy
    change (f.fn x).val = y
    exact (congrArg (fun p : Point e => (f.fn p).val) ex).trans (hit.trans ey)
  · have ex : x = ⟨a+1,ae'.le⟩ := Subtype.ext (Option.some.inj sx.symm)
    have ey : e+1 = y := Option.some.inj sy
    change (f.fn x).val = y
    exact (congrArg (fun p : Point e => (f.fn p).val) ex).trans (hs.trans ey)
  · have ex : x = ⟨e,show e ≤ e from le_rfl⟩ := Subtype.ext (Option.some.inj sx.symm)
    have ey : c = y := Option.some.inj sy
    change (f.fn x).val = y
    exact (congrArg (fun p : Point e => (f.fn p).val) ex).trans (cap.trans ey)

/-- Every suitable fact, at any width, supplies the same-anchor five
core. One need not guess its many nonshared middle positions. -/
theorem suitable_five_core {a e c : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (sz : xs.length = 2*l+1) (l2 : 2 ≤ l)
    (first : xs.head? = some a) (middle : xs[l]? = some e) (last : xs.getLast? = some c) :
    Fact [a,a+1,e,e+1,c] 2 := by
  obtain ⟨⟨sorted,positive,fit⟩,_,u,d,hd,cut,dc,f,pin⟩ := (fact_iff_candidate last).1 fact
  have ua : u = a := Option.some.inj (hd.symm.trans first)
  have il : xs.length-1-l = l := by omega
  rw [il] at cut
  have de : d = e := Option.some.inj (cut.symm.trans middle)
  subst u
  subst d
  have af : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have i0 : 0 < xs.length := (List.getElem?_eq_some_iff.mp af).1
  have a0 : xs[0] = a := (List.getElem?_eq_some_iff.mp af).2
  have el : xs[l] = e := (List.getElem?_eq_some_iff.mp middle).2
  have ae : a < e := by
    rw [← a0,← el]
    exact List.pairwise_iff_getElem.mp sorted 0 l i0 fit positive
  have high : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f pin
  rw [high]
  intro f pin
  apply suitable_five_of_one_overlap ae dc f pin.fixed _ pin.cap
  exact pin.row 0 ⟨a,ae.le⟩ e af (by simpa using middle)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.suitable_five_of_one_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.suitable_five_core
