import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-! A full disjoint even chart supplies every partial-source width
up to balance by clipping the cap, without any overlap premise. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalPartialEven

open Ordinal Order
open CountableNativeMotion
open CountableNativeCuts (Ω)
open Clipping (restrictView restrictView_apply liftPoint)
abbrev O := Ordinal.{0}

theorem balanced_take {W : Type*} [LinearOrder W] [WellFoundedLT W]
    {xs : List W} {l m : ℕ} (row : Fact xs l) (len : xs.length=2*l)
    (wide : 2≤l) (mp : 0<m) (ml : m≤l) : Fact (xs.take (l+m)) l := by
  let c := xs[xs.length-1]'(by omega)
  have last : xs.getLast?=some c := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
  have hi : (l != 1)=true := bne_iff_ne.mpr (by omega)
  have cand := (fact_iff_candidate last).mp row
  rw [hi] at cand
  obtain ⟨⟨inc,_,_⟩,_,a,e,ha,he,ec,g,pins⟩ := cand
  change Map Fact e c true at g
  let s : W := xs[m-1]'(by omega)
  have es : xs[l-1]?=some e := by
    rw [show xs.length-1-l=l-1 by omega] at he; exact he
  have evalE : xs[l-1]'(by omega)=e := (List.getElem?_eq_some_iff.mp es).2
  have ss : s≤e := by
    rcases lt_or_eq_of_le (show m-1≤l-1 by omega) with lt|eq
    · exact (evalE ▸ (List.pairwise_iff_getElem.mp inc _ _ (by omega) (by omega) lt)).le
    · have hFin : (⟨m-1,by omega⟩ : Fin xs.length)=⟨l-1,by omega⟩ := Fin.ext eq
      have se : s=e := by
        change xs.get ⟨m-1,by omega⟩=e
        rw [hFin]
        exact evalE
      exact se.le
  let t : Point e := ⟨s,ss⟩
  let v := (g.fn t).val
  have ve : v=xs[l+m-1]'(by omega) := by
    apply pins.row (m-1) t _
    · exact List.getElem?_eq_getElem (by omega)
    · have eq : m-1+l=l+m-1 := by omega
      rw [eq]
      exact List.getElem?_eq_getElem (by omega)
  have sv : s<v := by
    rw [ve]
    exact List.pairwise_iff_getElem.mp inc _ _ (by omega) (by omega) (by omega)
  let ys := xs.take (l+m)
  have yl : ys.length=l+m := by
    unfold ys; rw [List.length_take,min_eq_left]; omega
  have ylast : ys.getLast?=some v := by
    unfold ys
    rw [List.getLast?_take,if_neg (by omega),List.getElem?_eq_getElem (by omega)]
    exact congrArg some ve.symm
  have yhead : ys.head?=some a := by
    unfold ys
    rw [List.head?_take,if_neg (by omega)]
    exact ha
  have ysrc : ys[ys.length-1-l]?=some s := by
    rw [show ys.length-1-l=m-1 by omega]
    unfold ys
    rw [List.getElem?_take,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  let f := restrictView g t true
  apply (fact_iff_candidate ylast).mpr
  rw [hi]
  refine ⟨⟨inc.take,by omega,by omega⟩,by omega,a,s,yhead,ysrc,sv,f,⟨?_,?_,?_⟩⟩
  · intro x hx
    change (f.fn x).val=x.val
    rw [restrictView_apply]
    exact pins.fixed (liftPoint t x) hx
  · intro i x y hx hy
    have il := (List.getElem?_eq_some_iff.mp hx).1
    have jl := (List.getElem?_eq_some_iff.mp hy).1
    change (f.fn x).val=y
    rw [restrictView_apply]
    apply pins.row i (liftPoint t x) y
    · unfold ys at hx
      rw [List.getElem?_take,if_pos (by omega)] at hx
      exact hx
    · unfold ys at hy
      rw [List.getElem?_take,if_pos (by omega)] at hy
      exact hy
  · change (f.fn ⟨t.val,(show t.val≤t.val from le_rfl)⟩).val=v
    rw [restrictView_apply]
    have hh : liftPoint t (⟨t.val,show t.val≤t.val from le_rfl⟩ : Point t.val)=t := rfl
    rw [hh]

/-- Every permitted width from one active source up to balance is
realized by a prefix of the same countable ordinal chart. -/
theorem exists_countable_partial_even (l : ℕ) (wide : 2≤l) :
    ∃ xs : List O, xs.length=2*l ∧ Fact xs l ∧ (∃ c<Ω, xs.getLast?=some c) ∧
      ∀ m, 0<m → m≤l → Fact (xs.take (l+m)) l := by
  obtain ⟨B,bc,L,R,ll,rr,_,f⟩ := DiagramVirtual.exists_even_fact (l-1) (by omega)
  letI := bc
  have eq : l-1+1=l := by omega
  rw [eq] at f ll rr
  have sz : (L++R).length=2*l := by rw [List.length_append,ll,rr]; omega
  have ne : L++R ≠ [] := by intro e; rw [e,List.length_nil] at sz; omega
  obtain ⟨xs,len,fx,roof⟩ := native_of_countable_row f ne
  exact ⟨xs,len.trans sz,fx,roof,fun _ h k => balanced_take fx (len.trans sz) wide h k⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalPartialEven

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OrdinalPartialEven.exists_countable_partial_even
