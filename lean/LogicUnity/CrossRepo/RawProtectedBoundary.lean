import LogicUnity.CrossRepo.RawBoundaryCopy
import LogicUnity.CrossRepo.RawBoundaryCompletion

/-! With the strict prefix protected, the next live row
has a well-founded budget. Higher work leaves its budget
unchanged; a call taken at that row strictly lowers it. -/
namespace LogicUnity.CrossRepo.RawProtectedBoundary

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawBoundaryCore RawBoundaryCopy RawBoundaryCompletion
open LogicUnity.CrossRepo.RawPersistentPrefix RawStableCopy RawAncestrySignatures RawCallOrder

def Weak (a b : ℕ×ℕ) : Prop := a=b ∨ Less a b

theorem Less.trans {a b c : ℕ×ℕ} (x : Less a b) (y : Less b c) : Less a c := by
  simp only [Less,Prod.lex_def] at x y ⊢
  rcases x with h|⟨h,j⟩ <;> rcases y with k|⟨k,l⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k)
  · exact .inl (h.trans_lt k)
  · exact .inr ⟨h.trans k,j.trans l⟩

theorem Weak.trans {a b c : ℕ×ℕ} (x : Weak a b) (y : Weak b c) : Weak a c := by
  rcases x with e|h
  · exact e.symm ▸ y
  rcases y with e|l
  · exact e ▸ .inr h
  · exact .inr (h.trans l)

theorem Weak.strict {a b c : ℕ×ℕ} (x : Weak a b) (y : Less b c) : Less a c := by
  rcases x with e|h
  · exact e.symm ▸ y
  · exact h.trans y

theorem atBudget_prefix {P Q : Pat} (keep : P<+:Q) {j : ℕ} (fit : j<P.length) :
    atBudget P j=atBudget Q j := by
  have row := row_at_prefix keep (x:=j+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at row
  unfold atBudget
  rw [row]

theorem expansion_lower {P Q : Pat} (v : Valid P) (lim : case P=.limit)
    {m : ℕ} (go : E P (m+1)=some Q) :
    Less (atBudget Q (P.length-1)) (atBudget P (P.length-1)) := by
  obtain ⟨tag,last,pos,fit⟩ := limit_terminal v lim
  let P₀ := P.dropLast
  let a := fromEnd tag.1 3
  let j := P.length-1
  have n₀ : P₀.length=j := List.length_dropLast
  have endTag : P.getD j ([],0)=tag := by
    unfold j
    rw [List.getD_eq_getElem?_getD,←List.getLast?_eq_getElem?,last]
    rfl
  have Pbig : 2<P.length := by
    by_contra! h
    have b := v.base_len
    have e : P.length=2 := by omega
    simp [case,e] at lim
  have v₀ := v.dropLast Pbig
  have eq : Eiter a (m+1) P₀=some Q := by simpa [E,last,a,P₀] using go
  obtain ⟨R,first,tail⟩ := Option.bind_eq_some_iff.mp eq
  let B := P₀.drop (a-1)
  let f := sh a B.length
  have form : R=P₀++B.map (mapRow f) :=
    Option.some.inj (first.symm.trans (affine_Estep v₀ pos fit))
  have len : 0<B.length := by
    simp only [B,List.length_drop]
    change a≤P₀.length at fit
    omega
  have fwd : j<R.length := by rw [form,List.length_append,List.length_map,n₀]; omega
  have kept : R<+:Q := iteration_preserves a m tail
  have e : atBudget R j=atBudget Q j := atBudget_prefix kept fwd
  let s := P₀.getD (a-1) ([],0)
  have old : a-1<P₀.length := by
    change 0<a at pos
    change a≤P₀.length at fit
    omega
  have isRow : RowAt a s := by
    have h := v₀.rows _ old
    rw [show a-1+1=a by change 0<a at pos; omega] at h
    simpa only [s,List.getD_eq_getElem _ _ old] using h
  have earlier : fromEnd s.1 3<a := by
    have h := fromEnd_strict isRow.increasing (by decide : 0<2) (by decide : 2<3) isRow.nontrivial
    rwa [isRow.own] at h
  have rs : R.getD j ([],0)=mapRow f s := by
    simp only [List.getD_eq_getElem?_getD,form,List.getElem?_append_right n₀.le,
      n₀,Nat.sub_self,List.getElem?_map,B,List.getElem?_drop,Nat.add_zero,s]
    rw [List.getElem?_eq_getElem old]
    rfl
  rw [←e]
  apply Prod.lex_def.mpr
  left
  change fromEnd (R.getD j ([],0)).1 3<fromEnd (P.getD j ([],0)).1 3
  rw [rs,endTag]
  change fromEnd (s.1.map f) 3<a
  rw [fromEnd_map f s.1 (by decide : 0<3) isRow.nontrivial]
  exact (show f (fromEnd s.1 3)=fromEnd s.1 3 from if_pos earlier).symm ▸ earlier

theorem M_protected {P Q : Pat} (v : Valid P) {j : ℕ} (before : j<P.length)
    (move : M P=some Q) (fixed : P.take j=Q.take j) :
    Weak (atBudget Q j) (atBudget P j) ∧
      (P.length=j+1 → Less (atBudget Q j) (atBudget P j)) := by
  unfold M at move
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp move
  obtain ⟨F⟩ := first_copy v cp
  let is := (List.range C.length).reverse.filter (fun k=>suitable (C.getD k ([],0)).1)
  have full : P.length≤C.length := by
    rw [F.shape]
    simp only [List.length_append,List.length_cons,List.length_dropLast]
    omega
  have pos : j<C.length := before.trans_le full
  have short : j≤P.dropLast.length := by rw [List.length_dropLast]; omega
  have prefixEq : P.take j=C.take j := (prefix_take (List.dropLast_prefix P) short).symm.trans
      (prefix_take (copied_preserves cp) short)
  have out : atBudget C j=atBudget (is.foldl (fun X i=>fullcomp X (i+1)) C) j := by
    apply fold_budget j (C:=C) (copied_valid v cp) pos is
    · exact List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
    · intro k km
      have hit := List.mem_filter.mp km
      have inside := List.mem_range.mp (List.mem_reverse.mp hit.1)
      exact ⟨inside,inside,rfl,by simpa only [List.getD_eq_getElem _ _ inside] using hit.2⟩
    · exact prefixEq.symm.trans fixed
  rw [←out]
  have localDown (atEnd : P.length=j+1) : Less (atBudget C j) (atBudget P j) := by
    have addr : P.dropLast.length=j := by rw [List.length_dropLast,atEnd]; omega
    let newRow := F.first
    let suffix := F.remaining
    have form : C=P.dropLast++newRow::suffix := F.shape
    have first : C.getD j ([],0)=newRow := by
      rw [form,List.getD_append_right _ _ _ _ addr.le,addr,Nat.sub_self]
      rfl
    have last : P.getD j ([],0)=F.tag := by
      rw [List.getD_eq_getElem?_getD,←show P.length-1=j by omega,←List.getLast?_eq_getElem?,F.terminal]
      rfl
    unfold atBudget
    rw [first,last]
    exact copied_budget F.tagAt F.source F.image
  refine ⟨?_,localDown⟩
  by_cases e : P.length=j+1
  · exact .inr (localDown e)
  · have inside : j<P.dropLast.length := by rw [List.length_dropLast]; omega
    exact .inl ((atBudget_prefix (copied_preserves cp) inside).symm.trans
      (atBudget_prefix (List.dropLast_prefix _) inside))

theorem boundary_budget {P Q : Pat} (v : Valid P) {j : ℕ} (before : j<P.length) (after : j<Q.length)
    (fixed : P.take j=Q.take j) (h : StepR rawStep Q P) :
    Weak (atBudget Q j) (atBudget P j) ∧
      (P.length=j+1 → Less (atBudget Q j) (atBudget P j)) := by
  obtain ⟨i,go⟩ := h
  have discard (eq : Q=P.dropLast) :
    Weak (atBudget Q j) (atBudget P j) ∧
      (P.length=j+1 → Less (atBudget Q j) (atBudget P j)) := by
    subst Q
    refine ⟨.inl (atBudget_prefix (List.dropLast_prefix P) after),?_⟩
    intro impossible
    rw [List.length_dropLast,impossible] at after
    omega
  cases cl : case P with
  | zero => simp [rawStep,cl] at go
  | del => exact discard ((show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2.symm)
  | successor => exact discard ((show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2.symm)
  | M => exact M_protected v before ((show i=0 ∧ M P=some Q by simpa [rawStep,cl] using go).2) fixed
  | limit =>
    have openAt : E P (i+1)=some Q := by simpa [rawStep,cl] using go
    have edge (e : P.length=j+1) : Less (atBudget Q j) (atBudget P j) := by
      simpa only [show P.length-1=j by omega] using expansion_lower v cl openAt
    refine ⟨?_,edge⟩
    by_cases e : P.length=j+1
    · exact .inr (edge e)
    · have inside : j<P.dropLast.length := by rw [List.length_dropLast]; omega
      exact .inl ((atBudget_prefix (expansion_preserves openAt) inside).symm.trans
        (atBudget_prefix (List.dropLast_prefix _) inside))

end LogicUnity.CrossRepo.RawProtectedBoundary

#print axioms LogicUnity.CrossRepo.RawProtectedBoundary.boundary_budget
