import LogicUnity.CrossRepo.RawBoundaryCore

/-! The first physical row of a copy is dominated by the
terminal caller it replaces. The predecessor can only move
left or stay fixed. In the normalized support, the old
head is lost and any genuinely new name is smaller. -/
namespace LogicUnity.CrossRepo.RawBoundaryCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawBoundaryCore

theorem entry_side {n : ℕ} {t s : Row×ℕ} (tag : RowAt n t)
    (row : RowAt (cutLo t) s) {x y : ℕ} (present : x∈s.1)
    (move : apEntry t.1 t.2 x=some y) :
    (y<t.1.headD 0 ∨ (t.1.headD 0<y ∧ y∈core t)) ∧
      (x<cutLo t → y≤fromEnd t.1 3) := by
  let a := cutLo t
  let b := cutHi t
  let H := t.1.headD 0
  have allowed := row.entry_le present
  have ⟨ab,bn⟩ := cuts tag
  have sx := tag.step_fits
  have lp := tag.step_pos
  have hab : H≤a := head_le_cut tag.increasing sx
  have p : a≤fromEnd t.1 3 :=
    fromEnd_antitone tag.increasing (by decide) (by omega) sx
  have i0 : 0<t.1.length := by omega
  have iA : t.1.length-(t.2+2)<t.1.length := by omega
  have iP : t.1.length-3<t.1.length := by omega
  have own := tag.own
  change (if b<x then none else if x<H then some x else
    if x<a then (if x∈t.1 then some (t.1.getD (t.1.idxOf x+t.2) 0) else none)
    else some (fromEnd t.1 2+x-a))=some y at move
  have bound : x≤b := by omega
  rw [if_neg (not_lt.mpr bound)] at move
  by_cases small : x<H
  · rw [if_pos small] at move
    have h := Option.some.inj move
    subst y
    exact ⟨.inl small,fun _=>small.le.trans (hab.trans p)⟩
  rw [if_neg small] at move
  by_cases earlier : x<a
  · rw [if_pos earlier] at move
    have named : x∈t.1 := by
      by_contra bad
      rw [if_neg bad] at move
      contradiction
    let j := t.1.idxOf x
    have idx : j<t.1.length := List.idxOf_lt_length_of_mem named
    have left : j<t.1.length-(t.2+2) := by
      have cross : t.1[j]<t.1[t.1.length-(t.2+2)] := by
        have atJ := List.getElem_idxOf (x:=x) idx
        have atA : t.1[t.1.length-(t.2+2)]=a :=
          (List.getD_eq_getElem _ _ iA).symm
        rw [atJ,atA]
        exact earlier
      by_contra! ge
      rcases eq_or_lt_of_le ge with same|strict
      · have xEq : t.1[t.1.length-(t.2+2)]=t.1[j] := by congr 1
        exact (Nat.ne_of_lt cross xEq.symm)
      · exact Nat.not_lt_of_ge (List.pairwise_iff_getElem.mp tag.increasing _ _ iA idx strict).le cross
    have moved : j+t.2<t.1.length := by omega
    rw [if_pos named,show t.1.idxOf x+t.2=j+t.2 from rfl,List.getD_eq_getElem _ _ moved] at move
    have e := Option.some.inj move
    subst y
    have hlt : H<t.1[j+t.2] := by
      rw [show H=t.1[0] by simp only [H,head_getD,List.getD_eq_getElem _ _ i0]]
      exact List.pairwise_iff_getElem.mp tag.increasing _ _ i0 moved (by omega)
    have cap : t.1[j+t.2]≤fromEnd t.1 3 := by
      unfold fromEnd
      rw [List.getD_eq_getElem _ _ iP]
      rcases eq_or_lt_of_le (show j+t.2≤t.1.length-3 by omega) with same|strict
      · have ee : t.1[j+t.2]=t.1[t.1.length-3] := by congr 1
        exact ee.le
      · exact (List.pairwise_iff_getElem.mp tag.increasing _ _ moved iP strict).le
    exact ⟨.inr ⟨hlt,greater_core moved (by omega) lp⟩,fun _=>cap⟩
  · rw [if_neg earlier,own] at move
    have e := Option.some.inj move
    have choice : y=n ∨ y=n+1 := by omega
    have hi : H<n := by omega
    refine ⟨.inr ⟨by omega,?_⟩,fun impossible=>(earlier impossible).elim⟩
    rcases choice with h|h
    · rw [h]
      have i2 : t.1.length-2<t.1.length := by omega
      have here : t.1[t.1.length-2]=n :=
        (List.getD_eq_getElem _ _ i2).symm.trans own
      exact here ▸ greater_core i2 (by omega) lp
    · rw [h]
      have i1 : t.1.length-1<t.1.length := by omega
      have here : t.1[t.1.length-1]=n+1 :=
        (List.getD_eq_getElem _ _ i1).symm.trans tag.next
      exact here ▸ greater_core i1 (by omega) lp

theorem copied_budget {n : ℕ} {t s r : Row×ℕ} (tag : RowAt n t) (row : RowAt (cutLo t) s)
    (run : ap s.1 t.1 t.2=some r.1) :
    Less (budget r) (budget t) := by
  have mapping := ap_rel run
  have reach (y : ℕ) (my : y∈r.1) :
      y<t.1.headD 0 ∨ (t.1.headD 0<y ∧ y∈core t) := by
    obtain ⟨j,jr,e⟩ := List.getElem_of_mem my
    have js : j<s.1.length := by rw [mapping.length_eq]; exact jr
    have go := mapping.get js jr
    change apEntry t.1 t.2 s.1[j]=some r.1[j] at go
    rw [e] at go
    exact (entry_side tag row (List.getElem_mem js) go).1
  have lower : mask r<mask t :=
    mask_lt (head_core tag) (fun m=>by rcases reach _ (mem_original m) with l|l <;> omega)
      (fun x m h=>by rcases reach x (mem_original m) with l|l; exact l; exact (h l.2).elim)
  have sz := row.nontrivial
  have sp := fromEnd_strict row.increasing (by decide : 0<2) (by decide : 2<3) sz
  rw [row.own] at sp
  have join := ap_fromEnd run (j:=3) (by decide) sz
  have predSlot : fromEnd s.1 3∈s.1 := by
    unfold fromEnd
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have predBound := (entry_side tag row predSlot join).2 sp
  apply Prod.lex_def.mpr
  exact (lt_or_eq_of_le predBound).imp id (fun same=>⟨same,lower⟩)

structure FirstCopy (P Q : Pat) where
  tag : Row×ℕ
  src : Row×ℕ
  first : Row×ℕ
  remaining : Pat
  terminal : P.getLast?=some tag
  tagAt : RowAt P.length tag
  source : RowAt (cutLo tag) src
  image : ap src.1 tag.1 tag.2=some first.1
  shape : Q=P.dropLast++first::remaining

theorem first_copy {P Q : Pat} (v : Valid P) (run : copied P=some Q) : Nonempty (FirstCopy P Q) := by
  have nonzero : P.length≠2 := by
    intro h
    simp [copied,h] at run
  have len : 2<P.length := lt_of_le_of_ne v.base_len nonzero.symm
  let t := P.getD (P.length-1) ([],0)
  have last : P.getLast?=some t := by
    have h : P.length-1<P.length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem h]
    unfold t
    rw [List.getD_eq_getElem _ _ h]
  have tag : RowAt P.length t := by
    have h : P.length-1<P.length := by omega
    have v₁ := v.rows _ h
    rw [show P.length-1+1=P.length by omega] at v₁
    simpa only [t,List.getD_eq_getElem _ _ h] using v₁
  have span := cuts tag
  have go : copiedWith P t.1 t.2=some Q := by simpa only [copied,if_neg nonzero,last] using run
  change (if t.1.length<t.2+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows P t)).map (P.dropLast++·))=some Q at go
  by_cases fail : t.1.length<t.2+2 ∨ cutLo t<1
  · rw [if_pos fail] at go; contradiction
  rw [if_neg fail] at go
  obtain ⟨C,e,shape⟩ := Option.map_eq_some_iff.mp go
  have rel := optMap_rel _ e
  have a : 0<cutLo t := by omega
  have width := span_length a span.2
  have nonempty : 0<C.length := by rw [←rel.length_eq,width]; omega
  cases C with
  | nil => simp at nonempty
  | cons first rest =>
    have c : 0<(spanRows P t).length := by rw [width]; omega
    obtain ⟨j,eq⟩ := span_get 0 c
    let s := P[cutLo t-1+0]
    have read : RowAt (cutLo t) s := by
      have fact := v.rows _ j
      rw [show cutLo t-1+0+1=cutLo t by omega] at fact
      exact fact
    have data := rel.get c (show 0<(first::rest).length by simp)
    change remap t (spanRows P t)[0]=some first at data
    rw [eq] at data
    obtain ⟨y,h,eq⟩ := Option.map_eq_some_iff.mp data
    have out : ap s.1 t.1 t.2=some first.1 := by
      rw [←eq]
      exact h
    exact ⟨⟨t,s,first,rest,last,tag,read,out,shape.symm⟩⟩

end LogicUnity.CrossRepo.RawBoundaryCopy

#print axioms LogicUnity.CrossRepo.RawBoundaryCopy.copied_budget
