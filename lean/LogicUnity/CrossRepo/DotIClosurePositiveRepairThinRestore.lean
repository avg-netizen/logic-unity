import LogicUnity.CrossRepo.DotIClosurePositiveRepairTailDescend

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W:List Ω} {F G H:Finset Ω} {f:Ω→Ω}


/-- Thinness of the ACTUAL crossing row, without an assumption
on other rows at this head. -/
def ThinAt (W:List Ω) (l:ℕ):Prop:=
  ∃ y q,W[l]?=some y∧W.getLast?=some q∧W.length=l+2∧y⋖q

def OldThin (b:Ω):Prop:=
  ∀ {W:List Ω} {l:ℕ} {p:Ω},Fact W l→l+2≤W.length→
    W.head?=some p→p<b→(∀ t∈W.dropLast,t<b)∨ThinAt W l

theorem thin_of_sparse (T:Fact W l) (len:l+2≤W.length)
    (hd:W.head?=some p) (sp:Sparse p):ThinAt W l := by
  have ne:W≠[]:=by intro e;simp [e] at len
  let q:=W.getLast ne
  have last:W.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:W[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have S:=sparse_row T len last (head.symm ▸ sp)
  exact ⟨W[l]'(by omega),q,List.getElem?_eq_getElem (by omega),last,S.1,S.2⟩

theorem OldSafe.thin (H:OldSafe b):OldThin b:=by
  intro W l p T len hd pb
  exact (H T len hd pb).imp id (thin_of_sparse T len hd)

theorem thin_fixed_restore_high (Q:PosCopy b F f)
    (bc:b≤c)
    (small:∀ t∈F,t<c→f t<c) (high:∀ t∈F,c≤t→t≤f t)
    (sub:∀ t∈W,t∈F) (T:Fact W l) (len:l+2≤W.length)
    (hd:W.head?=some p) (pb:p<b) (thin:ThinAt W l) (gthin:ThinAt (W.map f) l)
    (mono:∀ u∈F,∀ v∈F,u<v→(if u<c then f u else u)<(if v<c then f v else v)) :
    Fact (W.map (fun t=>if t<c then f t else t)) l := by
  classical
  have ne:W≠[]:=by intro e;simp [e] at len
  let q:=W.getLast ne
  let y:=W[l]'(by omega)
  let h:Ω→Ω:=fun t=>if t<c then f t else t
  have last:W.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:W[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  obtain ⟨u,w,U,Z,sz,B'⟩:=thin
  have uy:u=y:=Option.some.inj (U.symm.trans (List.getElem?_eq_getElem (by omega)))
  have wq:w=q:=Option.some.inj (Z.symm.trans last)
  have SR:W.length=l+2∧y⋖q:=⟨sz,wq ▸ uy ▸ B'⟩
  have Tr:Fact [p,y,q] 1:=by
    have K:=pivot_triple T len last
    rw [head] at K
    exact K
  have pF:=sub _ (List.mem_of_head? hd)
  have yF:y∈F:=sub _ (List.getElem_mem (l:=W) (n:=l) (by omega))
  have qF:q∈F:=sub _ (List.getLast_mem ne)
  have fp:f p=p:=Q.2.1 _ pF pb
  have hp:h p=p:=(if_pos (pb.trans_le bc)).trans fp
  have gTr:Fact [p,f y,f q] 1:=by simpa [fp] using Q.2.2 [p,y,q] 1 (by simp [pF,yF,qF]) Tr
  obtain ⟨u',w',U',Z',_,A'⟩:=gthin
  have E:(W.map f)[l]?=some (f y):=by rw [List.getElem?_map,List.getElem?_eq_getElem (by omega)];rfl
  have L:(W.map f).getLast?=some (f q):=by simp [List.getLast?_map,last]
  have ue:u'=f y:=Option.some.inj (U'.symm.trans E)
  have we:w'=f q:=Option.some.inj (Z'.symm.trans L)
  have A:f y⋖f q:=we ▸ ue ▸ A'
  have B:y⋖q:=SR.2
  have Tr':Fact [h p,h y,h q] 1:=by
    rw [hp]
    by_cases yc:y<c
    · by_cases qc:q<c
      · simpa [h,yc,qc] using gTr
      have H:c≤q:=le_of_not_gt qc
      have eq:q=c:=H.antisymm' (le_of_not_gt (fun J=>B.2 yc J))
      have eq':f q=q:=by
        have fq:c≤f q:=eq ▸ high _ qF H
        have e:f q=c:=fq.antisymm' (le_of_not_gt fun J=>A.2 (small _ yF yc) J)
        exact e.trans eq.symm
      simpa [h,yc,qc,eq'] using gTr
    have qc:¬q<c:=fun J=>yc (B.1.trans J)
    simpa [h,yc,qc] using Tr
  have shape':ShapedFacts.Shape (W.map h) l:=
    (shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape T)
  have size':(W.map h).length=l+2:=by simpa using SR.1
  have last':(W.map h).getLast?=some (h q):=by simp [List.getLast?_map,last]
  apply (one_pin_iff shape' size' last').mpr
  rw [List.getElem_map,List.getElem_map,head]
  exact Tr'

theorem tail_preserve_high_thin (old:OldThin b) (C:TailCut b c z) (bc:b≤c)
    (Q:PosCopy b G f) (subF:F⊆G)
    (FL:∀ t∈F,t<z) (bound:∀ t∈G,f t<z)
    (small:∀ t∈F,t<c→f t<c)
    (high:∀ t∈F,c≤t→t≤f t)
    (low:∀ t∈G,b≤t→b≤f t)
    (dsc:∀ y∈F,c≤y→∀ (V:List Ω) n,
      (∀ t∈V,b≤t∧t<c)→Fact (V++[f y]) n→Fact (V++[y]) n) :
    PosCopy b F (fun t=>if t<c then f t else t) := by
  classical
  let h:Ω→Ω:=fun t=>if t<c then f t else t
  have mono:∀ u∈F,∀ v∈F,u<v→h u<h v:=by
    intro u hu v hv uv
    rcases lt_or_ge v c with vc|cv
    · simpa [h,vc,uv.trans vc] using Q.1 _ (subF hu) _ (subF hv) uv
    rcases lt_or_ge u c with uc|cu
    · simpa [h,uc,cv.not_gt] using (small _ hu uc).trans_le cv
    simpa [h,cu.not_gt,cv.not_gt] using uv
  refine ⟨mono,fun t ht tb=>(if_pos (tb.trans_le bc)).trans (Q.2.1 _ (subF ht) tb),?_⟩
  intro W l sub T
  by_cases all:∀ t∈W,c≤t
  · rw [List.map_congr_left (f:=h) (g:=id) (fun t ht=>if_neg (all _ ht).not_gt),List.map_id]
    exact T
  rcases lt_or_ge W.length (l+2) with short|len
  · exact (fact_iff_shape_of_len_lt (by simpa using short)).mpr
      ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape T))
  have ne:W≠[]:=by intro e;simp [e] at len
  let p:=W.head ne
  let y:=W.getLast ne
  have hd:W.head?=some p:=List.head?_eq_some_head ne
  have last:W.getLast?=some y:=List.getLast?_eq_some_getLast ne
  have pF:=sub _ (List.head_mem ne)
  have yF:=sub _ (List.getLast_mem ne)
  have pc:p<c:=by
    push Not at all
    obtain ⟨v,vm,vc⟩:=all
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have pw:=(fact_shape T).1
    rw [e] at pw vm
    rcases List.mem_cons.mp vm with e|e
    · exact e ▸ vc
    exact ((List.pairwise_cons.mp pw).1 _ e).trans vc
  by_cases pb:p<b
  · by_cases fixed:∀ t∈W.dropLast,t<b
    · have eq:W.dropLast.map h=W.dropLast:=by
        exact (List.map_congr_left (f:=h) (g:=id) (fun t ht=>(if_pos ((fixed _ ht).trans_le bc)).trans
          (Q.2.1 _ (subF (sub _ (List.mem_of_mem_dropLast ht))) (fixed _ ht)))).trans (List.map_id _)
      rw [←List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
      change Fact (W.dropLast++[h y]) l
      rcases lt_or_ge y c with yc|cy
      · have M:W.dropLast.map f=W.dropLast:=by
          exact (List.map_congr_left (f:=f) (g:=id) (fun t ht=>Q.2.1 _ (subF (sub _ (List.mem_of_mem_dropLast ht))) (fixed _ ht))).trans (List.map_id _)
        rw [show h y=f y from if_pos yc,←M,←List.map_singleton,←List.map_append,List.dropLast_append_getLast]
        exact Q.2.2 _ _ (fun _ ht=>subF (sub _ ht)) T
      rw [show h y=y from if_neg cy.not_gt,List.dropLast_append_getLast]
      exact T
    · have thin:ThinAt W l:=(old T len hd pb).resolve_left fixed
      have gT:Fact (W.map f) l:=Q.2.2 _ _ (fun t ht=>subF (sub _ ht)) T
      have fp:f p=p:=Q.2.1 _ (subF pF) pb
      have ghd:(W.map f).head?=some p:=by simp [List.head?_map,hd,fp]
      push Not at fixed
      obtain ⟨t,tm,tb⟩:=fixed
      have ft:b≤f t:=low _ (subF (sub _ (List.mem_of_mem_dropLast tm))) tb
      have fm:f t∈(W.map f).dropLast:=by rw [←List.map_dropLast];exact List.mem_map_of_mem tm
      have gthin:ThinAt (W.map f) l:=(old gT (by simpa using len) ghd pb).resolve_left
        (fun J=>(J _ fm).not_ge ft)
      exact thin_fixed_restore_high (posCopy_mono_subset Q subF) bc small high sub T len hd pb thin gthin mono
  have before:∀ t∈W.dropLast,t<c:=C T len (fun t ht=>FL _ (sub _ ht)) hd (le_of_not_gt pb) pc
  have eq:W.dropLast.map h=W.dropLast.map f:=
    List.map_congr_left fun t ht=>if_pos (before _ ht)
  rw [←List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  change Fact (W.dropLast.map f++[h y]) l
  rcases lt_or_ge y c with yc|cy
  · rw [show h y=f y from if_pos yc,←List.map_singleton,←List.map_append,List.dropLast_append_getLast]
    exact Q.2.2 _ _ (fun _ ht=>subF (sub _ ht)) T
  rw [show h y=y from if_neg cy.not_gt]
  apply dsc _ yF cy
  · intro t ht
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp ht
    have vp:p≤v:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      have pw:=(fact_shape T).1
      have m:=List.mem_of_mem_dropLast vm
      rw [e] at pw m
      rcases List.mem_cons.mp m with e|e
      · exact e.ge
      exact ((List.pairwise_cons.mp pw).1 _ e).le
    exact ⟨low _ (subF (sub _ (List.mem_of_mem_dropLast vm))) ((le_of_not_gt pb).trans vp),
      small _ (sub _ (List.mem_of_mem_dropLast vm)) (before _ vm)⟩
  rw [←List.map_singleton,←List.map_append,List.dropLast_append_getLast]
  exact Q.2.2 _ _ (fun _ ht=>subF (sub _ ht)) T

#print axioms thin_of_sparse
#print axioms thin_fixed_restore_high
#print axioms tail_preserve_high_thin
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
