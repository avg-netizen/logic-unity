import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteHull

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


/-- Old heads may have arbitrary finite width, with their
first crest below the fixed prefix. Their widths need not
share any uniform finite cap. -/
def OldFinite (reg:Reg Ω) (b:Ω):Prop:=
  ∀ {W:List Ω} {l:ℕ} {p:Ω},Fact W l→l+2≤W.length→
    W.head?=some p→p<b→(∀ t∈W.dropLast,t<b)∨Sparse p∨
      (∃ n,Cap reg n p∧crest reg p≤b)

theorem OldSafe.finite (K:OldSafe b):OldFinite reg b:=by
  intro W l p T len hd pb
  exact (K T len hd pb).imp id Or.inl

theorem tail_preserve_high_finite (old:OldFinite reg b) (C:TailCut b c z) (bc:b≤c)
    (Q:PosCopy b G f) (subF:F⊆G) (guards:FiniteGuardHull reg b F G)
    (FL:∀ t∈F,t<z) (bound:∀ t∈G,f t<z)
    (small:∀ t∈G,t<c→f t<c)
    (high:∀ t∈G,c≤t→t≤f t)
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
    · simpa [h,uc,cv.not_gt] using (small _ (subF hu) uc).trans_le cv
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
  · rcases old T len hd pb with fixed|sp|finite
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
    · exact sparse_fixed_restore_high (posCopy_mono_subset Q subF) bc
        (fun t ht=>small _ (subF ht)) (fun t ht=>high _ (subF ht)) sub T len hd pb sp mono
    · obtain ⟨n,cap,crest⟩:=finite
      by_cases fixed:∀ t∈W.dropLast,t<b
      · have eq:W.dropLast.map h=W.dropLast:=
          (List.map_congr_left (f:=h) (g:=id) (fun t ht=>(if_pos ((fixed _ ht).trans_le bc)).trans
            (Q.2.1 _ (subF (sub _ (List.mem_of_mem_dropLast ht))) (fixed _ ht)))).trans (List.map_id _)
        rw [←List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
        change Fact (W.dropLast++[h y]) l
        rcases lt_or_ge y c with yc|cy
        · have M:W.dropLast.map f=W.dropLast:=
            (List.map_congr_left (f:=f) (g:=id) (fun t ht=>Q.2.1 _ (subF (sub _ (List.mem_of_mem_dropLast ht))) (fixed _ ht))).trans (List.map_id _)
          rw [show h y=f y from if_pos yc,←M,←List.map_singleton,←List.map_append,List.dropLast_append_getLast]
          exact Q.2.2 _ _ (fun _ ht=>subF (sub _ ht)) T
        rw [show h y=y from if_neg cy.not_gt,List.dropLast_append_getLast]
        exact T
      push Not at fixed
      obtain ⟨z,zm,bz⟩:=fixed
      let V:=W.dropLast
      have e:V++[y]=W:=List.dropLast_append_getLast ne
      have L:l+1≤V.length:=by simp [V];omega
      have T':Fact (V++[y]) l:=e.symm ▸ T
      have sub':∀ t∈V++[y],t∈F:=fun t ht=>sub _ (e ▸ ht)
      have hd':V.head?=some p:=by
        obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp hd
        have tlne:tl≠[]:=by intro J;simp [E,J] at len
        rw [List.head?_eq_getElem?]
        change W.dropLast[0]?=some p
        rw [List.getElem?_dropLast,if_pos (by omega)]
        simpa [List.head?_eq_getElem?] using hd
      let v:=V[l]'(by omega)
      have K:=guards V y p v l n sub' T' L hd'
        (List.getElem?_eq_getElem (by omega)) pb cap crest ⟨z,zm,bz⟩
      have S:ShapedFacts.Shape (V.map h++[h y]) l:=by
        rw [←List.map_singleton,←List.map_append,e]
        exact (shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape T)
      have R:=finite_core_restore_high reg cap crest pb bc T' L hd' zm bz
        Q (fun t ht=>subF (sub' _ ht)) S small high (K.2 f Q) K.1
      change Fact (V.map h++[h y]) l at R
      rwa [←List.map_singleton,←List.map_append,e] at R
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
      small _ (subF (sub _ (List.mem_of_mem_dropLast vm))) (before _ vm)⟩
  rw [←List.map_singleton,←List.map_append,List.dropLast_append_getLast]
  exact Q.2.2 _ _ (fun _ ht=>subF (sub _ ht)) T

#print axioms tail_preserve_high_finite
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
