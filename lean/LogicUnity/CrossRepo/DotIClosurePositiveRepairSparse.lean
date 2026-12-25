import LogicUnity.CrossRepo.DotIClosurePositiveRepairBlock

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs:List Ω} {l:ℕ}

def HighPreserved (c:Ω) (U:Ultrafilter (Ω→Ω)) : Prop :=
  ∀ z,c≤z→∀ᶠ f in U.toFilter,c≤f z

theorem positive_splice_mono (P:PosCopy b F f)
    (H:∀ z∈F,c≤z→c≤f z) :
    ∀ x∈F,∀ y∈F,x<y→spliceAt c id f x<spliceAt c id f y := by
  intro x hx y hy xy
  by_cases xc:x<c <;> by_cases yc:y<c
  · simpa [spliceAt,xc,yc] using xy
  · simp only [spliceAt,xc,yc,if_pos,if_false,id_eq]
    exact xc.trans_le (H y hy (le_of_not_gt yc))
  · exact (xc (xy.trans yc)).elim
  · simpa [spliceAt,xc,yc] using P.1 _ hx _ hy xy

/-- A sparse fixed head has one real pin, regardless of row
width. At a positive-loss splice, that pin must be among the
reset labels and its roof must be EXACTLY the boundary. -/
theorem sparse_fixed_loss (P:PosCopy b F f)
    (H:∀ z∈F,c≤z→c≤f z) (R:SplitRow F b c xs l)
    (hd:xs.head?=some p) (pb:p<b) (bc:b<c) (sp:Sparse p)
    (L:PositiveLoss c xs l f) :
    ∃ y,b≤y∧y⋖c∧Fact [p,y,c] 1 := by
  classical
  have len:=R.len
  have ne:xs≠[]:=by intro e;simp [e] at len
  let q:=xs.getLast ne
  have last:xs.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:xs[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have SR:=sparse_row L.1 R.len last (head.symm ▸ sp)
  let y:=xs[l]'(by omega)
  have py:Fact [p,y,q] 1:=by
    have T:=pivot_triple L.1 R.len last
    rw [head] at T
    exact T
  have yq:y⋖q:=SR.2
  have yF:y∈F:=R.mem _ (List.getElem_mem _)
  have pF:p∈F:=R.mem _ (List.mem_of_head? hd)
  have qF:q∈F:=R.mem _ (List.getLast_mem ne)
  have cq:c≤q:=by
    obtain ⟨z,hz,cz⟩:=R.upper
    rcases List.mem_iff_getElem.mp hz with ⟨i,hi,eq⟩
    have zq:xs[i]≤q:=by
      dsimp [q]
      rw [List.getLast_eq_getElem ne]
      exact low_of_at (fact_shape L.1).1 (by omega : xs.length-1<xs.length) (by omega : i≤xs.length-1) le_rfl
    exact cz.trans (eq ▸ zq)
  let h:=spliceAt c id f
  have ehead:h p=f p:=(if_pos (pb.trans bc)).trans (P.2.1 _ pF pb).symm
  have eqroof:h q=f q:=if_neg (not_lt.mpr cq)
  have loss (E:h y=f y):False:=by
    have tr:=P.2.2 [p,y,q] 1 (by simp [pF,yF,qF]) py
    have tr':Fact [h p,h y,h q] 1:=by
      rw [ehead,E,eqroof]
      exact tr
    have shape':ShapedFacts.Shape (xs.map h) l:=
      (shape_map_iff_of_strictMonoOn (positive_splice_mono P H) R.mem).mp (fact_shape L.1)
    have size':(xs.map h).length=l+2:=by simpa using SR.1
    have last':(xs.map h).getLast?=some (h q):=by simp [List.getLast?_map,last]
    apply L.2
    apply (one_pin_iff shape' size' last').mpr
    rw [List.getElem_map,List.getElem_map,head]
    exact tr'
  have yc:y<c:=lt_of_not_ge (fun H=>loss (if_neg (not_lt.mpr H)))
  have by':b≤y:=le_of_not_gt (fun yb=>loss ((if_pos yc).trans (P.2.1 _ yF yb).symm))
  have eq:q=c:=cq.antisymm' (le_of_not_gt (fun cq'=>yq.2 yc cq'))
  exact ⟨y,by',eq ▸ yq,eq ▸ py⟩

theorem PositiveLimit.retreat_sparse_boundary (v:PositiveLimit b S U)
    (C:HighPreserved c U) (pb:p<b) (sp:Sparse p)
    (E:y⋖c) (T:Fact [p,y,c] 1) :
    HighPreserved y U := by
  have high:∀ᶠ f in U.toFilter,y≤f y:=by
    refine ((v {p,y,c}).and (C c le_rfl)).mono ?_
    intro f ⟨⟨P,_⟩,H⟩
    have F:=P.2.2 _ _ (by simp) T
    have eq:f p=p:=P.2.1 _ (by simp) pb
    simp only [List.map_cons,List.map_nil,eq] at F
    have C':f y⋖f c:=sp.triple_covBy F
    exact le_of_not_gt (fun l=>C'.2 l (E.lt.trans_le H))
  intro z yz
  rcases yz.eq_or_lt with e|e
  · exact e ▸ high
  refine (high.and (v {y,z})).mono ?_
  intro f ⟨J,P,_⟩
  exact J.trans (P.1 _ (by simp) _ (by simp) e).le

/-- Choose the least internal high-preserving boundary rather
than an arbitrary guard. Then EVERY sparse fixed-head defect is
the single adjacent pin at the original parameter b. A sparse
loss farther away would allow a strict retreat of the boundary. -/
theorem least_boundary_sparse (v:PositiveLimit b S U)
    (N:¬PosCoreI b) (bs:b<S) :
    ∃ c,b<c∧c<S∧HighPreserved c U ∧
      (∀ d,b<d→d<S→HighPreserved d U→c≤d) ∧
      (∀ F xs l p f,PosCopy b F f→
        (∀ z∈F,c≤z→c≤f z)→SplitRow F b c xs l→
        xs.head?=some p→p<b→Sparse p→PositiveLoss c xs l f→
        c=stepUp reg b∧Fact [p,b,c] 1) := by
  obtain ⟨r,R,Rb,bc,cs⟩:=component_internal_positive reg
    (positiveLimit_iff.mpr ⟨U,v⟩) N bs
  let A:={c:Ω|b<c∧c<S∧HighPreserved c U}
  have ne:A.Nonempty:=⟨reachBound reg r,bc,cs,fun _ cz=>v.high_side reg R.1 Rb.1 cz⟩
  let c:=wellFounded_lt.min A ne
  have mem:c∈A:=wellFounded_lt.min_mem A ne
  have min:∀ d,b<d→d<S→HighPreserved d U→c≤d:=
    fun d bd ds H=>wellFounded_lt.min_le (s:=A) ⟨bd,ds,H⟩
  refine ⟨c,mem.1,mem.2.1,mem.2.2,min,?_⟩
  intro F xs l p f P H R hd pb sp L
  obtain ⟨y,by',E,T⟩:=sparse_fixed_loss P H R hd pb mem.1 sp L
  have eq:b=y:=by
    rcases by'.eq_or_lt with e|e
    · exact e
    exact (E.lt.not_ge (min y e (E.lt.trans mem.2.1)
      (v.retreat_sparse_boundary reg mem.2.2 pb sp E T))).elim
  rw [←eq] at E T
  have cEq:c=stepUp reg b:=
    (le_of_not_gt (fun h=>E.2 (cov_step reg b).1 h)).antisymm
      (le_of_not_gt (fun h=>(cov_step reg b).2 E.1 h))
  exact ⟨cEq,T⟩

#print axioms positive_splice_mono
#print axioms sparse_fixed_loss
#print axioms PositiveLimit.retreat_sparse_boundary
#print axioms least_boundary_sparse
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
