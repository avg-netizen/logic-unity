import LogicUnity.CrossRepo.DotIClosureCorePredecessorRelativeBare

/-! A proper last pin controls the whole image when the new roof is
its immediate successor. No finite-width bound, no finite distance
from the first pivot, and no positive-core assumption. Suitable rows
at this smallest possible roof live exactly when there are no requests. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {W:List Ω} {l:ℕ} {y q r:Ω}

include reg in
theorem refl_at_immediate_roof (pw:W.Pairwise (· < ·)) (len:l < W.length)
    (pos:0 < l) (last:W.getLast?=some y) (yq:y < q)
    (R:Refl (BelowR Fact q) W q l) :
    Refl (BelowR Fact (stepUp reg y)) W (stepUp reg y) l := by
  classical
  have yn:W.length > 0:=by omega
  let n:=W.length-1
  let i:=n-l
  have ineq:i < n:=by omega
  have il:i < W.length:=by omega
  have nl:n < W.length:=by omega
  have iln:i+l=n:=by omega
  have atY:W[n]?=some y:=by
    have ne:W≠[]:=by intro H;simp [H] at yn
    rw [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem ne] at last
    simpa only [List.getElem?_eq_getElem nl,n] using last
  let x:=W[i]'il
  have xy:x < y:=by
    have yy:W[n]'nl=y:=Option.some.inj ((List.getElem?_eq_getElem nl).symm.trans atY)
    change W[i]<y
    rw [←yy]
    exact (List.pairwise_iff_getElem.mp pw) i n il nl ineq
  intro F lo
  let G:=insert y F
  have sub:F⊆G:=Finset.subset_insert .. 
  have gy:y∈G:=Finset.mem_insert_self .. 
  have ll (z) (hz:z∈F):z≤y:=le_of_not_gt (fun K=>(cov_step reg y).2 K (lo _ hz))
  have low (z) (hz:z∈G):z < q:=by
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact yq
    exact (ll _ hz).trans_lt yq
  obtain ⟨f,mono,fix,pin,keep⟩:=R G low
  have fy:f y=x:=pin i x y (List.getElem?_eq_getElem il) (iln.symm ▸ atY) gy
  have lower (z) (hz:z∈F):f z < stepUp reg y:=by
    have le:f z≤f y:=(ll _ hz).lt_or_eq.elim (fun K=>(mono _ (sub hz) _ gy K).le)
      (fun K=>congrArg f K |>.le)
    exact (le.trans_lt (fy.symm ▸ xy)).trans (cov_step reg y).1
  refine ⟨f,fun _ hx _ hz=>mono _ (sub hx) _ (sub hz),
    fun _ hz=>fix _ (sub hz),fun i a b e e' hb=>pin i a b e e' (sub hb),?_⟩
  intro zs n T inside
  have old:BelowR Fact q zs n:=⟨T.1,fun p hp=>low _ (sub (inside _ (List.mem_of_getLast? hp)))⟩
  have out:=keep _ _ old (fun z hz=>sub (inside _ hz))
  exact ⟨out.1,fun p hp=>by
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hp)
    exact lower _ (inside _ hz)⟩

include reg in
theorem basic_at_immediate_roof (T:Fact (W++[q]) l)
    (len:l+1≤W.length) (last:W.getLast?=some y) :
    Basic (BelowR Fact (stepUp reg y)) (stepUp reg y) (W++[stepUp reg y]) l := by
  have B:=(fact_unfold (c:=q) (by simp) T).1
  have pw:(W).Pairwise (· < ·):=(List.pairwise_append.mp B.1.1).1
  have yq:y<q:=before_last (xs:=W) (d:=q) T _ (List.mem_of_getLast? last)
  have bound:∀ z∈W,z≤y:=by
    intro z hz
    have ne:W≠[]:=by intro E;simp [E] at len
    rw [List.getLast?_eq_some_getLast ne] at last
    obtain ⟨i,hi,E⟩:=List.mem_iff_getElem.mp hz
    have lastIdx:W.length-1<W.length:=by omega
    have yy:W[W.length-1]'lastIdx=y:=by
      rw [List.getLast_eq_getElem ne] at last
      exact Option.some.inj last
    rw [←E,←yy]
    rcases (show i≤W.length-1 by omega).lt_or_eq with h|h
    · exact ((List.pairwise_iff_getElem.mp pw) i (W.length-1) hi lastIdx h).le
    · subst i;rfl
  have sh:ShapedFacts.Shape (W++[stepUp reg y]) l:=by
    refine ⟨List.pairwise_append.mpr ⟨pw,List.pairwise_singleton _ _,?_⟩,B.1.2.1,by simp;omega⟩
    intro z hz u hu
    obtain rfl:=List.mem_singleton.mp hu
    exact (bound _ hz).trans_lt (cov_step reg y).1
  refine ⟨sh,?_,?_⟩
  · rw [List.dropLast_concat]
    exact refl_at_immediate_roof reg pw (by omega) B.1.2.1 last yq (by simpa using B.2.1)
  intro L N
  have wl:W.length=5:=by simp at N;omega
  have drop: (W++[stepUp reg y]).drop 3=W.drop 3++[stepUp reg y]:=by
    rw [List.drop_append_of_le_length (by omega)]
  have oldDrop:(W++[q]).drop 3=W.drop 3++[q]:=by
    rw [List.drop_append_of_le_length (by omega)]
  have pp:=B.2.2 L (by simp [wl])
  rw [oldDrop,List.dropLast_concat] at pp
  rw [drop,List.dropLast_concat]
  refine ⟨⟨List.pairwise_append.mpr ⟨pw.sublist (List.drop_sublist ..),List.pairwise_singleton _ _,?_⟩,
    by decide,by simp [wl]⟩,?_⟩
  · intro z hz u hu
    obtain rfl:=List.mem_singleton.mp hu
    exact (bound _ (List.mem_of_mem_drop hz)).trans_lt (cov_step reg y).1
  have ld:(W.drop 3).getLast?=some y:=by
    have ne:W≠[]:=by intro E;simp [E] at wl
    have dn:W.drop 3≠[]:=by intro E;have :=congrArg List.length E;simp [wl] at this
    rw [List.getLast?_eq_some_getLast dn,List.getLast_eq_getElem dn,
      List.getElem_drop]
    rw [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem ne] at last
    have eq:3+((W.drop 3).length-1)=W.length-1:=by simp [wl]
    simpa only [eq] using last
  exact refl_at_immediate_roof reg (pw.sublist (List.drop_sublist ..)) (by simp [wl]) (by decide) ld yq pp.2

include reg in
theorem immediate_roof_iff (T:Fact (W++[q]) l)
    (len:l+1≤W.length) (last:W.getLast?=some y) :
    Fact (W++[stepUp reg y]) l ↔
      (¬Suitable (W++[stepUp reg y]) l ∨ ∀ us,¬ReqAt (W++[stepUp reg y]) l us) := by
  constructor
  · intro K
    by_cases su:Suitable (W++[stepUp reg y]) l
    · right
      intro us req
      obtain ⟨ys,answer,_⟩:=(fact_unfold (c:=stepUp reg y) (by simp) K).2 su us req
      have ne:ys≠[]:=by
        intro E
        have :=answer.1
        rw [E,List.length_nil] at this
        exact req.1 (List.length_eq_zero_iff.mp this.symm)
      obtain ⟨z,hz⟩:=List.exists_mem_of_ne_nil ys ne
      obtain ⟨low,high⟩:=answer.2.2.1 z hz
      have low':y < z:=low y (by rw [List.dropLast_concat];exact List.mem_of_getLast? last)
      have high':z < stepUp reg y:=high _ (by
        have :=su.1
        simp only [List.length_append,List.length_singleton] at this
        have eq:W.length=2*l:=by omega
        rw [←eq,List.drop_append_of_le_length le_rfl,List.drop_length];simp)
      exact (cov_step reg y).2 low' high'
    · exact .inl su
  rintro (ns|noreq)
  · exact fact_of_basic (by simp) (basic_at_immediate_roof reg T len last) ns
  apply coinduct (stepUp reg y) {((W++[stepUp reg y]),l)} _ _ rfl
  rintro _ rfl
  exact ⟨by simp,basic_at_immediate_roof reg T len last,fun _ us req=>(noreq us req).elim⟩

#print axioms refl_at_immediate_roof
#print axioms immediate_roof_iff
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
