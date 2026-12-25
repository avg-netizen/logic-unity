import LogicUnity.CrossRepo.DotIClosurePositiveRepairTargetEscape
import LogicUnity.CrossRepo.ImageCorePosCollapse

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
variable {a b c d p q r z x y t u:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs Z:List Ω} {l n:ℕ}

/-- At a noncore point with no earlier bounded ancestor, all
incoming pins have old positive-core sources. If they were
cofinal, closure of positive cores would make the point itself
a core. Hence every NONCORE RELATIVE ROOT is sparse, globally. -/
theorem relative_root_sparse (R:RelativeRoot r) : Sparse r := by
  classical
  by_contra N
  have H:∀ t<r,∃ p,t<p∧p<r∧PosCoreI p:=by
    intro t tr
    have e:¬∀ p<r,(∀ z∈({t}:Finset Ω),z<p)→∀ q,¬Fact [p,r,q] 1:=
      fun K=>N ⟨{t},by simpa using tr,K⟩
    push Not at e
    obtain ⟨p,pr,L,q,T⟩:=e
    have P:PosCoreI p:=by
      by_contra no
      exact R.2 p pr no (triple T)
    exact ⟨p,L _ (by simp),pr,P⟩
  have ne:∃ t:Ω,t<r:=by
    by_contra no
    push Not at no
    apply N
    exact ⟨∅,by simp,fun z rz _ _ _=>((no z).not_gt rz).elim⟩
  obtain ⟨t,tr⟩:=ne
  obtain ⟨p,tp,pr,P⟩:=H t tr
  exact R.1 (ImageCorePosCollapse.posCore_of_cofinal ⟨p,P,pr.le⟩
    (fun z zr=>by obtain ⟨p,zp,pr,P⟩:=H z zr;exact ⟨p,P,zp,pr.le⟩))

/-- Relative-root head cannot support a genuine native row
with a terminal roof STRICTLY beyond its own reach boundary.
This is a global endpoint law, not a finite width special case. -/
theorem root_external_impossible (R:RelativeRoot p)
    (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length)
    (Bq:reachBound reg p<q) : ¬Fact (xs++[q]) l := by
  intro T
  have hf:(xs++[q]).head?=some p:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    rw [e];simp
  have eq:(xs++[q])[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hf
    exact hf
  have row:=sparse_row (c:=q) T len (by simp) (eq.symm ▸ relative_root_sparse R)
  let y:=(xs++[q])[l]'(by omega)
  have ym:y∈(xs++[q]).dropLast:=by
    have h:l<(xs++[q]).dropLast.length:=by have L:=len;simp at L ⊢;omega
    simpa only [List.getElem_dropLast] using
      (List.getElem_mem (l:=(xs++[q]).dropLast) (n:=l) h)
  have H:Reach p y:=fact_head_reach T len hf ym
  have yB:=((global_reach_iff reg R.1).mp H).2
  exact row.2.2 yB Bq

/-- A noncore exterior true row necessarily starts strictly
inside a bounded relative component. If its roof is farther
than its reach boundary, its head has cofinally many
NONCORE pin origins in that same component. -/
theorem noncore_exterior_origins (N:¬PosCoreI p) (hd:xs.head?=some p)
    (len:l+2≤(xs++[q]).length) (Bq:reachBound reg p<q)
    (T:Fact (xs++[q]) l) :
    ∃ r,RelativeRoot r∧Reach r p∧r<p∧
      ∀ t<p,∃ z,t<z∧r≤z∧z<p∧Pin z p∧¬PosCoreI z := by
  obtain ⟨R,Rp⟩:=relativeRoot_spec N
  let r:=relativeRoot p N
  have rp:r<p:=Rp.1.lt_of_ne (fun eq=>root_external_impossible reg
    (eq ▸ R) hd len Bq T)
  have hf:(xs++[q]).head?=some p:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    rw [e];simp
  have eq:(xs++[q])[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hf
    exact hf
  have ns:¬Sparse p:=fun sp=>by
    have row:=sparse_row (c:=q) T len (by simp) (eq.symm ▸ sp)
    let y:=(xs++[q])[l]'(by omega)
    have ym:y∈(xs++[q]).dropLast:=by
      have h:l<(xs++[q]).dropLast.length:=by have L:=len;simp at L ⊢;omega
      simpa only [List.getElem_dropLast] using
        (List.getElem_mem (l:=(xs++[q]).dropLast) (n:=l) h)
    have Q:=fact_head_reach T len hf ym
    exact row.2.2 ((global_reach_iff reg N).mp Q).2 Bq
  have coreBound:∃ t<p,∀ z,t<z→z<p→¬PosCoreI z:=by
    by_contra! K
    obtain ⟨z,zr,zp,P⟩:=K r rp
    exact N (ImageCorePosCollapse.posCore_of_cofinal ⟨z,P,zp.le⟩
      (fun t tp=>by obtain ⟨z,tz,zp,P⟩:=K t tp;exact ⟨z,P,tz,zp.le⟩))
  obtain ⟨u,up,UB⟩:=coreBound
  refine ⟨r,R,Rp,rp,?_⟩
  intro t tp
  let k:=max t (max u r)
  have kp:k<p:=max_lt tp (max_lt up rp)
  have e:¬∀ z<p,(∀ v∈({k}:Finset Ω),v<z)→∀ a,¬Fact [z,p,a] 1:=
    fun K=>ns ⟨{k},by simpa using kp,K⟩
  push Not at e
  obtain ⟨z,zp,L,a,Q⟩:=e
  have kz:k<z:=L _ (by simp)
  exact ⟨z,(le_max_left _ _).trans_lt kz,
    ((le_max_right u r).trans (le_max_right t (max u r))).trans kz.le,
    zp,⟨_,Q⟩,UB z (((le_max_left u r).trans (le_max_right t (max u r))).trans_lt kz) zp⟩

include reg in
/-- A stage which is not itself positive core is a new sparse
relative root. Thus no nontrivial exterior row can start at
that stage and escape beyond its own reach boundary. -/
theorem noncore_posNext_sparse (small:(Set.Iio b).Countable)
    (N:¬PosCoreI (posNext b)) : Sparse (posNext b) :=
  relative_root_sparse ((posNext_relative_root_or_core reg small).resolve_left N)

#print axioms relative_root_sparse
#print axioms root_external_impossible
#print axioms noncore_exterior_origins
#print axioms noncore_posNext_sparse
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
