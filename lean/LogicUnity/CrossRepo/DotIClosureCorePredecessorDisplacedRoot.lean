import LogicUnity.CrossRepo.DotIClosureCorePredecessorPinObstruction
import LogicUnity.CrossRepo.DotIClosurePositiveRepairOmegaGap
import LogicUnity.CrossRepo.ImageCoreEscapingAnswers

namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {b t p:Ω} {W:List Ω} {l:ℕ}

theorem terminal_recurs_at_core (core:PosCoreI b) (bt:b<t)
    (old:∀ z∈W,z<b) (T:Fact (W++[t]) l) : Recurs b W l := by
  classical
  intro F Flt
  let H:=insert t (W.toFinset ∪ F)
  obtain ⟨f,k,m⟩:=core H
  have ti:t∈H:=Finset.mem_insert_self _ _
  have wi:∀ z∈W,z∈H:=fun z j=>Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr j))
  have fi:∀ z∈F,z∈H:=fun z j=>Finset.mem_insert_of_mem (Finset.mem_union_right _ j)
  have map:W.map f=W:=(List.map_congr_left (g:=id) (fun z j=>k.2.1 _ (wi z j) (old z j))).trans (List.map_id _)
  refine ⟨f t,m _ ti,fun z j=>?_,?_⟩
  · have h:=k.1 _ (fi z j) _ ti ((Flt z j).trans bt)
    rwa [k.2.1 _ (fi z j) (Flt z j)] at h
  have h:=k.2.2 _ _ (fun z j=> (List.mem_append.mp j).elim (wi z) (fun h=> (List.mem_singleton.mp h).symm ▸ ti)) T
  simpa only [List.map_append,map,List.map_singleton] using h

include reg in
theorem nonpin_core_long_gap (core:PosCoreI b) (bt:b<t) (N:¬Pin b t) :
  (∃ W l z,l+1≤W.length∧Fact (W++[t]) l∧z∈W∧b≤z) ∨
  (∃ W l p x y, Suitable (W++[t]) l∧Fact (W++[t]) l∧
    (∀ z∈W,z<b)∧¬Fact (W++[b]) l∧
    W.head?=some p∧W[l-1]?=some x∧W[l]?=some y∧
    crest reg x<y∧Recurs b W l∧EscapeAt b p) := by
  rcases nonpin_core_actual reg core bt N with h|⟨W,l,su,T,old,bad⟩
  · exact .inl h
  right
  have len:W.length=2*l:=by simpa using su.1
  have su':Suitable (W++[b]) l:=by
    exact ⟨by simp [len],su.2⟩
  let p:=W[0]'(by have h:=su.2;omega)
  let x:=W[l-1]'(by have h:=su.2;omega)
  let y:=W[l]'(by have h:=su.2;omega)
  have hp:W.head?=some p:=by rw [List.head?_eq_getElem?];exact List.getElem?_eq_getElem _
  have hx:W[l-1]?=some x:=List.getElem?_eq_getElem _
  have hy:W[l]?=some y:=List.getElem?_eq_getElem _
  have recur:=terminal_recurs_at_core core bt old T
  refine ⟨W,l,p,x,y,su,T,old,bad,hp,hx,hy,?_,recur,?_⟩
  · exact lt_of_not_ge (fun h=>bad (DotIClosurePositiveRepair.recurrent_omega_gap_list reg su' recur hx hy h))
  exact (escape_iff core (old p (List.getElem_mem _))).mpr
    (fun h=>bad (h W l hp recur))

#print axioms terminal_recurs_at_core
#print axioms nonpin_core_long_gap
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
