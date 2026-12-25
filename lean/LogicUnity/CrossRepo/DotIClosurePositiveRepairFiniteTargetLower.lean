import LogicUnity.CrossRepo.DotIClosurePositiveRepairUncappedOffsetGuard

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
local notation "S" => stageOneI reg
variable {p q r a b x y z d c:Ω}
variable {l n k:ℕ} {W V:List Ω} {F G:Finset Ω} {f g:Ω→Ω}





/-- A true nonsuitable nonpointer row with arbitrary source
roof can be lowered to ANY finite target roof fitting its
proper points. No cap, nor finite source roof, required.
Thus the residual in the uncapped roof-only restoration is
specifically a target at infinite distance from the moved pivot. -/
theorem lower_to_finite_target (T:Fact (W++[q]) l)
    (len:l+1≤W.length)
    (ns:¬Suitable (W++[q]) l) (ptr:¬(l=3∧(W++[q]).length=6))
    (rq:r≤q) (low:∀ t∈W,t<r)
    (eq:r=run reg (W[l]'(by omega)) (n+1)) :
    Fact (W++[r]) l := by
  let y:=W[l]'(by omega)
  have hy:(W++[q])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have hy':(W++[r])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have hp:(W++[r])[0]'(by simp <;> omega)=(W++[q])[0]'(by simp <;> omega):=by
    rw [List.getElem_append_left (by omega:0<W.length),List.getElem_append_left (by omega:0<W.length)]
  have tr:Fact [(W++[q])[0]'(by simp <;> omega),y,q] 1:=by
    have K:=pivot_triple (c:=q) T (by simp <;> omega) (by simp)
    rwa [hy] at K
  have w:Width reg n ((W++[q])[0]'(by simp <;> omega)) y:=
    ⟨q,((run_cov reg y n).1.trans_eq eq.symm).trans_le rq,tr⟩
  have last:(W++[r]).getLast?=some (run reg ((W++[r])[l]'(by simp <;> omega)) (n+1)):=by
    rw [hy',←eq];simp
  apply (finite_row_iff (reg:=reg) (shape_smaller (fact_shape T) low) (by simp <;> omega) last
    (by intro H;exact ns (by simpa [Suitable] using H))).mpr
  rw [hp,hy']
  refine ⟨w,?_,by simpa using ptr⟩
  intro i x z X Y
  rw [List.dropLast_concat] at X Y
  obtain ⟨ix,ex⟩:=List.getElem?_eq_some_iff.mp X
  obtain ⟨iy,ey⟩:=List.getElem?_eq_some_iff.mp Y
  have ex':(W++[q])[i]'(by simp;omega)=x:=by rw [List.getElem_append_left ix,ex]
  have ey':(W++[q])[i+l]'(by simp;omega)=z:=by rw [List.getElem_append_left iy,ey]
  by_cases I:i=0
  · subst i
    refine ⟨0,by omega,?_,?_⟩
    · simpa [run] using ex'.symm
    · simpa [run,hy] using ey'.symm
  have yz:y<z:=by
    rw [←ey]
    exact List.pairwise_iff_getElem.mp (List.pairwise_append.mp (fact_shape T).1).1 _ _ _ _ (by omega)
  have zr:z<r:=low _ (List.mem_of_getElem? Y)
  have zn:z≤run reg y n:=le_of_not_gt fun H=>(run_cov reg y n).2 H (zr.trans_eq eq)
  obtain ⟨j,jl,E⟩:=run_index yz zn
  have C:=finite_offset (reg:=reg) T (show (W++[q]).getLast?=some q by simp)
    (m:=i) (n:=j) (by simp;omega) (by rw [ey',hy,E])
  exact ⟨j+1,by omega,ex'.symm.trans C,E.symm⟩

#print axioms lower_to_finite_target
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
