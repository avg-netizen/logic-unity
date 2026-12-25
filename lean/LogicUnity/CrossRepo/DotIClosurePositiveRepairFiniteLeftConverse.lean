import LogicUnity.CrossRepo.DotIClosurePositiveRepairWideLossOrGain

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



/-- The missing converse to Second.offset: one cannot map
a proper right coordinate beyond the nth successor to
the nth successor of the head, even for an infinite roof.
This uses a finite interval of request points, not global
boundedness at either head. -/
theorem second_finite_left_bounds (v:Second a b c (run reg a n) y)
    (T:Fact [a,b,c] 1) (yc:y<c) : y≤run reg b n := by
  classical
  by_contra! ny
  let B:Finset Ω:=(Finset.range (n+1)).image (run reg b)
  let F:=insert y B
  have inc (j:ℕ) (jn:j≤n):run reg b j∈F:=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have bF:b∈F:=by simpa [run] using inc 0 (by omega)
  have yF:y∈F:=Finset.mem_insert_self _ _
  have low:∀ t∈F,t<c:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with e|e
    · exact e ▸ yc
    obtain ⟨j,jB,rfl⟩:=Finset.mem_image.mp e
    exact ((run_strict reg b).monotone (by have :=Finset.mem_range.mp jB;omega)).trans_lt
      (ny.trans yc)
  obtain ⟨f,Q,fb,fy⟩:=v F bF yF low
  have L:run reg a n≤f (run reg b n):=run_le_of_map reg
    (fun i hi=>Q.1 _ (inc _ hi.le) _ (inc _ (by omega)) (run_cov reg b i).1) fb.ge
  exact (L.trans_lt (Q.1 _ (inc _ le_rfl) _ yF ny)).not_ge fy.le

/-- Every actual pair with finite left offset has EXACTLY
the matching right offset, whether its roof is finite,
at the first crest, or above the first crest. -/
theorem second_finite_left_exact (v:Second a b c (run reg a n) y)
    (T:Fact [a,b,c] 1) (by':b<y) (yc:y<c) : y=run reg b n := by
  obtain ⟨j,jn,E⟩:=run_index by' (second_finite_left_bounds reg v T yc)
  have v':Second a b c (run reg a n) (run reg b (j+1)):=E.symm ▸ v
  have K:=v'.offset T (E.trans_lt yc)
  have J:n=j+1:=(run_strict reg a).injective K
  exact E.symm.trans (congrArg (run reg b) J.symm)

#print axioms second_finite_left_bounds
#print axioms second_finite_left_exact
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
