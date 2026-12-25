import LogicUnity.CrossRepo.DotIClosurePositiveRepairClassIIIUnbounded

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


/-- A finite marker below p rigidifies every offset through k
even when p itself admits arbitrarily wide rows. -/
theorem marker_pins_run (pb:p<b) (wide:∃ y,Width reg (k+1) p y) :
    ∃ G:Finset Ω,∀ f,PosCopy b G f→∀ j≤k, f (run reg p j)=run reg p j := by
  classical
  obtain ⟨y,Y⟩:=wide
  obtain ⟨r,rp,_,R,C⟩:=Y.marker (F:=∅) (by simp)
  let B:Finset Ω:=(Finset.range (k+2)).image (run reg p)
  let G:=insert r B
  have inc (j:ℕ) (jk:j≤k+1):run reg p j∈B:=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have sub:B⊆G:=Finset.subset_insert _ _
  have rG:r∈G:=Finset.mem_insert_self _ _
  have pG:p∈G:=by simpa [run] using sub (inc 0 (by omega))
  refine ⟨G,?_⟩
  intro f Q
  have fp:f p=p:=Q.2.1 _ pG pb
  have fr:f r=r:=Q.2.1 _ rG (rp.trans pb)
  have T:=Q.2.2 [r,p,run reg p (k+1)] 1 (by simp [rG,pG,sub (inc _ le_rfl)]) R.row
  simp only [List.map_cons,List.map_nil,fp,fr] at T
  have top:f (run reg p (k+1))≤run reg p (k+1):=(show Cap reg k r from C).bound T
  have lower:∀ j≤k+1,run reg p j≤f (run reg p j):=by
    intro j
    induction j with
    | zero=>intro _;simpa [run] using fp.ge
    | succ j ih=>
      intro jk
      have J:j≤k+1:=by omega
      exact le_of_not_gt ((run_cov reg p j).2 ((ih J).trans_lt
        (Q.1 _ (sub (inc _ J)) _ (sub (inc _ jk)) (run_cov reg p j).1)))
  have eq:(f (run reg p (k+1)))=run reg p (k+1):=top.antisymm (lower _ le_rfl)
  have into:∀ t∈B,f t∈B:=by
    intro t ht
    obtain ⟨j,jB,rfl⟩:=Finset.mem_image.mp ht
    have jk:j≤k+1:=by have :=Finset.mem_range.mp jB;omega
    have low:p≤f (run reg p j):=(run_ge reg _ _).trans (lower _ jk)
    have high:f (run reg p j)≤run reg p (k+1):=by
      rcases jk.eq_or_lt with e|e
      · rw [e,eq]
      exact (Q.1 _ (sub (inc _ jk)) _ (sub (inc _ le_rfl)) (run_strict reg p e)).le.trans eq.le
    rcases low.eq_or_lt with E|E
    · rw [←E];simpa [run] using inc 0 (by omega)
    obtain ⟨i,ik,E'⟩:=run_index E high
    rw [←E'];exact inc _ (by omega)
  have fixed:=ImageCoreAllStrideCovBlockAndSpectrumPinning.strictMono_eq_id_of_finset_mapsTo
    (fun _ j _ i h=>Q.1 _ (sub j) _ (sub i) h) into
  exact fun j jk=>fixed _ (inc j (by omega))

/-- No assumption on global width is needed to control the
finite left offsets actually occurring in a finite-roof row:
either its head has a finite cap, or its lower marker pins them. -/
theorem finite_roof_left_rigid (pb:p<b) :
    ∃ G:Finset Ω,∀ f,PosCopy b G f→∀ j≤k,LeftOffset reg p j→
      f (run reg p j)=run reg p j := by
  by_cases E:∃ y,Width reg (k+1) p y
  · obtain ⟨G,H⟩:=marker_pins_run reg pb E
    exact ⟨G,fun f Q j jk _=>H f Q j jk⟩
  push Not at E
  obtain ⟨G,H⟩:=finite_cap_left_rigid reg (show Cap reg k p from E) pb
  exact ⟨G,fun f Q j _ J=>H f Q j J⟩

#print axioms marker_pins_run
#print axioms finite_roof_left_rigid
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
