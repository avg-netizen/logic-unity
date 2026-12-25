import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteLeftConverse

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




/-- For any head fixed below b, the auxiliary actual
stride-four row rigidifies the right offset even if the
POSITIVE IMAGE acquires an infinite roof. No global cap
on the source head and no finite image-roof hypothesis.
This is the finite-offset part of the remaining relative
tail repair (the roof-only restoration remains open). -/
theorem uncapped_offset_guard (pb:p<b) (w:Width reg k p y)
    (cy:crest reg p≤y) (jp:0<j) (jk:j≤k) :
    ∃ G:Finset Ω,∀ f,PosCopy b G f→f (run reg y j)=run reg (f y) j := by
  classical
  let V:List Ω:=[p,run reg p j,run reg p (j+1),run reg p (j+2),y,run reg y j,run reg y (k+1)]
  have T:Fact V 4:=finite_offset_guard reg w cy jp jk
  have J:LeftOffset reg p j:=⟨V,4,1,by simp [V],T,by simp [V],by simp [V]⟩
  obtain ⟨B,H⟩:=finite_roof_left_rigid reg (k:=k) pb
  let G:=B∪V.toFinset
  have sub:∀ v∈V,v∈G:=fun v h=>Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  refine ⟨G,?_⟩
  intro f Q
  have left:f (run reg p j)=run reg p j:=H f (posCopy_mono_subset Q Finset.subset_union_left) _ jk J
  have fp:f p=p:=Q.2.1 _ (sub _ (by simp [V])) pb
  have M:Fact (V.map f) 4:=Q.2.2 _ _ sub T
  have M':Fact [p,run reg p j,f (run reg p (j+1)),f (run reg p (j+2)),f y,f (run reg y j),f (run reg y (k+1))] 4:=by
    simpa [V,fp,left] using M
  let L:List Ω:=[p,run reg p j,f (run reg p (j+1)),f (run reg p (j+2)),f y,f (run reg y j),f (run reg y (k+1))]
  have tr:Fact [p,f y,f (run reg y (k+1))] 1:=by
    have K:=pivot_triple (c:=f (run reg y (k+1))) (show Fact L 4 from M') (by simp [L]) (by simp [L])
    simpa [L] using K
  have v:Second p (f y) (f (run reg y (k+1))) (run reg p j) (f (run reg y j)):=by
    have K:=second_pin (show Fact L 4 from M') (show L.getLast?=some (f (run reg y (k+1))) by simp [L]) (m:=1) (by simp [L])
    simpa [L] using K
  have lt1:f y<f (run reg y j):=Q.1 _ (sub _ (by simp [V])) _ (sub _ (by simp [V]))
    (by simpa [run] using run_strict reg y jp)
  have lt2:f (run reg y j)<f (run reg y (k+1)):=Q.1 _ (sub _ (by simp [V])) _ (sub _ (by simp [V]))
    (run_strict reg y (by omega))
  exact second_finite_left_exact reg v tr lt1 lt2

#print axioms uncapped_offset_guard
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
