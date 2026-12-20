import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitBreaks

/-!
# The positive stage obtained by fixing D

Its least maxima form entire finite successor intervals below
the stage. A high cut anywhere strictly below it therefore
forces cuts cofinal in it and a cut at the stage itself.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

theorem after_D_countable : (Set.Iio T).Countable := by
  refine ((Iio_leastPosCoreI_countable reg).insert D).mono ?_
  intro x i
  exact (le_of_not_gt fun t => (cov_step reg D).2 t i).eq_or_lt.imp id id

theorem loss_progress (v : q < P) :
    ∃ r, q ≤ r ∧ ∀ n, run reg r n < P ∧ UnitLoss reg T (run reg r n) := by
  obtain ⟨r,j,_,k⟩ := loss_cofinal reg (after_D_countable reg) v
  exact ⟨r,j,fun n => ⟨(k.steps reg n).bound reg (after_D_countable reg),k.steps reg n⟩⟩

theorem loss_cuts_cofinal (s : Cut p) (dp : D < p) (pp : p < P) (bq : b < P) :
    ∃ r, max p b ≤ r ∧ ∀ n, run reg r n < P ∧ UnitLoss reg T (run reg r n) ∧
      Cut (run reg r n) := by
  obtain ⟨r,l,k⟩ := loss_progress reg (max_lt pp bq)
  have pr := (le_max_left ..).trans l
  exact ⟨_,l,fun n => ⟨(k n).1,(k n).2,(k n).2.cut_above reg s dp
    (pr.trans (run_ge reg _ _))⟩⟩

theorem loss_stage_cut (s : Cut p) (dp : D < p) (pp : p < P) : Cut P := by
  rintro zs l h n ⟨x,i,t⟩ y j
  obtain ⟨r,k,v⟩ := loss_cuts_cofinal reg s dp pp t
  have xr : x < run reg r 1 := ((le_max_right ..).trans k).trans_lt (run_cov reg r 0).1
  exact ((v 1).2.2 h n ⟨_,i,xr⟩ _ j).trans (v 1).1

theorem below_loss_stage (l : D < a) (t : Reach a P) : P ≤ a := by
  have k := (posNext_spec reg (after_D_countable reg)).2.1
  have w : T ≤ a := le_of_not_gt fun e => (cov_step reg D).2 l e
  apply (posNext_spec reg (after_D_countable reg)).2.2.1
  intro F
  obtain ⟨f,u,m⟩ := k F
  have z (x) (i : x ∈ F.image f) : x < P := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact m _ j
  obtain ⟨g,r,b⟩ := t.2 _ z
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp le_rfl u sub (posCopy_mono_param w r),fun _ i => b _ (sub _ i)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_progress
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_cuts_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_stage_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.below_loss_stage
