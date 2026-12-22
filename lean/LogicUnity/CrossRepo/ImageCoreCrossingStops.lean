import LogicUnity.CrossRepo.ImageCoreCrossingProjection
import LogicUnity.CrossRepo.ImageCoreCrossingSigned

/-!
# Stopped intervals and the points which first realize positive diagrams
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem stopped_iff_losses : Stopped d ↔
    ∀ x < d, ∃ q, x ≤ q ∧ q < d ∧ UnitLoss reg O q := by
  refine ⟨fun h => loss_before_stop reg h,?_⟩
  intro u a l m
  obtain ⟨q,k,t,h⟩ := u _ l
  exact h (m.2.mono (botI_le reg a) k (le_of_not_gt ((cov_step reg _).2 t)))

theorem stopped_iff_age : Stopped d ↔ ∀ x < d, ¬Local O x d := by
  simp only [local_bottom_iff reg,stopped_iff_reachRoot_eq reg]
  exact ⟨fun e _ v k => v.not_ge (e.symm.le.trans k),
    fun h => (reachRoot_le reg d).eq_of_not_lt (fun t => h _ t le_rfl)⟩

theorem first_placement_iff : Stopped (stepUp reg q) ↔
    ∃ F, LeastTopPosParam O F (stepUp reg q) :=
  (unit_iff_stopped reg).symm.trans (unit_loss_iff reg)

theorem stopped_end_loss (s : Stopped a) (ad : a < D) : UnitLoss reg O (E a) := by
  have k := stopped_reachBound_of_stopped reg ad s
  have j := reachMax_covBy_reachBound reg ad
  have m := cov_step reg (E a)
  have e := le_antisymm (le_of_not_gt (m.2 j.1)) (le_of_not_gt (j.2 m.1))
  exact (unit_iff_stopped reg).mpr (e.symm ▸ k)

theorem end_first_loss (s : Stopped a) (ad : a < D) :
    IsLeast {q | a ≤ q ∧ UnitLoss reg O q} (E a) := by
  refine ⟨⟨le_reachMax reg ad,stopped_end_loss reg s ad⟩,?_⟩
  rintro t ⟨i,j⟩
  exact le_of_not_gt fun l => j ((reach_reachMax reg ad).2.mono (botI_le reg _) i
    (le_of_not_gt ((cov_step reg _).2 l)))

include reg

theorem stopped_limit (s : Stopped a) (h : w < a) (t : ∀ r, ¬ r ⋖ a) : CutLimit a := by
  apply LossCuts.limit reg (a:=O) _ h
  intro x l
  obtain ⟨q,i,j,u⟩ := loss_before_stop reg s x l
  have v := cov_step reg q
  have r := (le_of_not_gt (v.2 j)).lt_of_ne fun e => t _ (e ▸ v)
  exact ⟨_,i.trans_lt v.1,r,u.step reg,Cut.unit_after reg (cut_of_stopped (stopped_botI reg))
    (u.step reg) (botI_le reg _)⟩

theorem stopped_active_iff (s : Stopped a) (h : w < a) :
    Active a ↔ ∀ r, ¬r ⋖ a := by
  refine ⟨?_,fun t => (stopped_limit reg s h t).active reg⟩
  intro u
  exact (Cut.first_pin reg (cut_of_stopped s) u).no_prev

#print axioms stopped_iff_losses
#print axioms stopped_iff_age
#print axioms first_placement_iff
#print axioms end_first_loss
#print axioms stopped_limit
#print axioms stopped_active_iff

end LogicUnity.CrossRepo.ImageCoreCofinalLift
