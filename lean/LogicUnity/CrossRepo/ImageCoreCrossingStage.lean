import LogicUnity.CrossRepo.ImageCoreCrossingCore

/-!
# Collapse of the positive iteration and the jump threshold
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

theorem positive_one : positive reg 1 = D := positive_stage_eq_core reg

theorem positive_all (n : ℕ) : positive reg (n + 1) = D := by
  induction n with
  | zero => exact positive_one reg
  | succ n ih =>
    rw [positive_succ, ih]
    exact (posNext_eq_iff reg (Iio_leastPosCoreI_countable reg)).mpr
      (leastPosCoreI_posCoreI reg)

theorem jump_bottom : J = O :=
  le_antisymm (jumpThreshold_le_of_posNext_eq reg (positive_stage_eq_core reg)) (botI_le reg _)

theorem low_cut_bottom : jumpLowCut reg = O :=
  le_antisymm ((jumpLowCut_le_jumpThreshold reg).trans_eq (jump_bottom reg)) (botI_le reg _)

theorem positive_through (v : a ≤ D) : posNext a = D :=
  posNext_eq_D_of_jumpThreshold_le reg ((jump_bottom reg).le.trans (botI_le reg _)) v

theorem positive_le_signed : D ≤ S :=
  (positive_stage_eq_core reg).symm.le.trans (posStageOneI_le_stageOneI reg)

theorem signed_root : reachRoot reg S = D := by
  rw [stage_root,min_eq_right (positive_le_signed reg)]

theorem signed_stopped : Stopped S ↔ S = D :=
  (stopped_stage_iff reg).trans ⟨fun h => le_antisymm h (positive_le_signed reg),Eq.le⟩

theorem losses_before (a : Ω) : LossCuts reg a D := by
  intro t td
  obtain ⟨q,k,v,U,C⟩ := loss_cuts_after reg (Iio_botI_countable reg)
    (cut_of_stopped (stopped_botI reg)) le_rfl (botI_lt_posStageOneI reg) t
    (td.trans_eq (positive_stage_eq_core reg).symm)
  exact ⟨q,k,v.trans_eq (positive_stage_eq_core reg),fun h =>
    U (h.mono (botI_le reg a) le_rfl le_rfl),C⟩

#print axioms positive_all
#print axioms jump_bottom
#print axioms low_cut_bottom
#print axioms positive_through
#print axioms positive_le_signed
#print axioms signed_root
#print axioms signed_stopped
#print axioms losses_before

end LogicUnity.CrossRepo.ImageCoreCofinalLift
