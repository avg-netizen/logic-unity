import LogicUnity.CrossRepo.ImageCoreCrossingCore

/-!
# The positive age of every initial segment is computed by reach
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

include reg in
/-- Minimal local bounds above a cut acquire the full fixing property. -/
theorem Cut.local_min (C : Cut a) (az : a ≤ z) (ad : a ≤ d) (V : Local a d z)
    (least : ∀ x, a ≤ x → Local a x z → d ≤ x) : Reach d z := by
  have dz := least _ az (Local.of_le le_rfl)
  rcases dz.eq_or_lt with e|dz
  · subst d
    exact ⟨le_rfl,Local.of_le le_rfl⟩
  rcases ad.eq_or_lt with e|ad
  · subst d
    exact ⟨dz.le,V⟩
  have k : LossCuts reg a d := by
    intro t l
    have j := max_lt ad l
    have n : ∃ q, max a t ≤ q ∧ q < d ∧ UnitLoss reg a q := by
      by_contra! h
      have r : Local a (max a t) d :=
        ImageCoreCrestNextLoss.local_of_no_unitLoss reg
          (fun q u w => Classical.byContradiction (h q u w))
      exact j.not_ge (least _ (le_max_left ..) (r.trans V))
    obtain ⟨q,u,w,U⟩ := n
    have p := cov_step reg q
    have m := U.step reg
    have s := (le_of_not_gt (p.2 w)).lt_of_ne fun e => by
      rw [e] at m
      exact m (V.mono le_rfl le_rfl (le_of_not_gt ((cov_step reg d).2 dz)))
    exact ⟨_,((le_max_right ..).trans u).trans_lt p.1,s,m,
      Cut.unit_after reg C m (((le_max_left ..).trans u).trans p.1.le)⟩
  exact k.localize reg ad dz.le V

include reg in
theorem Cut.local_iff (C : Cut a) (az : a ≤ z) (ad : a ≤ d) :
    Local a d z ↔ ∃ p, a ≤ p ∧ p ≤ d ∧ Reach p z := by
  constructor
  · intro V
    let B := {p | a ≤ p ∧ Local a p z}
    have i : d ∈ B := ⟨ad,V⟩
    let p := wellFounded_lt.min B ⟨d,i⟩
    have m : p ∈ B := wellFounded_lt.min_mem B _
    exact ⟨p,m.1,wellFounded_lt.min_le i,Cut.local_min reg C az m.1 m.2
      (fun _ j k => wellFounded_lt.min_le (s:=B) ⟨j,k⟩)⟩
  rintro ⟨p,i,j,t⟩
  exact t.2.mono i j le_rfl

theorem local_bottom_iff : Local O d z ↔ reachRoot reg z ≤ d := by
  constructor
  · intro V
    obtain ⟨p,_,j,k⟩ := (Cut.local_iff reg (cut_of_stopped (stopped_botI reg))
      (botI_le reg z) (botI_le reg d)).mp V
    exact (reachRoot_le_of_reach reg k).trans j
  exact fun j => (reach_reachRoot reg z).2.mono (botI_le reg _) j le_rfl

theorem positive_age (z : Ω) : IsLeast {d | Local O d z} (reachRoot reg z) :=
  ⟨(local_bottom_iff reg).mpr le_rfl,fun _ v => (local_bottom_iff reg).mp v⟩

theorem unit_iff_stopped : UnitLoss reg O q ↔ Stopped (stepUp reg q) := by
  rw [UnitLoss,local_bottom_iff reg,stopped_iff_reachRoot_eq reg]
  have m := cov_step reg q
  exact ⟨fun h => le_antisymm (reachRoot_le reg _) (le_of_not_gt (m.2 (lt_of_not_ge h))),
    fun e => e.symm ▸ m.1.not_ge⟩

theorem loss_before_stop (u : Stopped d) (x : Ω) (xd : x < d) :
    ∃ q, x ≤ q ∧ q < d ∧ UnitLoss reg O q := by
  by_contra! h
  have t : Local O x d := ImageCoreCrestNextLoss.local_of_no_unitLoss reg
    (fun q a j => Classical.byContradiction (h q a j))
  exact xd.not_ge (((stopped_iff_reachRoot_eq reg).mp u).symm.le.trans ((local_bottom_iff reg).mp t))

#print axioms Cut.local_min
#print axioms Cut.local_iff
#print axioms local_bottom_iff
#print axioms positive_age
#print axioms unit_iff_stopped
#print axioms loss_before_stop

end LogicUnity.CrossRepo.ImageCoreCofinalLift
