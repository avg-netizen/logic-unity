import LogicUnity.CrossRepo.JointPinsFullLimitStageArrows

/-!
The finite-subset limit inherits all the embedding algebra laws.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
theorem faithful (h : Function.Injective D.act) :
    Function.Injective (act (X:=X) z) := by
  intro a b t
  obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
  apply congrArg ((arrows z X).put F)
  apply h
  funext n
  apply (level_strict z F).injective
  rw [←act_put,←act_put,t]

theorem left_cancel (h : Function.Injective D.act) (a : D.A) :
    Function.Injective (D.app a) := by
  intro b c t
  apply h
  funext n
  apply (D.act_strictMono a).injective
  rw [←D.act_app a b,←D.act_app a c,t]

theorem arrows_cancel (h : Function.Injective D.act) : (arrows z X).Cancel :=
  (maps z).cancel (fun _ => left_cancel h _)

variable (X) [WellFoundedLT (Position z X)]

noncomputable def algebra : EmbeddingAlgebra (Position z X) where
  A := Arrow z X
  app := app z
  act := act z
  crit := crit z
  ld := by
    intro a b c
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (arrows z X) a b c
    simp only [app_put]
    rw [D.ld]
  act_strictMono := by
    intro a x y h
    obtain ⟨F,p,i,j,rfl,rfl,rfl⟩ := (arrows z X).three (levels z X) (levels z X) a x y
    rw [act_put,act_put]
    exact level_strict z F (D.act_strictMono p ((level_strict z F).lt_iff_lt.mp h))
  crit_lt := by
    intro a
    obtain ⟨F,p,rfl⟩ := (arrows z X).full a
    rw [crit_put,act_put]
    exact level_strict z F (D.crit_lt _)
  crit_fix := by
    intro a x h
    obtain ⟨F,p,i,rfl,rfl⟩ := (arrows z X).together (levels z X) a x
    rw [crit_put] at h
    rw [act_put,D.crit_fix p i ((level_strict z F).lt_iff_lt.mp h)]
  crit_app := by
    intro a b
    obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
    rw [app_put,crit_put,crit_put,act_put,D.crit_app]
  act_app := by
    intro a b x
    obtain ⟨F,p,q,i,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (levels z X) a b x
    simp only [app_put,act_put,D.act_app]

theorem algebra_faithful (h : Function.Injective D.act) :
    Function.Injective (algebra X z).act := faithful z h

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.left_cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.arrows_cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.algebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.algebra_faithful
