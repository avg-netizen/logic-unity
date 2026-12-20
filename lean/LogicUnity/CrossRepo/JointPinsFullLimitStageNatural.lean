import LogicUnity.CrossRepo.JointPinsFullLimitStageLaver
import LogicUnity.CrossRepo.JointPinsFullLimitStagePush

/-!
Functorial comparison of both sorts and all operations.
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
noncomputable abbrev onPoints (e : X ↪o Y) : Position z X → Position z Y := (points z).push e
noncomputable abbrev onArrows (e : X ↪o Y) : Arrow z X → Arrow z Y := (maps z).push e

theorem push_strict (e : X ↪o Y) : StrictMono (onPoints z e) := by
  intro x y h
  obtain ⟨F,i,j,rfl,rfl⟩ := (levels z X).together (levels z X) x y
  unfold onPoints
  rw [Insertion.push_put,Insertion.push_put]
  exact level_strict z _ ((level_strict z F).lt_iff_lt.mp h)

theorem push_app (e : X ↪o Y) (a b : Arrow z X) :
    onArrows z e (app z a b) = app z (onArrows z e a) (onArrows z e b) := by
  obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
  simp only [onArrows,app_put,Insertion.push_put]

theorem push_comp (e : X ↪o Y) (a b : Arrow z X) :
    onArrows z e (comp z l a b) = comp z l (onArrows z e a) (onArrows z e b) := by
  obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
  simp only [onArrows,comp_put,Insertion.push_put]

theorem push_act (e : X ↪o Y) (a : Arrow z X) (x : Position z X) :
    onPoints z e (act z a x) = act z (onArrows z e a) (onPoints z e x) := by
  obtain ⟨F,p,i,rfl,rfl⟩ := (arrows z X).together (levels z X) a x
  simp only [onArrows,onPoints,act_put,Insertion.push_put]

theorem push_crit (e : X ↪o Y) (a : Arrow z X) :
    onPoints z e (crit z a) = crit z (onArrows z e a) := by
  obtain ⟨F,p,rfl⟩ := (arrows z X).full a
  simp only [onArrows,onPoints,crit_put,Insertion.push_put]

theorem faithful_push (e : X ↪o Y) (h : Function.Injective D.act) :
    Function.Injective (onArrows z e) := (maps z).push_inj _ (arrows_cancel z h)

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.push_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.push_app
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.push_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.push_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.push_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.faithful_push
