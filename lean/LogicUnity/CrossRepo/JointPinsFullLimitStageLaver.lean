import LogicUnity.CrossRepo.JointPinsFullLimitStageAlgebra

/-!
Ordinary composition and the four Laver laws hold at every well-founded limit.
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
variable (X) [WellFoundedLT (Position z X)]
noncomputable def composition (l : Laver D C) : ComposeLaws (algebra X z) where
  comp := comp z l
  act_comp := by
    intro a b x
    change act z (comp z l a b) x = act z a (act z b x)
    obtain ⟨F,p,q,i,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (levels z X) a b x
    simp only [comp_put,act_put,C.act_comp]
  crit_comp := by
    intro a b
    change crit z (comp z l a b) = min (crit z a) (crit z b)
    obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
    rw [comp_put,crit_put,crit_put,crit_put,C.crit_comp,(level_strict z F).monotone.map_min]

theorem laver : Laver (algebra X z) (composition X z l) where
  assoc := by
    intro a b c
    change comp z l (comp z l a b) c = comp z l a (comp z l b c)
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (arrows z X) a b c
    simp only [comp_put,l.assoc]
  left := by
    intro a b c
    change app z (comp z l a b) c = app z a (app z b c)
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (arrows z X) a b c
    simp only [comp_put,app_put,l.left]
  right := by
    intro a b c
    change app z a (comp z l b c) = comp z l (app z a b) (app z a c)
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (arrows z X) a b c
    simp only [comp_put,app_put,l.right]
  braid := by
    intro a b
    change comp z l a b = comp z l (app z a b) a
    obtain ⟨F,p,q,rfl,rfl⟩ := (arrows z X).together (arrows z X) a b
    simp only [comp_put,app_put]
    rw [l.braid p q]

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.laver
