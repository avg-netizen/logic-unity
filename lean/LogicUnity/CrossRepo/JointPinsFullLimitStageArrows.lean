import LogicUnity.CrossRepo.JointPinsFullLimitStagePoints

/-!
Transporting the original applications and compositions

A new position acts by left application on arrows and by the point
action on indices. This works without faithfulness or cancellation.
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

def maps : Insertion D.A where
  jump i := D.app (uWord D z i)
  diamond := by
    intro i j h t
    rw [←Products.Abstract.jj z h,←D.ld]

noncomputable abbrev arrows (X : Type) [LinearOrder X] := (maps z).diagram X
abbrev Arrow (X : Type) [LinearOrder X] := (arrows z X).Total

theorem app_ok : (arrows z X).Compatible (arrows z X)
    (fun F a b => (arrows z X).put F (D.app a b)) :=
  (maps z).binary_compatible (maps z) (maps z) X D.app (fun _ _ _ => (D.ld _ _ _).symm)

theorem comp_ok (l : Laver D C) : (arrows z X).Compatible (arrows z X)
    (fun F a b => (arrows z X).put F (C.comp a b)) :=
  (maps z).binary_compatible (maps z) (maps z) X C.comp (fun _ _ _ => (l.right _ _ _).symm)

theorem crit_ok : (arrows z X).Unary (fun F a => (levels z X).put F (D.crit a)) :=
  (maps z).unary_compatible (points z) X D.crit (fun _ _ => D.crit_app _ _)

theorem act_ok : (arrows z X).Compatible (levels z X)
    (fun F a i => (levels z X).put F (D.act a i)) :=
  (maps z).binary_compatible (points z) (points z) X D.act (fun _ _ _ => D.act_app _ _ _)

noncomputable def app : Arrow z X → Arrow z X → Arrow z X := (app_ok z).desc
noncomputable def comp (l : Laver D C) : Arrow z X → Arrow z X → Arrow z X := (comp_ok z l).desc
noncomputable def crit : Arrow z X → Position z X := (crit_ok z).desc
noncomputable def act : Arrow z X → Position z X → Position z X := (act_ok z).desc

theorem app_put (F : Finset X) (a b : D.A) :
    app z ((arrows z X).put F a) ((arrows z X).put F b) =
      (arrows z X).put F (D.app a b) := (app_ok z).put _ _ _

theorem comp_put (F : Finset X) (a b : D.A) :
    comp z l ((arrows z X).put F a) ((arrows z X).put F b) =
      (arrows z X).put F (C.comp a b) := (comp_ok z l).put _ _ _

theorem crit_put (F : Finset X) (a : D.A) :
    crit z ((arrows z X).put F a) = (levels z X).put F (D.crit a) := (crit_ok z).put _ _

theorem act_put (F : Finset X) (a : D.A) (i : ℕ) :
    act z ((arrows z X).put F a) ((levels z X).put F i) =
      (levels z X).put F (D.act a i) := (act_ok z).put _ _ _

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.maps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.app_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.comp_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.crit_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.act_put
