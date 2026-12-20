import LogicUnity.CrossRepo.JointPinsFullLimitStageTransport
import LogicUnity.CrossRepo.JointPinsFullLimitRender

/-!
The point limit has precisely the original comparison

The image of a point in the predilator on X followed by ω provides
a linear order and gives the exact well-foundedness criterion.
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

def points : Insertion ℕ where
  jump := step z
  diamond := fun {_ _} u => Limit.diamond z u

noncomputable abbrev levels (X : Type) [LinearOrder X] := (points z).diagram X
abbrev Position (X : Type) [LinearOrder X] := (levels z X).Total

theorem levels_cancel : (levels z X).Cancel :=
  (points z).cancel (fun i => (increasing z i).injective)

theorem numerical (F G : Finset X) (n : ℕ) :
    (levels z X).send F G n = (grow z G (F,n)).2 := rfl

theorem carry (l : F ⊆ G) (n : ℕ) :
    grow z G (F,n) = (G,(levels z X).send F G n) := (points z).widen l n

theorem render_leg : (levels z X).Unary
    (fun F i => Faces.render (E:=pred z) (anchor z) (F,i)) := by
  intro F G l i
  dsimp only
  rw [←carry z l]
  exact (own z).render_grow _ _

noncomputable def expose : Position z X → Obj z (X ⊕ₗ ℕ) := (render_leg z).desc

theorem exposes (F : Finset X) (n : ℕ) :
    expose z ((levels z X).put F n) = Faces.render (E:=pred z) (anchor z) (F,n) :=
  (render_leg z).put _ _

theorem expose_inj : Function.Injective (expose (X:=X) z) := by
  intro x y h
  obtain ⟨F,i,j,rfl,rfl⟩ := (levels z X).together (levels z X) x y
  rw [exposes,exposes] at h
  have ht := ((own z).render_eq (F,i) (F,j)).mp h
  rw [twin_common z (F:=F) (Finset.Subset.refl _) (Finset.Subset.refl _),
    included z (t:=(F,i)) (Finset.Subset.refl _),included z (t:=(F,j)) (Finset.Subset.refl _)] at ht
  exact congrArg ((levels z X).put F) (congrArg Prod.snd ht)

noncomputable instance pointOrder : LinearOrder (Position z X) :=
  LinearOrder.lift' _ (expose_inj z)

theorem level_lt (F G : Finset X) (i j : ℕ) :
    (levels z X).put F i < (levels z X).put G j ↔ Less z (F,i) (G,j) := by
  change expose z _ < expose z _ ↔ _
  rw [exposes,exposes]
  exact (own z).render_lt _ _

theorem level_strict (F : Finset X) : StrictMono ((levels z X).put F) :=
  fun _ _ l => (level_lt z _ _ _ _).mpr ((fiber z _ _ _).mpr l)

theorem level_eq (F G : Finset X) (i j : ℕ) :
    (levels z X).put F i = (levels z X).put G j ↔ Twin z (F,i) (G,j) := by
  rw [←(expose_inj z).eq_iff,exposes,exposes]
  exact (own z).render_eq _ _

theorem precise : WellFoundedLT (Position z X) ↔ WellFounded (Less (X:=X) z) := by
  constructor
  · intro h
    exact Subrelation.wf (fun {x y} t => (level_lt z x.1 y.1 x.2 y.2).mpr t)
      (InvImage.wf (fun p : State X => (levels z X).put p.1 p.2) wellFounded_lt)
  intro h
  choose F p v using (levels z X).full
  refine ⟨Subrelation.wf ?_ (InvImage.wf (fun x => (F x,p x)) h)⟩
  intro x y l
  apply (level_lt z _ _ _ _).mp
  rwa [v,v]

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.levels_cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.numerical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.carry
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.exposes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.expose_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.level_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.level_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.level_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.precise
