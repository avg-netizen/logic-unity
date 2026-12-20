import LogicUnity.CrossRepo.JointPinsFullLimitGenerate

/-!
Initiality among all predilator realizations

Even an arbitrary family of functions commuting with relabelling and
carrying the distinguished numbers has to be the canonical one.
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
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}

abbrev Family (z : D.A) (E : Predilator) :=
  ∀ (X : Type) [LinearOrder X], Obj z X → E.obj X

structure Extends (z : D.A) (E : Predilator) (g : ℕ → E.obj ℕ) (u : Family z E) : Prop where
  point (n : ℕ) : u ℕ (anchor z n) = g n
  along {X Y : Type} [LinearOrder X] [LinearOrder Y] (e : X ↪o Y) (o : Obj z X) :
    u Y (relabel z e o) = E.map e (u X o)

namespace Faces

variable (h : Faces z E g)

noncomputable def lift (h : Faces z E g) : Family z E := fun _ _ => h.pull

include h

theorem extends_lift : Extends z E g h.lift := ⟨h.on_anchor,h.natural⟩

theorem unique {u : Family z E} (r : Extends z E g u) : u = h.lift := by
  funext X _ o
  apply (E.map (place X)).injective
  change E.map (place X) (u X o) = E.map (place X) (h.pull o)
  rw [h.pull_spec,←r.along,image_anchor,r.along,r.point]
  rfl

theorem initial : ∃! u : Family z E, Extends z E g u :=
  ⟨h.lift,h.extends_lift,fun _ r => h.unique r⟩

theorem forced_mono {u : Family z E} (r : Extends z E g u) :
    StrictMono (u X) := by rw [h.unique r];exact h.pull_strict

theorem forced_supp {u : Family z E} (r : Extends z E g u) (x : Obj z X) :
    E.supp (u X x) = supp x := by rw [h.unique r];exact h.pull_supp x

end Faces

theorem rigid {u : Family z (pred z)} (r : Extends z (pred z) (anchor z) u) :
    u = (fun _ _ => id) := by
  have h : Extends z (pred z) (anchor z) (fun _ _ => id) :=
    ⟨fun _ => rfl,fun _ _ => rfl⟩
  exact ((own z).unique r).trans ((own z).unique h).symm

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.extends_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.forced_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.forced_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.rigid
