import LogicUnity.CrossRepo.JointPinsFullLimitRender
import LogicUnity.CrossRepo.JointPinsFullLimitExt

/-!
Recovering the reading on the actual order

For a bounded name the reading uses precisely the active positions,
so the terminal tail can always be removed.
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
namespace Faces
variable (h : Faces z E g)
include h

theorem render_map (e : X ↪o Y) (x : State X) :
    render g (map e x) = E.map (augment e) (render g x) := by
  rw [render,render,←E.map_comp,aug_embed]
  rfl

theorem support_range (v : Bounded z x) :
    E.supp (render g x) = (active z x).image (leftEmb X) := by
  rw [render,E.supp_natural]
  ext a
  rw [Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨i,t,rfl⟩
    obtain ⟨b,r,rfl⟩ := exists_pos (F:=x.1) (h.bound v i t)
    exact ⟨b,(mem_active z).mpr ⟨r,(h.support _ _).mp t⟩,(pad_at r).symm⟩
  rintro ⟨b,t,rfl⟩
  obtain ⟨m,u⟩ := (mem_active z).mp t
  exact ⟨_,(h.support _ _).mpr u,pad_at m⟩

omit h in
def place (X : Type) [LinearOrder X] : X ↪o (Room X ⊕ₗ ℕ) := compEmb (leftEmb (Room X)) (pinAt X)

theorem support_rep (o : Obj z X) :
    E.supp (render g (rep o).val) = (supp o).image (place X) := by
  rw [h.support_range (rep o).property.1,←pinned,Finset.map_eq_image,Finset.image_image]
  rfl

theorem pull_exists (o : Obj z X) :
    ∃ a : E.obj X, E.map (place X) a = render g (rep o).val := by
  apply E.supp_cond
  rw [h.support_rep]
  intro y m
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
  exact ⟨a,rfl⟩

noncomputable def pull (h : Faces z E g) (o : Obj z X) := (h.pull_exists o).choose

theorem pull_spec (o : Obj z X) : E.map (place X) (h.pull o) = render g (rep o).val :=
  (h.pull_exists o).choose_spec

theorem pull_name (x : RawName z X) : E.map (place X) (h.pull (name x)) = render g x.val :=
  (h.pull_spec _).trans ((h.render_eq _ _).mpr (rep_name x))

theorem pull_strict : StrictMono (h.pull (X:=X)) := by
  intro x y l
  rw [←(E.map (place X)).lt_iff_lt,h.pull_spec,h.pull_spec,h.render_lt]
  exact (rep_lt _ _).mp l

end Faces

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.render_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.support_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.support_rep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.pull_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.pull_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.pull_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.pull_strict
