import LogicUnity.CrossRepo.JointPinsFullLimitNatural

/-!
Each element is forced by a single index at ω

After embedding the base into the padded order, the image of a name
is an explicit reindexing of the original copy of its numerical label.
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

open Faces (render place)

theorem self_direct (v : Bounded z x) :
    render (E:=pred z) (anchor z) x = relabel z (leftEmb X) (direct v) := by
  change relabel z (embed x.1) (anchor z x.2) = _
  have h : x.2 < ax x.1.card := v
  rw [anchor_at h,direct_map,direct_map,direct_eq]
  have e : map (embed x.1) (Finset.range x.1.card,x.2) = map (leftEmb X) x :=
    Prod.ext (map_range x.1) rfl
  rw [e]
  exact twin_self _ _

theorem pin_direct (x : RawName z X) :
    relabel z (pinAt X) (name x) = direct x.property.1 := by
  rw [relabel_name,direct,name_eq]
  change Twin z (map (widen (pinAt X)) x.val) (map (pinAt (Room X)) x.val)
  apply relocate
  intro a m
  obtain ⟨i,rfl⟩ := x.property.2 _ m
  rfl

theorem image_name (x : RawName z X) :
    relabel z (place X) (name x) = render (E:=pred z) (anchor z) x.val := by
  rw [Faces.place,relabel_comp,pin_direct,←self_direct]

theorem image_anchor (o : Obj z X) :
    relabel z (place X) o = relabel z (embed (rep o).val.1) (anchor z (rep o).val.2) := by
  have h := image_name (rep o)
  rw [name_rep] at h
  exact h

theorem generated (o : Obj z X) :
    ∃ (n : ℕ) (b : ℕ ↪o (Room X ⊕ₗ ℕ)),
      relabel z (place X) o = relabel z b (anchor z n) :=
  ⟨_,_,image_anchor o⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.self_direct
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pin_direct
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.image_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.image_anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.generated
