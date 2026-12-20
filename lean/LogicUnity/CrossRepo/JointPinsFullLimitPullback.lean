import LogicUnity.CrossRepo.JointPinsFullLimitSupport
import LogicUnity.CrossRepo.JointPinsFullLimitBucket

/-!
Exact range on every order embedding

Recover a name on its finite set of real positions. Allocation of the
unused positions preserves the order and the image in the quotient.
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

def localize (x : State X) : State x.1 := (x.1.attach,x.2)

theorem restore (x : State X) : map (finsetEmb x.1) (localize x) = x :=
  Prod.ext Finset.attach_map_val rfl

theorem local_active (z : D.A) (x : State X) (a : x.1)
    (m : a ∈ active z (localize x)) : a.val ∈ active z x := by
  have p : a.val ∈ active z (map (finsetEmb x.1) (localize x)) := by
    rw [active_map]
    exact Finset.mem_map.mpr ⟨a,m,rfl⟩
  rwa [restore] at p

theorem raw_pull {B : Finset X} (y : State (Room Y)) (b : Bounded z y)
    (h : recoverable e B (active z y)) :
    ∃ x : RawName z X, Twin z (map (widen e) x.val) y := by
  let u := localize y
  let q := alloc h y.1
  have l : ∀ a ∈ active z u, ∃ i, q a = pinAt X i ∧ pinAt Y (e i) = a.val :=
    fun a m => assigned h a (local_active z y a m)
  have a : Admissible z (map q u) := by
    refine ⟨(bounded_map z q _).mpr ((bounded_map z (finsetEmb y.1) u).mp ?_),?_⟩
    · rw [show map (finsetEmb y.1) u = y from restore y]
      exact b
    rw [active_map]
    intro c p
    obtain ⟨a,m,rfl⟩ := Finset.mem_map.mp p
    obtain ⟨i,t,_⟩ := l _ m
    exact ⟨i,t.symm⟩
  refine ⟨⟨_,a⟩,?_⟩
  change Twin z (map (widen e) (map q u)) y
  rw [←map_comp]
  have r : Twin z (map (compEmb (widen e) q) u) (map (finsetEmb y.1) u) := by
    apply relocate
    intro a m
    obtain ⟨i,t,w⟩ := l _ m
    change widen e (q a) = a.val
    rw [t,widen_pin,w]
  rwa [show map (finsetEmb y.1) u = y from restore y] at r

theorem supp_cond (e : X ↪o Y) (y : Obj z Y) (h : ∀ a ∈ supp y, a ∈ Set.range e) :
    ∃ x, relabel z e x = y := by
  let B := (supp y).preimage e e.injective.injOn
  have w : recoverable e B (active z (rep y).val) := by
    intro v m
    obtain ⟨a,rfl⟩ := (rep y).property.2 v m
    have l := (mem_supp y a).mpr m
    obtain ⟨x,rfl⟩ := h a l
    exact ⟨x,Finset.mem_preimage.mpr l,rfl⟩
  obtain ⟨x,l⟩ := raw_pull _ (rep y).property.1 w
  exact ⟨name x,(relabel_name _ _).trans (((name_eq _ _).mpr l).trans (name_rep _))⟩

theorem relabel_range (e : X ↪o Y) (y : Obj z Y) :
    y ∈ Set.range (relabel z e) ↔ ∀ a ∈ supp y, a ∈ Set.range e := by
  refine ⟨?_,supp_cond _ _⟩
  rintro ⟨x,rfl⟩ a m
  rw [supp_natural] at m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact ⟨i,rfl⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.restore
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.local_active
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.raw_pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.supp_cond
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relabel_range
