import LogicUnity.CrossRepo.JointPinsFullLimitFunctor

/-!
A natural finite support on the quotient

Recover the real coordinates from the active positions in any
representative. Reindexing acts on the resulting set by direct image.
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

noncomputable def supp (o : Obj z X) :=
  (active z (rep o).val).preimage (pinAt X) (pinAt X).injective.injOn

theorem mem_supp (o : Obj z X) (a : X) : a ∈ supp o ↔ pinAt X a ∈ active z (rep o).val :=
  Finset.mem_preimage

theorem name_supp (x : RawName z X) (a : X) : a ∈ supp (name x) ↔ pinAt X a ∈ active z x.val := by
  rw [mem_supp,(rep_name x).active_eq]

theorem pinned (o : Obj z X) : (supp o).map (pinAt X).toEmbedding = active z (rep o).val := by
  ext v
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact (mem_supp _ _).mp h
  intro h
  obtain ⟨x,rfl⟩ := (rep o).property.2 v h
  exact ⟨x,(mem_supp _ _).mpr h,rfl⟩

theorem pinned_name (x : RawName z X) :
    (supp (name x)).map (pinAt X).toEmbedding = active z x.val :=
  (pinned (name x)).trans (rep_name x).active_eq

theorem supp_natural (e : X ↪o Y) (o : Obj z X) :
    supp (relabel z e o) = (supp o).image e := by
  apply Finset.map_injective (pinAt Y).toEmbedding
  change (supp (name (actRaw e (rep o)))).map _ = _
  rw [pinned_name]
  change active z (map (widen e) (rep o).val) = _
  rw [active_map,←pinned]
  have h : (supp o).image e = (supp o).map e.toEmbedding :=
    (Finset.map_eq_image _ _).symm
  rw [h,Finset.map_map,Finset.map_map]
  rfl

theorem same_image (e d : X ↪o Y) (o : Obj z X) :
    relabel z e o = relabel z d o ↔ ∀ x ∈ supp o, e x = d x := by
  change name (actRaw e (rep o)) = name (actRaw d (rep o)) ↔ _
  rw [name_eq]
  change Twin z (map (widen e) (rep o).val) (map (widen d) (rep o).val) ↔ _
  rw [exact_support,←pinned]
  constructor
  · intro h x m
    exact (pinAt Y).injective (h (pinAt X x) (Finset.mem_map.mpr ⟨x,m,rfl⟩))
  intro h a m
  obtain ⟨x,k,rfl⟩ := Finset.mem_map.mp m
  exact congrArg (pinAt Y) (h x k)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.mem_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.name_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pinned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pinned_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.supp_natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.same_image
