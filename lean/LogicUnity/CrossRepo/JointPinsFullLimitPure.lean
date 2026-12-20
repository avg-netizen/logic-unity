import LogicUnity.CrossRepo.JointPinsFullLimitPred

/-!
Bounded names written entirely on real coordinates

Every bounded raw comparison embeds without change. The resulting
names can subsequently be relabelled by any order embedding.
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

def directRaw (h : Bounded z x) : RawName z X :=
  ⟨map (pinAt X) x,(bounded_map z _ _).mpr h,by
    intro a m
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (active_sub z _ m)
    exact ⟨b,rfl⟩⟩

def direct (h : Bounded z x) := name (directRaw h)

theorem direct_lt (l : Bounded z x) (r : Bounded z y) :
    direct l < direct r ↔ Less z x y :=
  (name_lt _ _).trans (less_map z (pinAt X) x y)

theorem direct_eq (l : Bounded z x) (r : Bounded z y) :
    direct l = direct r ↔ Twin z x y :=
  (name_eq _ _).trans (twin_map z (pinAt X) x y)

theorem direct_map (e : X ↪o Y) (h : Bounded z x) :
    relabel z e (direct h) = direct ((bounded_map z e x).mpr h) := by
  rw [direct,direct,relabel_name]
  apply congrArg name
  apply Subtype.ext
  change map (widen e) (map (pinAt X) x) = map (pinAt Y) (map e x)
  rw [←map_comp,←map_comp]
  rfl

theorem direct_supp (h : Bounded z x) : supp (direct h) = active z x := by
  apply Finset.map_injective (pinAt X).toEmbedding
  exact (pinned_name _).trans (active_map z _ x)

theorem twin_add (z : D.A) (x : State X) (a : X) : Twin z (add z x a) x := by
  have h := twin_grow z (insert a ∅) x
  rwa [insert_any,empty] at h

theorem direct_add (h : Bounded z x) (a : X) :
    direct ((bounded_add z x a).mpr h) = direct h :=
  (direct_eq _ _).mpr (twin_add z x a)

theorem direct_grow (h : Bounded z x) (F : Finset X) :
    direct ((bounded_grow z F x).mpr h) = direct h :=
  (direct_eq _ _).mpr (twin_grow z F x)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.direct_grow
