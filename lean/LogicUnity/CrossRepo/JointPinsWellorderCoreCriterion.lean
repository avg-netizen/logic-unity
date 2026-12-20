import LogicUnity.CrossRepo.JointPinsWellorderCoreAnchor

/-!
# Both all-orders tests reduce to one countable copy inside a fixed hull
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}


def LayerCopy (L : Leveled) :=
  ∃ g : ℕ → O, StrictMono g ∧ (∀ i, Layer z (width L i) (g i)) ∧
    ∀ i n, g (@Limit.step (initial L) (root L) i n) ≤ (U) i (g n)

theorem layer_copy (h : validAt) : LayerCopy z L :=
  ⟨anchorHeight z h,anchor_strict z h,anchor_layer z h,anchor_action z h⟩

theorem LayerCopy.core (h : LayerCopy z L) : CoreCopy z L := by
  obtain ⟨g,v,u,w⟩ := h
  exact ⟨g,v,fun i => ⟨_,u i⟩,w⟩

theorem core_copy_iff : CoreCopy z L ↔ validAt :=
  ⟨fun h => h.test z,fun h => (layer_copy z h).core z⟩

theorem layer_copy_iff : LayerCopy z L ↔ validAt :=
  ⟨fun h => (h.core z).test z,layer_copy z⟩

theorem critical_core : Critical ↔ ∃ L, CoreCopy z L := by
  simp only [Critical,core_copy_iff]

theorem tables_core : Tables ↔ ∃ L, CoreCopy z L :=
  critical_tables.symm.trans (critical_core z)

theorem critical_layers : Critical ↔ ∃ L, LayerCopy z L := by
  simp only [Critical,layer_copy_iff]


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.core_copy_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.layer_copy_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_layers
