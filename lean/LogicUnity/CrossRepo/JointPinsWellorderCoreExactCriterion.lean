import LogicUnity.CrossRepo.JointPinsWellorderCoreHullAnchor

/-!
# Exact inclusion of the countable critical action in the first-seed hull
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


structure ExactCore (L : Leveled) (g : ℕ → O) : Prop where
  strict : StrictMono g
  orbit : ∀ n, g (kappa (initial L) (root L) n) = κ n
  depth : ∀ i, HullLevel z (width L i) (g i)
  action : ∀ k i, g (@Limit.step (initial L) (root L) k i) = (U) k (g i)

theorem exact_anchor (h : validAt) : ExactCore z L (anchorHeight z h) :=
  ⟨anchor_strict z h,anchor_orbit z h,anchor_hull z h,anchor_eq z h⟩

theorem ExactCore.placement {g : ℕ → O} (h : ExactCore z L g) : LayerCopy z L :=
  ⟨g,h.strict,fun i => (h.depth i).layer z,fun k i => (h.action k i).le⟩

theorem ExactCore.depth_minimal {g : ℕ → O} (h : ExactCore z L g)
    (t : HullLevel z n (g i)) : width L i ≤ n :=
  width_le (h.strict.lt_iff_lt.mp ((t.lt z).trans_eq (h.orbit n).symm))

theorem exact_core_iff : (∃ g, ExactCore z L g) ↔ validAt := by
  constructor
  · rintro ⟨g,t⟩
    exact (layer_copy_iff z).mp (t.placement z)
  exact fun h => ⟨_,exact_anchor z h⟩

theorem critical_exact_core : Critical ↔ ∃ L g, ExactCore z L g := by
  simp only [Critical,exact_core_iff]

theorem tables_exact_core : Tables ↔ ∃ L g, ExactCore z L g :=
  critical_tables.symm.trans (critical_exact_core z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ExactCore.depth_minimal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_core_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_exact_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_exact_core
