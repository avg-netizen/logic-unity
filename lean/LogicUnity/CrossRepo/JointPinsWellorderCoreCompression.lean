import LogicUnity.CrossRepo.JointPinsWellorderCoreCardAnchor

/-!
# Exact compression of the critical-index action into its least cardinal bounds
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

open Cardinal
local notation "γ" => RealizeAbstractTables.gamma A z


theorem anchor_comparison (h : validAt) (i : ℕ) :
    anchorHeight z h i ≤ (γ) i ∧
    (anchorHeight z h i = (γ) i ↔ ∃ n, i = orbitAt n) := by
  have e (k) : anchorHeight z h (orbitAt k) = (γ) (orbitAt k) :=
    (anchor_orbit z h k).trans (gamma_orbit z L k).symm
  obtain ⟨n,l,t⟩ := index_interval L i
  refine ⟨?_,?_,?_⟩
  · rcases l.eq_or_lt with rfl|m
    · exact (e _).le
    exact (anchor_interior z h m t).le
  · intro m
    exact ⟨n,(l.eq_or_lt.resolve_right fun r => (anchor_interior z h r t).ne m).symm⟩
  rintro ⟨k,rfl⟩
  exact e k

structure Compressed (L : Leveled) (g : ℕ → O) : Prop extends ExactCore z L g where
  size : ∀ n i, kappa (initial L) (root L) n ≤ i → i < kappa (initial L) (root L) (n+1) →
    #(Set.Iio (g i)) = #(Set.Iio (κ n))
  interior : ∀ i, g i ≤ (γ) i ∧
    (g i = (γ) i ↔ ∃ n, i = kappa (initial L) (root L) n)

theorem compressed_anchor (h : validAt) : Compressed z L (anchorHeight z h) :=
  ⟨exact_anchor z h,fun _ _ => anchor_card z h,anchor_comparison z h⟩

theorem compressed_iff : (∃ g, Compressed z L g) ↔ validAt :=
  ⟨by rintro ⟨g,t⟩; exact (exact_core_iff z).mp ⟨g,t.toExactCore⟩,
    fun h => ⟨_,compressed_anchor z h⟩⟩

theorem critical_compressed : Critical ↔ ∃ L g, Compressed z L g := by
  simp only [Critical,compressed_iff]

theorem tables_compressed : Tables ↔ ∃ L g, Compressed z L g :=
  critical_tables.symm.trans (critical_compressed z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_comparison
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.compressed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_compressed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_compressed
