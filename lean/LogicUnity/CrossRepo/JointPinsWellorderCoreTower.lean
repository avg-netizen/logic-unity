import LogicUnity.CrossRepo.JointPinsWellorderCoreDropTest

/-!
# Simultaneous exact comparison on every finite subset of a countable well-order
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

open Reindex
variable {σ : ℕ → ℕ}
variable {w : List ℕ}
variable {y : ℕ → Set.Iio o}
local notation "γ" => RealizeAbstractTables.gamma A z

open RootCover (SmallSet)
variable {X : Type} [LinearOrder X] {F G : Finset X} {c d₀ : X}
local notation "CO" => {a : Set.Iio o // Core z a}
local notation "Bag" => SmallSet CO
variable {T : SmallSet {a : Set.Iio o // Core z a}}

noncomputable def readKey (T : Bag) : CO → CO := (exact_core z T.val T.prop).choose

noncomputable def tower (T : Bag) (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X] :
    X → Bag := (wellFounded_lt (α:=X)).fix fun x g =>
  ⟨T.val ∪ ⋃ b : Set.Iio x, readKey z (g b.val b.prop) '' (g b.val b.prop).val,
    T.prop.union (Set.countable_iUnion fun b => (g b.val b.prop).prop.image _)⟩

variable [WellFoundedLT X] [Countable X]
local notation "here" => tower z T X
local notation "old" => fun x => readKey z (here x)

theorem tower_eq (c : X) : (here c).val =
    T.val ∪ ⋃ b : Set.Iio c, (old) b.val '' (here b.val).val := by
  unfold tower
  rw [WellFounded.fix_eq]

theorem tower_entry (c : X) {s : CO} (t : s ∈ T.val) : s ∈ (here c).val := by
  rw [tower_eq]
  exact .inl t

theorem tower_later (l : c < d₀) {s : CO} (t : s ∈ (here c).val) :
    (old) c s ∈ (here d₀).val := by
  rw [tower_eq]
  exact .inr (Set.mem_iUnion.mpr ⟨⟨c,l⟩,s,t,rfl⟩)

theorem tower_strict (c : X) : StrictMonoOn ((old) c) (here c).val :=
  (exact_core z _ (here c).prop).choose_spec.1

theorem tower_absorb {s : CO} (t : s ∈ (here c).val) : (old) c (within z 0 s) = s :=
  (exact_core z _ (here c).prop).choose_spec.2.1 s t

theorem tower_shift {s : CO} (t : s ∈ (here c).val) (k : ℕ) :
    (old) c (within z (k+1) s) = within z k ((old) c s) :=
  (exact_core z _ (here c).prop).choose_spec.2.2 k s t


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tower_entry
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tower_later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tower_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tower_absorb
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tower_shift
