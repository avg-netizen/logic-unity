import LogicUnity.CrossRepo.JointPinsWellorderCoreBudgetStep

/-!
# Iterating the local choices along a countable well-order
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

variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (initial L) (root L)
local notation "promote" => @Limit.grow X _ (initial L) (root L)

variable {ρ : X → Set.Iio o}
local notation "OS" => SmallSet (Set.Iio o)
variable {T₀ : SmallSet (Set.Iio o)}

structure AdmittedStart (ρ : X → O) where
  points : Set O
  small : points.Countable
  fits : ∀ a ∈ points, AdmitsAll z ρ a

variable [WellFoundedLT X] [Countable X]

omit [WellFoundedLT X] in
noncomputable def addRead (T : AdmittedStart z ρ) (c : X)
    (g : ∀ x, x < c → AdmittedSet z ρ x) : AdmittedSet z ρ c where
  points := T.points ∪ ⋃ b : Set.Iio c, readAt z (g b.val b.prop) '' (g b.val b.prop).points
  small := T.small.union (Set.countable_iUnion fun b => (g b.val b.prop).small.image _)
  fits := by
    rintro _ (m|m)
    · exact fun _ _ => T.fits _ m _
    obtain ⟨b,a,h,rfl⟩ := Set.mem_iUnion.mp m
    exact (readAt_spec z (g b.val b.prop)).later _ h _ b.prop

noncomputable def allReads (T : AdmittedStart z ρ) : ∀ c, AdmittedSet z ρ c :=
  (wellFounded_lt (α:=X)).fix (addRead z T)

variable {T' : AdmittedStart z ρ}
local notation "rowOf" => allReads z T'
local notation "reader" => fun c => readAt z (rowOf c)

theorem reads_eq (c : X) : rowOf c = addRead z T' c (fun b _ => rowOf b) := by
  unfold allReads
  rw [WellFounded.fix_eq]

theorem reads_start (c : X) (t : a ∈ T'.points) : a ∈ (rowOf c).points := by
  rw [reads_eq]
  exact .inl t

theorem reads_later (l : c < d₀) (t : a ∈ (rowOf c).points) :
    (reader) c a ∈ (rowOf d₀).points := by
  rw [reads_eq z d₀]
  exact .inr (Set.mem_iUnion.mpr ⟨⟨c,l⟩,a,t,rfl⟩)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.reads_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.reads_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.reads_later
