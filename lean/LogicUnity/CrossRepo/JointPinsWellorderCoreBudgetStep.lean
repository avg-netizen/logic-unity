import LogicUnity.CrossRepo.JointPinsWellorderCoreBudgetRead

/-!
# One exact read on a countable admissible set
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

structure AdmittedSet (ρ : X → O) (c : X) where
  points : Set O
  small : points.Countable
  fits : ∀ a ∈ points, AdmitsFrom z ρ c a

structure AdmittedRead (T : AdmittedSet z ρ c) (f : O → O) : Prop where
  strict : StrictMonoOn f T.points
  later : ∀ a ∈ T.points, ∀ d > c, AdmitsFrom z ρ d (f a)
  absorb : ∀ a ∈ T.points, f ((U) 0 a) = a
  shift : ∀ k a, a ∈ T.points → f ((U) (k+1) a) = (U) k (f a)

theorem admittedRead_exists (T : AdmittedSet z ρ c) : ∃ f, AdmittedRead z T f := by
  let S := T.points ∪ ⋃ k, (U) k '' T.points
  have s : S.Countable := T.small.union (Set.countable_iUnion (fun _ => T.small.image _))
  have w : ∀ a ∈ S, Admits z ρ c a := by
    rintro _ (m|m)
    · exact T.fits _ m _ le_rfl
    obtain ⟨k,a,r,rfl⟩ := Set.mem_iUnion.mp m
    exact (T.fits _ r).action z k _ le_rfl
  obtain ⟨f,h⟩ := read_all z s w
  have v (k a) (t : a ∈ T.points) : (U) k a ∈ S :=
    .inr (Set.mem_iUnion.mpr ⟨k,a,t,rfl⟩)
  refine ⟨f,?_,?_,?_,?_⟩
  · exact fun _ t _ b l => (h _ (.inl t) _ (.inl b) none).2.1 l
  · exact fun a t _ l _ u => (h _ (.inl t) _ (.inl t) none).1 _ (l.trans_le u)
  · exact fun a t => (h _ (.inl t) _ (v 0 _ t) none).2.2 rfl
  exact fun k a t => (h _ (.inl t) _ (v (k+1) _ t) (some k)).2.2 rfl

noncomputable def readAt (T : AdmittedSet z ρ c) : O → O :=
  (admittedRead_exists z T).choose

theorem readAt_spec (T : AdmittedSet z ρ c) : AdmittedRead z T (readAt z T) :=
  (admittedRead_exists z T).choose_spec


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.admittedRead_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.readAt_spec
