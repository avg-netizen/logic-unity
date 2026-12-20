import LogicUnity.CrossRepo.JointPinsWellorderCoreTowerSplice

/-!
# The same list of insertions transports labels and prices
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

inductive Insertions (F : Finset X) : Finset X → List ℕ → Prop
  | nil : Insertions F F []
  | next {G : Finset X} {w : List ℕ} {c : X} :
      Insertions F G w → c ∉ G → Insertions F (insert c G) (Limit.pos G c :: w)

theorem insertions_exist (t : F ⊆ G) : ∃ w, Insertions F G w := by
  suffices ∀ K : Finset X, ∃ w, Insertions F (K ∪ F) w by
    simpa only [Finset.union_eq_left.mpr t] using this G
  intro K
  induction K using Finset.induction_on with
  | empty => rw [Finset.empty_union]; exact ⟨_,.nil⟩
  | insert a K _ ih =>
    obtain ⟨w,s⟩ := ih
    rw [Finset.insert_union]
    by_cases u : a ∈ K ∪ F
    · rw [Finset.insert_eq_of_mem u]; exact ⟨_,s⟩
    exact ⟨_,s.next u⟩

theorem Insertions.sub (t : Insertions F G w) : F ⊆ G := by
  induction t with
  | nil => exact Finset.Subset.refl _
  | next _ _ ih => exact ih.trans (Finset.subset_insert ..)

theorem Insertions.grow (t : Insertions F G w) (L : Leveled) (i : ℕ) :
    @Limit.grow X _ (initial L) (root L) G (F,i) = (G,pass L w i) := by
  induction t with
  | nil => exact Limit.included _ (Finset.Subset.refl _)
  | next _ u ih =>
    rw [Limit.insert_any,ih,Limit.fresh _ u]
    rfl

theorem Insertions.price [WellFoundedLT X] [Countable X] {s : CO}
    (t : Insertions F G w) (h : CompleteBag z T) (v : s ∈ T.val) :
    priceAt z T G (withinWord z w s) = priceAt z T F s := by
  induction t with
  | nil => rfl
  | next _ u ih => exact (price_splice z u (h.words z v _)).trans ih


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.insertions_exist
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Insertions.grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Insertions.price
