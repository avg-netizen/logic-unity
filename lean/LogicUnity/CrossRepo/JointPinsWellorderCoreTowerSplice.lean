import LogicUnity.CrossRepo.JointPinsWellorderCoreTowerRead

/-!
# An insertion anywhere preserves the exact value of each old point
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

variable [WellFoundedLT X] [Countable X]
local notation "here" => tower z T X
local notation "old" => fun x => readKey z (here x)

variable {s : {a : Set.Iio o // Core z a}}

theorem price_splice (w : c ∉ F) (t : s ∈ T.val) :
    priceAt z T (insert c F) (within z (Limit.pos F c) s) = priceAt z T F s := by
  induction F using Finset.induction_on_max with
  | empty => exact price_final z (by simp) t
  | insert x F h ih =>
    rcases lt_or_ge x c with l|l
    · exact price_final z (fun a r => by
        rcases Finset.mem_insert.mp r with rfl|r
        · exact l
        exact (h _ r).trans l) t
    have u : c < x := lt_of_le_of_ne l (by rintro rfl; exact w (Finset.mem_insert_self ..))
    have v : ∀ a ∈ insert c F, a < x := by
      intro a r
      rcases Finset.mem_insert.mp r with rfl|r
      · exact u
      exact h _ r
    rw [Limit.pos_left l,Finset.insert_comm,price_append z v,price_append z h,
      ih (fun r => w (Finset.mem_insert_of_mem r))]

noncomputable def withinWord (w : List ℕ) (s : CO) : CO :=
  ⟨ground z w s.val,by
    induction w with
    | nil => exact s.prop
    | cons k w ih => exact ih.action z k⟩

def CompleteBag (T : Bag) := ∀ k a, a ∈ T.val → within z k a ∈ T.val

theorem CompleteBag.words (h : CompleteBag z T) (t : s ∈ T.val) (w : List ℕ) :
    withinWord z w s ∈ T.val := by
  induction w with
  | nil => exact t
  | cons k w ih => exact h k _ ih

theorem complete_exists (y : ℕ → CO) :
    ∃ T : Bag, CompleteBag z T ∧ ∀ i, y i ∈ T.val := by
  let B : Bag := ⟨Set.range y,Set.countable_range _⟩
  refine ⟨Solvable.close (within z) B,?_,?_⟩
  · exact fun k _ u => Solvable.more k u
  exact fun i => Solvable.inside (Set.mem_range_self i)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.price_splice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.CompleteBag.words
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.complete_exists
