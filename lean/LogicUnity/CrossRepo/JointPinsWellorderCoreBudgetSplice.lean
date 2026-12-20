import LogicUnity.CrossRepo.JointPinsWellorderCoreBudgetPrice

/-!
# Removing an arbitrarily positioned insertion with variable seed bounds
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

variable [WellFoundedLT X] [Countable X]
variable {T' : AdmittedStart z ρ}
local notation "rowOf" => allReads z T'
local notation "reader" => fun c => readAt z (rowOf c)

theorem cost_splice (w : c ∉ F) (t : a ∈ T'.points) :
    costAt z T' (insert c F) ((U) (Limit.pos F c) a) = costAt z T' F a := by
  induction F using Finset.induction_on_max with
  | empty => exact cost_final z (by simp) t
  | insert x F h ih =>
    rcases lt_or_ge x c with l|l
    · exact cost_final z (fun a r => by
        rcases Finset.mem_insert.mp r with rfl|r
        · exact l
        exact (h _ r).trans l) t
    have u : c < x := lt_of_le_of_ne l (by rintro rfl; exact w (Finset.mem_insert_self ..))
    have v : ∀ a ∈ insert c F, a < x := by
      intro a r
      rcases Finset.mem_insert.mp r with rfl|r
      · exact u
      exact h _ r
    rw [Limit.pos_left l,Finset.insert_comm,cost_append z v,cost_append z h,
      ih (fun r => w (Finset.mem_insert_of_mem r))]

omit [WellFoundedLT X] [Countable X] in
theorem AdmitsAll.word (t : AdmitsAll z ρ a) (w : List ℕ) :
    AdmitsAll z ρ (ground z w a) := by
  induction w with
  | nil => exact t
  | cons k w ih => exact ih.action z k

omit [WellFoundedLT X] [Countable X] in
theorem admitted_words (v : ∀ n, AdmitsAll z ρ (y n)) :
    ∃ T : AdmittedStart z ρ, ∀ n w, ground z w (y n) ∈ T.points := by
  let S := ⋃ n, Set.range fun w => ground z w (y n)
  have c : S.Countable := Set.countable_iUnion fun _ => Set.countable_range _
  have h : ∀ a ∈ S, AdmitsAll z ρ a := by
    intro a t
    obtain ⟨n,w,rfl⟩ := Set.mem_iUnion.mp t
    exact (v n).word z w
  exact ⟨⟨S,c,h⟩,fun n w => Set.mem_iUnion.mpr ⟨n,w,rfl⟩⟩

theorem Insertions.cost (t : Insertions F G w) (v : ∀ w, ground z w a ∈ T'.points) :
    costAt z T' G (ground z w a) = costAt z T' F a := by
  induction t with
  | nil => rfl
  | next _ u ih => exact (cost_splice z u (v _)).trans ih


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cost_splice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.admitted_words
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Insertions.cost
