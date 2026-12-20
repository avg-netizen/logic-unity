import LogicUnity.CrossRepo.JointPinsWellorderCoreBudgetTower

/-!
# Prices from bounds depending on the slot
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

noncomputable def costAt (T : AdmittedStart z ρ) (F : Finset X) (a : O) : O :=
  (F.sort (· ≥ ·)).foldr (fun c => readAt z (allReads z T c)) a

theorem cost_nil (T : AdmittedStart z ρ) (a : O) : costAt z T ∅ a = a := by
  simp [costAt]

theorem cost_append (w : ∀ a ∈ F, a < c) (p : O) :
    costAt z T' (insert c F) p = (reader) c (costAt z T' F p) := by
  rw [costAt,Finset.sort_insert (· ≥ ·) (fun a h => (w a h).le) (max_fresh w)]
  rfl

theorem cost_ready (w : ∀ a ∈ F, a < c) (t : a ∈ T'.points) :
    costAt z T' F a ∈ (rowOf c).points := by
  induction F using Finset.induction_on_max generalizing c with
  | empty => rw [cost_nil]; exact reads_start z c t
  | insert x G u ih =>
    rw [cost_append z u]
    exact reads_later z (w _ (Finset.mem_insert_self ..)) (ih u)

theorem cost_strict (F : Finset X) : StrictMonoOn (costAt z T' F) T'.points := by
  induction F using Finset.induction_on_max with
  | empty => intro a _ b _ l; rw [cost_nil,cost_nil]; exact l
  | insert x G u ih =>
    intro a r b t l
    rw [cost_append z u,cost_append z u]
    exact (readAt_spec z _).strict (cost_ready z u r) (cost_ready z u t) (ih r t l)

theorem cost_shift (F : Finset X) (t : a ∈ T'.points) (k : ℕ) :
    costAt z T' F ((U) (F.card+k) a) = (U) k (costAt z T' F a) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [cost_nil,cost_nil,Finset.card_empty,Nat.zero_add]
  | insert x G u ih =>
    rw [cost_append z u,cost_append z u,Finset.card_insert_of_notMem (max_fresh u),
      Nat.add_right_comm G.card 1 k,Nat.add_assoc,ih (k+1)]
    exact (readAt_spec z _).shift k _ (cost_ready z u t)

theorem cost_final (w : ∀ a ∈ F, a < c) (t : a ∈ T'.points) :
    costAt z T' (insert c F) ((U) (Limit.pos F c) a) = costAt z T' F a := by
  rw [cost_append z w,max_pos w,←Nat.add_zero F.card,cost_shift z F t]
  exact (readAt_spec z _).absorb _ (cost_ready z w t)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cost_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cost_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cost_final
