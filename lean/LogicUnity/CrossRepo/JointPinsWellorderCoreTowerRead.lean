import LogicUnity.CrossRepo.JointPinsWellorderCoreTower

/-!
# Omitting a final slot in the comparison tower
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

noncomputable def priceAt (T : Bag) (F : Finset X) (s : CO) : CO :=
  (F.sort (· ≥ ·)).foldr (fun x => readKey z (tower z T X x)) s

variable {s : {a : Set.Iio o // Core z a}}

theorem price_nil (T : Bag) (s : CO) : priceAt z T (∅ : Finset X) s = s := by
  simp [priceAt]

theorem price_append (w : ∀ a ∈ F, a < c) (s : CO) :
    priceAt z T (insert c F) s = (old) c (priceAt z T F s) := by
  rw [priceAt,Finset.sort_insert (· ≥ ·) (fun a h => (w a h).le) (max_fresh w)]
  rfl

theorem price_ready (w : ∀ a ∈ F, a < c) (t : s ∈ T.val) :
    priceAt z T F s ∈ (here c).val := by
  induction F using Finset.induction_on_max generalizing c with
  | empty => rw [price_nil]; exact tower_entry z c t
  | insert x G u ih =>
    rw [price_append z u]
    exact tower_later z (w _ (Finset.mem_insert_self ..)) (ih u)

theorem price_strict (F : Finset X) : StrictMonoOn (priceAt z T F) T.val := by
  induction F using Finset.induction_on_max with
  | empty => intro a _ b _ l; rw [price_nil,price_nil]; exact l
  | insert x G u ih =>
    intro a r b t l
    rw [price_append z u,price_append z u]
    exact tower_strict z x (price_ready z u r) (price_ready z u t) (ih r t l)

theorem price_shift (F : Finset X) (t : s ∈ T.val) (k : ℕ) :
    priceAt z T F (within z (F.card+k) s) = within z k (priceAt z T F s) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [price_nil,price_nil,Finset.card_empty,Nat.zero_add]
  | insert x G u ih =>
    rw [price_append z u,price_append z u,Finset.card_insert_of_notMem (max_fresh u),
      Nat.add_right_comm G.card 1 k,Nat.add_assoc,ih (k+1)]
    exact tower_shift z (price_ready z u t) k

theorem price_final (w : ∀ a ∈ F, a < c) (t : s ∈ T.val) :
    priceAt z T (insert c F) (within z (Limit.pos F c) s) = priceAt z T F s := by
  rw [price_append z w,max_pos w,←Nat.add_zero F.card,price_shift z F t]
  exact tower_absorb z (price_ready z w t)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.price_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.price_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.price_final
