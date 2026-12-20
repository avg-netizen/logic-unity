import LogicUnity.CrossRepo.JointPinsWellorderCoreTests

/-!
# Pullback along the earlier slots of a finite support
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

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}


noncomputable def lowerRow (y : ℕ → O) (χ : O → O) (F : Finset O) (n : ℕ) :=
  (F.sort (· ≥ ·)).foldr (fun x a => unpack z a (χ x)) (y n)

theorem lower_empty (y : ℕ → O) (χ : O → O) (i : ℕ) : lowerRow z y χ ∅ i = y i := by
  simp [lowerRow]

theorem Earlier.fresh (t : Earlier d F) : d ∉ F := fun c => (t d c).false

theorem Earlier.sub (t : Earlier d F) (v : G ⊆ F) : Earlier d G := fun _ h => t _ (v h)

theorem Earlier.first (t : Earlier d F) (v : d ≤ a) : Earlier a F := fun _ h => (t _ h).trans_le v

theorem lower_insert (y : ℕ → O) (χ : O → O) (t : Earlier d F) (i : ℕ) :
    lowerRow z y χ (insert d F) i = unpack z (lowerRow z y χ F i) (χ d) := by
  unfold lowerRow
  erw [Finset.sort_insert (· ≥ ·) (fun a h => (t a h).le) t.fresh]
  rfl

theorem lower_eq (y : ℕ → O) (t : ∀ x ∈ F, χ x = τ x) :
    lowerRow z y χ F = lowerRow z y τ F := by
  funext n
  induction F using Finset.induction_on_max with
  | empty => rw [lower_empty,lower_empty]
  | insert x F h ih =>
    rw [lower_insert z _ _ h,lower_insert z _ _ h,t _ (Finset.mem_insert_self ..),
      ih (fun _ l => t _ (Finset.mem_insert_of_mem l))]

def pool (y : ℕ → O) (χ : O → O) (F : Finset O) :=
  ⋃ G : F.powerset, (Set.range (lowerRow z y χ G.val) ∪
    ⋃ k, Set.range ((U) k ∘ lowerRow z y χ G.val))

theorem pool_small (y : ℕ → O) (χ : O → O) (F : Finset O) : (pool z y χ F).Countable :=
  Set.countable_iUnion (fun _ => (Set.countable_range _).union
    (Set.countable_iUnion (fun _ => Set.countable_range _)))

theorem pool_row (y : ℕ → O) (χ : O → O) (t : G ⊆ F) (i : ℕ) :
    lowerRow z y χ G i ∈ pool z y χ F :=
  Set.mem_iUnion.mpr ⟨⟨G,Finset.mem_powerset.mpr t⟩,.inl (Set.mem_range_self i)⟩

theorem pool_act (y : ℕ → O) (χ : O → O) (t : G ⊆ F) (k i : ℕ) :
    (U) k (lowerRow z y χ G i) ∈ pool z y χ F :=
  Set.mem_iUnion.mpr ⟨⟨G,Finset.mem_powerset.mpr t⟩,
    .inr (Set.mem_iUnion.mpr ⟨k,i,rfl⟩)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_insert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pool_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pool_act
