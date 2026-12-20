import LogicUnity.CrossRepo.JointPinsWellorderCoreSeparation

/-!
# A separated copy of the labels suffices, even using independent reindexings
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

def ForwardGap (a b : O) :=
  ∃ σ : ℕ → ℕ, ∃ h : StrictMono σ, Separates z (liftIndex z h a) (liftIndex z h b)

theorem forwardGap_iff : ForwardGap z a b ↔ Separates z a b := by
  constructor
  · rintro ⟨_,h,m⟩
    exact (separates_lift z h).mp m
  exact fun t => ⟨_,strictMono_id,(separates_lift z strictMono_id).mpr t⟩

structure WeakCopy (L : Leveled) (y : ℕ → O) : Prop where
  moves : ∀ k i, y (@Limit.step (initial L) (root L) k i) ≤ (U) k (y i)

def SplitCopy (L : Leveled) := ∃ y, WeakCopy z L y ∧ ∀ i, ForwardGap z (y i) (y (i+1))

theorem WeakCopy.placement (t : WeakCopy z L y)
    (w : ∀ i, ForwardGap z (y i) (y (i+1))) : Placement z L (hullRound z ∘ y) := by
  refine ⟨strictMono_nat_of_lt_succ (fun i => ?_), fun _ => (hullRound_spec z _).2,?_⟩
  · exact (separates_iff z).mp ((forwardGap_iff z).mp (w i))
  exact fun k i => (hullRound_mono z (t.moves k i)).trans (hullRound_action z _ _)

theorem split_iff : SplitCopy z L ↔ validAt := by
  constructor
  · rintro ⟨_,t,w⟩
    exact (t.placement z w).test z
  intro h
  let t := (exact_anchor z h).place z
  exact ⟨_,⟨t.action⟩,fun i => (forwardGap_iff z).mpr
    ⟨_,t.inside (i+1),t.strict (Nat.lt_succ_self i),le_rfl⟩⟩

theorem weak_gamma (L : Leveled) : WeakCopy z L (γ) := by
  constructor
  intro k i
  change (γ) (@Limit.step (initial L) (root L) k i) ≤ (A).act (D k) ((γ) i)
  rw [Full.moves L,Limit.read_critical]

theorem critical_splits : Critical ↔ ∃ L, SplitCopy z L := by
  simp only [Critical,split_iff]

theorem tables_splits : Tables ↔ ∃ L, SplitCopy z L :=
  critical_tables.symm.trans (critical_splits z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.placement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.split_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.weak_gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_splits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_splits
