import LogicUnity.CrossRepo.JointPinsWellorderCoreRunRound

/-!
# Two readings force a closed interval gap on the whole tail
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

def MissesCore (a b : O) := ∀ p, a ≤ p → p ≤ b → ¬Core z p

theorem rounds_miss (t : a < ground z w b)
    (u : ∀ s, coreRound z s a = ground z w (coreRound z s b)) :
    MissesCore z a (ground z w b) := by
  intro p l v h
  rcases l.eq_or_lt with rfl|m
  · have q : coreRound z false a ≤ a := coreRound_le z le_rfl h
    rw [u] at q
    exact t.not_ge (((ground_increasing z _).monotone (accepts_le
      (coreRound_spec z false b).1)).trans q)
  have q : coreRound z true a ≤ p := coreRound_le z m h
  rw [u] at q
  exact (ground_increasing z w (show b < coreRound z true b from
    (coreRound_spec z true b).1)).not_ge (q.trans v)

variable [WellFoundedLT X] [Countable X]

theorem run_rounds (p : ∀ n, Insertions (B n) (B (n+1)) (W n))
    (t : ∀ n, y (n+1) ≤ ground z (W n) (y n)) :
    ∃ n, ∀ i ≥ n, ∀ s, coreRound z s (y (i+1)) = ground z (W i) (coreRound z s (y i)) := by
  have v (s) := core_tail z p (y:=coreRound z s ∘ y) (fun i => (coreRound_spec z s _).2)
    (fun i => coreRound_move z s (t i))
  obtain ⟨a,u⟩ := v false
  obtain ⟨b,q⟩ := v true
  refine ⟨max a b,fun i l s => ?_⟩
  cases s
  · exact u i ((le_max_left ..).trans l)
  exact q i ((le_max_right ..).trans l)

theorem run_misses (p : ∀ n, Insertions (B n) (B (n+1)) (W n))
    (t : ∀ n, y (n+1) < ground z (W n) (y n)) :
    ∃ n, ∀ i ≥ n, MissesCore z (y (i+1)) (ground z (W i) (y i)) := by
  obtain ⟨n,r⟩ := run_rounds z p (fun i => (t i).le)
  exact ⟨n,fun i l => rounds_miss z (t i) (r i l)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rounds_miss
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.run_rounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.run_misses
