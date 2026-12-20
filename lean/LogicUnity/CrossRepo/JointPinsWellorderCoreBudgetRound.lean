import LogicUnity.CrossRepo.JointPinsWellorderCoreDepthTest

/-!
# Rounding to arbitrary slot bounds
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

theorem admitted_above (h : ∀ c, c₁ ≤ ρ c) (s : Bool) (a : O) :
    {p | acceptsCut s a p ∧ AdmitsAll z ρ p}.Nonempty := by
  obtain ⟨n,l⟩ := orbit_cofinal z a
  exact ⟨_,accepts_lt _ l,((InHull.orbit z n).core z).admitted z h⟩

noncomputable def budgetRound (h : ∀ c, c₁ ≤ ρ c) (s : Bool) (a : O) :=
  wellFounded_lt.min _ (admitted_above z h s a)

variable {H : ∀ c, kappa (universeAlgebra ho) z 1 ≤ ρ c}
local notation "near" => budgetRound z H

theorem budgetRound_spec (s : Bool) (a : O) :
    acceptsCut s a (near s a) ∧ AdmitsAll z ρ (near s a) :=
  wellFounded_lt.min_mem _ (admitted_above z H s a)

theorem budgetRound_le {s : Bool} (t : acceptsCut s a p) (v : AdmitsAll z ρ p) :
    near s a ≤ p :=
  wellFounded_lt.min_le (show p ∈ {p | acceptsCut s a p ∧ AdmitsAll z ρ p} from ⟨t,v⟩)

theorem budgetRound_move (s : Bool) (t : a ≤ ground z w b) :
    near s a ≤ ground z w (near s b) :=
  budgetRound_le z (accepts_move z (budgetRound_spec z (H:=H) s b).1 _ t)
    ((budgetRound_spec z (H:=H) s b).2.word z _)

theorem budget_miss (t : a < ground z w b)
    (u : ∀ s, near s a = ground z w (near s b)) :
    ∀ p, a ≤ p → p ≤ ground z w b → ¬AdmitsAll z ρ p := by
  intro p l v h
  rcases l.eq_or_lt with rfl|m
  · have q : near false a ≤ a := budgetRound_le z le_rfl h
    rw [u] at q
    exact t.not_ge (((ground_increasing z _).monotone (accepts_le
      (budgetRound_spec z (H:=H) false b).1)).trans q)
  have q : near true a ≤ p := budgetRound_le z m h
  rw [u] at q
  exact (ground_increasing z w (show b < near true b from
    (budgetRound_spec z (H:=H) true b).1)).not_ge (q.trans v)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.budgetRound_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.budgetRound_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.budget_miss
