import LogicUnity.CrossRepo.JointPinsWellorderCorePriceTail

/-!
# A run of arbitrary rank ordinals can eventually skip no point in the core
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

theorem InHull.core (v : InHull z a) : Core z a := by
  obtain ⟨n,t⟩ := v
  exact ⟨n,t.layer z⟩

def acceptsCut (strict : Bool) (a p : O) :=
  if strict then a < p else a ≤ p

theorem accepts_lt (s : Bool) (t : a < p) : acceptsCut s a p := by
  cases s
  · exact t.le
  exact t

theorem accepts_le {s : Bool} (h : acceptsCut s a p) : a ≤ p := by
  cases s
  · exact h
  exact (show a < p from h).le

theorem accepts_move {s : Bool} (h : acceptsCut s a p) (w : List ℕ)
    (t : b ≤ ground z w a) : acceptsCut s b (ground z w p) := by
  cases s
  · exact t.trans ((ground_increasing z w).monotone h)
  exact t.trans_lt (ground_increasing z w h)

theorem Core.word (t : Core z a) (w : List ℕ) : Core z (ground z w a) := by
  induction w with
  | nil => exact t
  | cons k w ih => exact ih.action z k

theorem core_above (s : Bool) (a : O) :
    {p | acceptsCut s a p ∧ Core z p}.Nonempty := by
  obtain ⟨n,l⟩ := orbit_cofinal z a
  exact ⟨_,accepts_lt _ l,(InHull.orbit z n).core z⟩

noncomputable def coreRound (s : Bool) (a : O) := wellFounded_lt.min _ (core_above z s a)

theorem coreRound_spec (s : Bool) (a : O) :
    acceptsCut s a (coreRound z s a) ∧ Core z (coreRound z s a) :=
  wellFounded_lt.min_mem _ (core_above z s a)

theorem coreRound_le {s : Bool} (t : acceptsCut s a p) (v : Core z p) :
    coreRound z s a ≤ p :=
  wellFounded_lt.min_le (show p ∈ {p | acceptsCut s a p ∧ Core z p} from ⟨t,v⟩)

theorem coreRound_move (s : Bool) (t : a ≤ ground z w b) :
    coreRound z s a ≤ ground z w (coreRound z s b) :=
  coreRound_le z (accepts_move z (coreRound_spec z s b).1 _ t)
    ((coreRound_spec z s b).2.word z _)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.core_above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.coreRound_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.coreRound_move
