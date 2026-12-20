import LogicUnity.CrossRepo.JointPinsWellorderCoreDrop

/-!
# Moving a label through a finite list of skips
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

noncomputable def pass (L : Leveled) : List ℕ → ℕ → ℕ
  | [], i => i
  | k::w, i => @Limit.step (initial L) (root L) k (pass L w i)

theorem gamma_pass (L : Leveled) (w : List ℕ) (i : ℕ) :
    (γ) (pass L w i) = ground z w ((γ) i) := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [pass,gamma_move z L,ih,ground]

theorem WeakCopy.word (t : WeakCopy z L y) (w : List ℕ) (i : ℕ) :
    y (pass L w i) ≤ ground z w (y i) := by
  induction w with
  | nil => exact le_rfl
  | cons k w ih =>
    exact (t.moves k _).trans (((A).act_strictMono (D k)).monotone ih)

theorem WeakCopy.ordered (t : WeakCopy z L y) (m : Monotone y)
    (h : (γ) l < ground z w ((γ) i)) : y l ≤ ground z w (y i) := by
  rw [←gamma_pass z L] at h
  exact (m ((RealizeAbstractTables.strict A z).lt_iff_lt.mp h).le).trans (t.word z _ _)

theorem WeakCopy.strict (t : WeakCopy z L y) (m : StrictMono y)
    (h : (γ) l < ground z w ((γ) i)) : y l < ground z w (y i) := by
  rw [←gamma_pass z L] at h
  exact (m ((RealizeAbstractTables.strict A z).lt_iff_lt.mp h)).trans_le (t.word z _ _)

theorem hullRound_word (w : List ℕ) (a : O) :
    hullRound z (ground z w a) ≤ ground z w (hullRound z a) := by
  induction w with
  | nil => exact le_rfl
  | cons k w ih =>
    exact (hullRound_action z k _).trans (((A).act_strictMono (D k)).monotone ih)

theorem InHull.word (t : InHull z a) (w : List ℕ) : InHull z (ground z w a) := by
  induction w with
  | nil => exact t
  | cons k w ih => exact ih.action z k

theorem WeakCopy.rounded (t : WeakCopy z L y) : WeakCopy z L (hullRound z ∘ y) :=
  ⟨fun k i => (hullRound_mono z (t.moves k i)).trans (hullRound_action z _ _)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.gamma_pass
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.ordered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.hullRound_word
