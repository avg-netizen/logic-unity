import LogicUnity.CrossRepo.JointPinsWellorderWindowCofinite
import LogicUnity.CrossRepo.JointPinsRankReindexCriterion

/-!
# Each shifted lift is exactly left application by the generator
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


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

local notation "level" => grade z

open Reindex
variable {σ τ : ℕ → ℕ}
variable {P Q : (ℕ → ℕ) → Prop}

theorem ne_prepend (u : σ ≠ id) : prepend σ ≠ id := by
  intro t
  apply u
  funext i
  exact Nat.succ.inj (congrFun t (i+1))

theorem prepend_action (h : StrictMono σ) (u : σ ≠ id) :
    (A).app z (arrow z h u) = arrow z (mono_prepend h) (ne_prepend u) := by
  obtain ⟨n,p,m,_⟩ := Reindex.first z h u
  have t : Reindex.Tail (skipAt 0) n := by intro i _; simp [skipAt]
  obtain ⟨r,s,k,e,w⟩ :=
    application_formula z (skipAt_mono 0) (omit_ne 0) h u p m t
  rw [arrow_skip] at e
  refine e.trans ((arrow_eq z s k _ _).mpr ?_)
  funext i
  rw [w]
  cases i with
  | zero => simp [skipAt,prepend]
  | succ i =>
    by_cases v : i < n
    · simp [skipAt,prepend,v,p i v]
    simp [skipAt,prepend,v]

theorem lift_action (h : StrictMono σ) (u : σ ≠ id) :
    liftIndex z h = (A).act (arrow z h u) := by
  funext a
  apply (V).injective
  exact (lift_levels z h _).trans (point_index (arrow z h u).val _).symm

theorem lift_applied (h : StrictMono σ) (u : σ ≠ id) :
    liftIndex z (mono_prepend h) = (A).act ((A).app z (arrow z h u)) := by
  rw [prepend_action]
  exact lift_action z _ _


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.prepend_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_applied
