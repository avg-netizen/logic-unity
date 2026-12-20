import LogicUnity.CrossRepo.JointPinsWellorderInterleave

/-!
# Once a shift is solvable, all later shifts are solvable

One map on the closure of a countable set works for every tail.
This only uses monotonicity of the sampled map on that closure and
the decrease of successive orbital actions.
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


local notation "act" => Bounds.actions A z
local notation "F" => fun n => Bounds.actions A (D n)
open Bounds

theorem solvable_tail (h : Solvable act) : Solvable (Bounds.tail act) := by
  intro S u
  let T := Solvable.close act ⟨S,u⟩
  have m : S ⊆ T.val := fun _ l => Solvable.inside l
  obtain ⟨t,w⟩ := h T.val T.prop
  refine ⟨t,w.1.mono m,?_,fun i a l => w.2.2 (i+1) a (m l)⟩
  intro a l
  have r : act 1 a ≤ act 0 a := decreasing z a (Nat.zero_le 1)
  exact (w.1.monotoneOn (Solvable.more 1 (m l)) (Solvable.more 0 (m l)) r).trans
    (w.2.1 a (m l))

theorem solvable_later {n k : ℕ} (h : Solvable ((F) n)) (m : n ≤ k) :
    Solvable ((F) k) := by
  induction k, m using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    change Solvable (Bounds.actions A (D (k+1)))
    rw [next_actions]
    exact solvable_tail (D k) ih

theorem ChosenStage.eventually (h : ChosenStage z) : ∃ n, ∀ k ≥ n, Solvable ((F) k) := by
  obtain ⟨n,w⟩ := (chosenStage_iff z).mp h
  exact ⟨n,fun _ => solvable_later z w⟩

theorem ChosenStage.exact (h : ChosenStage z) :
    ∃ n, ∀ k ≥ n, ∀ (R : Bounds.Problem) (t : R.Feasible act),
      column z t (k+1) = (U) k ∘ column z t k := by
  obtain ⟨n,w⟩ := h.eventually z
  refine ⟨n,?_⟩
  intro k m R t
  rw [column_next]
  obtain ⟨_,e⟩ := (exactMinima_iff A (D k)).mpr (w k m) R ((higher_iff z R k).mpr t)
  exact e

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.solvable_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.solvable_later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ChosenStage.eventually
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ChosenStage.exact
