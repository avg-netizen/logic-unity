import LogicUnity.CrossRepo.JointPinsWellorderBoundedActivity
import LogicUnity.CrossRepo.JointPinsWellorderCommutation

/-!
# A necessary cofinal obstruction on every pure rank witness

If the all-orders test fails, reflection fails at one variable of
one countable system. Its least shifted solution is cofinal in the
rank. Every other shifted solution meeting the same bound has upward
comparisons at arbitrarily high labels.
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
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {a : Set.Iio o} {r : ℕ}

def Failure (R : Bounds.Problem) (r : ℕ) (a : O) :=
  R.AtMost (Bounds.tail (actions A z)) r ((j) a) ∧ ¬ R.AtMost (actions A z) r a

theorem exists_failure (h : ¬Critical) : ∃ R r a, Failure z R r a := by
  by_contra t
  apply h
  have d : Reflects (actions A z) := by
    intro R r a b
    exact Classical.byContradiction fun k => t ⟨R,r,a,b,k⟩
  exact d.solvable.critical

theorem Failure.cofinal (h : Failure z R r a) (t : R.Solves (Bounds.tail (actions A z)) x)
    (w : x r ≤ (j) a) (d : O) : ∃ i, d < x i := by
  by_contra! m
  exact h.2 (bounded z t ⟨d,by rintro _ ⟨i,rfl⟩; exact m i⟩ w)

theorem Failure.active (h : Failure z R r a) (t : R.Solves (Bounds.tail (actions A z)) x)
    (w : x r ≤ (j) a) (n : ℕ) : ∃ k i q, R.move k i q ∧ x i < x q ∧ n < k := by
  by_contra m
  exact h.2 (bounded_activity z t n (fun k i q b l => le_of_not_gt fun u =>
    m ⟨k,i,q,b,l,u⟩) w)

theorem Failure.least (h : Failure z R r a) :
    ∃ t : R.Feasible (Bounds.tail (actions A z)), Bounds.Problem.least t r ≤ (j) a ∧
      (∀ d, ∃ i, d < Bounds.Problem.least t i) ∧
      (∀ n, ∃ k i q, R.move k i q ∧ Bounds.Problem.least t i < Bounds.Problem.least t q ∧ n < k) := by
  obtain ⟨y,m,l⟩ := h.1
  let t : R.Feasible (Bounds.tail (actions A z)) := ⟨y,m⟩
  have b := (Bounds.Problem.minimum t m r).trans l
  have p := Bounds.Problem.solves_least t
  exact ⟨t,b,h.cofinal z p b,h.active z p b⟩

theorem pure_failure (ho : IsSuccPrelimit o) (e : RankEmbedding o) (m : MovesObject e)
    (h : ¬Critical) : ∃ R r a, Failure (generator ho e m) R r a :=
  exists_failure (generator ho e m) h

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.exists_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.active
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.pure_failure
