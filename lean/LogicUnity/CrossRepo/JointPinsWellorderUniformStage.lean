import LogicUnity.CrossRepo.JointPinsWellorderMissed
import LogicUnity.CrossRepo.JointPinsWellorderBundle

/-!
# A single finite stage or one counterexample at every stage

Each comparison problem may first choose how far to shift the
critical sequence. Countable disjoint union then gives a single
stage which works for all problems.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins

theorem next_actions (n : ℕ) :
    Bounds.actions A (D (n+1)) = Bounds.tail (Bounds.actions A (D n)) := by
  have u : (A).app (D n) (D n) = D (n+1) := Products.Abstract.jj z le_rfl
  funext i
  exact congrArg (A).act (RootCover.successor u i)

theorem shifted_iff (R : Bounds.Problem) :
    R.Feasible (Bounds.tail act) ↔ R.Feasible act := by
  constructor
  · rintro ⟨x,w⟩
    exact feasible z w
  rintro ⟨x,w⟩
  exact ⟨_,Bounds.push A z w⟩

theorem stage_iff (R : Bounds.Problem) (n : ℕ) :
    R.Feasible (Bounds.actions A (D n)) ↔ R.Feasible act := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [next_actions,shifted_iff,ih]

theorem higher_iff (R : Bounds.Problem) (n : ℕ) :
    R.Feasible (Bounds.tail (Bounds.actions A (D n))) ↔ R.Feasible act :=
  (shifted_iff _ R).trans (stage_iff z R n)

def Clear (R : Bounds.Problem) :=
  ∀ h : R.Feasible (Bounds.tail act), ∃ d, Separates z R (Bounds.Problem.least h) d

theorem clear_iff : (∀ R, Clear z R) ↔ Solvable act := by
  constructor
  · intro t
    apply Reflects.solvable
    rintro R i a ⟨x,m,l⟩
    let h : R.Feasible (Bounds.tail act) := ⟨x,m⟩
    obtain ⟨_,u⟩ := t R h
    exact u.image_le z (Bounds.Problem.solves_least h)
      ((Bounds.Problem.minimum h m i).trans l)
  intro t R h
  obtain ⟨d,v⟩ := (boundedSeeds_iff z).mpr t R h
  exact ⟨d,fun i k l => ⟨_,v i,le_rfl,(Bounds.Problem.solves_least h).1 i k l⟩⟩

def ChosenStage :=
  ∀ R : Bounds.Problem, R.Feasible act → ∃ n, Clear (D n) R

theorem chosenStage_iff : ChosenStage z ↔ ∃ n, Solvable (Bounds.actions A (D n)) := by
  refine ⟨?_,?_⟩
  · intro t
    by_contra! h
    have b (n : ℕ) : ∃ R : Bounds.Problem, ¬ Clear (D n) R :=
      not_forall.mp (fun v => h n ((clear_iff _).mp v))
    choose P w using b
    have u (n : ℕ) : (P n).Feasible act := by
      by_contra k
      exact w n (fun r => (k ((higher_iff z _ n).mp r)).elim)
    let R := Bounds.Problem.bundle P
    have v := Bounds.Problem.bundle_feasible u
    obtain ⟨n,e⟩ := t R v
    let q := (higher_iff z R n).mpr v
    obtain ⟨d,a⟩ := e q
    apply w n
    intro p
    refine ⟨d,?_⟩
    intro i l m
    have y : R.lt (Nat.pair n i) (Nat.pair n l) := ⟨n,i,l,rfl,rfl,m⟩
    have s := a _ _ y
    rwa [Bounds.Problem.bundle_least q n p,Bounds.Problem.bundle_least q n p] at s
  rintro ⟨n,h⟩ R _
  exact ⟨n,(clear_iff _).mpr h R⟩

theorem ChosenStage.critical (h : ChosenStage z) : Critical := by
  obtain ⟨_,v⟩ := (chosenStage_iff z).mp h
  exact v.critical

theorem ChosenStage.tables (h : ChosenStage z) : Tables := critical_tables.mp (h.critical z)


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.stage_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.clear_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.chosenStage_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ChosenStage.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ChosenStage.tables
