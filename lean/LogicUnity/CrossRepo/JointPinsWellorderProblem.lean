import LogicUnity.CrossRepo.JointPinsWellorderMonogenic

/-!
# A comparison problem on natural numbers

Two relations on natural numbers give the strict comparisons and
the labelled weak comparisons. There are no ordinal constants in a
problem. A height bound at one distinguished variable is imposed
separately. Nonempty families of solutions have pointwise minima.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


structure Problem where
  lt : ℕ → ℕ → Prop
  move : ℕ → ℕ → ℕ → Prop

def tail (f : ℕ → α → α) := fun i => f (i+1)

namespace Problem
variable {P : Problem} {x y : ℕ → α}

def Solves (P : Problem) (f : ℕ → α → α) (x : ℕ → α) : Prop :=
  (∀ i j, P.lt i j → x i < x j) ∧
  ∀ k i j, P.move k i j → x j ≤ f k (x i)

def AtMost (P : Problem) (f : ℕ → α → α) (r : ℕ) (a : α) : Prop :=
  ∃ x, P.Solves f x ∧ x r ≤ a

def Feasible (P : Problem) (f : ℕ → α → α) := ∃ x, P.Solves f x

variable [WellFoundedLT α] (h : P.Feasible f)

def values (P : Problem) (f : ℕ → α → α) (i : ℕ) := {a | ∃ x, P.Solves f x ∧ x i = a}

omit [WellFoundedLT α] in
theorem Feasible.available (h : P.Feasible f) (i : ℕ) : (P.values f i).Nonempty :=
  ⟨_,h.choose,h.choose_spec,rfl⟩

noncomputable def least (h : P.Feasible f) (i : ℕ) :=
  wellFounded_lt.min (P.values f i) (h.available i)

theorem attained (i : ℕ) : ∃ x, P.Solves f x ∧ x i = least h i :=
  wellFounded_lt.min_mem _ (h.available i)

theorem minimum (q : P.Solves f x) (i : ℕ) : least h i ≤ x i :=
  wellFounded_lt.min_le (s := P.values f i) ⟨x,q,rfl⟩

theorem solves_least : P.Solves f (least h) := by
  constructor
  · intro i j p
    obtain ⟨x,q,w⟩ := attained h j
    exact (minimum h q i).trans_lt ((q.1 _ _ p).trans_eq w)
  intro k i j p
  obtain ⟨x,q,w⟩ := attained h i
  rw [←w]
  exact (minimum h q j).trans (q.2 _ _ _ p)

theorem atMost_iff (r : ℕ) (a : α) : P.AtMost f r a ↔ least h r ≤ a := by
  constructor
  · rintro ⟨x,q,u⟩
    exact (minimum h q _).trans u
  exact fun t => ⟨_,solves_least h,t⟩

end Problem

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.solves_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.atMost_iff
