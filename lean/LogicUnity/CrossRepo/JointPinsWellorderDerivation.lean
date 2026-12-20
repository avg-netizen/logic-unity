import LogicUnity.CrossRepo.JointPinsWellorderTransport

/-!
# A proof system for a failed upper bound

For a feasible problem, every false bound has a well-founded
derivation using a single edge at each step. A strict edge tests all
smaller bounds at its other endpoint. A labelled edge tests all
bounds up to its image. Only one ordinal is needed at a node.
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


namespace Problem
variable {P : Problem} {x : ℕ → α} {i : ℕ} {a : α}

inductive Refutation (P : Problem) (f : ℕ → α → α) : ℕ → α → Type v where
| smaller (i : ℕ) (a : α) (j : ℕ) (h : P.lt j i)
    (d : ∀ b < a, Refutation P f j b) : Refutation P f i a
| image (i : ℕ) (a : α) (k j : ℕ) (h : P.move k i j)
    (d : ∀ b ≤ f k a, Refutation P f j b) : Refutation P f i a

def Open (P : Problem) (f : ℕ → α → α) (i : ℕ) : Set α :=
  {a | ¬Nonempty (Refutation P f i a)}

variable (m : ∀ i, Monotone (f i))

include m in
theorem Refutation.excludes (q : P.Solves f x) (t : Refutation P f i a) : ¬ x i ≤ a := by
  induction t with
  | smaller i a j h _ ih => exact fun v => ih _ ((q.1 j i h).trans_le v) le_rfl
  | image i a k j h _ ih => exact fun v => ih _ ((q.2 k i j h).trans (m k v)) le_rfl

include m in
theorem Feasible.open (h : P.Feasible f) (i : ℕ) : (P.Open f i).Nonempty := by
  obtain ⟨x,q⟩ := h
  exact ⟨x i,fun ⟨t⟩ => t.excludes m q le_rfl⟩

variable [WellFoundedLT α]

theorem first_open (h : ∀ i, (P.Open f i).Nonempty) :
    P.Solves f (fun i => wellFounded_lt.min _ (h i)) := by
  constructor
  · intro j i u
    by_contra t
    apply wellFounded_lt.min_mem _ (h i)
    refine ⟨.smaller i _ j u ?_⟩
    intro b l
    have q : b ∉ P.Open f j := fun v => t ((wellFounded_lt.min_le v).trans_lt l)
    exact Classical.choice (Classical.byContradiction q)
  intro k i j u
  by_contra t
  apply wellFounded_lt.min_mem _ (h i)
  refine ⟨.image i _ k j u ?_⟩
  intro b l
  have q : b ∉ P.Open f j := fun v => t ((wellFounded_lt.min_le v).trans l)
  exact Classical.choice (Classical.byContradiction q)

include m in
theorem refutation_iff (h : P.Feasible f) :
    Nonempty (Refutation P f i a) ↔ ¬P.AtMost f i a := by
  constructor
  · rintro ⟨d⟩ ⟨x,q,u⟩
    exact d.excludes m q u
  intro l
  by_contra t
  exact l ⟨_,first_open (h.open m),wellFounded_lt.min_le (show a ∈ P.Open f i from t)⟩

end Problem

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.Refutation.excludes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.first_open
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.refutation_iff
