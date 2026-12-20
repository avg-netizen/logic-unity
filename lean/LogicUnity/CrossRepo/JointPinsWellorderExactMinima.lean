import LogicUnity.CrossRepo.JointPinsWellorderTransport

/-!
# Exact preservation of pointwise least solutions

A strict bound at the image of an ordinal also reflects. An
inequality at one variable therefore determines its entire least
value, including at discontinuity points.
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


variable {P : Problem} {x : ℕ → α} {a : α} {i : ℕ}

theorem Solvable.pull_lt (h : Solvable f) (m : P.Solves (tail f) x) (v : x i < f 0 a) :
    ∃ y, P.Solves f y ∧ y i < a := by
  obtain ⟨t,w⟩ := h _ (requested x a)
  have p (q : ℕ) : x q ∈ request f x a := .inr (.inr (.inl (Set.mem_range_self q)))
  have b (k q : ℕ) : f (k+1) (x q) ∈ request f x a :=
    .inr (.inr (.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_range_self q⟩)))
  refine ⟨t ∘ x,⟨fun u v l => w.1 (p u) (p v) (m.1 _ _ l),?_⟩,?_⟩
  · intro k u v l
    exact (w.1.monotoneOn (p v) (b k u) (m.2 _ _ _ l)).trans (w.2.2 _ _ (p u))
  exact (w.1 (p i) (.inr (.inl rfl)) v).trans_le (w.2.1 _ (.inl rfl))

variable [WellFoundedLT α]

theorem Solvable.image_le (h : Solvable f) (l : P.Feasible f) (m : P.Solves (tail f) x)
    (i : ℕ) : f 0 (Problem.least l i) ≤ x i := by
  by_contra! v
  obtain ⟨_,w,d⟩ := h.pull_lt m v
  exact d.not_ge (Problem.minimum l w i)

variable (B : EmbeddingAlgebra.{v,w} α) (J : B.A)
local notation "act" => actions B J

def ExactMinima :=
  ∀ (P : Problem) (q : P.Feasible (tail act)), ∃ h : P.Feasible act,
    Problem.least q = B.act J ∘ Problem.least h

theorem exactMinima_iff : ExactMinima B J ↔ Solvable act := by
  constructor
  · intro t
    apply Reflects.solvable
    rintro P i a ⟨x,m,w⟩
    let q : P.Feasible (tail act) := ⟨x,m⟩
    obtain ⟨h,e⟩ := t P q
    apply (Problem.atMost_iff h i a).mpr
    apply (B.act_strictMono J).le_iff_le.mp
    exact (congrFun e.symm i).trans_le ((Problem.minimum q m i).trans w)
  intro h P q
  have r : P.Feasible act := by
    obtain ⟨x,m⟩ := q
    obtain ⟨_,u,_⟩ := h.reflects P 0 (x 0) ⟨x,m,(B.act_strictMono J).le_apply⟩
    exact ⟨_,u⟩
  refine ⟨r,funext fun i => ?_⟩
  exact (Problem.minimum q (push B J (Problem.solves_least r)) i).antisymm
    (h.image_le r (Problem.solves_least q) i)

theorem exactMinima_small : Critical ↔
    ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
      (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
      Countable B.A ∧ Function.Surjective (term B J) ∧
      (∀ g, B.app g g ≠ J) ∧ ExactMinima B J := by
  rw [critical_without_roots]
  unfold WithoutRoots
  simp only [exactMinima_iff]


end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.pull_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.image_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.exactMinima_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.exactMinima_small
